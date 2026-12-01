open Nkpl_parser

type lexer_state = {
  lookahead : Nkpl_parser.token Queue.t;
  mutable prev_token : Nkpl_parser.token option ref;
}

let fresh_state () = {
  lookahead = Queue.create ();
  prev_token = ref None;
}

let to_string t = match t with
| DROP -> "DROP"
| SKIP -> "SKIP"
| IMPORT -> "IMPORT"
| CHECK -> "CHECK"
| PRINT -> "PRINT"
| TIKZ -> "TIKZ"
| REP -> "REP"
| SIMULATE -> "SIMULATE"
| EXHAUSTIVE -> "EXHAUSTIVE"
| BESTEFFORT -> "BESTEFFORT"
| FOR -> "FOR"
| FWD -> "FWD"
| BWD -> "BWD"
| EXISTS -> "EXISTS"
| FORALL -> "FORALL"
| DO -> "DO"
| DOTDOT -> "DOTDOT"
| IN -> "IN"
| LPAR -> "LPAR"
| RPAR -> "RPAR"
| PLUS -> "PLUS"
| DIFF -> "DIFF"
| DOT -> "DOT"
| STAR -> "STAR"
| NEG -> "NEG"
| AND -> "AND"
| TST -> "TST"
| XOR -> "XOR"
| DUP -> "DUP"
| MOD -> "MOD"
| EQUIV -> "EQUIV"
| NEQUIV -> "NEQUIV"
| LEQ -> "LEQ"
| NTST -> "NTST"
| FILENAME s -> Printf.sprintf "FILENAME(%s)" s
| IDENT s -> Printf.sprintf "IDENT(%s)" s
| NUM i -> Printf.sprintf "NUM(%d)" i
| NEWLINE -> "<newline>"
| RANGESUM -> "RANGESUM"
| EOF -> "EOF"
| LAMBDA -> "LAMBDA"
| ARROW -> "ARROW"
| RBRACE -> "RBRACE"
| LBRACE -> "LBRACE"
| LCURLY -> "LCURLY"
| RCURLY -> "RCURLY"
| COM -> "COM"
| NETSRC -> "NETSRC"
| NETDST -> "NETDST"
| CIDR c -> Printf.sprintf "CIDR(%s)" (Cidr.to_string c)
| INTERFACE -> "INTERFACE"
| ALWAYS -> "ALWAYS"
| SOMETIMES -> "SOMETIMES"
| BIND (n, t) -> Printf.sprintf "BIND(%s = %s)" n t
| HEXADDR s -> Printf.sprintf "HEXADDR(%s)" s
| ANNOT (k, a) -> Printf.sprintf "ANNOT(%s, %s)" k a

let can_end_cmd t = match t with
| Some(DROP | SKIP | DUP | RPAR | STAR | NUM _ | IDENT _ | FILENAME _
       (* UPDATE-04: a line may end in a binding or an address *)
       | RCURLY | BIND _ | HEXADDR _ | CIDR _
       (* FEATURE-09 *)
       | ANNOT _) -> true
| _ -> false

let can_begin_cmd t = match t with
| IMPORT | CHECK | PRINT | TIKZ | REP | SIMULATE | FOR | IDENT _
| INTERFACE | BIND _ -> true
| _ -> false

let digit = [%sedlex.regexp? '0' .. '9']
let number = [%sedlex.regexp? Opt '-', Plus digit]
let subdigit = [%sedlex.regexp? 0x2080 .. 0x2089]
let letter = [%sedlex.regexp? 'a' .. 'z' | 'A' .. 'Z']
let letteru = [%sedlex.regexp? 'a' .. 'z' | 'A' .. 'Z' | '_']
let alphanum = [%sedlex.regexp? digit | letter | subdigit | '_' | '-' ]
let ch = [%sedlex.regexp? digit | number | letter | '.' | '/' | '_' | '-']
let fn = [%sedlex.regexp? Star ch]
let whsp = [%sedlex.regexp? ' ' | '\t' | '\r' | '\n' | '?']
let newline = [%sedlex.regexp? '\n']
let comment = [%sedlex.regexp? "--", Star (Compl (Chars "\n")), '\n']
let cidr = [%sedlex.regexp? (Plus digit, '.', Plus digit, '.', Plus digit, '.', Plus digit, '/', Plus digit) | (Plus digit, '.', Plus digit, '.', Plus digit, '.', Plus digit) ]

(* UPDATE-04: IPv6 literals (2001:db8::/32, ::ffff:10.0.0.1): hex digits
   and at least two ':', an optional dotted-quad tail and an optional /LEN.
   Parsed by Ip6 in the parser (UPDATE-08: MAC literals are gone). *)
let hexd = [%sedlex.regexp? '0' .. '9' | 'a' .. 'f' | 'A' .. 'F']
let hexaddr = [%sedlex.regexp? Star hexd, ':', Star hexd, ':', Star (hexd | ':'),
                Opt (Plus digit, '.', Plus digit, '.', Plus digit, '.', Plus digit),
                Opt ('/', Plus digit)]
let hspace = [%sedlex.regexp? ' ' | '\t']

(* FIX-05: every lexer error is a catchable Decl.Error with the line of the
   offending lexeme (never [exit]); Interp.load_file returns it. *)
let fail buf kind fmt =
  let first, _ = Sedlexing.lexing_positions buf in
  Printf.ksprintf
    (fun s ->
      raise (Decl.Error (kind, Printf.sprintf "line %d, column %d: %s"
                                 first.pos_lnum (first.pos_cnum - first.pos_bol) s)))
    fmt

(* Sedlex's [_] case consumes nothing, so the character is read here. *)
let unrecognized buf =
  let s = Sedlexing.Utf8.lexeme buf in
  let s =
    if s <> "" then s
    else match Sedlexing.next buf with
      | Some u -> let b = Buffer.create 4 in Buffer.add_utf_8_uchar b u; Buffer.contents b
      | None -> "" in
  fail buf Decl.Syntax "unrecognized character %S" s

let cidr_of_lexeme buf =
  let s = Sedlexing.Latin1.lexeme buf in
  try Cidr.of_string s with Failure _ -> fail buf Decl.Address "invalid network address %s" s
(* [bind @NAME = TEXT]: the rest of the line is backend text (an nft
   construct for nktables), which netkat keeps uninterpreted. The '@' is
   optional here so that [bind NAME = ...] gets a helpful error (Nkopaque). *)
let bind = [%sedlex.regexp? "bind", Plus hspace, Opt '@', letteru, Star alphanum, Star hspace, '=',
             Star (Compl (Chars "\n"))]

(* FEATURE-09: [log("PREFIX")] and [counter("NAME")], one token each, so
   [log] and [counter] stay identifiers everywhere else. The string is any
   printable ASCII but '"' and '\\'; Nkannot validates it. *)
let annot_char = [%sedlex.regexp? 0x20 .. 0x21 | 0x23 .. 0x5B | 0x5D .. 0x7E]
let annot = [%sedlex.regexp? ("log" | "counter"), Star hspace, '(', Star hspace, '"',
              Star annot_char, '"', Star hspace, ')']

let rec peek_token state buf =
  if Queue.is_empty state.lookahead then begin
    let t = raw_token buf in
    Queue.add t state.lookahead
  end;
  Queue.peek state.lookahead

and token state buf =
  let t = if not (Queue.is_empty state.lookahead) then
    Queue.take state.lookahead
  else
    raw_token buf
  in
  let next_token = peek_token state buf in
  let return t = (
    state.prev_token := Some(t);
    t
  ) in
  let test = (can_end_cmd !(state.prev_token)) && (can_begin_cmd next_token) in
  (*Printf.printf "prev: %s, current: %s --> %s\n"
    (match !(state.prev_token) with None -> "<none>" | Some(t) -> to_string t)
    (to_string t)
    (if test then "true" else "false");*)
  match t with
  | NEWLINE -> if test then return t else token state buf
  | _ -> return t

and raw_token buf =
  match%sedlex buf with
  | comment (* line comment *)
  | newline, Star (newline | whsp) -> NEWLINE
  | whsp -> raw_token buf    (* ignore whitespace *)
  | "rangesum" ->  RANGESUM
  | "import" ->  IMPORT
  | "check" ->  CHECK
  | "print" ->  PRINT
  | "tikz" ->  TIKZ
  | "interface" -> INTERFACE
  | "always" -> ALWAYS
  | "sometimes" -> SOMETIMES
  | bind -> BIND (Nkopaque.split_bind (Sedlexing.Utf8.lexeme buf))
  | annot -> ANNOT (Nkannot.split (Sedlexing.Latin1.lexeme buf))
  | hexaddr -> HEXADDR (Sedlexing.Latin1.lexeme buf)
  | "netsrc" -> NETSRC
  | "netdst" -> NETDST
  | "drop"
  | "emp" ->  DROP
  | "eps"
  | "skip" ->  SKIP
  | "forward" ->  FWD
  | "backward" ->  BWD
  | "exists" ->  EXISTS
  | "forall" ->  FORALL
  | "rep" ->  REP
  | "simulate" ->  SIMULATE
  | "exhaustive" ->  EXHAUSTIVE
  | "best_effort" ->  BESTEFFORT
  | "for" ->  FOR
  | "do" ->  DO
  | ".." ->  DOTDOT
  | "in" ->  IN
  | cidr ->  CIDR (cidr_of_lexeme buf)
  | '(' ->  LPAR
  | ')' ->  RPAR
  | '[' ->  LBRACE
  | ']' ->  RBRACE
  | '{' ->  LCURLY
  | '}' ->  RCURLY
  | '\\' ->  LAMBDA
  | '|'
  | '+' ->  PLUS
  | '-' ->  DIFF
  | '.'
  | ';' ->  DOT
  | ',' ->  COM
  | '*' ->  STAR
  | '~' ->  NEG
  | '&' ->  AND
  | '=' ->  TST
  | '^' ->  XOR
  | "dup" ->  DUP
  | "=>"
  | "->" ->  ARROW
  | ":="
  | "<-" ->  MOD
  | "==" ->  EQUIV
  | "!==" ->  NEQUIV
  | "<=" ->  LEQ
  | "!=" ->  NTST
  | number ->
    let s = Sedlexing.Latin1.lexeme buf in
    (match int_of_string_opt s with
     | Some n -> NUM n
     | None -> fail buf Decl.Syntax "number %s is out of range" s)

  (* Unicode symbols for compatibility with 5stars *)
  | math -> let s = Sedlexing.Utf8.lexeme buf in
            begin match s with
            | "\u{21d2}" ->  ARROW  (* ⇒ *)
            | "\u{2295}" ->  XOR    (* ⊕ *)
            | "\u{2227}"           (* ∧ *)
            | "\u{2229}" ->  AND    (* ∩ *)
            | "\u{00AC}" ->  NEG    (* ¬ *)
            | "\u{22c5}" ->  DOT    (* ⋅ *)
            | "\u{03b4}" ->  DUP    (* δ *)
            | "\u{03b5}" ->  SKIP   (* ε *)
            | "\u{2205}" ->  DROP   (* ∅ *)
            | "\u{22a4}" ->  SKIP   (* ⊤ *)
            | "\u{22a5}" ->  DROP   (* ⊥ *)
            | "\u{222a}"           (* ∪ *)
            | "\u{2228}" ->  PLUS   (* ∨ *)
            | "\u{2190}" ->  MOD    (* ← *)
            | "\u{22c6}" ->  STAR   (* ⋆ *)
            | "\u{2261}" ->  EQUIV  (* ≡ *)
            | "\u{2262}" ->  NEQUIV (* ≢ *)
            | "\u{2260}" ->  NTST   (* ≠ *)
            | "\u{2208}" ->  IN     (* ∈ *)
            | _ -> fail buf Decl.Syntax "unknown math symbol %S" s
            end
  | 'T' -> SKIP
  | letteru, Star alphanum ->
    let s = Sedlexing.Utf8.lexeme buf in
     (IDENT(s))
  | lowercase ->
      begin match Sedlexing.Utf8.lexeme buf with
      | "\u{03b5}" ->  SKIP  (* ε *)
      | "\u{03b4}" ->  DUP    (* δ *)
      | "\u{03bb}" ->  LAMBDA (* λ *)
      | _ -> unrecognized buf
      end
  | '@', Plus alphanum ->
    let s = Sedlexing.Utf8.lexeme buf in
    (*String.iter (fun c -> Printf.printf "char: %c\n" c) s;*)
     (IDENT (s))
  | '"', fn, '"' -> 
      let s = Sedlexing.Latin1.lexeme buf in
      let fn = String.sub s 1 (String.length s - 2) in
       (FILENAME fn)
  | '"', fn ->
      fail buf Decl.Syntax
        "unterminated string %s (a file name holds only letters, digits and . / _ - and ends with \")"
        (Sedlexing.Utf8.lexeme buf)
  | eof -> EOF
  | _ -> unrecognized buf
