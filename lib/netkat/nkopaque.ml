(* UPDATE-04 (was nktables' FEATURE-05 front end): opaque predicates.
   UPDATE-08: no `opaque` keyword; a predicate is a plain macro and the
   binding makes its field opaque.

     game_site = @game_site=1           ->  a plain macro
     bind @game_site = ip daddr @games  ->  (no command; the text is recorded)
     check always A == B                ->  Nkcmd.QCheck (Always, ...)

   An opaque predicate is a free boolean field [@NAME], tested only as
   [@NAME=1] / [@NAME!=1] and never modified (checked on evaluated
   expressions: [misuse] here, Field_map in nktables). The binding is
   backend text (for nktables an nft construct); netkat keeps it
   uninterpreted. Check modes quantify over the bound fields a check depends
   on; Interp decides them. *)

let decls : string list ref = ref [] (* newest first *)
let binds : (string, int * string) Hashtbl.t = Hashtbl.create 8

let reset () =
  decls := [];
  Hashtbl.reset binds

(* The bound names (without '@'), in declaration order. *)
let names () = List.rev !decls
let binding n = Hashtbl.find_opt binds n

(* The opaque fields, in declaration order. *)
let fields () = List.map (fun n -> Field.get_or_assign_fid ("@" ^ n)) (names ())

(* [bind @NAME = TEXT], as lexed: [field] is what follows [bind], TEXT
   everything after the first '='. *)
let bind ~line (field : string) (text : string) : Nkcmd.t =
  let name =
    if String.length field > 1 && field.[0] = '@' then String.sub field 1 (String.length field - 1)
    else
      Decl.fail ~line Decl.Opaque
        "bind %s: a binding names the field it makes opaque; write `bind @%s = ...` (and the \
         predicate as the macro `%s = @%s=1`)"
        field field field field
  in
  if (not (Decl.valid_name name)) || Ip6.is_field field then
    Decl.fail ~line Decl.Opaque "%S cannot name an opaque predicate" field;
  if Hashtbl.mem binds name then Decl.fail ~line Decl.Opaque "%s is bound twice" field;
  Hashtbl.replace binds name (line, text);
  decls := name :: !decls;
  Nkcmd.Declare (Printf.sprintf "bind %s = %s" field text)

let pname f =
  let s = Field.get_or_fail_fid f in
  String.sub s 1 (String.length s - 1)

(* R20 on an evaluated expression (definitions the parser did not see, such
   as imported ones): an opaque field is tested only against 1 and never
   modified. *)
let misuse (opq : Field.t list) (e : Nk.t) : string option =
  let is f = List.mem f opq in
  let rec nk = function
    | Nk.Drop | Nk.Skip | Nk.Dup -> None
    | Nk.Filter (_, f, v) when is f && Value.to_int v <> 1 ->
        let n = Field.get_or_fail_fid f in
        Some
          (Printf.sprintf "the opaque field %s is tested against %d; test it only as %s=1 or %s!=1"
             n (Value.to_int v) n n)
    | Nk.Filter _ -> None
    | Nk.Mod (f, _) when is f -> Some (Printf.sprintf "opaque predicate %s cannot be modified" (pname f))
    | Nk.Mod _ -> None
    | Nk.Seq l | Nk.Union l | Nk.Intersect l -> List.find_map nk l
    | Nk.Star e -> nk e
    | Nk.Diff (a, b) | Nk.Xor (a, b) -> ( match nk a with None -> nk b | r -> r)
  in
  nk e

(* Splits [s] at its [--] comment. A [--] inside an identifier (netkat lexes
   [a--b] as one identifier) is not a comment. *)
let strip_comment s =
  let is_ident_char = function
    | 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' | '-' -> true
    | _ -> false
  in
  let n = String.length s in
  let rec go i =
    if i + 1 >= n then s
    else if s.[i] = '-' && s.[i + 1] = '-' && (i = 0 || not (is_ident_char s.[i - 1])) then
      String.sub s 0 i
    else go (i + 1)
  in
  go 0

(* The lexer's BIND token text, "bind @NAME = TEXT": ("@NAME", TEXT). *)
let split_bind (lexeme : string) : string * string =
  let e = String.index lexeme '=' in
  let name = String.trim (String.sub lexeme 4 (e - 4)) in
  let text = String.sub lexeme (e + 1) (String.length lexeme - e - 1) in
  (name, String.trim (strip_comment text))
