(* FEATURE-09 (nktables): log and counter annotations.

     log("blocked games")   ->  @log("blocked games") <- 1
     counter("ssh")         ->  @counter("ssh") <- 1

   An annotation is a modification of a field of its own, named by the
   annotation (an identifier cannot contain '(' or '"', so users cannot
   write the field). Equal annotations are one field. The field is only ever
   written, never tested, so a policy's outputs with the annotation fields
   projected away are those of the policy with every annotation replaced by
   [skip]: netkat's own commands see that ([erase], applied by Interp). The
   projection commutes with [.], [+] and [*] but not with [&], [-], [^] or
   [~], so an annotation under one of those is an error (Interp.eval). A
   backend (nktables) keeps the modifications and reads them back with
   [of_field]. *)

type t = Log of string | Counter of string

let to_string = function
  | Log p -> Printf.sprintf "log(\"%s\")" p
  | Counter c -> Printf.sprintf "counter(\"%s\")" c

let field_name a = "@" ^ to_string a

(* Set once an annotation is lowered: [contains] and [erase] are no-ops
   (no traversal) for the policies that have none. *)
let used = ref false

let field a =
  used := true;
  Field.get_or_assign_fid (field_name a)

let between ~prefix ~suffix s =
  let n = String.length s and p = String.length prefix and q = String.length suffix in
  if n >= p + q && String.starts_with ~prefix s && String.ends_with ~suffix s then
    Some (String.sub s p (n - p - q))
  else None

let of_name s =
  match between ~prefix:"@log(\"" ~suffix:"\")" s with
  | Some p -> Some (Log p)
  | None -> (
      match between ~prefix:"@counter(\"" ~suffix:"\")" s with
      | Some c -> Some (Counter c)
      | None -> None)

let of_field f = if !used then of_name (Field.get_or_fail_fid f) else None
let is_field f = of_field f <> None

(* The annotations written in the file being loaded, with their lines, in
   order (reset by Interp.reset_declarations). A backend uses it to reject
   an annotation that never fires: [log("x") . drop] evaluates to [drop],
   so the annotation is gone from the policy itself. *)
let written : (t * int) list ref = ref []

let reset () = written := []

let printable c = c >= ' ' && c <= '~' && c <> '"' && c <> '\\'

(* [log("...")] / [counter("...")] as lexed: (keyword, the string). *)
let split (lexeme : string) : string * string =
  let i = String.index lexeme '"' and j = String.rindex lexeme '"' in
  let kw = String.trim (String.sub lexeme 0 (String.index lexeme '(')) in
  (kw, String.sub lexeme (i + 1) (j - i - 1))

(* The parser's atom: validates and lowers (R23). *)
let lower ~line (kw, arg) : Nkexp.t =
  let a =
    match kw with
    | "log" ->
        if arg = "" || String.length arg > 127 || not (String.for_all printable arg) then
          Decl.fail ~line Decl.Annotation
            "log(%S): a log prefix is 1 to 127 printable characters, without \" or \\" arg;
        Log arg
    | _ ->
        if (not (Decl.valid_name arg)) || String.length arg > 64 then
          Decl.fail ~line Decl.Annotation
            "counter(%S): a counter name is letters, digits and _, not starting with a \
             digit, at most 64 characters"
            arg;
        Counter arg
  in
  if not (List.mem_assoc a !written) then written := !written @ [ (a, line) ];
  Nkexp.modif (field a) (Value.of_int 1)

(* [fs] without annotation fields: the packet fields traces show. *)
let packet_fields (fs : Field.S.t) : Field.S.t =
  if !used then Field.S.filter (fun f -> not (is_field f)) fs else fs

(* The first annotation modified in [e], if any. *)
let rec find (e : Nk.t) : t option =
  match e with
  | Nk.Mod (f, _) -> of_field f
  | Nk.Drop | Nk.Skip | Nk.Dup | Nk.Filter _ -> None
  | Nk.Seq l | Nk.Union l | Nk.Intersect l -> List.find_map find l
  | Nk.Star e -> find e
  | Nk.Diff (a, b) | Nk.Xor (a, b) -> ( match find a with None -> find b | r -> r)

let contains e = !used && find e <> None

(* [e] with every annotation replaced by [skip]: its NetKAT meaning. *)
let erase (e : Nk.t) : Nk.t =
  if not (contains e) then e
  else
    let rec go = function
      | Nk.Mod (f, _) when is_field f -> Nk.skip
      | (Nk.Drop | Nk.Skip | Nk.Dup | Nk.Filter _ | Nk.Mod _) as e -> e
      | Nk.Seq l -> Nk.seq (List.map go l)
      | Nk.Union l -> Nk.union (List.map go l)
      | Nk.Intersect l -> Nk.intersect (List.map go l)
      | Nk.Star e -> Nk.star (go e)
      | Nk.Diff (a, b) -> Nk.diff (go a) (go b)
      | Nk.Xor (a, b) -> Nk.xor (go a) (go b)
    in
    go e

(* R23: an operand of [op] (&, -, ^ or ~) contains an annotation. *)
let check_operands (op : string) (es : Nk.t list) : unit =
  if !used then
    match List.find_map find es with
    | Some a ->
        Decl.fail Decl.Annotation
          "%s is under %s; an annotation may only appear under ., + and * (under &, -, ^ \
           and ~ it would change what the policy outputs)"
          (to_string a) op
    | None -> ()
