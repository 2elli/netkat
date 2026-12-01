(* UPDATE-04: errors and the name registry shared by netkat's declaration
   macros (Nkiface: interfaces; Nkopaque: bindings and check modes; Ip6:
   IPv6 address literals).

   A declaration takes effect from its line on, like a netkat constant. The
   tables are global, like Field's, and are cleared by [reset] (called by
   Interp.interp_file and Interp.load_file before a top-level file). *)

type kind =
  | Syntax  (** the text does not fit the grammar *)
  | Interface  (** an interface is undeclared or declared wrongly *)
  | Opaque  (** a bind declaration is wrong *)
  | Opaque_use  (** an opaque field is tested against a value other than 1, or modified *)
  | Check_mode  (** a check over an opaque predicate states no mode *)
  | Address  (** an IPv6 literal is malformed or misused *)
  | Annotation  (** FEATURE-09: a log/counter annotation is malformed or under &, -, ^, ~ *)
  | Quantifier  (** FEATURE-11: the body of exists/forall is not a predicate *)

exception Error of kind * string

let kind_to_string = function
  | Syntax -> "syntax"
  | Interface -> "interface"
  | Opaque -> "opaque"
  | Opaque_use -> "opaque use"
  | Check_mode -> "check mode"
  | Address -> "address"
  | Annotation -> "annotation"
  | Quantifier -> "quantifier"

let () =
  Printexc.register_printer (function
    | Error (k, m) -> Some (Printf.sprintf "netkat %s error: %s" (kind_to_string k) m)
    | _ -> None)

(* [fail ~line kind fmt]: raises Error with "line N: " in front. *)
let fail ?line kind fmt =
  Printf.ksprintf
    (fun s ->
      raise
        (Error (kind, match line with Some l -> Printf.sprintf "line %d: %s" l s | None -> s)))
    fmt

(* ---- names ---- *)

(* An interface name, or a name bound by [NAME = ...]. *)
type name = Iface_name | Bound

let names : (string, name) Hashtbl.t = Hashtbl.create 16

let reset () = Hashtbl.reset names

let lookup n = Hashtbl.find_opt names n

(* An interface declaration claims [n]: a second declaration, or a name
   already bound by [NAME = ...], is an error. *)
let claim ~line n =
  (match lookup n with
  | Some Bound -> fail ~line Interface "%s is already bound by %s = ... and cannot be declared" n n
  | Some Iface_name -> fail ~line Interface "%s is declared twice" n
  | None -> ());
  Hashtbl.replace names n Iface_name

(* [NAME = ...]: a declared name would change what the policy means without
   changing the names the backend uses. *)
let bind ~line n =
  match lookup n with
  | Some Iface_name ->
      fail ~line Interface "%s is a declared interface and cannot be bound again" n
  | Some Bound -> ()
  | None -> Hashtbl.replace names n Bound

(* letters, digits and _, starting with a letter or _ *)
let valid_name s =
  String.length s > 0
  && (match s.[0] with 'a' .. 'z' | 'A' .. 'Z' | '_' -> true | _ -> false)
  && String.for_all (function 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' -> true | _ -> false) s
