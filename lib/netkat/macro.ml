(* UPDATE-04: the parser's field tests, in one place. Each [f OP v] form of
   nkpl_parser.mly calls one of these, which enforces the declarations
   (@iif/@oif take declared interface names) and lowers to plain Nkexp.
   UPDATE-08: the [f in ...] forms, zones, @vlan, MAC and the parse-time
   opaque check are gone; [net] is the netsrc/netdst macro for both
   families. *)

let fid = Field.get_or_assign_fid

(* Adds "line N: " to an error raised without one. *)
let at ~line f =
  try f () with
  | Decl.Error (k, m) when not (String.starts_with ~prefix:"line " m) ->
      raise (Decl.Error (k, Printf.sprintf "line %d: %s" line m))

(* FIX-05: a Failure raised by a parser action (Cidr, rangesum) becomes
   Decl.Error (Syntax, "line N: ...") so Interp.load_file returns it. *)
let syntax ~line f =
  try f () with Failure m -> Decl.fail ~line Decl.Syntax "%s" m

(* @src6/@dst6 name an IPv6 address, which is sixteen byte fields: written
   as a field it is a mistake. *)
let plain ~line f = if Ip6.is_field f then Ip6.misuse ~line f

(* f=N, f!=N *)
let test ~line (b : bool) (f : string) (v : int) : Nkexp.t =
  plain ~line f;
  Nkexp.filter b (fid f) (Value.of_int v)

(* f=X, f!=X for a constant X *)
let vtest ~line (b : bool) (f : string) (x : string) : Nkexp.t =
  plain ~line f;
  if Nkiface.is_iface_field f then Nkiface.check_name ~line ~field:f x;
  Nkexp.vfilter b (fid f) x

(* f<-N *)
let modif ~line (f : string) (v : int) : Nkexp.t =
  plain ~line f;
  Nkexp.modif (fid f) (Value.of_int v)

(* f<-X *)
let vmodif ~line (f : string) (x : string) : Nkexp.t =
  plain ~line f;
  if Nkiface.is_iface_field f then Nkiface.check_name ~line ~field:f x;
  Nkexp.vmodif (fid f) x

(* The argument of netsrc(...)/netdst(...). *)
type net_arg =
  | V4 of Cidr.t  (** a.b.c.d or a.b.c.d/n *)
  | V4_range of Cidr.t * Cidr.t  (** a.b.c.d..e.f.g.h *)
  | V6 of string  (** an IPv6 address or prefix *)
  | V6_range of string * string  (** ADDR..ADDR *)

(* netsrc(X) / netdst(X): the source or destination address is in X. IPv4
   lowers to the octet fields @src0..3 (Cidr), IPv6 to the byte fields
   @src6_0..15 (Ip6); @dst alike. *)
let net ~line (dir : Cidr.direction) (a : net_arg) : Nkexp.t =
  let name = match dir with Cidr.SRC -> "netsrc" | Cidr.DST -> "netdst" in
  let field6 = match dir with Cidr.SRC -> "@src6" | Cidr.DST -> "@dst6" in
  let in6 what f =
    at ~line (fun () ->
        try f ()
        with Decl.Error (k, m) -> raise (Decl.Error (k, Printf.sprintf "%s(%s): %s" name what m)))
  in
  match a with
  | V4 c -> syntax ~line (fun () -> Cidr.to_exp dir c)
  | V4_range (c1, c2) -> syntax ~line (fun () -> Cidr.range_to_exp dir c1 c2)
  | V6 s -> in6 s (fun () -> Ip6.to_exp ~field:field6 s)
  | V6_range (x, y) -> in6 (x ^ ".." ^ y) (fun () -> Ip6.range_of_strings ~field:field6 x y)
