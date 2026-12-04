(* UPDATE-07 (nktables SB-2), FIX-07 (nktables B5): checks range over real
   packets only.

   NetKAT's fields are independent and unbounded, so a check also ranges
   over packets no network carries: an IPv4 packet with IPv6 address bytes,
   one whose @nfproto is neither 4 nor 6, @dir=2, @dport=70000. A `!==`
   check can then pass with such a witness while the firewall treats every
   real packet otherwise. [well_formed vals] is a test that keeps only real
   packets, in the packet model of nktables' contract (section 2) and of the
   address macros (Cidr's @src0..@dst3 octets, Ip6's @src6_K/@dst6_K bytes):

     field domains:  @dir 0..1, @proto 0..255, @sport/@dport/@port 0..65535
     family:         nf4 . (every IPv6 byte field = 256) . (IPv4 octets 0..255)
                   + nf6 . (every IPv4 octet field = 256) . (IPv6 bytes 0..255)

   where nf4/nf6 is @nfproto=4/6 if the check names @nfproto. 256 is
   outside 0..255: the other family's address is absent, so a positive test
   on it fails and a negative one holds (~netsrc(X6) holds on every IPv4
   packet). Interfaces and opaque fields have no finite domain.

   [vals] maps each field the check names to the constants it tests or
   assigns; fields a check never names cannot change its verdict. A domain
   lo..hi is enforced by [in_dom]: values the check does not name all behave
   alike, so it is enough to exclude the named values outside lo..hi, unless
   the check names every value of lo..hi (then the class of unnamed values
   holds no real packet and the test is the union of lo..hi). Its size is
   bounded by the check's own constants. Witnesses stay real: netkat picks
   the least non-negative unnamed value (Value.val_outside), which is in
   lo..hi since every domain starts at 0. The result is [None] when the test
   would be [skip].

   Backends turn it on with [Interp.load_file ~assume:Family.well_formed];
   netkat's own meaning (every packet) is unchanged otherwise. *)

let absent = 256

let is_octet name =
  match name with
  | "@src0" | "@src1" | "@src2" | "@src3" | "@dst0" | "@dst1" | "@dst2" | "@dst3" -> true
  | _ -> false

let is_byte name =
  let n = String.length name in
  n > 6
  && (String.sub name 0 6 = "@src6_" || String.sub name 0 6 = "@dst6_")
  &&
  match int_of_string_opt (String.sub name 6 (n - 6)) with
  | Some i -> i >= 0 && i < 16 && string_of_int i = String.sub name 6 (n - 6)
  | None -> false

(* The finite domain lo..hi of a field outside the family part. *)
let domain name =
  match name with
  | "@dir" -> Some (0, 1)
  | "@proto" -> Some (0, 255)
  | "@sport" | "@dport" | "@port" -> Some (0, 65535)
  | _ -> None

(* [f] restricted to lo..hi, given the values [vs] the check names for it. *)
let in_dom f (lo, hi) (vs : Value.S.t) : Nk.t =
  let ok v = let i = Value.to_int v in lo <= i && i <= hi in
  let inside = Value.S.filter ok vs in
  if Value.S.cardinal inside = hi - lo + 1 then
    Nk.union (List.map (fun v -> Nk.filter true f v) (Value.S.elements inside))
  else
    Nk.seq (Value.S.fold (fun v acc -> if ok v then acc else Nk.filter false f v :: acc) vs [])

let well_formed (vals : Value.S.t Field.M.t) : Nk.t option =
  let fs = Field.M.bindings vals in
  let named p = List.filter (fun (f, _) -> p (Field.get_or_fail_fid f)) fs in
  let v4 = named is_octet and v6 = named is_byte in
  let nfproto = List.map fst (named (( = ) "@nfproto")) in
  let family =
    if nfproto = [] && v4 = [] && v6 = [] then []
    else
      let fam n = List.map (fun f -> Nk.filter true f (Value.of_int n)) nfproto in
      let absent_all l = List.map (fun (f, _) -> Nk.filter true f (Value.of_int absent)) l in
      let own l = List.map (fun (f, vs) -> in_dom f (0, 255) vs) l in
      match Nk.seq (fam 4 @ absent_all v6 @ own v4), Nk.seq (fam 6 @ absent_all v4 @ own v6) with
      | Nk.Skip, _ | _, Nk.Skip -> []
      | b4, b6 -> [ Nk.union [ b4; b6 ] ]
  in
  let fields =
    List.filter_map
      (fun (f, vs) -> Option.map (fun d -> in_dom f d vs) (domain (Field.get_or_fail_fid f)))
      fs
  in
  match Nk.seq (family @ fields) with Nk.Skip -> None | g -> Some g
