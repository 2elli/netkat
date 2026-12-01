(* UPDATE-07 (nktables SB-2): a packet has exactly one address family.

   NetKAT's fields are independent, so a check over IPv4 and IPv6 also ranges
   over packets no network carries: an IPv4 packet with IPv6 address bytes,
   or one whose @nfproto is neither 4 nor 6. [well_formed fields] is the test
   that keeps only real packets, in the packet model of the address macros
   (Cidr's @src0..@dst3 octets, Ip6's @src6_K/@dst6_K bytes):

     @nfproto=4 . (every IPv6 byte field = 256)
   + @nfproto=6 . (every IPv4 octet field = 256)

   256 is outside 0..255: the other family's address is absent, so a
   positive test on it fails and a negative one holds (~netsrc(X6) holds on
   every IPv4 packet). Only the fields in [fields] (those a check names) are
   constrained; a field a check never tests cannot change its verdict. The
   result is [None] when the test would be [skip], i.e. when [fields] has no
   @nfproto and lacks one family's address fields: such checks run unchanged.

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

let well_formed (fields : Field.S.t) : Nk.t option =
  let fs = Field.S.elements fields in
  let named p = List.filter (fun f -> p (Field.get_or_fail_fid f)) fs in
  let v4 = named is_octet and v6 = named is_byte in
  let nfproto = named (( = ) "@nfproto") in
  if nfproto = [] && (v4 = [] || v6 = []) then None
  else
    let fam n = List.map (fun f -> Nk.filter true f (Value.of_int n)) nfproto in
    let absent_all l = List.map (fun f -> Nk.filter true f (Value.of_int absent)) l in
    Some (Nk.union [ Nk.seq (fam 4 @ absent_all v6); Nk.seq (fam 6 @ absent_all v4) ])
