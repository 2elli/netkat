type octets = int * int * int * int
type direction = SRC | DST
type t = { octets : octets; prefix : int }

let to_list (ip : octets) : int list =
  match ip with a, b, c, d -> [ a; b; c; d ]

let of_string (s : string) : t =
  let invalid () = failwith (Printf.sprintf "invalid network address: %s" s) in
  let create_octets (addr : string) : octets =
    match List.map int_of_string (String.split_on_char '.' addr) with
    | [ a; b; c; d ] -> (a, b, c, d)
    | _ -> invalid ()
  in
  let addr, prefix =
    match String.split_on_char '/' s with
    | [ addr; p ] -> (addr, int_of_string p)
    | [ addr ] -> (addr, 32)
    | _ -> invalid ()
  in
  let octets = create_octets addr in
  if List.exists (fun o -> o > 255) (to_list octets) || prefix > 32 then
    invalid ()
  else { octets; prefix }

let to_string ({ octets; prefix } : t) : string =
  Printf.sprintf "%s/%d"
    (String.concat "." (List.map string_of_int (to_list octets)))
    prefix

let to_exp (dir : direction) ({ octets; prefix } : t) : Nkexp.t =
  let test k v =
    Nkexp.filter true
      (Field.get_or_assign_fid
         (Printf.sprintf "@%s%d"
            (match dir with SRC -> "src" | DST -> "dst")
            k))
      (Value.of_int v)
  in
  let full = prefix / 8 and rest = prefix mod 8 in
  let fulls =
    List.filteri (fun k _ -> k < full) (to_list octets) |> List.mapi test
  in
  let partial =
    if rest = 0 then []
    else
      let size = 1 lsl (8 - rest) in
      let base = List.nth (to_list octets) full land lnot (size - 1) in
      [ Nkexp.union (List.init size (fun i -> test full (base + i))) ]
  in
  match fulls @ partial with [] -> Nkexp.skip | es -> Nkexp.seq es

(* ---- address ranges (FEATURE-02; UPDATE-08: netsrc(A..B), netdst(A..B)) ---- *)

let to_int ({ octets = a, b, c, d; _ } : t) : int =
  (a lsl 24) lor (b lsl 16) lor (c lsl 8) lor d

let of_int (n : int) (prefix : int) : t =
  {
    octets = ((n lsr 24) land 255, (n lsr 16) land 255, (n lsr 8) land 255, n land 255);
    prefix;
  }

(* The fewest CIDR blocks whose union is exactly [lo, hi]: from [lo], take the
   largest block that is aligned at [lo] and does not pass [hi]. *)
let blocks_of_range (lo : int) (hi : int) : t list =
  if lo < 0 || hi > 0xFFFFFFFF || lo > hi then
    invalid_arg (Printf.sprintf "Cidr.blocks_of_range: bad range %d..%d" lo hi);
  let rec go lo acc =
    if lo > hi then List.rev acc
    else
      let rec grow k =
        (* block of size 2^(k+1) still aligned and inside? *)
        if k < 32 && lo land ((1 lsl (k + 1)) - 1) = 0 && lo + (1 lsl (k + 1)) - 1 <= hi
        then grow (k + 1)
        else k
      in
      let k = grow 0 in
      go (lo + (1 lsl k)) (of_int lo (32 - k) :: acc)
  in
  go lo []

let range_to_exp (dir : direction) (lo : t) (hi : t) : Nkexp.t =
  let host c =
    if c.prefix <> 32 then
      failwith
        (Printf.sprintf "address range bound %s must be a single address"
           (to_string c));
    to_int c
  in
  let l = host lo and h = host hi in
  if l > h then
    failwith
      (Printf.sprintf "address range %s..%s is empty" (to_string lo)
         (to_string hi));
  Nkexp.union (List.map (to_exp dir) (blocks_of_range l h))
