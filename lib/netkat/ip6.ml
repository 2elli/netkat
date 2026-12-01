(* UPDATE-04 (moved from nktables' FEATURE-01 work): IPv6 address literals,
   the 128-bit analogue of Cidr.

   A netkat value is an OCaml int, but netkat has no interval tests: a range
   of a field is a union of its values (FEATURE-02 stage 1), so a field that
   a prefix or range only partly fixes costs one disjunct per value. An IPv6
   address is therefore sixteen 8-bit fields, like IPv4's four octets
   (FEATURE-01): @src6_0 is the first byte of the source address (0x20 in
   2001:db8::1), @src6_15 the last (@dst6_K for the destination). A partial
   byte has at most 255 values; a 16-bit hextet would have up to 65535.

     netsrc(2001:db8::/32)          ->  @src6_0=32 . @src6_1=1 . @src6_2=13 . @src6_3=184
     netsrc(2001:db8::1..2001:db8::ff)
                                    ->  a union of prefix-shaped byte tests

   (UPDATE-08: was [@src6 in X]; netsrc/netdst now take both families,
   Macro.net.)

   Text is read and printed as hextets (RFC 4291, RFC 5952). Errors are
   Decl.Error (Address, _). *)

let n_chunks = 8
let chunk_max = 0xFFFF

type addr = int list (* 8 hextets, most significant first *)

(* The lowered fields: bytes. *)
let n_bytes = 16
let byte_max = 0xFF

let bytes_of (a : addr) : int array =
  Array.of_list (List.concat_map (fun h -> [ h lsr 8; h land 0xFF ]) a)

let bad fmt = Decl.fail Decl.Address fmt

let is_hex = function '0' .. '9' | 'a' .. 'f' | 'A' .. 'F' -> true | _ -> false

let hextet s =
  if s = "" || String.length s > 4 || not (String.for_all is_hex s) then
    bad "%S is not a hextet" s;
  int_of_string ("0x" ^ s)

let ipv4_hextets s =
  match String.split_on_char '.' s with
  | [ a; b; c; d ] ->
      let o x =
        if x = "" || String.length x > 3
           || not (String.for_all (function '0' .. '9' -> true | _ -> false) x)
        then bad "%S is not an IPv4 octet" x;
        let n = int_of_string x in
        if n > 255 then bad "%S is not an IPv4 octet" x;
        n
      in
      [ (o a lsl 8) lor o b; (o c lsl 8) lor o d ]
  | _ -> bad "%S is not an IPv4 address" s

(* RFC 4291 text forms: x:x:x:x:x:x:x:x, with one "::" for a run of zero
   hextets, and optionally a dotted IPv4 address as the last 32 bits. *)
let of_string (s : string) : addr =
  try
    let groups part =
      if part = "" then []
      else
        let gs = String.split_on_char ':' part in
        let n = List.length gs in
        List.concat
          (List.mapi
             (fun i g -> if i = n - 1 && String.contains g '.' then ipv4_hextets g else [ hextet g ])
             gs)
    in
    let find_dc () =
      let rec go i =
        if i + 1 >= String.length s then None
        else if s.[i] = ':' && s.[i + 1] = ':' then Some i
        else go (i + 1)
      in
      go 0
    in
    match find_dc () with
    | None ->
        let g = groups s in
        if List.length g <> n_chunks then bad "%S does not have 8 hextets" s;
        g
    | Some i ->
        let l = String.sub s 0 i and r = String.sub s (i + 2) (String.length s - i - 2) in
        if (String.length r >= 1 && r.[0] = ':')
           || (String.length l >= 1 && l.[String.length l - 1] = ':')
        then bad "%S has a misplaced ':'" s;
        let gl = groups l and gr = groups r in
        let k = n_chunks - List.length gl - List.length gr in
        if k < 1 then bad "%S has too many hextets for '::'" s;
        gl @ List.init k (fun _ -> 0) @ gr
  with Failure _ | Invalid_argument _ -> bad "%S is not an IPv6 address" s

(* RFC 5952: lowercase, no leading zeros, the longest run (at least two) of
   zero hextets as "::", the first one on a tie. *)
let to_string (a : addr) : string =
  let arr = Array.of_list a in
  let best = ref (-1, 0) and cur = ref (-1, 0) in
  Array.iteri
    (fun i h ->
      if h = 0 then (
        let s, n = !cur in
        cur := if n = 0 then (i, 1) else (s, n + 1);
        if snd !cur > snd !best then best := !cur)
      else cur := (-1, 0))
    arr;
  let hex i = Printf.sprintf "%x" arr.(i) in
  match !best with
  | s, n when n >= 2 ->
      let left = String.concat ":" (List.init s hex) in
      let right = String.concat ":" (List.init (n_chunks - s - n) (fun j -> hex (s + n + j))) in
      left ^ "::" ^ right
  | _ -> String.concat ":" (List.init n_chunks hex)

(* "ADDR" or "ADDR/LEN" *)
let prefix_of_string (s : string) : addr * int =
  match String.split_on_char '/' s with
  | [ a ] -> (of_string a, 128)
  | [ a; l ] ->
      let len =
        match int_of_string_opt l with
        | Some n when n >= 0 && n <= 128 && String.for_all (function '0' .. '9' -> true | _ -> false) l -> n
        | _ -> bad "%S: the prefix length must be 0..128" s
      in
      (of_string a, len)
  | _ -> bad "%S is not an IPv6 prefix" s

(* The lowest and highest address of [a]/[len]. *)
let block (a : addr) (len : int) : addr * addr =
  List.split
    (List.mapi
       (fun i h ->
         let keep = max 0 (min 16 (len - (16 * i))) in
         let mask = if keep = 0 then 0 else (chunk_max lsl (16 - keep)) land chunk_max in
         (h land mask, h land mask lor (chunk_max lxor mask)))
       a)

(* ---- lowering ---- *)

(* The union of byte tests equal to the addresses [lo..hi] (inclusive), as
   a list of conjunctions. Each conjunction fixes a run of leading bytes,
   constrains the next one to a range, and leaves the rest free, so every
   one is a left-to-right prefix. *)
type term = Eq of int * int | Range of int * int * int (* chunk, lo, hi *)

let terms_of_range (lo : addr) (hi : addr) : term list list =
  let lo = bytes_of lo and hi = bytes_of hi in
  let n_chunks = n_bytes and chunk_max = byte_max in
  let zeros_from a i =
    let r = ref true in
    for j = i to n_chunks - 1 do if a.(j) <> 0 then r := false done;
    !r
  in
  let ones_from a i =
    let r = ref true in
    for j = i to n_chunks - 1 do if a.(j) <> chunk_max then r := false done;
    !r
  in
  let rng i a b = if a = b then Eq (i, a) else Range (i, a, b) in
  let rec ge a i =
    if i >= n_chunks || zeros_from a i then [ [] ]
    else
      List.map (fun t -> Eq (i, a.(i)) :: t) (ge a (i + 1))
      @ if a.(i) < chunk_max then [ [ rng i (a.(i) + 1) chunk_max ] ] else []
  and le b i =
    if i >= n_chunks || ones_from b i then [ [] ]
    else
      (if b.(i) > 0 then [ [ rng i 0 (b.(i) - 1) ] ] else [])
      @ List.map (fun t -> Eq (i, b.(i)) :: t) (le b (i + 1))
  in
  let rec go i =
    if i >= n_chunks then [ [] ]
    else if lo.(i) = hi.(i) then List.map (fun t -> Eq (i, lo.(i)) :: t) (go (i + 1))
    else if zeros_from lo i && ones_from hi i then [ [] ]
      (* every byte from here on is free (FEATURE-01: trailing bytes
         unconstrained, as Cidr leaves trailing octets) *)
    else
      let lfull = zeros_from lo (i + 1) and hfull = ones_from hi (i + 1) in
      let a = if lfull then lo.(i) else lo.(i) + 1 and b = if hfull then hi.(i) else hi.(i) - 1 in
      (if lfull then [] else List.map (fun t -> Eq (i, lo.(i)) :: t) (ge lo (i + 1)))
      @ (if a <= b then [ [ rng i a b ] ] else [])
      @ if hfull then [] else List.map (fun t -> Eq (i, hi.(i)) :: t) (le hi (i + 1))
  in
  go 0

(* "@src6" -> fields @src6_0..15 *)
let check_field (f : string) =
  if f <> "@src6" && f <> "@dst6" then
    bad "%s: an IPv6 address needs field @src6 or @dst6" f

let chunk_field f i = Field.get_or_assign_fid (Printf.sprintf "%s_%d" f i)

(* The parser's right-nested chain [(a . b)], so a macro is the same Nkexp
   as the text it abbreviates. *)
let rec seq_right = function
  | [] -> Nkexp.skip
  | [ x ] -> x
  | x :: r -> Nkexp.seq_pair x (seq_right r)

let range_to_exp ~(field : string) (lo : addr) (hi : addr) : Nkexp.t =
  check_field field;
  if compare lo hi > 0 then bad "address range %s..%s is empty" (to_string lo) (to_string hi);
  let test = function
    | Eq (i, v) -> Nkexp.filter true (chunk_field field i) (Value.of_int v)
    | Range (i, a, b) -> Nkexp.range_filter (chunk_field field i) a b
  in
  Nkexp.union_right (List.map (fun t -> seq_right (List.map test t)) (terms_of_range lo hi))

(* [netsrc(ADDR[/LEN])] on [field] @src6 (netdst: @dst6) *)
let to_exp ~(field : string) (s : string) : Nkexp.t =
  check_field field;
  let a, len = prefix_of_string s in
  let lo, hi = block a len in
  range_to_exp ~field lo hi

(* [netsrc(A..B)]: both bounds are single addresses. *)
let range_of_strings ~(field : string) (a : string) (b : string) : Nkexp.t =
  check_field field;
  if String.contains a '/' || String.contains b '/' then
    bad "address range bounds %s..%s must be single addresses" a b;
  range_to_exp ~field (of_string a) (of_string b)

let is_field f = f = "@src6" || f = "@dst6"

let misuse ~line f =
  let m = if f = "@src6" then "netsrc" else "netdst" in
  Decl.fail ~line Decl.Address
    "write %s(ADDR), %s(ADDR/LEN) or %s(ADDR..ADDR); the address %s is the byte fields %s_0..%s_15"
    m m m f f f
