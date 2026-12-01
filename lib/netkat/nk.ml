(* AST for NKPL program *)

open Pk

type t =
  | Drop
  | Skip
  | Dup
  | Filter of bool * field * value
  | Mod of field * value
  | Seq of t list
  | Union of t list
  | Star of t
  | Intersect of t list
  | Diff of t * t
  | Xor of t * t

let skip = Skip
let drop = Drop
let dup = Dup
let filter b f v = Filter (b,f,v)
let modif f v = Mod (f,v)
let diff t1 t2 = if t1 = t2 then Drop else
  match t1,t2 with
  | Drop, _ -> Drop
  | _, Drop -> t1
  | _,_ -> Diff (t1,t2)

let rec compare (t1:t) (t2:t) =
  match t1,t2 with
  | Drop, Drop -> 0
  | Drop, _ -> -1
  | _, Drop -> 1
  | Skip, Skip -> 0
  | Skip, _ -> -1
  | _, Skip -> 1
  | Dup, Dup -> 0
  | Dup, _ -> -1
  | _, Dup -> 1
  | Filter (true,_,_), Filter (false,_,_) -> 1
  | Filter (false,_,_), Filter (true,_,_) -> -1
  | Filter (b1,f1,v1), Filter (b2,f2,v2) ->
      if f1 = f2 then Value.compare v1 v2 else Field.compare f1 f2
  | Filter (_,_,_), _ -> -1
  | _, Filter (_,_,_) -> 1
  | Mod (f1,v1), Mod (f2,v2)->
      if f1 = f2 then Value.compare v1 v2 else Field.compare f1 f2
  | Mod (_,_), _ -> -1
  | _, Mod (_,_) -> 1
  | Seq lst1, Seq lst2 -> List.compare compare lst1 lst2
  | Seq _, _ -> -1
  | _, Seq _ -> 1
  | Union t1, Union t2 -> List.compare compare t1 t2
  | Union _, _ -> -1
  | _, Union _ -> 1
  | Star s1, Star s2 -> compare s1 s2
  | Star _, _ -> -1
  | _, Star _ -> 1
  | Diff (t1,t2), Diff (t3,t4) -> if compare t1 t3 = 0 then compare t2 t4 else compare t1 t3
  | Diff _, _ -> -1
  | _, Diff _ -> 1
  | Intersect s1, Intersect s2 -> List.compare compare s1 s2
  | Intersect _, _ -> -1
  | _, Intersect _ -> 1
  | Xor (t1,t2), Xor (t3,t4) -> if compare t1 t3 = 0 then compare t2 t4 else compare t1 t3

(* Syntactic equivalence *)
and eq (r1:t) (r2:t) = ((compare r1 r2) = 0)

(* Sort and remove adjacent duplicates *)
let usort (lst: t list) : t list =
  List.sort compare lst |>
  List.fold_left (fun r x ->
    match r with
    | [] -> [x]
    | p::rem -> if eq x p then r else x::r
    ) [] |>
  List.rev

(** We have to implement ACI here so that taking derivatives terminates.*)
let rec union_pair (r1:t) (r2:t) : t =
  match r1,r2 with
  | Drop, _ -> r2
  | _, Drop -> r1
  | Star r, Skip
  | Skip, Star r -> Star r
  | Union t1, Union t2 -> Union (usort (t1 @ t2))
  | Union t1, _ -> if List.exists (fun x -> eq x r2) t1 then
                      r1
                   else
                     Union (usort (r2::t1))
  | _, Union t2 -> if List.exists (fun x -> eq x r1) t2 then
                      r2
                   else
                     Union (usort (r1::t2))
  | _, _ -> if eq r1 r2 then r1 else Union (usort [r1;r2])

(* FIX-04: [union lst] returns exactly [List.fold_left union_pair Drop lst],
   but in O(n log n) comparisons instead of O(n^2 log n). The fold re-sorts
   the whole accumulated list on every step; here the accumulated Union is
   kept as a balanced set and only turned back into a list at the end.

   The fold has three quirks that the state below reproduces:
   - [Star r] absorbs [Skip] (and vice versa) only while the accumulator is a
     single non-Union term;
   - adding a term already present returns the accumulator unchanged, so a
     Union taken verbatim from the input (possibly unsorted, or with
     duplicates) is returned as given until something new is added;
   - [x + Union t] with [x] in [t] returns that input Union as given.
   [compare = 0] implies structural equality, so which of two equal copies
   a set keeps does not matter. *)
module NkSet = Set.Make (struct type nonrec t = t let compare = compare end)

type union_acc =
  | Acc_drop
  | Acc_one of t                       (* a single term, never Drop/Union *)
  | Acc_union of NkSet.t * t list option
      (* the set of members; [Some l]: the value is still the input [Union l]
         verbatim, [None]: the value is [Union (NkSet.elements set)] *)

let union lst =
  let add_member set raw x =
    if NkSet.mem x set then Acc_union (set, raw)
    else Acc_union (NkSet.add x set, None) in
  let step acc r2 =
    match acc, r2 with
    | _, Drop -> acc
    | Acc_drop, Union l -> Acc_union (NkSet.of_list l, Some l)
    | Acc_drop, _ -> Acc_one r2
    | Acc_one (Star r), Skip | Acc_one Skip, Star r -> Acc_one (Star r)
    | Acc_union (s1, _), Union l2 ->
        Acc_union (List.fold_left (fun s x -> NkSet.add x s) s1 l2, None)
    | Acc_union (s1, raw), _ -> add_member s1 raw r2
    | Acc_one r1, Union l2 ->
        let s2 = NkSet.of_list l2 in
        if NkSet.mem r1 s2 then Acc_union (s2, Some l2)
        else Acc_union (NkSet.add r1 s2, None)
    | Acc_one r1, _ ->
        if eq r1 r2 then acc else Acc_union (NkSet.of_list [r1; r2], None) in
  match List.fold_left step Acc_drop lst with
  | Acc_drop -> Drop
  | Acc_one r -> r
  | Acc_union (_, Some l) -> Union l
  | Acc_union (s, None) -> Union (NkSet.elements s)

let rec seq_pair (r1:t) (r2:t) : t =
  match r1,r2 with
  | Drop, _ -> Drop
  | _, Drop -> Drop
  | Skip, _ -> r2
  | _, Skip -> r1
  | Seq t1, Seq t2 -> Seq (t1 @ t2)
  | Seq t1, _ -> Seq (t1 @ [r2])
  | _, Seq t2 -> Seq (r1::t2)
  | _, _ -> Seq [r1; r2]

(* FIX-04: [seq lst] returns exactly [List.fold_left seq_pair Skip lst] in
   linear time. The fold appends with [t1 @ [r2]], which is quadratic in the
   length of the sequence (Spp.to_exp builds [f!=v1 . f!=v2 . ...] chains as
   long as a range). Here the pieces are collected in reverse and
   concatenated once. Any Drop makes the result Drop, as in the fold. *)
let seq lst =
  let exception Dropped in
  (* [`Skip], [`One x] with x not Skip/Drop/Seq, or [`Chunks] (reversed
     pieces of a Seq) *)
  let step acc r2 =
    match acc, r2 with
    | _, Drop -> raise Dropped
    | _, Skip -> acc
    | `Skip, _ -> (match r2 with Seq l -> `Chunks [l] | _ -> `One r2)
    | `One r1, Seq t2 -> `Chunks [r1 :: t2]
    | `One r1, _ -> `Chunks [[r1; r2]]
    | `Chunks cs, Seq t2 -> `Chunks (t2 :: cs)
    | `Chunks cs, _ -> `Chunks ([r2] :: cs) in
  match List.fold_left step `Skip lst with
  | `Skip -> Skip
  | `One r -> r
  | `Chunks cs -> Seq (List.concat (List.rev cs))
  | exception Dropped -> Drop

let star (r0:t) : t =
  match r0 with
  | Skip | Drop -> Skip
  | Star _ -> r0
  | _ -> Star r0

let intersect (lst:t list) : t =
  let flatten a x =
    match x with
    | Intersect i -> i @ a
    | _ -> x::a in
  let flat = List.fold_left flatten lst [] in
  match flat with
  | [] -> failwith "Nullary intersection undefined"
  | [r] -> r
  | _ -> if List.exists (fun x -> eq x Drop) flat then Drop
         else Intersect flat

let intersect_pair (r1:t) (r2:t) : t =
  match r1,r2 with
  | Drop, _
  | _, Drop -> Drop
  | Star r, Skip
  | Skip, Star r -> Skip
  | Intersect t1, Intersect t2 -> Intersect (t1 @ t2)
  | Intersect t1, _ -> if List.exists (fun x -> eq x r2) t1 then r1 else intersect (r2::t1)
  | _, Intersect t2 -> if List.exists (fun x -> eq x r1) t2 then r2 else intersect (r1::t2)
  | _, _ -> if eq r1 r2 then r1 else intersect [r1;r2]

let xor (r1:t) (r2:t) : t =
  union_pair (diff r1 r2) (diff r2 r1)

let rec neg (e: t) = match e with
  | Drop -> Skip
  | Skip -> Drop
  | Dup -> failwith "Negation undefined for dup"
  | Filter (b,f,v) -> Filter (not b, f, v)
  | Mod (f,v) -> failwith "Negation undefined for mod"
  | Seq es -> List.map neg es |> union
  | Union es -> List.map neg es |> seq
  | Star e -> Star (neg e)
  | Diff (e1,e2) -> failwith "Negation undefined for diff"
  | Xor (e1,e2) -> failwith "Negation undefined for xor"
  | Intersect es -> List.map neg es |> union 

let rec rand (fs : field list) (vs : value list) (n : int) : t =
  let rand_choice l =
    let len = List.length l in
    if len = 0 then failwith "Need non-zero number of elements!";
    let index = Random.int len in
    List.nth l index in
  let get_drop () = drop in
  let get_skip () = skip in
  let get_dup () = dup in
  let get_kv () =
    let f = rand_choice fs in
    let v = rand_choice vs in
    (f, v) in
  let get_filter () =
    let (f, v) = get_kv () in
    filter (Random.bool ()) f v in
  let get_modif () =
    let (f, v) = get_kv () in
    modif f v in
  let star_pair e1 _ = star e1 in
  let atoms = [get_drop; get_skip; get_dup; get_filter; get_modif] in
  let bin = [union_pair; intersect_pair; seq_pair; (*diff; xor;*) star_pair] in
  let rec loop base k =
    if k = 0
    then base
    else
      let rand_el = rand fs vs (k-1) in
      let rand_op = rand_choice bin in
      loop (rand_op base rand_el) (k-1) in
  loop (rand_choice atoms ()) n

let rec rand_dupless (fs : field list) (vs : value list) (n : int) : t =
    let rand_choice l =
      let len = List.length l in
      if len = 0 then failwith "Need non-zero number of elements!";
      let index = Random.int len in
      List.nth l index in
    let get_drop () = drop in
    let get_skip () = skip in
    let get_kv () =
      let f = rand_choice fs in
      let v = rand_choice vs in
      (f, v) in
    let get_filter () =
      let (f, v) = get_kv () in
      filter (Random.bool ()) f v in
    let get_modif () =
      let (f, v) = get_kv () in
      modif f v in
    let star_pair e1 _ = star e1 in
    let atoms = [get_drop; get_skip; get_filter; get_modif] in
    let bin = [union_pair; (*intersect_pair;*) seq_pair; (*diff; xor;*) star_pair] in
    let rec loop base k =
      if k = 0
      then base
      else
        let rand_el = rand_dupless fs vs (k-1) in
        let rand_op = rand_choice bin in
        loop (rand_op base rand_el) (k-1) in
    loop (rand_choice atoms ()) n

(* --- Pretty print --- *)

let to_string (nk: t) : string =
  (* TODO: we likely need more precedences here... *)
  let prec (r:t) : int =
    match r with
    | Union _ -> 1
    | Intersect _ -> 2
    | Seq _ -> 3
    | _ -> 4 in

  let rec to_string_parent (parent_prec: int) (e: t) : string =
    let s = match e with
    | Drop  -> "drop"
    | Skip -> "skip"
    | Seq e0 -> String.concat "⋅" (List.map (to_string_parent (prec e)) e0)
    | Union e0 -> String.concat " ∪ " (List.map (to_string_parent (prec e)) e0)
    | Star e0 -> (to_string_parent (prec e) e0) ^ "*"
    | Intersect e0 -> String.concat "&" (List.map (to_string_parent (prec e)) e0)
    | Diff (e0,e1) -> (to_string_parent (prec e) e0) ^ "-" ^ (to_string_parent (prec e) e1)
    | Xor (e0,e1) -> (to_string_parent (prec e) e0) ^ "⊕" ^ (to_string_parent (prec e) e1)
    | Dup -> "dup"
    | Filter (b,f,v) -> (Field.get_or_fail_fid f) ^ (if b then "=" else "≠") ^ (Value.to_string v)
    | Mod (f,v) -> (Field.get_or_fail_fid f) ^ "\u{2190}" ^ (Value.to_string v)
    in

    if (prec e) < parent_prec then "(" ^ s ^ ")" else s in

  to_string_parent 0 nk

let rec get_field_vals e : Value.S.t Field.M.t = match e with
  | Drop | Skip | Dup -> Field.M.empty
  | Filter(_,f,v) -> Field.M.singleton f (Value.S.singleton v)
  | Mod(f,v) -> Field.M.singleton f (Value.S.singleton v)
  | Seq(el)
  | Union(el)
  | Intersect(el) -> List.fold_left (fun acc e -> Field.M.union  (fun key v1 v2 -> Some(Value.S.union v1 v2)) (get_field_vals e) acc) Field.M.empty el
  | Star(e) -> get_field_vals e
  | Diff(e1,e2)
  | Xor(e1,e2) -> Field.M.union  (fun key v1 v2 -> Some(Value.S.union v1 v2)) (get_field_vals e1) (get_field_vals e2)
