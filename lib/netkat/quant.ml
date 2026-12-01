(* FEATURE-11: exists @f e / forall @f e (spec FEATURE-11).

   Following KATch [1] (section 6 and Appendix B), the quantifiers are
   defined on packet sets: p ∈ ∃f P iff p[f←v] ∈ P for some v, and
   p ∈ ∀f P iff p[f←v] ∈ P for every v. They are computed on the symbolic
   packet ([Sp.exists]/[Sp.forall]), never by enumerating values. A body
   must denote a predicate; anything else is a Decl.Quantifier error. *)

(* Fast path: a body built only from tests and the boolean/KAT operators
   maps straight to an Sp. [p*] is [skip] for a predicate [p]. *)
let rec syntactic (e : Nk.t) : Sp.t option =
  let all es = List.fold_right (fun e acc ->
      match acc, syntactic e with
      | Some l, Some s -> Some (s :: l)
      | _ -> None) es (Some []) in
  match e with
  | Nk.Skip -> Some Sp.skip
  | Nk.Drop -> Some Sp.drop
  | Nk.Filter (b, f, v) ->
    let hit, miss = if b then (Sp.skip, Sp.drop) else (Sp.drop, Sp.skip) in
    Some (Sp.mk (f, Value.M.singleton v hit, miss))
  | Nk.Union es -> Option.map Sp.union (all es)
  | Nk.Seq es | Nk.Intersect es -> Option.map Sp.intersect (all es)
  | Nk.Star p -> Option.map (fun _ -> Sp.skip) (syntactic p)
  | Nk.Diff (a, b) ->
    (match syntactic a, syntactic b with Some a, Some b -> Some (Sp.diff a b) | _ -> None)
  | Nk.Xor (a, b) ->
    (match syntactic a, syntactic b with Some a, Some b -> Some (Sp.xor a b) | _ -> None)
  | Nk.Dup | Nk.Mod _ -> None

let rec has_dup = function
  | Nk.Dup -> true
  | Nk.Skip | Nk.Drop | Nk.Filter _ | Nk.Mod _ -> false
  | Nk.Union es | Nk.Seq es | Nk.Intersect es -> List.exists has_dup es
  | Nk.Star e -> has_dup e
  | Nk.Diff (a, b) | Nk.Xor (a, b) -> has_dup a || has_dup b

(* Semantic fallback for bodies with modifications: without dup, [e] is its
   one-step meaning [Deriv.e e] (an Spp), and it is a predicate iff that is
   the identity on its own domain. *)
let semantic (e : Nk.t) : Sp.t option =
  if has_dup e then None
  else
    let spp = Deriv.e e in
    let dom = Spp.pull spp Sp.skip in
    if Spp.eq spp (Spp.of_sp dom) then Some dom else None

let sp_of_pred (e : Nk.t) : Sp.t option =
  match syntactic e with Some s -> Some s | None -> semantic e

let quantify name op (f : Field.t) (e : Nk.t) : Nk.t =
  match sp_of_pred e with
  | Some sp -> Sp.to_exp (op f sp)
  | None ->
    Decl.fail Decl.Quantifier
      "%s %s: the body is not a predicate (a packet set); %s quantifies over the values of a \
       field in a set of packets, so its body may not modify fields or use dup: %s"
      name (Field.get_or_fail_fid f) name (Nk.to_string e)

let exists f e = quantify "exists" Sp.exists f e
let forall f e = quantify "forall" Sp.forall f e
