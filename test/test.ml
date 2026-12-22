open Netkat_netkat

let stub_test () =
  Alcotest.(check bool) "same bool" true true

(* Regression tests for the Nka.forward algorithm (KATch paper, Figure 8(i)).

   These two expressions were found by differential fuzzing against an
   independent, literal transcription of the paper's pseudocode: the shipped
   forward_init accumulated pending contributions per-state by overwriting
   (NkMap.add) instead of union-accumulating (the paper's `todo(q') += ...`),
   which could silently drop contributions and yield an under- or
   over-approximate result. Both cases below were hand-verified by direct
   semantic reasoning about the NetKAT expressions (see PR/commit
   description), independent of any of the fixer/checker code. *)

let fa = Field.get_or_assign_fid "a"
let fb = Field.get_or_assign_fid "b"
let fc = Field.get_or_assign_fid "c"
let fd = Field.get_or_assign_fid "d"
let v0 = Value.of_int 0
let v1 = Value.of_int 1
let v2 = Value.of_int 2
let v3 = Value.of_int 3

(* [Nka.simulate_init] takes one [Nka.diversify_mode] per diversify field
   rather than a plain [Field.S.t]; this wraps a set into the all
   -[BestEffort] map most tests below just want (the previous behavior). *)
let best_effort fs = Field.S.fold (fun f m -> Field.M.add f Nka.BestEffort m) fs Field.M.empty

(* c<-3 + (c!=1 + dup*.b<-0).c=2.dup
   Hand-derivation: the c<-3 branch contributes "c=3" (b free); the other
   branch's two sub-cases are "c=2" (via c!=1, b free) and "c=2 & b=0" (via
   dup*.b<-0), and the latter is a subset of the former, so the whole
   expression's forward image is exactly "c=2 ∪ c=3" -- it must NOT depend on
   b. The buggy implementation returned "b≠0.c=3 ∪ b=0.(c=2 ∪ c=3))", which
   spuriously depends on b even though the c<-3 branch never touches b. *)
let forward_regression_diamond_union () =
  let e =
    Nk.union_pair (Nk.modif fc v3)
      (Nk.seq
         [ Nk.union_pair (Nk.filter false fc v1)
             (Nk.seq [ Nk.star Nk.dup; Nk.modif fb v0 ]);
           Nk.filter true fc v2;
           Nk.dup ])
  in
  Alcotest.(check string) "forward(c<-3 + (c!=1 + dup*.b<-0).c=2.dup) = c=2 ∪ c=3"
    "c=2 ∪ c=3" (Sp.to_string (Nka.forward e))

(* d<-0 + (b<-2 + dup*.c!=3).(dup + a=0)
   Hand-derivation: distributing the sequence over the trailing union gives
   four terms -- "b=2", "c!=3", "a=0 & b=2", "a=0 & c!=3" -- of which the last
   two are subsets of the first two, collapsing to "b=2 ∪ c!=3 ∪ d=0"
   (a is unconstrained throughout). In particular, the packet a=5,b=5,c=5,d=5
   must be a valid output (via the dup*.c!=3.dup path, which never touches
   a, b, or d). The buggy implementation's result excluded that packet
   whenever a != 0, which is unsound: it was dropping a reachable output. *)
let forward_regression_distribute_over_union () =
  let e =
    Nk.union_pair (Nk.modif fd v0)
      (Nk.seq
         [ Nk.union_pair (Nk.modif fb v2)
             (Nk.seq [ Nk.star Nk.dup; Nk.filter false fc v3 ]);
           Nk.union_pair Nk.dup (Nk.filter true fa v0) ])
  in
  Alcotest.(check string)
    "forward(d<-0 + (b<-2 + dup*.c!=3).(dup + a=0)) = b=2 ∪ b≠2.(c≠3 ∪ c=3.d=0)"
    "b=2 ∪ b≠2⋅(c≠3 ∪ c=3⋅d=0)" (Sp.to_string (Nka.forward e))

(* Nka.forward_over is an automaton-native reimplementation of the same
   fixed point Nka.forward_init computes over an Nk.t expression directly
   (needed because Nka.simulate_init only has the already-built automaton
   on hand, not the original expression) -- so it had better agree with
   forward_init on every expression, not just the trivial ones. Reuses
   both expressions above (one with a union-of-diamonds shape, one with a
   star and a distributed union) as a cross-check against the
   already-trusted forward_init, independent of any hand-derivation. *)
let forward_over_regression_matches_forward_init () =
  let check name e =
    let a = Nka.autom e in
    Alcotest.(check bool) (name ^ ": forward_over a init = forward_init e init")
      true (Sp.eq (Nka.forward_over a Sp.skip) (Nka.forward_init e Sp.skip)) in
  check "diamond_union"
    (Nk.union_pair (Nk.modif fc v3)
      (Nk.seq
         [ Nk.union_pair (Nk.filter false fc v1)
             (Nk.seq [ Nk.star Nk.dup; Nk.modif fb v0 ]);
           Nk.filter true fc v2;
           Nk.dup ]));
  check "distribute_over_union"
    (Nk.union_pair (Nk.modif fd v0)
      (Nk.seq
         [ Nk.union_pair (Nk.modif fb v2)
             (Nk.seq [ Nk.star Nk.dup; Nk.filter false fc v3 ]);
           Nk.union_pair Nk.dup (Nk.filter true fa v0) ]))

(* Regression tests for the Nka.backward algorithm (KATch paper, Figure 8(ii)).

   Backward has a fundamentally different structure than forward: propagating
   a state's newly-discovered contribution requires knowing its
   *predecessors* (states with an edge into it), not its successors. The
   shipped backward_final tried to reuse forward_init's on-the-fly,
   discover-states-as-you-go style, which only ever has a state's successors
   (via Deriv.d) on hand -- so it propagated each state's contribution onto
   its successors instead of its predecessors, which is simply a different
   (and wrong) computation. In particular, any state whose own zero-hop
   output is bottom (e.g. any expression with an unconsumed leading dup)
   immediately short-circuited the whole computation to "drop", instead of
   exploring further transitions -- so backward was badly broken for
   essentially any realistic dup-containing program. All three cases below
   were hand-verified by direct semantic reasoning about the NetKAT
   expressions (see PR/commit description), independent of the fix. *)

(* dup
   Hand-derivation: dup's own zero-hop output is bottom (must take at least
   one hop), but after that one hop (packet unchanged) we reach the terminal
   "skip" state, whose output is the identity relation, matching any packet.
   So every input packet eventually produces some output: backward(dup) must
   be "skip" (all packets). The buggy implementation returned "drop" because
   it treated dup's own empty zero-hop seed as "nothing to explore here" and
   never looked at dup's transition at all. *)
let backward_regression_dup () =
  let e = Nk.dup in
  Alcotest.(check string) "backward(dup) = skip"
    "skip" (Sp.to_string (Nka.backward e))

(* dup.c=1
   Hand-derivation: same as above, but after the one hop we reach the
   terminal state "c=1" (a bare filter), whose own output is exactly the
   packets with c=1. So backward(dup.c=1) = "c=1". The buggy implementation
   again returned "drop", for the same short-circuit reason. *)
let backward_regression_dup_then_filter () =
  let e = Nk.seq [ Nk.dup; Nk.filter true fc v1 ] in
  Alcotest.(check string) "backward(dup.c=1) = c=1"
    "c=1" (Sp.to_string (Nka.backward e))

(* (a=0 + c<-0).dup
   Hand-derivation: the c<-0 branch is an unconditional mod with no test, so
   for ANY input packet it reaches the trailing dup and then the terminal
   "skip" state (output = identity, matches anything). Since this branch
   alone accepts every input unconditionally, the whole expression's
   backward-relevant set is everything: "skip". The buggy implementation
   returned "drop", since the whole expression's own zero-hop epsilon is
   bottom (trailing, unconsumed dup) regardless of the union underneath it. *)
let backward_regression_union_unconditional_branch () =
  let e = Nk.seq [ Nk.union_pair (Nk.filter true fa v0) (Nk.modif fc v0); Nk.dup ] in
  Alcotest.(check string) "backward((a=0 + c<-0).dup) = skip"
    "skip" (Sp.to_string (Nka.backward e))

(* Tests for Nka.simulate_init: it explores states reachable from the given
   symbolic input, and returns one representative concrete trace per
   distinct automaton state with non-empty output -- i.e. it exercises every
   state, not every value-combination within a single relation. The number
   of traces returned is therefore bounded by the (finite) number of
   automaton states, not by how many rule-branches happen to feed into any
   one of them. *)

let fsw = Field.get_or_assign_fid "sw"
let fpt = Field.get_or_assign_fid "pt"

(* sw=1.dup.pt<-10 + sw=2.dup.pt<-20.dup.pt<-99
   Two branches of different depth reach two DIFFERENT non-empty-output
   states (residual "pt<-10" after 1 hop, residual "pt<-99" after 2 hops),
   so simulate must return exactly 2 traces, one per state. Hand-verified:
   the sw=1 branch's witness is [sw=1,pt=0];[sw=1,pt=10] (packet unchanged
   across the one dup -- collapsed by destutter -- then pt<-10 applied as
   the final, dup-free tail); the sw=2 branch's witness is
   [sw=2,pt=0];[sw=2,pt=20];[sw=2,pt=99] (pt<-20 applied before the second
   dup, pt<-99 applied as the final tail). *)
let simulate_regression_two_states () =
  let e =
    Nk.union_pair
      (Nk.seq [ Nk.filter true fsw v1; Nk.dup; Nk.modif fpt (Value.of_int 10) ])
      (Nk.seq
         [ Nk.filter true fsw v2; Nk.dup; Nk.modif fpt (Value.of_int 20);
           Nk.dup; Nk.modif fpt (Value.of_int 99) ])
  in
  let a = Nka.autom e in
  let traces = Nka.simulate_init a Sp.skip (best_effort Field.S.empty) (Field.get_fields ()) in
  let strs = List.map Trace.to_string traces |> List.sort compare in
  (* Other fields (a,b,c,d) registered by earlier tests in this same process
     are also picked up by Field.get_fields () and filled in via
     Value.choose; only sw/pt are actually constrained by this expression. *)
  Alcotest.(check (list string)) "simulate finds one trace per distinct state, both branches"
    (List.sort compare
       [ "[a=0,b=0,c=0,d=0,sw=1,pt=0];[a=0,b=0,c=0,d=0,sw=1,pt=10]";
         "[a=0,b=0,c=0,d=0,sw=2,pt=0];[a=0,b=0,c=0,d=0,sw=2,pt=20];[a=0,b=0,c=0,d=0,sw=2,pt=99]" ])
    strs

(* a<-1 + a<-2 + a<-3
   All three branches are unconditional mods with no test, so they all have
   overlapping domains; Sts.add merges any transitions sharing a target
   state, so this automaton has exactly one non-trivial state (the shared
   terminal residual), regardless of how many rule-branches feed into it.
   simulate must therefore return exactly 1 trace here, not 3 -- pinning
   down that simulate exercises automaton states, not every value
   enumerable from a single (possibly multi-valued) transition relation. *)
let simulate_regression_merged_state_gives_one_trace () =
  let e = Nk.union [ Nk.modif fa v1; Nk.modif fa v2; Nk.modif fa v3 ] in
  let a = Nka.autom e in
  let traces = Nka.simulate_init a Sp.skip (best_effort Field.S.empty) (Field.get_fields ()) in
  Alcotest.(check int) "simulate on a<-1+a<-2+a<-3 gives exactly 1 trace (one merged state)"
    1 (List.length traces)

(* Same a<-1 + a<-2 + a<-3 automaton as above, but with field [a] passed as
   a diversify set: since the single merged self-loop's own output relation
   branches on [a] (the three mods have overlapping domains and share a
   target, so Sts.add unions them into one multi-valued transition), asking
   to diversify over [a] must enumerate all three branches -- one trace per
   value -- rather than the single arbitrary representative from
   [simulate_regression_merged_state_gives_one_trace]. This is the fix for
   the case where the real behavioral diversity of a *(hop.dup)⋆-style
   network policy lives entirely inside one collapsed relation, not across
   distinct automaton states. *)
let simulate_regression_diversify_enumerates_merged_branches () =
  let e = Nk.union [ Nk.modif fa v1; Nk.modif fa v2; Nk.modif fa v3 ] in
  let a = Nka.autom e in
  let traces = Nka.simulate_init a Sp.skip (best_effort (Field.S.singleton fa)) (Field.get_fields ()) in
  let strs = List.map Trace.to_string traces |> List.sort compare in
  (* Other fields registered by earlier tests in this same process (b,c,d,
     and sw,pt from simulate_regression_two_states) are also picked up by
     Field.get_fields () and filled in via Value.choose; only a is actually
     diversified/constrained by this expression. *)
  Alcotest.(check (list string)) "simulate with diversify={a} enumerates all 3 branches of the merged relation"
    (List.sort compare
       [ "[a=0,b=0,c=0,d=0,sw=0,pt=0];[a=1,b=0,c=0,d=0,sw=0,pt=0]";
         "[a=0,b=0,c=0,d=0,sw=0,pt=0];[a=2,b=0,c=0,d=0,sw=0,pt=0]";
         "[a=0,b=0,c=0,d=0,sw=0,pt=0];[a=3,b=0,c=0,d=0,sw=0,pt=0]" ])
    strs

(* ((a<-1 + a<-2).dup)*, diversify={a}
   Mirrors the shape of a real (hop.dup)* network policy at small scale:
   the automaton has exactly one real, self-looping state, whose own
   epsilon is always top (zero iterations is always valid), and whose
   self-loop edge carries the real, a-branching behavior. This pins down
   that simulate_init unrolls the self-loop round by round (finding the
   genuine 2-hop path "a=0;a=1;a=2", not just the two 1-hop witnesses),
   and that max_rounds genuinely bounds how many rounds it unrolls:
   max_rounds=1 only ever sees the trivial zero-hop witness; max_rounds=2
   additionally sees both 1-hop witnesses (but not yet the 2-hop one,
   which needs the self-loop traversed twice); the default cap (50) finds
   all 5 (the zero-hop witness, both 1-hop witnesses, and both orderings
   of the 2-hop witness). Further rounds add nothing new: from round 2 on,
   the self-loop's own forward [Sp.t] has reached a fixed point where both
   values of [a] are simultaneously live, so backing out through any
   number of additional rounds keeps reconstructing a history consistent
   with whichever origin the witness being backed out belongs to (see
   [simulate_init]'s [bias_to_origin]), and duplicate, longer
   reconstructions of an already-found trace just destutter back down to
   it rather than growing into a genuinely new, longer one. Since
   exploration keeps a single merged [Sp.t] per automaton state (no
   per-diversify-combination frontier splitting), the frontier here never
   grows past one entry regardless of max_rounds -- unlike a design that
   split per combination, which would double its frontier every round on
   this exact shape. *)
let simulate_regression_max_rounds_bounds_self_loop_unrolling () =
  let e = Nk.star (Nk.seq [ Nk.union_pair (Nk.modif fa v1) (Nk.modif fa v2); Nk.dup ]) in
  let a = Nka.autom e in
  let count mr = List.length (Nka.simulate_init ~max_rounds:mr a Sp.skip (best_effort (Field.S.singleton fa)) (Field.get_fields ())) in
  Alcotest.(check int) "max_rounds=1 only finds the trivial zero-hop witness" 1 (count 1);
  Alcotest.(check int) "max_rounds=2 additionally finds both 1-hop witnesses" 3 (count 2);
  Alcotest.(check int) "default max_rounds finds both orderings of the 2-hop witness too" 5 (count 50)

(* [@a=1 + @a=3] simulated on (dup.a<-0.dup), diversify={a}
   Direct regression test for the ambiguous-shared-Mod bug: two distinct
   diversify origins (a=1, a=3) both flow through an unconditional a<-0
   Mod that erases the very field distinguishing them, with ANOTHER dup
   after the Mod -- so witnessing happens one round later than the Mod
   itself, not immediately at the Mod's own state. The buggy
   implementation inverted a<-0 via a single, unbranched Sp.rep (or, in an
   intermediate attempt, deduplicated frontier entries that reconverged on
   the same (state, sp) one round before either was due to be witnessed),
   either way deterministically dropping one origin's trace. Correct
   behavior finds both. *)
let simulate_regression_diverse_origins_survive_shared_mod () =
  let init = Sp.union_pair (Sp.of_pk (Field.M.singleton fa v1)) (Sp.of_pk (Field.M.singleton fa v3)) in
  let e = Nk.seq [ Nk.dup; Nk.modif fa v0; Nk.dup ] in
  let a = Nka.autom e in
  let traces = Nka.simulate_init a init (best_effort (Field.S.singleton fa)) (Field.get_fields ()) in
  let strs = List.map Trace.to_string traces |> List.sort compare in
  Alcotest.(check (list string)) "both origins survive the shared a<-0 Mod, one round later"
    (List.sort compare
       [ "[a=1,b=0,c=0,d=0,sw=0,pt=0];[a=0,b=0,c=0,d=0,sw=0,pt=0]";
         "[a=3,b=0,c=0,d=0,sw=0,pt=0];[a=0,b=0,c=0,d=0,sw=0,pt=0]" ])
    strs

(* [@a=1 + @a=3] simulated on (dup.a<-0.dup.(b<-2+b<-3)), diversify={a,b}
   Direct regression test for the untested-diversify-field bug: [b] is a
   diversify field but is never tested anywhere near the origin -- it only
   becomes live several hops later (mirroring a hub-dispatch-style policy
   that branches on a second field partway through). The buggy
   Sp.restrict_over (built by reusing Sp.rep_over and filtering) filled in
   [b] with an arbitrary Value.choose default the moment it split on [a],
   permanently excluding every [b] value but that one from the rest of the
   exploration. Correct behavior finds all four (origin x branch)
   combinations, not just whichever [b] default got picked early. *)
let simulate_regression_untested_diversify_field_stays_free () =
  let init = Sp.union_pair (Sp.of_pk (Field.M.singleton fa v1)) (Sp.of_pk (Field.M.singleton fa v3)) in
  let e = Nk.seq [ Nk.dup; Nk.modif fa v0; Nk.dup; Nk.union_pair (Nk.modif fb v2) (Nk.modif fb v3) ] in
  let a = Nka.autom e in
  let traces = Nka.simulate_init a init (best_effort (Field.S.of_list [fa; fb])) (Field.get_fields ()) in
  let strs = List.map Trace.to_string traces |> List.sort compare in
  Alcotest.(check (list string)) "all four (origin x b-branch) combinations survive"
    (List.sort compare
       [ "[a=1,b=0,c=0,d=0,sw=0,pt=0];[a=0,b=0,c=0,d=0,sw=0,pt=0];[a=0,b=2,c=0,d=0,sw=0,pt=0]";
         "[a=1,b=0,c=0,d=0,sw=0,pt=0];[a=0,b=0,c=0,d=0,sw=0,pt=0];[a=0,b=3,c=0,d=0,sw=0,pt=0]";
         "[a=3,b=0,c=0,d=0,sw=0,pt=0];[a=0,b=0,c=0,d=0,sw=0,pt=0];[a=0,b=2,c=0,d=0,sw=0,pt=0]";
         "[a=3,b=0,c=0,d=0,sw=0,pt=0];[a=0,b=0,c=0,d=0,sw=0,pt=0];[a=0,b=3,c=0,d=0,sw=0,pt=0]" ])
    strs

(* (b=2.c<-10 + b!=2), diversify={b}
   Direct regression test for the wildcard-collapsing bug in
   Sp.diversify_keys: this automaton has exactly one state, and its own
   output tests [b] against exactly one explicit value (2, the branch that
   also sets c<-10) with a non-drop default covering everything else
   (b<>2, identity) -- there is nothing in that state's own output to
   recover which OTHER values of [b] the default region actually covers.
   Best-effort diversify_keys tags the whole default region with one
   arbitrary value (Value.val_outside {2} = 0), so plain diversify={b}
   finds only 2 of however many values of [b] actually reach this state
   (2 and 0) -- 1 and 3 are silently dropped. Passing
   [Nka.Explicit {0;1;2;3}] for [b] instead forces every value in that
   declared domain not already explicit to get its own copy of the
   default region's continuation, recovering all four. *)
let simulate_regression_explicit_domain_recovers_default_values () =
  let e = Nk.union_pair
      (Nk.seq [ Nk.filter true fb v2; Nk.modif fc (Value.of_int 10) ])
      (Nk.filter false fb v2) in
  let a = Nka.autom e in
  let b_values traces =
    List.map (fun tr -> Field.M.find fb (List.hd tr) |> Value.to_int) traces
    |> List.sort_uniq Int.compare in
  let best_effort_traces = Nka.simulate_init a Sp.skip (best_effort (Field.S.singleton fb)) (Field.get_fields ()) in
  Alcotest.(check (list int)) "best-effort finds only the explicit branch and the default's one arbitrary tag"
    [0; 2] (b_values best_effort_traces);
  let explicit = Field.M.singleton fb (Nka.Explicit (Value.S.of_list [ v0; v1; v2; v3 ])) in
  let explicit_traces = Nka.simulate_init a Sp.skip explicit (Field.get_fields ()) in
  Alcotest.(check (list int)) "Explicit {0,1,2,3} recovers all four values hidden behind the default"
    [0; 1; 2; 3] (b_values explicit_traces)

(* sw=1.(b=2.c<-10 + b!=2).dup + sw=2.(b=0 + b=1 + b=3).dup.d<-9, diversify={b}
   Companion to the [Explicit] test above, for [Exhaustive]: the same
   wildcard-collapsing shape reaches one state (gated behind, and so
   distinguished by, sw=1), but this time [b]'s other values (0, 1, 3) are
   never given to simulate_init directly -- they only become explicit on
   a completely separate branch gated behind sw=2, reaching a different
   automaton state, mirroring a real network where a field's fuller
   domain becomes explicit somewhere else in the topology, not in a
   caller-supplied set. The sw=1/sw=2 gating matters: without it, the two
   branches' overlapping domains on [b] (sw=1's "b<>2" default and sw=2's
   "b in {0,1,3}" both cover b=0,1,3) make Sts.add -- which keeps a
   state's outgoing transitions disjoint by construction -- merge them
   into one combined target for that overlap, which would incidentally
   make [b] explicit there even under BestEffort and defeat the test.
   Gating on the otherwise-unused field [sw] keeps the two branches'
   domains disjoint, so they reach genuinely separate states, and [b]'s
   own local under-enumeration at the sw=1 state survives untouched.
   [Exhaustive] must recover the full domain via
   [forward_over]/[Sp.collect_values] over the whole automaton, not by
   being told. *)
let simulate_regression_exhaustive_domain_recovers_default_values () =
  let e = Nk.union_pair
      (Nk.seq [
         Nk.filter true fsw v1;
         Nk.union_pair
           (Nk.seq [ Nk.filter true fb v2; Nk.modif fc (Value.of_int 10) ])
           (Nk.filter false fb v2);
         Nk.dup ])
      (Nk.seq [
         Nk.filter true fsw v2;
         Nk.union [ Nk.filter true fb v0; Nk.filter true fb v1; Nk.filter true fb v3 ];
         Nk.dup;
         Nk.modif fd (Value.of_int 9) ])
  in
  let a = Nka.autom e in
  (* Only the sw=1 branch is the one under test -- the sw=2 branch already
     has b fully explicit on its own and would make any b-value trivially
     findable regardless of BestEffort/Exhaustive. sw itself is never
     modified anywhere, so it reliably distinguishes the two branches at
     every packet in a trace, unlike a field one of the branches modifies
     partway through (backing out through a Mod makes its prior value
     arbitrary again, as established earlier this session). *)
  let b_values_at_sw1 traces =
    List.filter (fun tr -> Field.M.find fsw (List.hd tr) |> Value.to_int = 1) traces
    |> List.map (fun tr -> Field.M.find fb (List.hd tr) |> Value.to_int)
    |> List.sort_uniq Int.compare in
  let best_effort_traces = Nka.simulate_init a Sp.skip (best_effort (Field.S.singleton fb)) (Field.get_fields ()) in
  Alcotest.(check (list int)) "best-effort still under-enumerates the sw=1 branch on its own"
    [0; 2] (b_values_at_sw1 best_effort_traces);
  let exhaustive = Field.M.singleton fb Nka.Exhaustive in
  let exhaustive_traces = Nka.simulate_init a Sp.skip exhaustive (Field.get_fields ()) in
  Alcotest.(check (list int)) "Exhaustive recovers all four values via the separate sw=2 branch"
    [0; 1; 2; 3] (b_values_at_sw1 exhaustive_traces)

(* FIX-02: Nkexp.compare must distinguish Diff/Xor nodes that differ in either
   operand, keep equal pairs at 0, and be antisymmetric. *)
let nkexp_compare_diff_xor () =
  let a = Nkexp.Filter (true, fa, v0) in
  let b = Nkexp.Filter (true, fa, v1) in
  let c = Nkexp.Mod (fb, v2) in
  let ne msg x y = Alcotest.(check bool) msg true (Nkexp.compare x y <> 0) in
  let eq0 msg x y = Alcotest.(check int) msg 0 (Nkexp.compare x y) in
  ne "Diff(a,b) <> Diff(a,c)" (Nkexp.Diff (a, b)) (Nkexp.Diff (a, c));
  ne "Diff(a,b) <> Diff(c,b)" (Nkexp.Diff (a, b)) (Nkexp.Diff (c, b));
  ne "Xor(a,b) <> Xor(a,c)" (Nkexp.Xor (a, b)) (Nkexp.Xor (a, c));
  ne "Xor(a,b) <> Xor(c,b)" (Nkexp.Xor (a, b)) (Nkexp.Xor (c, b));
  eq0 "Diff(a,b) = Diff(a,b)" (Nkexp.Diff (a, b)) (Nkexp.Diff (a, b));
  eq0 "Xor(a,b) = Xor(a,b)" (Nkexp.Xor (a, b)) (Nkexp.Xor (a, b));
  let sample = [ a; b; c;
    Nkexp.Diff (a, b); Nkexp.Diff (a, c); Nkexp.Diff (c, b); Nkexp.Diff (b, a);
    Nkexp.Xor (a, b); Nkexp.Xor (a, c); Nkexp.Xor (c, b); Nkexp.Xor (b, a) ] in
  List.iter (fun x -> List.iter (fun y ->
    let sgn n = Stdlib.compare n 0 in
    Alcotest.(check int) "antisymmetry"
      (sgn (Nkexp.compare x y)) (- (sgn (Nkexp.compare y x)))) sample) sample

(* FIX-01: [rangesum f a..b] must parse to the union f=a + ... + f=b (it used
   to parse to [drop]), and an empty range a > b must be rejected. *)
let parse_exp s =
  let lexbuf = Sedlexing.Utf8.from_string s in
  let lexer = Sedlexing.with_tokenizer (Nkpl_lexer.token (Nkpl_lexer.fresh_state ())) lexbuf in
  MenhirLib.Convert.Simplified.traditional2revised Nkpl_parser.single_exp lexer

let rangesum_is_union () =
  let fr = Field.get_or_assign_fid "@rsx" in
  let filt v = Nkexp.filter true fr (Value.of_int v) in
  let parsed = parse_exp "rangesum @rsx 1..3" in
  Alcotest.(check int) "rangesum @rsx 1..3 = @rsx=1 + @rsx=2 + @rsx=3" 0
    (Nkexp.compare parsed (Nkexp.union [filt 1; filt 2; filt 3]));
  Alcotest.(check bool) "rangesum is not drop" true (Nkexp.compare parsed Nkexp.drop <> 0);
  Alcotest.(check int) "singleton range" 0
    (Nkexp.compare (parse_exp "rangesum @rsx 2..2") (filt 2));
  let semantic cmd =
    match snd (Interp.interp_string (fun _ -> ()) (Env.empty, None) cmd) with
    | [Interp.Success _] -> true
    | _ -> false in
  Alcotest.(check bool) "semantically equal to hand-written union" true
    (semantic "check rangesum @rsx 1..3 \u{2261} @rsx=1 \u{222A} @rsx=2 \u{222A} @rsx=3");
  Alcotest.(check bool) "semantically non-empty" true
    (semantic "check rangesum @rsx 1..3 \u{2262} \u{2205}")

let rangesum_empty_range_errors () =
  Alcotest.check_raises "rangesum @rsx 3..1 raises"
    (Decl.Error (Decl.Syntax, "line 1: rangesum: empty range 3..1"))
    (fun () -> ignore (parse_exp "rangesum @rsx 3..1"))

(* FEATURE-02, as trimmed by UPDATE-08: [rangesum f lo..hi], [netsrc(a.b.c.d/n)]
   and [netsrc(A..B)] (netdst alike). Each parsed form is compared, as a
   symbolic packet set ([Sp.eq]), with a union built by hand from
   single-value filters, without going through the parser's own lowering.
   The [f in ...] forms they replaced are parse errors. *)
let rec sp_of_exp (e : Nkexp.t) : Sp.t =
  match e with
  | Nkexp.Filter (true, f, v) -> Sp.mk (f, Value.M.singleton v Sp.skip, Sp.drop)
  | Nkexp.Union es -> Sp.union (List.map sp_of_exp es)
  | Nkexp.Seq es -> Sp.seq (List.map sp_of_exp es)
  | Nkexp.Skip -> Sp.skip
  | Nkexp.Drop -> Sp.drop
  | _ -> failwith ("sp_of_exp: unexpected " ^ Nkexp.to_string e)

let sp_filter name v =
  let f = Field.get_or_assign_fid name in
  Sp.mk (f, Value.M.singleton (Value.of_int v) Sp.skip, Sp.drop)

(* One host as @<dir>0=a . @<dir>1=b . @<dir>2=c . @<dir>3=d. *)
let sp_host dir n =
  Sp.seq (List.init 4 (fun k ->
    sp_filter (Printf.sprintf "@%s%d" dir k) ((n lsr (8 * (3 - k))) land 255)))

(* The leading [k] octets of [n], k = 1..4. *)
let sp_octets dir k n =
  Sp.seq (List.init k (fun i ->
    sp_filter (Printf.sprintf "@%s%d" dir i) ((n lsr (8 * (3 - i))) land 255)))

let ip n = Printf.sprintf "%d.%d.%d.%d" (n lsr 24) ((n lsr 16) land 255) ((n lsr 8) land 255) (n land 255)

let check_sp msg a b = Alcotest.(check bool) msg true (Sp.eq a b)

let rangesum_equals_enumeration () =
  Random.init 2024;
  for _ = 1 to 60 do
    let lo = Random.int 2000 and w = Random.int 150 in
    let hi = lo + w in
    let src = Printf.sprintf "rangesum @rin %d..%d" lo hi in
    let enum = Sp.union (List.init (w + 1) (fun i -> sp_filter "@rin" (lo + i))) in
    check_sp (src ^ " = enumeration") (sp_of_exp (parse_exp src)) enum
  done;
  Alcotest.(check int) "singleton" 0
    (Nkexp.compare (parse_exp "rangesum @rin 7..7") (Nkexp.filter true (Field.get_or_assign_fid "@rin") (Value.of_int 7)))

let net_prefix_equals_enumeration () =
  Random.init 7;
  for _ = 1 to 80 do
    let n = Random.int 33 in
    let addr = Random.bits () land 0xFFFFFFFF in
    let dir = if Random.bool () then "src" else "dst" in
    let src = Printf.sprintf "net%s(%s/%d)" dir (ip addr) n in
    let parsed = sp_of_exp (parse_exp src) in
    (* Oracle: every value of the leading k = ceil(n/8) octets that lies in
       the prefix (at most 128 of them), as a sequence of octet tests. *)
    let k = (n + 7) / 8 in
    let oracle =
      if k = 0 then Sp.skip
      else
        let free = 8 * k - n in
        let lead = (addr lsr (32 - 8 * k)) land (lnot ((1 lsl free) - 1)) in
        Sp.union (List.init (1 lsl free) (fun i ->
          sp_octets dir k ((lead + i) lsl (32 - 8 * k))))
    in
    check_sp (src ^ " = enumeration") parsed oracle
  done;
  check_sp "no prefix means /32"
    (sp_of_exp (parse_exp "netsrc(10.1.2.3)")) (sp_host "src" 0x0A010203)

(* NetKAT values are unbounded integers, so a block such as /24 (no test on
   the last octet) also holds packets whose last octet is 256, which no host
   enumeration contains. Like netsrc, an address range is exact on real
   addresses: both sides are compared inside the valid-octet domain 0..255. *)
let valid_octets dir =
  Sp.seq (List.init 4 (fun k ->
    Sp.union (List.init 256 (fun v -> sp_filter (Printf.sprintf "@%s%d" dir k) v))))

let net_range_equals_enumeration () =
  Random.init 99;
  for _ = 1 to 40 do
    let lo = Random.bits () land 0xFFFFFFFF in
    let lo = min lo (0xFFFFFFFF - 1200) in
    let hi = lo + Random.int 1200 in
    let dir = if Random.bool () then "src" else "dst" in
    let src = Printf.sprintf "net%s(%s..%s)" dir (ip lo) (ip hi) in
    let enum = Sp.union (List.init (hi - lo + 1) (fun i -> sp_host dir (lo + i))) in
    let dom = valid_octets dir in
    check_sp (src ^ " = enumeration on valid addresses")
      (Sp.intersect_pair dom (sp_of_exp (parse_exp src))) enum;
    (* and the same set as the union of netsrc/netdst blocks *)
    check_sp (src ^ " = net" ^ dir ^ " blocks")
      (sp_of_exp (parse_exp src))
      (Sp.union (List.map (fun c ->
         sp_of_exp (parse_exp (Printf.sprintf "net%s(%s)" dir (Cidr.to_string c))))
         (Cidr.blocks_of_range lo hi)))
  done;
  check_sp "a range that is one /24 is that prefix"
    (sp_of_exp (parse_exp "netsrc(10.0.1.0..10.0.1.255)"))
    (sp_of_exp (parse_exp "netsrc(10.0.1.0/24)"))

(* [Cidr.blocks_of_range] is exact (a partition of [lo,hi] into aligned
   blocks) and minimal (checked against a dynamic program over every
   aligned block). *)
let cidr_blocks_minimal () =
  Random.init 5;
  let size (c : Cidr.t) = 1 lsl (32 - c.prefix) in
  for _ = 1 to 200 do
    let lo = Random.int 5000 and hi_off = Random.int 3000 in
    let lo = if Random.bool () then lo else 0xFFFFFFFF - 8000 + lo in
    let hi = lo + hi_off in
    let bs = Cidr.blocks_of_range lo hi in
    let next = List.fold_left (fun at c ->
      let b = Cidr.to_int c in
      Alcotest.(check int) "contiguous" at b;
      Alcotest.(check int) "aligned" 0 (b land (size c - 1));
      b + size c) lo bs in
    Alcotest.(check int) "covers exactly" (hi + 1) next;
    let len = hi - lo + 1 in
    let dp = Array.make (len + 1) max_int in
    dp.(len) <- 0;
    for x = len - 1 downto 0 do
      let a = lo + x in
      let k = ref 0 in
      while !k <= 32 && a land ((1 lsl !k) - 1) = 0 && x + (1 lsl !k) <= len do
        let r = dp.(x + (1 lsl !k)) in
        if r < max_int && r + 1 < dp.(x) then dp.(x) <- r + 1;
        incr k
      done
    done;
    Alcotest.(check int) (Printf.sprintf "minimal for %d..%d" lo hi) dp.(0) (List.length bs)
  done;
  Alcotest.(check int) "whole space is one /0" 1 (List.length (Cidr.blocks_of_range 0 0xFFFFFFFF))

let net_errors () =
  let fails name src =
    match parse_exp src with
    | exception _ -> ()
    | _ -> Alcotest.failf "%s: %s should fail" name src in
  fails "empty address range" "netsrc(10.0.0.9..10.0.0.1)";
  fails "prefixed range bound" "netsrc(10.0.0.0/8..10.0.0.9)";
  fails "mixed families" "netsrc(10.0.0.1..::1)";
  (* UPDATE-08: the [f in ...] forms are gone *)
  fails "f in lo..hi" "@rin in 3..5";
  fails "@src in CIDR" "@src in 10.0.0.0/8";
  fails "@src in A..B" "@src in 10.0.0.1..10.0.0.2";
  fails "@src6 in ADDR" "@src6 in ::1";
  fails "f in {a, b}" "@dport in {22, 80}"

(* "for x in a..b" is a command and still parses. *)
let for_loops_parse () =
  let lexbuf = Sedlexing.Utf8.from_string "for i in 1..3 do print @a=1\nx = rangesum @b 1..2\n" in
  let lexer = Sedlexing.with_tokenizer (Nkpl_lexer.token (Nkpl_lexer.fresh_state ())) lexbuf in
  match MenhirLib.Convert.Simplified.traditional2revised Nkpl_parser.nkpl_file lexer with
  | [ Nkcmd.For ("i", 1, 3, Nkcmd.Print _); Nkcmd.Let ("x", e) ] ->
      Alcotest.(check int) "let body" 0 (Nkexp.compare e (parse_exp "@b=1 + @b=2"))
  | _ -> Alcotest.fail "unexpected parse"

(* ---- FIX-04: linear Nk.union / Nk.seq / Spp.union / Sp.union ----
   The references below are verbatim copies of the pre-FIX-04 left folds, so
   the new implementations are checked against the old behaviour even if
   union_pair/seq_pair change later. *)
module Fix04_ref = struct
  open Nk
  let usort (lst: t list) : t list =
    List.sort compare lst |>
    List.fold_left (fun r x ->
      match r with
      | [] -> [x]
      | p::rem -> if eq x p then r else x::r
      ) [] |>
    List.rev
  let union_pair (r1:t) (r2:t) : t =
    match r1,r2 with
    | Drop, _ -> r2
    | _, Drop -> r1
    | Star r, Skip
    | Skip, Star r -> Star r
    | Union t1, Union t2 -> Union (usort (t1 @ t2))
    | Union t1, _ -> if List.exists (fun x -> eq x r2) t1 then r1
                     else Union (usort (r2::t1))
    | _, Union t2 -> if List.exists (fun x -> eq x r1) t2 then r2
                     else Union (usort (r1::t2))
    | _, _ -> if eq r1 r2 then r1 else Union (usort [r1;r2])
  let union lst = List.fold_left union_pair Drop lst
  let seq_pair (r1:t) (r2:t) : t =
    match r1,r2 with
    | Drop, _ -> Drop
    | _, Drop -> Drop
    | Skip, _ -> r2
    | _, Skip -> r1
    | Seq t1, Seq t2 -> Seq (t1 @ t2)
    | Seq t1, _ -> Seq (t1 @ [r2])
    | _, Seq t2 -> Seq (r1::t2)
    | _, _ -> Seq [r1; r2]
  let seq lst = List.fold_left seq_pair Skip lst
end

let fix04_pick l = List.nth l (Random.int (List.length l))

(* Terms that exercise every branch of the folds: Drop, Skip, Star/Skip
   absorption, raw Unions/Seqs (unsorted, duplicated, empty, singleton,
   nested), and random NetKAT terms. *)
let rec fix04_term depth =
  let atom () = fix04_pick [
    (fun () -> Nk.Drop); (fun () -> Nk.Skip); (fun () -> Nk.Dup);
    (fun () -> Nk.Filter (Random.bool (), fix04_pick [fa; fb], Value.of_int (Random.int 3)));
    (fun () -> Nk.Mod (fix04_pick [fa; fb], Value.of_int (Random.int 3)));
    (fun () -> Nk.Star (Nk.Filter (true, fa, Value.of_int (Random.int 2))));
    (fun () -> Nk.rand_dupless [fa; fb] [v0; v1] 2);
  ] () in
  if depth = 0 then atom ()
  else match Random.int 4 with
    | 0 -> Nk.Union (fix04_list (depth - 1) 4)
    | 1 -> Nk.Seq (fix04_list (depth - 1) 4)
    | _ -> atom ()
and fix04_list depth n = List.init (Random.int (n + 1)) (fun _ -> fix04_term depth)

let fix04_nk_union_matches_fold () =
  Random.init 4;
  for _ = 1 to 3000 do
    let l = fix04_list 2 12 in
    if Nk.union l <> Fix04_ref.union l then
      Alcotest.failf "Nk.union differs from fold on [%s]"
        (String.concat "; " (List.map Nk.to_string l))
  done

let fix04_nk_seq_matches_fold () =
  Random.init 5;
  for _ = 1 to 3000 do
    let l = fix04_list 2 12 in
    if Nk.seq l <> Fix04_ref.seq l then
      Alcotest.failf "Nk.seq differs from fold on [%s]"
        (String.concat "; " (List.map Nk.to_string l))
  done

let fix04_spp_union_matches_fold () =
  Random.init 6;
  for _ = 1 to 500 do
    let l = List.init (Random.int 10) (fun _ ->
      Deriv.e (Nk.rand_dupless [fa; fb; fc] [v0; v1; v2] 3)) in
    let fold = List.fold_left Spp.union_pair Spp.drop l in
    Alcotest.(check bool) "Spp.union == fold" true (Spp.union l == fold)
  done;
  (* many distinct values of one field: the case the balanced tree is for *)
  let l = List.init 300 (fun i -> Spp.filter (i mod 3 <> 0) fd (Value.of_int i)) in
  Alcotest.(check bool) "Spp.union == fold (wide)" true
    (Spp.union l == List.fold_left Spp.union_pair Spp.drop l)

let fix04_sp_union_matches_fold () =
  Random.init 7;
  let rec rsp d =
    if d = 0 then
      let pk = Pk.singleton (fix04_pick [fa; fb; fc]) (Value.of_int (Random.int 3)) in
      if Random.bool () then Sp.of_pk pk else Sp.neg (Sp.of_pk pk)
    else match Random.int 3 with
      | 0 -> Sp.seq_pair (rsp (d - 1)) (rsp (d - 1))
      | 1 -> Sp.union_pair (rsp (d - 1)) (rsp (d - 1))
      | _ -> rsp 0 in
  for _ = 1 to 500 do
    let l = List.init (Random.int 10) (fun _ -> rsp 3) in
    Alcotest.(check bool) "Sp.union == fold" true
      (Sp.union l == List.fold_left Sp.union_pair Sp.drop l)
  done

(* Generous bound: the pre-FIX-04 code did not finish in 120 s; ~1 s after. *)
let fix04_wide_range_scales () =
  let t0 = Unix.gettimeofday () in
  let fs = List.init 65536 (fun i -> Nk.filter true fd (Value.of_int i)) in
  let u = Nk.union (List.rev fs) in
  (match u with
   | Nk.Union l -> Alcotest.(check int) "members" 65536 (List.length l)
   | _ -> Alcotest.fail "expected a Union");
  let spp = Deriv.e u in
  let back = Spp.to_exp spp in
  ignore (Nk.to_string back);
  let dt = Unix.gettimeofday () -. t0 in
  if dt > 20.0 then Alcotest.failf "65536-value union took %.1f s (bound 20 s)" dt

(* ---- FIX-04 addendum: parser sums via Nkexp.union_right ----
   Verbatim copy of the pre-addendum Nkexp.union_pair; the parser used to
   build [e1 + (e2 + ... + eN)] with it, one call per [+]. *)
module Fix04_ref_nkexp = struct
  open Nkexp
  let union_pair (r1:t) (r2:t) : t =
    match r1,r2 with
    | Drop, _ -> r2
    | _, Drop -> r1
    | Star r, Skip
    | Skip, Star r -> Star r
    | Union t1, Union t2 -> Union (t1 @ t2)
    | Union t1, _ -> if List.exists (fun x -> eq x r2) t1 then r1 else Union (r2::t1)
    | _, Union t2 -> if List.exists (fun x -> eq x r1) t2 then r2 else Union (r1::t2)
    | _, _ -> if eq r1 r2 then r1 else Union [r1;r2]
  let union_right lst = List.fold_right union_pair lst Drop
end

let rec fix04_exp depth =
  let fe = Field.get_or_assign_fid "@fxa" and fe2 = Field.get_or_assign_fid "@fxb" in
  let atom () = fix04_pick [
    (fun () -> Nkexp.Drop); (fun () -> Nkexp.Skip); (fun () -> Nkexp.Dup);
    (fun () -> Nkexp.Filter (Random.bool (), fix04_pick [fe; fe2], Value.of_int (Random.int 3)));
    (fun () -> Nkexp.Mod (fix04_pick [fe; fe2], Value.of_int (Random.int 3)));
    (fun () -> Nkexp.Star (Nkexp.Filter (true, fe, Value.of_int (Random.int 2))));
    (fun () -> Nkexp.Var (fix04_pick ["x"; "y"]));
  ] () in
  if depth = 0 then atom ()
  else match Random.int 5 with
    | 0 -> Nkexp.Union (fix04_exp_list (depth - 1) 4)
    | 1 -> Nkexp.Seq (fix04_exp_list (depth - 1) 4)
    | 2 -> Nkexp.Diff (fix04_exp (depth - 1), fix04_exp (depth - 1))
    | _ -> atom ()
and fix04_exp_list depth n = List.init (Random.int (n + 1)) (fun _ -> fix04_exp depth)

let fix04_nkexp_union_right_matches_fold () =
  Random.init 8;
  for _ = 1 to 5000 do
    let l = fix04_exp_list 2 14 in
    if Nkexp.compare (Nkexp.union_right l) (Fix04_ref_nkexp.union_right l) <> 0 then
      Alcotest.failf "Nkexp.union_right differs from fold on [%s]"
        (String.concat "; " (List.map Nkexp.to_string l))
  done

(* A parsed [+]-chain equals the old right-nested union_pair of its parsed
   summands (summands include drop/skip/stars/parenthesised sums). *)
let fix04_parser_sum_matches_fold () =
  Random.init 9;
  let piece () = fix04_pick [
    (fun () -> Printf.sprintf "@fxa=%d" (Random.int 4));
    (fun () -> Printf.sprintf "@fxb!=%d" (Random.int 2));
    (fun () -> "drop"); (fun () -> "skip"); (fun () -> "dup");
    (fun () -> Printf.sprintf "(@fxa=%d)*" (Random.int 2));
    (fun () -> Printf.sprintf "(@fxa=%d + @fxb=%d)" (Random.int 3) (Random.int 2));
    (fun () -> Printf.sprintf "@fxa=%d . @fxb<-%d" (Random.int 2) (Random.int 2));
  ] () in
  for _ = 1 to 1000 do
    let ps = List.init (1 + Random.int 10) (fun _ -> piece ()) in
    let src = String.concat " + " ps in
    let expected = Fix04_ref_nkexp.union_right (List.map parse_exp ps) in
    if Nkexp.compare (parse_exp src) expected <> 0 then
      Alcotest.failf "parse %S differs from the old fold" src
  done

(* Before the addendum 16000 terms took ~2 s and grew 4x per doubling. *)
let fix04_parser_sum_scales () =
  let n = 32000 in
  let src = String.concat " + " (List.init n (fun i -> Printf.sprintf "@fxa=%d" (i mod 20000))) in
  let t0 = Unix.gettimeofday () in
  let e = parse_exp src in
  let dt = Unix.gettimeofday () -. t0 in
  (match e with
   | Nkexp.Union l -> Alcotest.(check int) "distinct members" 20000 (List.length l)
   | _ -> Alcotest.fail "expected a Union");
  if dt > 5.0 then Alcotest.failf "%d-term sum took %.1f s to parse (bound 5 s)" n dt

(* ---- UPDATE-04: declaration macros (interfaces, bindings, check modes,
   IPv6 literals; UPDATE-08 removed zones, VLANs, MAC and `opaque`) ----
   Each macro is compared with the text it abbreviates, parsed in the same
   program ([Nkexp.compare] = 0, so the backend sees the same terms as the
   old nktables front end produced), and checked semantically by the
   interpreter. *)

let u4_parse (src : string) : Nkcmd.t list =
  Interp.reset_declarations ();
  Interp.parse_program_string (fun _ -> ()) Env.empty src

let u4_lets src = List.filter_map (function Nkcmd.Let (x, e) -> Some (x, e) | _ -> None) (u4_parse src)

let u4_same msg src a b =
  let l = u4_lets src in
  Alcotest.(check int) msg 0 (Nkexp.compare (List.assoc a l) (List.assoc b l))

(* Runs [src] as a file through Interp.load_file. *)
let u4_load (src : string) =
  let path = Filename.temp_file "u4_" ".nkpl" in
  Out_channel.with_open_bin path (fun oc -> output_string oc src);
  Fun.protect ~finally:(fun () -> Sys.remove path) (fun () -> Interp.load_file (fun _ -> ()) path)

let u4_results src =
  match u4_load src with
  | Ok (_, r) -> List.map (function Interp.Success _ -> true | Interp.Fail _ -> false) r
  | Error (_, m) -> Alcotest.failf "unexpected error: %s" m

let u4_fails name src (kind : Decl.kind) (sub : string) =
  match u4_load src with
  | Ok _ -> Alcotest.failf "%s: accepted" name
  | Error (k, m) ->
      let contains s sub =
        let n = String.length sub in
        let rec go i = i + n <= String.length s && (String.sub s i n = sub || go (i + 1)) in
        go 0 in
      if k <> kind then Alcotest.failf "%s: wrong kind %s: %s" name (Decl.kind_to_string k) m;
      if not (contains m sub) then Alcotest.failf "%s: %S lacks %S" name m sub

let u4_ifs =
  "interface lan = \"eth0\"\n\
   interface guest = \"eth0.20\"\n\
   interface iot = \"wlan1\"\n\
   interface wan\n"

(* UPDATE-08: a set of interfaces (formerly a zone) is a plain macro. *)
let u4_iface_lowering () =
  let src =
    u4_ifs
    ^ "untrusted = @iif=guest + @iif=iot\na = untrusted . @proto=6\n\
       a_ = (@iif=guest + @iif=iot) . @proto=6\n"
  in
  let cmds = u4_parse src in
  (* interfaces are constants 1..n *)
  Alcotest.(check (list (pair string int))) "constants"
    [ ("lan", 1); ("guest", 2); ("iot", 3); ("wan", 4) ]
    (List.filter_map (function Nkcmd.VLet (x, v) -> Some (x, Value.to_int v) | _ -> None) cmds);
  Alcotest.(check (list (pair string string))) "interfaces"
    [ ("lan", "eth0"); ("guest", "eth0.20"); ("iot", "wlan1"); ("wan", "wan") ]
    (Nkiface.interfaces ());
  Alcotest.(check (list bool)) "checked by the interpreter" [ true; true ]
    (u4_results
       (src
       ^ "check untrusted \u{2261} @iif=2 + @iif=3\n\
          check a \u{2261} a_\n"))

let u4_iface_errors () =
  let open Decl in
  let f = u4_fails in
  f "undeclared name" (u4_ifs ^ "x = @iif=eth9\n") Interface "@iif uses eth9, which is not a declared interface";
  f "undeclared in a modification" (u4_ifs ^ "x = @oif <- eth9\n") Interface "eth9, which is not a declared interface";
  f "use before declaration" "x = @iif=lan\ninterface lan\n" Interface "not a declared interface";
  f "declared twice" "interface a\ninterface a = \"x\"\n" Interface "a is declared twice";
  f "kernel name twice" "interface a = \"x\"\ninterface b = \"x\"\n" Interface "interface \"x\" is declared twice";
  f "rebound" (u4_ifs ^ "lan = 9\n") Interface "lan is a declared interface and cannot be bound again";
  f "bound, then declared" "lan = 9\ninterface lan\n" Interface "already bound";
  f "loopback" "interface lo\n" Interface "loopback";
  f "name over 15 bytes" "interface a = \"abcdefghijklmnop\"\n" Interface "not a valid interface name";
  (* UPDATE-08: no zones, no vlan clause *)
  f "vlan clause" "interface a = \"eth0.20\" vlan 20\n" Syntax "Parse error";
  f "zone" "interface a\nzone z = {a}\n" Syntax "Parse error";
  f "set of interfaces" (u4_ifs ^ "x = @iif in {lan, wan}\n") Syntax "Parse error";
  f "error line number" "-- one\n\ninterface a\nx = @iif=b\n" Interface "line 4:"

(* UPDATE-08: a predicate is the plain macro NAME = @NAME=1; the binding
   makes the field opaque. *)
let u4_opaque () =
  let src = "lim = @lim=1 -- a comment\nbind @lim = limit rate 5/minute -- another\nx = lim\n" in
  ignore (u4_parse src);
  Alcotest.(check (list string)) "names" [ "lim" ] (Nkopaque.names ());
  Alcotest.(check (option (pair int string))) "binding text, uninterpreted, comment stripped"
    (Some (2, "limit rate 5/minute")) (Nkopaque.binding "lim");
  let base =
    "lim = @lim=1\nbind @lim = limit rate 5/minute\nssh = @proto=6 . @dport=22\n\
     firewall = @dir=0 . ssh . (@src0=10 + lim)\n"
  in
  Alcotest.(check (list bool)) "always / sometimes" [ true; false; true; true; false; true; true ]
    (u4_results
       (base
       ^ "check always \"a\" @dir=0 . @src0=10 . ssh . firewall == @dir=0 . @src0=10 . ssh\n\
          check always @dir=0 . @src0!=10 . ssh . firewall !== drop\n\
          check sometimes @dir=0 . @src0!=10 . ssh . firewall !== drop\n\
          check sometimes @dir=0 . @src0!=10 . ssh . firewall == drop\n\
          check always @dir=0 . @src0!=10 . ssh . firewall == drop\n\
          check sometimes @dir=0 . @src0!=10 . ssh . firewall <= skip\n\
          check always @dir=1 . @proto=6 == @dir=1 . @proto=6\n"));
  Alcotest.(check (list bool)) "a mode inside for" [ false; true ]
    (u4_results (base ^ "for i in 0..1 do check always @dir=i . firewall == drop\n"));
  Alcotest.(check (list bool)) "the binding may follow the macro or precede it" [ true ]
    (u4_results
       "bind @lim = limit rate 5/minute\nlim = @lim=1\n\
        check sometimes @dir=0 . lim == drop\n");
  (match u4_parse "check sometimes \"t\" @a=1 == @a=1\n" with
   | [ Nkcmd.QCheck (Nkcmd.Sometimes, Some "t", true, _, _) ] -> ()
   | _ -> Alcotest.fail "QCheck not parsed")

let u4_opaque_errors () =
  let open Decl in
  let f = u4_fails in
  let o = "lim = @lim=1\nbind @lim = limit rate 5/minute\n" in
  f "check without a mode" (o ^ "firewall = @dir=0 . lim\ncheck firewall == drop\n") Check_mode "state a mode";
  f "no mode in for" (o ^ "firewall = lim\nfor i in 0..1 do check @dir=i . firewall == drop\n") Check_mode "state a mode";
  f "tested against another value" (o ^ "x = @lim=0\ncheck always x == x\n") Opaque_use "test it only as @lim=1";
  f "field modified" (o ^ "x = @lim <- 1\ncheck always x == x\n") Opaque_use "opaque predicate lim cannot be modified";
  f "bound twice" "bind @x = a\nbind @x = b\n" Opaque "@x is bound twice";
  f "bind without @" "bind x = a\n" Opaque "write `bind @x = ...`";
  f "IPv6 name" "bind @src6 = a\n" Opaque "cannot name an opaque predicate";
  f "opaque keyword is gone" "opaque x\n" Syntax "Parse error";
  f "mode keyword bound" "always = skip\n" Syntax "Parse error"

let u4_addresses () =
  let src =
    "a = netsrc(2001:db8::/32)\na_ = @src6_0=32 . @src6_1=1 . @src6_2=13 . @src6_3=184\n\
     b = netdst(::1)\nb_ = @dst6_0=0 . @dst6_1=0 . @dst6_2=0 . @dst6_3=0 . @dst6_4=0 . @dst6_5=0 . @dst6_6=0 . @dst6_7=0 . @dst6_8=0 . @dst6_9=0 . @dst6_10=0 . @dst6_11=0 . @dst6_12=0 . @dst6_13=0 . @dst6_14=0 . @dst6_15=1\n\
     c = netsrc(2001:db8::/20)\nc_ = @src6_0=32 . @src6_1=1 . rangesum @src6_2 0..15\n\
     d = netsrc(::/0)\nd_ = skip\n\
     h = netsrc(::ffff:10.0.0.1/128)\nh_ = @src6_0=0 . @src6_1=0 . @src6_2=0 . @src6_3=0 . @src6_4=0 . @src6_5=0 . @src6_6=0 . @src6_7=0 . @src6_8=0 . @src6_9=0 . @src6_10=255 . @src6_11=255 . @src6_12=10 . @src6_13=0 . @src6_14=0 . @src6_15=1\n"
  in
  (* FEATURE-01: a /17's partial field is one byte, 128 values (a hextet
     would have 32768). *)
  let src = src ^ "i = netsrc(2001:8000::/17)\ni_ = @src6_0=32 . @src6_1=1 . rangesum @src6_2 128..255\n" in
  List.iter (fun x -> u4_same ("lowering of " ^ x) src x (x ^ "_")) [ "a"; "b"; "c"; "d"; "h"; "i" ];
  Alcotest.(check string) "RFC 5952" "2001:db8::1" (Ip6.to_string (Ip6.of_string "2001:0DB8:0:0:0::1"));
  (* ranges over the low 32 bits = enumeration, inside the valid byte domain
     (FEATURE-01: an address is sixteen 8-bit fields) *)
  Random.init 404;
  let host lo =
    Sp.seq (List.init 16 (fun i ->
      sp_filter (Printf.sprintf "@src6_%d" i)
        (if i < 12 then [| 0x20; 0x01; 0x0d; 0xb8; 0; 0; 0; 0; 0; 0; 0; 0 |].(i)
         else (lo lsr (8 * (15 - i))) land 0xFF)))
  in
  let dom = Sp.seq (List.init 4 (fun i -> sp_of_exp (Nkexp.range_filter (Field.get_or_assign_fid (Printf.sprintf "@src6_%d" (i + 12))) 0 0xFF))) in
  for _ = 1 to 25 do
    let lo = Random.bits () land 0xFFFFFFFF in
    let lo = min lo (0xFFFFFFFF - 700) in
    let hi = lo + Random.int 700 in
    let a n = Printf.sprintf "2001:db8::%x:%x" (n lsr 16) (n land 0xFFFF) in
    let s = Printf.sprintf "netsrc(%s..%s)" (a lo) (a hi) in
    check_sp (s ^ " = enumeration")
      (Sp.intersect_pair dom (sp_of_exp (parse_exp s)))
      (Sp.union (List.init (hi - lo + 1) (fun i -> host (lo + i))))
  done;
  let open Decl in
  let f = u4_fails in
  f "bad hextet" "x = netsrc(12345::1)\n" Address "is not a hextet";
  f "bad prefix" "x = netsrc(::1/129)\n" Address "prefix length";
  f "empty range" "x = netdst(::9..::1)\n" Address "is empty";
  f "@src6 as a field" "x = @src6=1\n" Address "write netsrc(ADDR)";
  f "@dst6 as a field" "x = @dst6 <- 1\n" Address "write netdst(ADDR)";
  f "MAC literals are gone" "x = @ethsrc=aa:bb:cc:dd:ee:ff\n" Syntax "Parse error"

(* A line may end in an address or a binding. *)
let u4_line_ends () =
  match u4_parse "a = netsrc(10.0.0.0/8)\nb = netsrc(::1)\nbind @o = x y\nd = skip\n" with
  | [ Nkcmd.Let ("a", _); Nkcmd.Let ("b", _); Nkcmd.Declare _; Nkcmd.Let ("d", _) ] -> ()
  | cmds -> Alcotest.failf "unexpected parse: %s" (String.concat " | " (List.map Nkcmd.to_string cmds))

(* ---- FIX-05: lexer and parse errors are Decl.Error with a line ---- *)
let fix05_contains s sub =
  let n = String.length sub in
  let rec go i = i + n <= String.length s && (String.sub s i n = sub || go (i + 1)) in
  go 0

(* [src] through Interp.load_file must fail with [kind] and every [subs]. *)
let fix05_fails name src (kind : Decl.kind) (subs : string list) =
  match u4_load src with
  | Ok _ -> Alcotest.failf "%s: accepted" name
  | Error (k, m) ->
      if k <> kind then Alcotest.failf "%s: wrong kind %s: %s" name (Decl.kind_to_string k) m;
      List.iter (fun sub -> if not (fix05_contains m sub) then Alcotest.failf "%s: %S lacks %S" name m sub) subs


let fix05_load_errors () =
  let open Decl in
  let f = fix05_fails in
  let pre = "a = skip\n-- a comment\n" in
  f "lone colon" (pre ^ "x = netsrc(fe80:1)\n") Syntax [ "line 3"; "unrecognized character \":\"" ];
  f "stray dollar" (pre ^ "x = @a=1 $ @b=2\n") Syntax [ "line 3, column 9"; "\"$\"" ];
  f "unknown math symbol" (pre ^ "x = @a=1 \u{2297} @b=2\n") Syntax [ "line 3"; "unknown math symbol" ];
  f "unknown lowercase letter" (pre ^ "x = \u{03b1}\n") Syntax [ "line 3"; "unrecognized character" ];
  f "unterminated string" (pre ^ "import \"x.nkpl\n") Syntax [ "line 3"; "unterminated string" ];
  f "number out of range" (pre ^ "x = @a=99999999999999999999999\n") Syntax [ "line 3"; "out of range" ];
  f "octet over 255" (pre ^ "x = netsrc(10.0.0.256)\n") Address [ "line 3"; "invalid network address 10.0.0.256" ];
  f "prefix over 32" (pre ^ "x = netsrc(10.0.0.1/33)\n") Address [ "line 3"; "10.0.0.1/33" ];
  f "bad IPv6" (pre ^ "x = netsrc(12345::1)\n") Address [ "line 3"; "is not a hextet" ];
  f "empty rangesum" (pre ^ "x = rangesum @a 3..1\n") Syntax [ "line 3"; "empty range" ];
  f "empty address range" (pre ^ "x = netsrc(10.0.0.9..10.0.0.1)\n") Syntax [ "line 3"; "is empty" ];
  f "missing import" (pre ^ "import \"no-such-fix05-file.nkpl\"\n") Syntax [ "no-such-fix05-file.nkpl" ]

(* The raw lexer raises (no exit), so library users can catch it. *)
let fix05_lexer_raises () =
  let lexbuf = Sedlexing.Utf8.from_string "@a=1\n  :" in
  let st = Nkpl_lexer.fresh_state () in
  match
    for _ = 1 to 10 do ignore (Nkpl_lexer.token st lexbuf) done
  with
  | exception Decl.Error (Decl.Syntax, m) ->
      Alcotest.(check string) "message" "line 2, column 2: unrecognized character \":\"" m
  | () -> Alcotest.fail "no error"

(* The "cidr" keyword is gone: cidr is an ordinary identifier. *)
let fix05_cidr_identifier () =
  let lexbuf = Sedlexing.Utf8.from_string "cidr" in
  (match Nkpl_lexer.token (Nkpl_lexer.fresh_state ()) lexbuf with
   | Nkpl_parser.IDENT "cidr" -> ()
   | t -> Alcotest.failf "cidr lexes as %s" (Nkpl_lexer.to_string t));
  match u4_load "cidr = netsrc(10.0.0.0/8)\nx = cidr . @dport=22\ncheck x . cidr == x\n" with
  | Ok (env, [ Interp.Success _ ]) ->
      Alcotest.(check bool) "cidr bound" true (Env.lookup_val_opt env "cidr" <> None)
  | Ok _ -> Alcotest.fail "unexpected check results"
  | Error (_, m) -> Alcotest.failf "rejected: %s" m


(* UPDATE-07: Interp.load_file ~assume:Family.well_formed decides every
   check over packets of one address family. [src]'s checks, in order,
   without and with the assumption. *)
let u7_results ?assume src =
  let path = Filename.temp_file "u7_" ".nkpl" in
  Out_channel.with_open_bin path (fun oc -> output_string oc src);
  Fun.protect ~finally:(fun () -> Sys.remove path) (fun () ->
      match Interp.load_file ?assume (fun _ -> ()) path with
      | Ok (_, r) -> List.map (function Interp.Success _ -> true | Interp.Fail _ -> false) r
      | Error (_, m) -> Alcotest.failf "unexpected error: %s" m)

let u7_well_formed () =
  let both src = (u7_results src, u7_results ~assume:Family.well_formed src) in
  let check msg src ~plain ~wf =
    let p, w = both src in
    Alcotest.(check (list bool)) (msg ^ " (every packet)") plain p;
    Alcotest.(check (list bool)) (msg ^ " (one family)") wf w
  in
  (* ~netsrc(X6) holds on every IPv4 packet: its IPv6 bytes are absent *)
  check "negated IPv6 test on IPv4"
    "check @nfproto=4 . ~(netsrc(2001:db8::/32)) == @nfproto=4\n"
    ~plain:[ false ] ~wf:[ true ];
  check "negated IPv4 test on IPv6"
    "check @nfproto=6 . ~netsrc(10.0.0.0/8) == @nfproto=6\n"
    ~plain:[ false ] ~wf:[ true ];
  (* without @nfproto: an address test implies its family *)
  check "addresses of both families"
    "check netsrc(10.0.0.0/8) . netsrc(2001:db8::/32) == drop\n\
     check ~(netsrc(2001:db8::/32)) . netsrc(10.0.0.0/8) == netsrc(10.0.0.0/8)\n"
    ~plain:[ false; false ] ~wf:[ true; true ]

let u7_well_formed_more () =
  let r ?assume s = u7_results ?assume s in
  let wf = Family.well_formed in
  (* @nfproto has two values *)
  Alcotest.(check (list bool)) "nfproto two values" [ false; true ]
    [ List.hd (r "check @nfproto!=4 == @nfproto=6\n");
      List.hd (r ~assume:wf "check @nfproto!=4 == @nfproto=6\n") ];
  (* ~netsrc(X6) . skip is skip on IPv4 and the complement on IPv6 *)
  Alcotest.(check (list bool)) "policy split by family" [ true; true ]
    (r ~assume:wf
       "p = ~(netsrc(2001:db8::/32))\n\
        check @nfproto=4 . p == @nfproto=4\n\
        check @nfproto=6 . p . netsrc(2001:db8::/32) == drop\n");
  (* a property false on some real packet still fails *)
  Alcotest.(check (list bool)) "real counterexample kept" [ false ]
    (r ~assume:wf "check @nfproto=6 . ~(netsrc(2001:db8::/32)) == drop\n");
  (* FIX-07: a check naming no family, domain-bound or address field runs
     unchanged *)
  Alcotest.(check bool) "no assumption without such fields" true
    (Family.well_formed
       (Field.M.singleton (Field.get_or_assign_fid "@iif") (Value.S.of_list [ Value.of_int 1; Value.of_int 2 ]))
     = None);
  (* it applies to check modes too *)
  Alcotest.(check (list bool)) "check always" [ true ]
    (r ~assume:wf
       "x = @x=1\nbind @x = limit rate 1/second\n\
        check always @nfproto=4 . ~(netsrc(::1)) . x == @nfproto=4 . x\n")

(* FIX-07 (nktables B5): checks range over packets whose fields are in
   their domains: @dir 0..1, @proto 0..255, ports 0..65535, address
   octets 0..255 on their own family. Each source's checks are decided
   without and with the assumption. *)
let fix07_domains () =
  let check msg src ~plain ~wf =
    Alcotest.(check (list bool)) (msg ^ " (every packet)") plain (u7_results src);
    Alcotest.(check (list bool)) (msg ^ " (real packets)") wf
      (u7_results ~assume:Family.well_formed src)
  in
  (* the B5 repro: the admin's SSH only reaches with @dir=2 *)
  check "B5 repro"
    "admin = netsrc(10.0.1.5)\n\
     firewall = @proto=6 . @dport!=22 + admin . @proto=6 . @dport=22 . @dir!=0 . @dir!=1\n\
     check @proto=6 . @dport=22 . admin . firewall !== drop\n\
     check @proto=6 . @dport=22 . admin . firewall == drop\n"
    ~plain:[ true; false ] ~wf:[ false; true ];
  check "@dir has two values"
    "check @dir!=0 . @dir!=1 !== drop\n\
     check @dir=0 + @dir=1 == skip\n\
     check @dir!=0 == @dir=1\n"
    ~plain:[ true; false; false ] ~wf:[ false; true; true ];
  check "ports and @proto out of domain"
    "check @dport=70000 !== drop\n\
     check @sport=65536 !== drop\n\
     check @port=65536 !== drop\n\
     check @proto=256 !== drop\n\
     check @proto=6 . @dport=65535 !== drop\n"
    ~plain:[ true; true; true; true; true ] ~wf:[ false; false; false; false; true ];
  check "every @proto value named"
    (Printf.sprintf "check %s == skip\n"
       (String.concat " + " (List.init 256 (Printf.sprintf "@proto=%d"))))
    ~plain:[ false ] ~wf:[ true ];
  (* IPv4 octets without @nfproto: 0..255, or all absent (an IPv6 packet) *)
  check "address octets"
    "check @src0=300 !== drop\n\
     check @src0=256 . @src1=10 !== drop\n\
     check @src0=256 . @src1=256 !== drop\n\
     check @dst6_0=300 . @nfproto=6 !== drop\n\
     check @src0=10 . @src1=0 !== drop\n"
    ~plain:[ true; true; true; true; true ] ~wf:[ false; false; true; false; true ];
  (* the witness of a passing !== check is a real packet *)
  let out = Buffer.create 256 in
  let path = Filename.temp_file "fix07_" ".nkpl" in
  Out_channel.with_open_bin path (fun oc ->
      output_string oc "check @dir!=0 . @dport!=0 . @dport!=1 . @proto=6 !== drop\n");
  Fun.protect ~finally:(fun () -> Sys.remove path) (fun () ->
      match
        Interp.load_file ~assume:Family.well_formed (Buffer.add_string out) path
      with
      | Ok (_, [ Interp.Success _ ]) -> ()
      | _ -> Alcotest.fail "expected the check to pass");
  let s = Buffer.contents out in
  let has sub =
    let n = String.length sub and m = String.length s in
    let rec go i = i + n <= m && (String.sub s i n = sub || go (i + 1)) in
    go 0
  in
  Alcotest.(check bool) ("witness @dir=1: " ^ s) true (has "@dir=1");
  Alcotest.(check bool) "witness @dport=2" true (has "@dport=2")

(* FIX-08 (nktables B6): a predicate bound to a named set of one family is
   false on packets of the other. Without [implied] it is free there. *)
let fix08_implied () =
  let implied text =
    let v n = Some (Field.get_or_assign_fid "@nfproto", Value.of_int n) in
    match String.split_on_char ' ' text with "ip" :: _ -> v 4 | "ip6" :: _ -> v 6 | _ -> None
  in
  let run ?implied src =
    let path = Filename.temp_file "fix08_" ".nkpl" in
    Out_channel.with_open_bin path (fun oc -> output_string oc src);
    Fun.protect ~finally:(fun () -> Sys.remove path) (fun () ->
        match Interp.load_file ~assume:Family.well_formed ?implied (fun _ -> ()) path with
        | Ok (_, r) -> List.map (function Interp.Success _ -> true | Interp.Fail _ -> false) r
        | Error (_, m) -> Alcotest.failf "unexpected error: %s" m)
  in
  let check msg src ~free ~impl =
    Alcotest.(check (list bool)) (msg ^ " (free)") free (run src);
    Alcotest.(check (list bool)) (msg ^ " (implied)") impl (run ~implied src)
  in
  let pre = "g = @g=1\nbind @g = ip saddr @s\nh = @h=1\nbind @h = ip6 saddr @t\nl = @l=1\nbind @l = limit rate 1/second\n" in
  check "IPv4 set on IPv6 packets"
    (pre ^ "check sometimes @nfproto=6 . g !== drop\n\
            check always @nfproto=6 . g == drop\n\
            check always @nfproto=6 . ~g == @nfproto=6\n\
            check sometimes @nfproto=4 . g !== drop\n\
            check always @nfproto=4 . g == drop\n")
    ~free:[ true; false; false; true; false ] ~impl:[ false; true; true; true; false ];
  check "without @nfproto, by addresses, and both families"
    (pre ^ "check always g . netsrc(2001:db8::/32) == drop\n\
            check always g . h == drop\n\
            check always ~g + ~h == skip\n\
            check always g + ~g == skip\n")
    ~free:[ false; false; false; true ] ~impl:[ true; true; true; true ];
  (* [sometimes ==] must not pass because a slice excludes a family: with g
     true, IPv6 packets still count, and see g false *)
  check "sometimes == covers both families"
    (pre ^ "check sometimes @dport=1 . g == @dport=1\n\
            check sometimes @dport=1 . g == @dport=1 . @nfproto=4\n")
    ~free:[ true; false ] ~impl:[ false; true ];
  check "other predicates stay free"
    (pre ^ "check sometimes @nfproto=6 . l !== drop\n")
    ~free:[ true ] ~impl:[ true ]

(* ---- FEATURE-09: log/counter annotations ---- *)
let f9_annotations () =
  let src =
    "log = @a=1 -- `log` stays an identifier\n\
     ssh = @proto=6 . @dport=22\n\
     fw = ssh . log(\"ssh in: \") + @proto=6 . counter(\"tcp_all\") . log ( \"x\" )\n\
     check fw == @proto=6\n\
     check fw . log == @proto=6 . @a=1\n\
     check (fw . log(\"y\"))* == (@proto=6)*\n\
     check forward fw == forward @proto=6\n"
  in
  Alcotest.(check (list bool)) "checks see the erased policy" [ true; true; true; true ] (u4_results src);
  (* the lowering: one field per annotation, set to 1 *)
  let fs =
    match u4_load "x = log(\"p\") . counter(\"c\") . log(\"p\")\n" with
    | Ok (env, _) -> (
        match Env.lookup_val_opt env "x" with
        | Some (Env.Expr e) -> Nk.get_field_vals e
        | _ -> Alcotest.fail "x not bound")
    | Error (_, m) -> Alcotest.fail m
  in
  Alcotest.(check (list string)) "fields"
    [ "@counter(\"c\")"; "@log(\"p\")" ]
    (List.sort compare (List.map (fun (f, _) -> Field.get_or_fail_fid f) (Field.M.bindings fs)));
  List.iter
    (fun (f, _) ->
      Alcotest.(check bool) "of_field" true
        (List.mem (Nkannot.of_field f) [ Some (Nkannot.Log "p"); Some (Nkannot.Counter "c") ]))
    (Field.M.bindings fs);
  let open Decl in
  let f = u4_fails in
  f "under &" "x = (@a=1 . log(\"x\")) & @a=1\n" Annotation "log(\"x\") is under &";
  f "under -" "y = @a=1 . counter(\"c\")\nx = @a=1 - y\n" Annotation "counter(\"c\") is under -";
  f "under ^" "x = @a=1 ^ (@a=1 . log(\"x\"))\n" Annotation "is under ^";
  f "under ~" "x = ~(@a=1 . log(\"x\"))\n" Annotation "is under ~";
  f "empty prefix" "x = log(\"\")\n" Annotation "line 1: log(\"\")";
  f "long prefix" (Printf.sprintf "x = log(\"%s\")\n" (String.make 128 'a')) Annotation "1 to 127";
  f "bad counter name" "x = counter(\"a-b\")\n" Annotation "counter(\"a-b\")";
  f "counter name with a digit first" "x = counter(\"1a\")\n" Annotation "not starting with a digit";
  f "quote in a prefix" "x = log(\"a\\\"b\")\n" Syntax "unterminated string";
  f "unknown annotation" "x = quota(\"10\")\n" Syntax "Parse error"


(* ---- FEATURE-11: exists / forall (cylindrification on packet sets) ----
   Checked by brute force over fields a, b: the predicates mention values
   0..2 only, so 0..3 (3 = "every other value") covers every case. *)
let f11_dom = [ 0; 1; 2; 3 ]

let f11_rand_pred =
  let st = Random.State.make [| 1111 |] in
  let rec go d =
    let leaf () =
      Nk.filter (Random.State.bool st) (if Random.State.bool st then fa else fb)
        (Value.of_int (Random.State.int st 3)) in
    if d = 0 then leaf ()
    else match Random.State.int st 6 with
      | 0 -> leaf ()
      | 1 -> Nk.union_pair (go (d - 1)) (go (d - 1))
      | 2 -> Nk.seq_pair (go (d - 1)) (go (d - 1))
      | 3 -> Nk.neg (go (d - 1))
      | 4 -> Nk.intersect_pair (go (d - 1)) (go (d - 1))
      | _ -> Nk.star (go (d - 1))
  in
  (* Nk.neg is undefined on diff/xor, so those only appear at the top *)
  fun () -> match Random.State.int st 4 with
    | 0 -> Nk.diff (go 3) (go 3)
    | 1 -> Nk.xor (go 3) (go 3)
    | _ -> go 4

let f11_pk a b = Field.M.(empty |> add fa (Value.of_int a) |> add fb (Value.of_int b))
let f11_mem pk sp = Sp.le (Sp.of_pk pk) sp
let f11_sp e = match Quant.sp_of_pred e with Some s -> s | None -> Alcotest.fail "not a predicate"

(* every packet over the small domain: [expected a b] vs membership in [got] *)
let f11_agree msg got expected =
  List.iter (fun a -> List.iter (fun b ->
      if f11_mem (f11_pk a b) got <> expected a b then
        Alcotest.failf "%s: packet a=%d b=%d" msg a b) f11_dom) f11_dom

let f11_brute () =
  for i = 1 to 300 do
    let e = f11_rand_pred () in
    let sp = f11_sp e in
    let inp a b = f11_mem (f11_pk a b) sp in
    let msg q = Printf.sprintf "%s #%d %s" q i (Nk.to_string e) in
    f11_agree (msg "exists a") (Sp.exists fa sp) (fun _ b -> List.exists (fun v -> inp v b) f11_dom);
    f11_agree (msg "forall a") (Sp.forall fa sp) (fun _ b -> List.for_all (fun v -> inp v b) f11_dom);
    f11_agree (msg "exists b") (Sp.exists fb sp) (fun a _ -> List.exists (fun v -> inp a v) f11_dom);
    f11_agree (msg "forall b") (Sp.forall fb sp) (fun a _ -> List.for_all (fun v -> inp a v) f11_dom);
    (* through the Nk-level entry point the interpreter uses *)
    f11_agree (msg "Quant.exists a") (f11_sp (Quant.exists fa e)) (fun _ b -> List.exists (fun v -> inp v b) f11_dom);
    f11_agree (msg "Quant.forall b") (f11_sp (Quant.forall fb e)) (fun a _ -> List.for_all (fun v -> inp a v) f11_dom)
  done

let f11_duality () =
  for i = 1 to 300 do
    let sp = f11_sp (f11_rand_pred ()) in
    List.iter (fun f ->
        if not (Sp.eq (Sp.forall f sp) (Sp.neg (Sp.exists f (Sp.neg sp)))) then
          Alcotest.failf "forall = ~exists~ fails at #%d" i;
        if not (Sp.eq (Sp.exists f sp) (Sp.neg (Sp.forall f (Sp.neg sp)))) then
          Alcotest.failf "exists = ~forall~ fails at #%d" i) [ fa; fb ]
  done;
  Alcotest.(check (list bool)) "duality in nkpl" [ true; true ]
    (u4_results
       "p = @a=1 . @b!=2 + @a=0\n\
        check forall @a p ≡ ~(exists @a (~p))\n\
        check exists @b p ≡ ~(forall @b (~p))\n")

let f11_nested () =
  for i = 1 to 200 do
    let sp = f11_sp (f11_rand_pred ()) in
    let inp a b = f11_mem (f11_pk a b) sp in
    if not (Sp.eq (Sp.exists fa (Sp.exists fb sp)) (Sp.exists fb (Sp.exists fa sp))) then
      Alcotest.failf "exists commutes #%d" i;
    if not (Sp.eq (Sp.forall fa (Sp.forall fb sp)) (Sp.forall fb (Sp.forall fa sp))) then
      Alcotest.failf "forall commutes #%d" i;
    f11_agree (Printf.sprintf "forall a exists b #%d" i) (Sp.forall fa (Sp.exists fb sp))
      (fun _ _ -> List.for_all (fun a -> List.exists (fun b -> inp a b) f11_dom) f11_dom);
    f11_agree (Printf.sprintf "exists b forall a #%d" i) (Sp.exists fb (Sp.forall fa sp))
      (fun _ _ -> List.exists (fun b -> List.for_all (fun a -> inp a b) f11_dom) f11_dom)
  done;
  Alcotest.(check (list bool)) "nested in nkpl" [ true; true; true ]
    (u4_results
       "p = @x=1 . @y=2 + @x=2 . @y=3 + @z=7\n\
        check exists @x (exists @y p) ≡ skip\n\
        check forall @x (exists @y p) ≡ @z=7\n\
        check exists @y (forall @x p) ≡ @z=7\n")

let f11_modifications () =
  Alcotest.(check (list bool)) "around and inside forward"
    [ true; true; true; true; true ]
    (u4_results
       "check exists @x (forward (@y=1 . @x<-2)) ≡ @y=1\n\
        check (exists @x (@x=1)) . @x<-5 ≡ @x<-5\n\
        check exists @x (@x=1 . @x<-1 . @y=5) ≡ @y=5\n\
        check forall @x (@x=1 . @x<-1 + @x!=1) ≡ skip\n\
        check exists @pt (exists @dst (forward (@sw=0 . ((@sw=0 . @sw<-1 + @sw=1 . @sw<-2) . dup)*))) ≡ @sw=0 + @sw=1 + @sw=2\n");
  u4_fails "a modification is not a predicate" "check exists @x (@x<-1) ≡ skip\n"
    Decl.Quantifier "exists @x: the body is not a predicate";
  u4_fails "dup is not a predicate" "check forall @x (@x=1 . dup) ≡ skip\n"
    Decl.Quantifier "forall @x: the body is not a predicate"

(* The old evaluator failed with "TODO FORALL" (any body but skip/drop) and
   "TODO EXISTS" (always). KATch's forall maps ⊥ to ⊤; the paper (and this
   implementation) map it to ⊥. *)
let f11_no_todo () =
  Alcotest.(check (list bool)) "no TODO failures"
    [ true; true; true; true; true; true; true ]
    (u4_results
       "check exists @x (@x=3) ≡ skip\n\
        check forall @x (@x=3) ≡ drop\n\
        check forall @x drop ≡ drop\n\
        check exists @x skip ≡ skip\n\
        check (forall @x (@y=1)) ≡ @y=1\n\
        check exists @x (@x=3 . @y=1 + @x=4 . @y=2) ≡ @y=1 + @y=2\n\
        check forall @x (@x=3 + @x!=3) ≡ skip\n")

let () =
  Alcotest.run "Stub"
  [
    ( "stub",
      [
        Alcotest.test_case "stub" `Quick stub_test;
      ]
    );
    ( "nka_forward_regressions",
      [
        Alcotest.test_case "diamond_union" `Quick forward_regression_diamond_union;
        Alcotest.test_case "distribute_over_union" `Quick forward_regression_distribute_over_union;
        Alcotest.test_case "forward_over_matches_forward_init" `Quick forward_over_regression_matches_forward_init;
      ]
    );
    ( "nka_backward_regressions",
      [
        Alcotest.test_case "dup" `Quick backward_regression_dup;
        Alcotest.test_case "dup_then_filter" `Quick backward_regression_dup_then_filter;
        Alcotest.test_case "union_unconditional_branch" `Quick backward_regression_union_unconditional_branch;
      ]
    );
    ( "nka_simulate_tests",
      [
        Alcotest.test_case "two_states" `Quick simulate_regression_two_states;
        Alcotest.test_case "merged_state_gives_one_trace" `Quick simulate_regression_merged_state_gives_one_trace;
        Alcotest.test_case "diversify_enumerates_merged_branches" `Quick simulate_regression_diversify_enumerates_merged_branches;
        Alcotest.test_case "max_rounds_bounds_self_loop_unrolling" `Quick simulate_regression_max_rounds_bounds_self_loop_unrolling;
        Alcotest.test_case "diverse_origins_survive_shared_mod" `Quick simulate_regression_diverse_origins_survive_shared_mod;
        Alcotest.test_case "untested_diversify_field_stays_free" `Quick simulate_regression_untested_diversify_field_stays_free;
        Alcotest.test_case "explicit_domain_recovers_default_values" `Quick simulate_regression_explicit_domain_recovers_default_values;
        Alcotest.test_case "exhaustive_domain_recovers_default_values" `Quick simulate_regression_exhaustive_domain_recovers_default_values;
      ]
    );
    ( "nkexp_compare",
      [
        Alcotest.test_case "diff_xor" `Quick nkexp_compare_diff_xor;
      ]
    );
    ( "nkpl_parser_rangesum",
      [
        Alcotest.test_case "union" `Quick rangesum_is_union;
        Alcotest.test_case "empty_range_errors" `Quick rangesum_empty_range_errors;
      ]
    );
    ( "nkpl_parser_net",
      [
        Alcotest.test_case "rangesum_equals_enumeration" `Quick rangesum_equals_enumeration;
        Alcotest.test_case "net_prefix_equals_enumeration" `Quick net_prefix_equals_enumeration;
        Alcotest.test_case "net_range_equals_enumeration" `Quick net_range_equals_enumeration;
        Alcotest.test_case "cidr_blocks_minimal" `Quick cidr_blocks_minimal;
        Alcotest.test_case "errors" `Quick net_errors;
        Alcotest.test_case "for_loops_parse" `Quick for_loops_parse;
      ]
    );
    ( "fix04_linear_union",
      [
        Alcotest.test_case "nk_union_matches_fold" `Quick fix04_nk_union_matches_fold;
        Alcotest.test_case "nk_seq_matches_fold" `Quick fix04_nk_seq_matches_fold;
        Alcotest.test_case "spp_union_matches_fold" `Quick fix04_spp_union_matches_fold;
        Alcotest.test_case "sp_union_matches_fold" `Quick fix04_sp_union_matches_fold;
        Alcotest.test_case "wide_range_scales" `Quick fix04_wide_range_scales;
        Alcotest.test_case "nkexp_union_right_matches_fold" `Quick fix04_nkexp_union_right_matches_fold;
        Alcotest.test_case "parser_sum_matches_fold" `Quick fix04_parser_sum_matches_fold;
        Alcotest.test_case "parser_sum_scales" `Quick fix04_parser_sum_scales;
      ]
    );
    ( "update04_macros",
      [
        Alcotest.test_case "iface_lowering" `Quick u4_iface_lowering;
        Alcotest.test_case "iface_errors" `Quick u4_iface_errors;
        Alcotest.test_case "opaque_and_modes" `Quick u4_opaque;
        Alcotest.test_case "opaque_errors" `Quick u4_opaque_errors;
        Alcotest.test_case "ip6_literals" `Quick u4_addresses;
        Alcotest.test_case "line_ends" `Quick u4_line_ends;
      ]
    );
    ( "fix05_lexer_errors",
      [
        Alcotest.test_case "load_file_errors" `Quick fix05_load_errors;
        Alcotest.test_case "lexer_raises" `Quick fix05_lexer_raises;
        Alcotest.test_case "cidr_identifier" `Quick fix05_cidr_identifier;
      ]
    );
    ( "update07_one_family",
      [
        Alcotest.test_case "well_formed" `Quick u7_well_formed;
        Alcotest.test_case "well_formed_more" `Quick u7_well_formed_more;
        Alcotest.test_case "fix07_domains" `Quick fix07_domains;
        Alcotest.test_case "fix08_implied" `Quick fix08_implied;
      ]
    );
    ( "feature09_annotations",
      [
        Alcotest.test_case "log_and_counter" `Quick f9_annotations;
      ]
    );
    ( "feature11_quantifiers",
      [
        Alcotest.test_case "brute_force" `Quick f11_brute;
        Alcotest.test_case "duality" `Quick f11_duality;
        Alcotest.test_case "nested" `Quick f11_nested;
        Alcotest.test_case "modifications" `Quick f11_modifications;
        Alcotest.test_case "no_todo_failures" `Quick f11_no_todo;
      ]
    );
  ]
