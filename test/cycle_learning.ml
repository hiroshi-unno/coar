(* The cycle learners on examples over a UNIVERSALLY QUANTIFIED SORT.

   A well-foundedness, non-well-foundedness or parity predicate is refuted by a
   CYCLE in the sample: a set of positive atoms whose argument tuples close a
   loop cannot all hold, so the learner emits the clause saying so.  The three
   learners bottom out in this tree's two loop detectors, and each is fed the
   positive atoms the labeling has decided.

   Why a test and not a benchmark.  The argument tuples of such an atom are
   ordinary terms until the problem quantifies over a SORT, and then each
   parameter of an example is instantiated at a constant of that sort variable
   -- a variable, not a literal -- so the detectors' maps are keyed on terms
   the original corpus rarely put there, reaching the WF learner alone.
   The reader now has explicit WF, NWF, Parity and FN declarations. That syntax
   does not replace this API property: directly supplying the samples lets the
   test compare the learned clauses and witnesses for the same graph over
   quantified-sort terms and integer controls, independently of which samples
   an end-to-end solve happens to produce.

   Each case is paired with a control over integers, so that a failure over the
   quantified sort is attributable to the sort and not to the detector.
     dune build test/cycle_learning.exe && ./_build/default/test/cycle_learning.exe *)
open Core
open Common.Combinator
open Ast
open Ast.LogicOld
module LoopDetector = Labeling.LoopDetector
module NWFLoopDetector = Labeling.NWFLoopDetector
module FnConflict = Labeling.FnConflict

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    print_endline ("VIOLATION " ^ name))

let quiet = lazy ()
let print _ = ignore (Lazy.force quiet)
let int = T_int.SInt
let i n = T_int.mk_int (Z.of_int n)

(* A sort variable, and the constants a parametric example's parameters are
   instantiated at.  The naming scheme is the producer's own, so that what the
   detector sees here is what it sees on the solving path. *)
let svar = Sort.mk_fresh_svar ()
let d k = T_dt.mk_dummy_for (Ident.Tvar ("$" ^ Int.to_string k)) svar

(* --- the WF / DWF learner, through LoopDetector ------------------------- *)

(* [sample] is what the labeling hands the learner: decided positive atoms as
   (predicate, argument tuple) pairs.  A WF predicate's tuple is a state and its
   successor, so its length is even and the halves are the two nodes. *)
let wf_sample pvar sorts tuples =
  Set.Poly.of_list (List.map tuples ~f:(fun ts -> ((Ident.Pvar pvar, sorts), ts)))

let wf_learn pvar sorts tuples =
  let sample = wf_sample pvar sorts tuples in
  let open IntDigraph in
  let graph, rev = LoopDetector.gen_graph sample in
  LoopDetector.detect ~print (Ident.Pvar pvar) sorts
    (graph, Components.scc_list graph, rev)
    Set.Poly.empty

let () =
  (* the swap 2-cycle: WF(a,b) and WF(b,a) cannot both hold *)
  let sorts = [ svar; svar ] in
  let learned = wf_learn "WF_p" sorts [ [ d 1; d 2 ]; [ d 2; d 1 ] ] in
  check "WF over a quantified sort: the 2-cycle is learned"
    (Set.length learned = 1);
  check "WF over a quantified sort: the learned clause is all-negative"
    (Set.for_all learned ~f:(fun c ->
         Set.is_empty c.ExClause.positive
         && Set.length c.ExClause.negative = 2));
  (* the control: the same shape over integers *)
  let learned_int = wf_learn "WF_q" [ int; int ] [ [ i 0; i 1 ]; [ i 1; i 0 ] ] in
  check "WF over integers: the same 2-cycle is learned (control)"
    (Set.length learned_int = 1);
  (* one edge is not a cycle *)
  let none = wf_learn "WF_r" sorts [ [ d 1; d 2 ] ] in
  check "WF: a single edge learns nothing" (Set.is_empty none);
  (* a longer cycle over the quantified sort *)
  let three =
    wf_learn "WF_s" sorts [ [ d 1; d 2 ]; [ d 2; d 3 ]; [ d 3; d 1 ] ]
  in
  check "WF over a quantified sort: a 3-cycle is learned" (Set.length three = 1);
  (* a state that MIXES a quantified-sort element with an integer, which is the
     shape the corpus actually has -- a trait value carried beside an index *)
  let mixed =
    wf_learn "WF_t" [ svar; int; svar; int ]
      [ [ d 1; i 0; d 2; i 1 ]; [ d 2; i 1; d 1; i 0 ] ]
  in
  check "WF over a mixed quantified/integer state: the 2-cycle is learned"
    (Set.length mixed = 1)

(* A self-loop is caught before the graph is built, by a test on the tuple
   itself, so it is checked where it lives. *)
let () =
  check "self-loop over a quantified sort is recognised"
    (ExClause.has_self_loop [ d 1; d 1 ]);
  check "self-loop over integers is recognised (control)"
    (ExClause.has_self_loop [ i 7; i 7 ]);
  check "a non-loop over a quantified sort is not a self-loop"
    (not (ExClause.has_self_loop [ d 1; d 2 ]));
  check "a mixed state equal in both halves is a self-loop"
    (ExClause.has_self_loop [ d 1; i 3; d 1; i 3 ]);
  check "a mixed state differing in its integer half is not"
    (not (ExClause.has_self_loop [ d 1; i 3; d 1; i 4 ]))

(* --- the NWF and Parity learners, through NWFLoopDetector ---------------- *)

(* An NWF or parity predicate is a FAMILY: one tag per predicate of the mutual
   recursion, and one predicate per ordered pair of tags.  [m] is what the
   learner is given -- per tag pair, the family record and the three argument
   groups (shared, left, right).  Neither kind has input syntax, so this record
   is the only way to reach either learner. *)
let tag s = Ident.Tvar s

let mk_nwf ~name ~sigma ~acc =
  {
    Kind.name = tag name;
    sorts_shared = [];
    sorts_map = Hashtbl.Poly.create ();
    max_pri = List.fold (Map.Poly.data sigma) ~init:0 ~f:max;
    sigma;
    trunc = Fn.id;
    acc_set = acc;
    priority_switch = None;
  }

let pair_map nwf sort tags =
  Map.Poly.of_alist_exn
  @@ List.concat_map tags ~f:(fun l ->
         List.map tags ~f:(fun r -> ((l, r), (nwf, [], [ sort ], [ sort ]))))

let nwf_sample tags_and_tuples =
  Set.Poly.of_list
  @@ List.map tags_and_tuples ~f:(fun (l, r, ts) ->
         ((Ident.Pvar "unused", []), (l, r), ts))

let nwf_learn m sample =
  let open IntDigraph in
  let graph, rev = NWFLoopDetector.gen_graph m sample in
  ( NWFLoopDetector.detect_nwf ~print (tag "fam") m
      (graph, Components.scc_list graph, rev)
      Set.Poly.empty,
    NWFLoopDetector.detect_parity ~print m
      (graph, Components.scc_list graph, rev)
      Set.Poly.empty )

let () =
  let a = tag "a" and b = tag "b" in
  let sigma = Map.Poly.of_alist_exn [ (a, 1); (b, 2) ] in
  (* NWF: no accepting priorities, so every cycle is a violation *)
  let nwf = mk_nwf ~name:"fam" ~sigma ~acc:Set.Poly.empty in
  let m = pair_map nwf svar [ a; b ] in
  let sample =
    nwf_sample [ (a, b, [ d 1; d 2 ]); (b, a, [ d 2; d 1 ]) ]
  in
  let learned_nwf, learned_par = nwf_learn m sample in
  check "NWF over a quantified sort: the two-tag cycle is learned"
    (Set.length learned_nwf = 1);
  check "NWF: the learned clause is all-negative"
    (Set.for_all learned_nwf ~f:(fun c ->
         Set.is_empty c.ExClause.positive
         && Set.length c.ExClause.negative = 2));
  (* Parity on the SAME cycle: its least priority is 1, which is not accepting,
     so the cycle is a violation here too *)
  check "Parity over a quantified sort: a cycle whose least priority is not \
         accepting is learned"
    (Set.length learned_par = 1);
  (* the control over integers *)
  let m_int = pair_map nwf int [ a; b ] in
  let sample_int = nwf_sample [ (a, b, [ i 0; i 1 ]); (b, a, [ i 1; i 0 ]) ] in
  let learned_int, _ = nwf_learn m_int sample_int in
  check "NWF over integers: the same cycle is learned (control)"
    (Set.length learned_int = 1);
  (* a single edge closes no cycle *)
  let one = nwf_sample [ (a, b, [ d 1; d 2 ]) ] in
  let learned_one, learned_par_one = nwf_learn m one in
  check "NWF: a single edge learns nothing" (Set.is_empty learned_one);
  check "Parity: a single edge learns nothing" (Set.is_empty learned_par_one)

let () =
  (* Parity's own condition, which is what distinguishes it from NWF: a cycle
     whose LEAST priority is accepting is allowed and must learn nothing, on
     the very sample NWF rejects.  Without this case the parity learner is
     indistinguishable from the NWF one. *)
  let a = tag "a" and b = tag "b" in
  let sigma = Map.Poly.of_alist_exn [ (a, 1); (b, 2) ] in
  let nwf = mk_nwf ~name:"fam" ~sigma ~acc:(Set.Poly.singleton 1) in
  let m = pair_map nwf svar [ a; b ] in
  let sample = nwf_sample [ (a, b, [ d 1; d 2 ]); (b, a, [ d 2; d 1 ]) ] in
  let learned_nwf, learned_par = nwf_learn m sample in
  check "Parity over a quantified sort: an accepting cycle learns nothing"
    (Set.is_empty learned_par);
  check "NWF on that same accepting cycle still learns it, which is what says \
         the two learners differ"
    (Set.length learned_nwf = 1)

(* The self-loop shortcut the labeler tries before building the graph: one
   atom over a diagonal tag pair (t, t) whose two nodes are equal.  Under NWF
   every such loop is a violation; under parity only one at a rejecting
   priority is, since the loop visits that one priority forever. *)
let () =
  let a = tag "a" and b = tag "b" in
  let sigma = Map.Poly.of_alist_exn [ (a, 1); (b, 2) ] in
  let loop = nwf_sample [ (a, a, [ d 1; d 1 ]) ] in
  let not_loop = nwf_sample [ (a, a, [ d 1; d 2 ]) ] in
  let is_unit_neg = function
    | Some c ->
        Set.is_empty c.ExClause.positive && Set.length c.ExClause.negative = 1
    | None -> false
  in
  let rejecting = pair_map (mk_nwf ~name:"fam" ~sigma ~acc:Set.Poly.empty) svar [ a; b ] in
  check "Parity: a self-loop at a rejecting priority learns its unit lemma"
    (is_unit_neg (NWFLoopDetector.parity_self_loop rejecting loop));
  let accepting =
    pair_map (mk_nwf ~name:"fam" ~sigma ~acc:(Set.Poly.singleton 1)) svar [ a; b ]
  in
  check "Parity: a self-loop at an accepting priority learns nothing"
    (Option.is_none (NWFLoopDetector.parity_self_loop accepting loop));
  (* priority 2 is accepting, but the loop stays at tag a, priority 1 *)
  let other_acc =
    pair_map (mk_nwf ~name:"fam" ~sigma ~acc:(Set.Poly.singleton 2)) svar [ a; b ]
  in
  check "Parity: a self-loop is judged by its own tag's priority"
    (is_unit_neg (NWFLoopDetector.parity_self_loop other_acc loop));
  check "Parity: a diagonal edge between different nodes is no self-loop"
    (Option.is_none (NWFLoopDetector.parity_self_loop rejecting not_loop));
  (* NWF with the placeholder record the labeler passes, whose priority
     function is empty: the NWF search must not read it *)
  let placeholder = pair_map Kind.dummy_nwf svar [ a; b ] in
  check "NWF: a self-loop learns its unit lemma, with a placeholder family record"
    (is_unit_neg (NWFLoopDetector.nwf_self_loop placeholder loop));
  check "NWF: a self-loop is a violation even where parity would accept it"
    (is_unit_neg (NWFLoopDetector.nwf_self_loop accepting loop));
  check "NWF: a diagonal edge between different nodes is no self-loop"
    (Option.is_none (NWFLoopDetector.nwf_self_loop placeholder not_loop))

(* --- the witness checker's re-check of a learned NWF / Parity lemma ------- *)

(* A refutation may rest on one of these lemmas, and the checker that
   re-verifies an [unsat] answer has to re-establish the lemma's side condition
   from the problem's own kind map rather than trust the learner.  The family
   here is registered the way the fixpoint reduction registers it: every tag
   carries its argument sorts, and the kind map holds one entry per tag pair. *)
let family_pcsp ~kind nwf =
  let kind_map =
    match kind with
    | `NWF -> Kind.kind_map_of_nwf nwf
    | `Parity -> Kind.kind_map_of_parity nwf
  in
  PCSP.Problem.of_clauses
    ~params:(PCSP.Params.make ~kind_map Map.Poly.empty)
    Set.Poly.empty

let recheck pcsp lemma = PCSat.WitnessChecker.check_lemma pcsp lemma
let passed = function PCSat.WitnessChecker.Passed -> true | _ -> false
let failed = function PCSat.WitnessChecker.Failed _ -> true | _ -> false

let drop_one_atom (c : ExClause.t) =
  { c with negative = Set.Poly.of_list (List.tl_exn (Set.to_list c.negative)) }

let () =
  let a = tag "a" and b = tag "b" in
  let sigma = Map.Poly.of_alist_exn [ (a, 1); (b, 2) ] in
  let fam ~acc =
    let nwf = mk_nwf ~name:"fam" ~sigma ~acc in
    Hashtbl.Poly.set nwf.sorts_map ~key:a ~data:[ Logic.ExtTerm.of_old_sort svar ];
    Hashtbl.Poly.set nwf.sorts_map ~key:b ~data:[ Logic.ExtTerm.of_old_sort svar ];
    nwf
  in
  let nwf = fam ~acc:Set.Poly.empty in
  let m = pair_map nwf svar [ a; b ] in
  let sample = nwf_sample [ (a, b, [ d 1; d 2 ]); (b, a, [ d 2; d 1 ]) ] in
  let learned_nwf, learned_par = nwf_learn m sample in
  let pcsp_nwf = family_pcsp ~kind:`NWF nwf in
  let pcsp_par = family_pcsp ~kind:`Parity nwf in
  check "recheck: a learned NWF lemma passes"
    (Set.for_all learned_nwf ~f:(recheck pcsp_nwf >> passed)
    && not (Set.is_empty learned_nwf));
  check "recheck: an NWF lemma with an atom removed is not a cycle and fails"
    (Set.for_all learned_nwf ~f:(drop_one_atom >> recheck pcsp_nwf >> failed));
  check "recheck: a learned Parity lemma passes"
    (Set.for_all learned_par ~f:(recheck pcsp_par >> passed)
    && not (Set.is_empty learned_par));
  check "recheck: a Parity lemma with an atom removed fails"
    (Set.for_all learned_par ~f:(drop_one_atom >> recheck pcsp_par >> failed));
  (* the same Parity lemma against a family whose least priority on that cycle,
     1, is ACCEPTING: the atoms still close a loop, but a loop the parity
     condition allows, so the lemma does not follow *)
  let pcsp_acc = family_pcsp ~kind:`Parity (fam ~acc:(Set.Poly.singleton 1)) in
  check "recheck: a Parity lemma whose cycle is accepting fails"
    (Set.for_all learned_par ~f:(recheck pcsp_acc >> failed));
  (* priority 2 alone is accepting: the least priority of the cycle is still 1,
     so the lemma holds -- a check reading the maximum, or any one tag, would
     get this or the previous case wrong *)
  let pcsp_acc2 = family_pcsp ~kind:`Parity (fam ~acc:(Set.Poly.singleton 2)) in
  check "recheck: a Parity lemma whose least priority is rejecting passes"
    (Set.for_all learned_par ~f:(recheck pcsp_acc2 >> passed));
  (* a self-loop, the unit lemma the labeler emits before building the graph:
     one atom over the pair (a, a) whose two nodes are equal *)
  let self_atom tagp =
    ExAtom.PApp
      ( ( Ident.tvar_to_pvar tagp, [ svar; svar ] ), [ d 1; d 1 ] )
  in
  let self_nwf = ExClause.mk_unit_neg (self_atom (Kind.nwf_tvar_of_nwf nwf.name a a)) in
  check "recheck: an NWF self-loop passes" (passed (recheck pcsp_nwf self_nwf));
  let par_self = ExClause.mk_unit_neg (self_atom (Kind.parity_tvar_of_nwf nwf a a)) in
  check "recheck: a Parity self-loop at a rejecting priority passes"
    (passed (recheck pcsp_par par_self));
  check "recheck: a Parity self-loop at an accepting priority fails"
    (failed (recheck pcsp_acc par_self));
  let not_loop =
    ExClause.mk_unit_neg
      (ExAtom.PApp
         ( (Ident.tvar_to_pvar (Kind.nwf_tvar_of_nwf nwf.name a a), [ svar; svar ]),
           [ d 1; d 2 ] ))
  in
  check "recheck: one NWF edge between different nodes fails"
    (failed (recheck pcsp_nwf not_loop))

(* --- the FN learner, through FnConflict --------------------------------- *)

(* A functional predicate's last argument is the value the witness chose, and
   the others are what it may depend on.  Two decided positives that agree on
   the dependencies and disagree on the value cannot both hold. *)
let fn_sample pvar sorts tuples =
  Set.Poly.of_list (List.map tuples ~f:(fun ts -> ((Ident.Pvar pvar, sorts), ts)))

let () =
  let sorts = [ svar; svar ] in
  (* the same argument, two different witnesses, both over the quantified sort *)
  let learned =
    FnConflict.learn (fn_sample "FN_p" sorts [ [ d 1; d 2 ]; [ d 1; d 3 ] ])
      Set.Poly.empty
      [ (Ident.Pvar "FN_p", sorts, List.length (sorts) - 1) ]
  in
  check "FN over a quantified sort: two witnesses for one argument are refuted"
    (Set.length learned = 1);
  check "FN: the learned clause is all-negative and binary"
    (Set.for_all learned ~f:(fun c ->
         Set.is_empty c.ExClause.positive
         && Set.length c.ExClause.negative = 2));
  (* the control over integers *)
  let learned_int =
    FnConflict.learn
      (fn_sample "FN_q" [ int; int ] [ [ i 0; i 1 ]; [ i 0; i 2 ] ])
      Set.Poly.empty
      [ (Ident.Pvar "FN_q", [ int; int ], List.length ([ int; int ]) - 1) ]
  in
  check "FN over integers: the same conflict is refuted (control)"
    (Set.length learned_int = 1);
  (* one witness per argument is consistent, however many arguments there are *)
  let none =
    FnConflict.learn
      (fn_sample "FN_r" sorts [ [ d 1; d 2 ]; [ d 3; d 2 ] ])
      Set.Poly.empty
      [ (Ident.Pvar "FN_r", sorts, List.length (sorts) - 1) ]
  in
  check "FN: different arguments with the same witness are consistent"
    (Set.is_empty none);
  (* the SAME atom twice is one atom and no conflict -- which is what says the
     grouping compares witnesses rather than counting occurrences *)
  let dup =
    FnConflict.learn
      (fn_sample "FN_s" sorts [ [ d 1; d 2 ]; [ d 1; d 2 ] ])
      Set.Poly.empty
      [ (Ident.Pvar "FN_s", sorts, List.length (sorts) - 1) ]
  in
  check "FN: one argument with one witness, stated twice, is no conflict"
    (Set.is_empty dup);
  (* a predicate with no decided positive contributes nothing *)
  let empty =
    FnConflict.learn Set.Poly.empty Set.Poly.empty
      [ (Ident.Pvar "FN_t", sorts, List.length (sorts) - 1) ]
  in
  check "FN: a predicate with no sample learns nothing" (Set.is_empty empty);
  (* three witnesses for one argument: every pair conflicts *)
  let three =
    FnConflict.learn
      (fn_sample "FN_u" sorts [ [ d 1; d 2 ]; [ d 1; d 3 ]; [ d 1; d 4 ] ])
      Set.Poly.empty
      [ (Ident.Pvar "FN_u", sorts, List.length (sorts) - 1) ]
  in
  check "FN: three witnesses for one argument give all three pairs"
    (Set.length three = 3);
  (* Uniq at a middle position: tuples agreeing everywhere but position 1 and
     differing there conflict, and the learned atoms put the values back at 1 *)
  let sorts3 = [ svar; svar; svar ] in
  let mid =
    FnConflict.learn
      (fn_sample "U_m" sorts3 [ [ d 1; d 2; d 5 ]; [ d 1; d 3; d 5 ] ])
      Set.Poly.empty
      [ (Ident.Pvar "U_m", sorts3, 1) ]
  in
  check "Uniq at position 1: two values there for one rest conflict"
    (Set.length mid = 1);
  (* agreeing at the position and differing elsewhere is no conflict, which
     is what a learner keyed on the wrong position would get wrong *)
  let other =
    FnConflict.learn
      (fn_sample "U_o" sorts3 [ [ d 1; d 2; d 5 ]; [ d 1; d 2; d 6 ] ])
      Set.Poly.empty
      [ (Ident.Pvar "U_o", sorts3, 1) ]
  in
  check "Uniq at position 1: tuples agreeing there are no conflict"
    (Set.is_empty other)

let () =
  printf "cycle learning: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
