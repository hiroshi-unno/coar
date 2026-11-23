(* Does the transitivity test on a ranking decide what it should?

   A strategy check won with a transitive disjunctively well-founded ranking is
   a sound answer, and one won with a non-transitive ranking may not be: the
   reduced check can then be satisfied by choices that read the remembered copy
   of the state.  So the solver can be told to accept a win only when every
   substituted ranking is proved transitive, and that proof is this function.
   Its two failure directions cost different things: calling a transitive
   ranking non-transitive only loses an answer, while calling a non-transitive
   one transitive lets an unsound answer through.  The cases pin both, and the
   decisive one is the union of an upward and a downward measure, which is
   exactly the ranking a counterexample to the unguarded check uses.

   No benchmark states this: the rankings are what a run synthesises, not what
   an input contains.  The relations are built here, over a copy [a] and a
   state [b], both integers or both pairs of integers. *)

open Core
open Common.Ext
open Ast
open Ast.LogicOld

let vi n = Term.mk_var (Ident.Tvar n) T_int.SInt
let i n = T_int.mk_int (Z.of_int n)

(* the lambda over [params] whose body is [phi] *)
let ranking params phi =
  Logic.ExtTerm.mk_lambda
    (List.map params ~f:(fun n -> (Ident.Tvar n, Logic.IntTerm.SInt)))
    (Logic.ExtTerm.of_old_formula phi)

let fails = ref 0
let oks = ref 0

let expect name want t =
  let got = MuStrat.RankingCheck.transitive ~timeout_ms:5000 t in
  if Bool.(got = want) then (
    incr oks;
    printf "ok   %s: %b\n" name got)
  else (
    incr fails;
    printf "FAIL %s: got %b, want %b\n" name got want)

let () =
  let a = vi "a" and b = vi "b" in
  (* the initial strategy: the empty relation *)
  expect "false is transitive" true (ranking [ "a"; "b" ] (Formula.mk_false ()));
  (* one bounded decreasing piece *)
  expect "a > b /\\ a >= 0 is transitive" true
    (ranking [ "a"; "b" ] (Formula.and_of [ Formula.gt a b; Formula.geq a (i 0) ]));
  (* the counterexample's union: up below zero, down above it *)
  expect "(a > b /\\ a >= 0) \\/ (a < b /\\ a <= 0) is not transitive" false
    (ranking [ "a"; "b" ]
       (Formula.or_of
          [
            Formula.and_of [ Formula.gt a b; Formula.geq a (i 0) ];
            Formula.and_of [ Formula.lt a b; Formula.leq a (i 0) ];
          ]));
  (* two pieces that are nested: the union is the larger one, transitive *)
  expect "(a > b /\\ a >= 0) \\/ (a > b + 1 /\\ a >= 5) is transitive" true
    (ranking [ "a"; "b" ]
       (Formula.or_of
          [
            Formula.and_of [ Formula.gt a b; Formula.geq a (i 0) ];
            Formula.and_of
              [ Formula.gt a (T_int.mk_add b (i 1)); Formula.geq a (i 5) ];
          ]));
  (* a lexicographic ranking over pairs, written as a union: transitive *)
  let a1 = vi "a1" and a2 = vi "a2" and b1 = vi "b1" and b2 = vi "b2" in
  expect "lexicographic (a1, a2) > (b1, b2) as a union is transitive" true
    (ranking [ "a1"; "a2"; "b1"; "b2" ]
       (Formula.or_of
          [
            Formula.and_of [ Formula.gt a1 b1; Formula.geq a1 (i 0) ];
            Formula.and_of
              [ Formula.eq a1 b1; Formula.gt a2 b2; Formula.geq a2 (i 0) ];
          ]));
  (* two independent measures, one per coordinate: disjunctively
     well-founded (the termination-argument shape) but not transitive *)
  expect "(a1 > b1 /\\ a1 >= 0) \\/ (a2 > b2 /\\ a2 >= 0) is not transitive" false
    (ranking [ "a1"; "a2"; "b1"; "b2" ]
       (Formula.or_of
          [
            Formula.and_of [ Formula.gt a1 b1; Formula.geq a1 (i 0) ];
            Formula.and_of [ Formula.gt a2 b2; Formula.geq a2 (i 0) ];
          ]));
  (* not a relation over a copy and a state of one shape *)
  expect "an odd parameter list is refused" false
    (ranking [ "a"; "b"; "c" ] (Formula.mk_true ()));
  (* a single real-valued piece, as the refinement writes it: the copy's first
     coordinate is below the state's by at least 1 and at most 2 *)
  let vr n = Term.mk_var (Ident.Tvar n) T_real.SReal in
  let r q = T_real.mk_real (Q.of_int q) in
  let rranking params phi =
    Logic.ExtTerm.mk_lambda
      (List.map params ~f:(fun n -> (Ident.Tvar n, Logic.RealTerm.SReal)))
      (Logic.ExtTerm.of_old_formula phi)
  in
  expect "real: 2 - b1 + 1 <= 2 - a1 /\\ 0 <= 2 - a1 is transitive" true
    (rranking [ "a1"; "a2"; "b1"; "b2" ]
       (Formula.and_of
          [
            Formula.leq
              (T_real.mk_radd (T_real.mk_rsub (r 2) (vr "b1")) (r 1))
              (T_real.mk_rsub (r 2) (vr "a1"));
            Formula.leq (r 0) (T_real.mk_rsub (r 2) (vr "a1"));
          ]));
  (* The region filter of the chain-pair generalisation: a region the ranking
     must contain is kept only if it is not refuted to have a linear ranking.
     Dropping a well-founded region loses a hint; keeping one that is not
     well-founded makes the whole re-synthesis unsatisfiable, which is the
     failure the filter exists for.  The regions below are the shapes traced
     from real runs: a decrease with its floor dropped, a fixed target that
     contains a self-loop, and the same decrease with its floor kept. *)
  (* the nested test at depth 1 is the linear test: same verdict on every
     region case *)
  let depth1_agrees name s t phi want =
    let got =
      match
        MuStrat.RankingCheck.region_nested_ranking ~timeout_ms:5000 ~depth:1 s t
          phi
      with
      | `Ranking _ -> Some true
      | `Infeasible -> Some false
      | `Undecided -> None
    in
    if Stdlib.( = ) got want then (
      incr oks;
      printf "ok   depth-1 nested test agrees: %s\n" name)
    else (
      incr fails;
      printf "FAIL depth-1 nested test disagrees: %s\n" name)
  in
  let region name want phi =
    let s = [ (Ident.Tvar "a", T_int.SInt) ] and t = [ (Ident.Tvar "b", T_int.SInt) ] in
    let got = MuStrat.RankingCheck.region_has_linear_ranking ~timeout_ms:5000 s t phi in
    if Stdlib.( = ) got want then (
      incr oks;
      printf "ok   region %s\n" name)
    else (
      incr fails;
      printf "FAIL region %s\n" name);
    depth1_agrees name s t phi want
  in
  region "b = a - 1 over all integers has no linear ranking" (Some false)
    (Formula.eq b (T_int.mk_sub a (i 1)));
  region "(a, 1) for every a has no linear ranking (it holds (1, 1))" (Some false)
    (Formula.and_of [ Formula.eq b (i 1); Formula.geq b (i 0) ]);
  region "b = a - 1 /\\ a >= 0 has a linear ranking" (Some true)
    (Formula.and_of [ Formula.eq b (T_int.mk_sub a (i 1)); Formula.geq a (i 0) ]);
  region "b <= a - 4 /\\ a <= -2 has none (unbounded below)" (Some false)
    (Formula.and_of [ Formula.leq b (T_int.mk_sub a (i 4)); Formula.leq a (i (-2)) ]);
  region "a non-linear region gives no verdict" None
    (Formula.eq b (T_int.mk_mul a a));
  (* Regions over real states, and over mixed integer and real states.  A
     region over reals with no floor must be refuted as the integer one is:
     answering no verdict lets it reach the re-synthesis, which cannot fit it.
     A strict comparison between reals is weakened to a non-strict one, so
     [y < x] alone has no ranking (no decrease by a fixed amount), while a
     rational step is scaled to integer rows and keeps its ranking. *)
  let rregion name want s t phi =
    let got = MuStrat.RankingCheck.region_has_linear_ranking ~timeout_ms:5000 s t phi in
    if Stdlib.( = ) got want then (
      incr oks;
      printf "ok   region %s\n" name)
    else (
      incr fails;
      printf "FAIL region %s\n" name);
    depth1_agrees name s t phi want
  in
  let rx = (Ident.Tvar "x", T_real.SReal) and ry = (Ident.Tvar "y", T_real.SReal) in
  let x = vr "x" and y = vr "y" in
  rregion "real y = x + 3 (no floor) has no linear ranking" (Some false) [ rx ] [ ry ]
    (Formula.eq y (T_real.mk_radd x (r 3)));
  rregion "real y <= x - 1 /\\ x >= 0 has a linear ranking" (Some true) [ rx ] [ ry ]
    (Formula.and_of [ Formula.leq y (T_real.mk_rsub x (r 1)); Formula.geq x (r 0) ]);
  rregion "real y < x /\\ x >= 0 has none (no fixed decrease)" (Some false) [ rx ] [ ry ]
    (Formula.and_of [ Formula.lt y x; Formula.geq x (r 0) ]);
  rregion "real 2y <= 2x - 1 /\\ x >= 0 has one (scaled rows)" (Some true) [ rx ] [ ry ]
    (Formula.and_of
       [
         Formula.leq (T_real.mk_rmul (r 2) y) (T_real.mk_rsub (T_real.mk_rmul (r 2) x) (r 1));
         Formula.geq x (r 0);
       ]);
  rregion "mixed b = a - 1 /\\ a >= 0 /\\ y = x + 3 has a linear ranking" (Some true)
    [ (Ident.Tvar "a", T_int.SInt); rx ] [ (Ident.Tvar "b", T_int.SInt); ry ]
    (Formula.and_of
       [ Formula.eq b (T_int.mk_sub a (i 1)); Formula.geq a (i 0); Formula.eq y (T_real.mk_radd x (r 3)) ]);
  rregion "mixed b = a /\\ y = x + 3 (warehouse shape) has none" (Some false)
    [ (Ident.Tvar "a", T_int.SInt); rx ] [ (Ident.Tvar "b", T_int.SInt); ry ]
    (Formula.and_of [ Formula.eq b a; Formula.eq y (T_real.mk_radd x (r 3)) ]);
  (* The passed-choice narrowing of a chain-pair region.  The clauses are the
     strategy check of [F a b =mu G a b \/ F (a + 2) (b + 1)] with
     [G a b =nu a > b /\ G (a + 2) (b + 1)], checked for the refuter: the
     prover's choice at [F] is two alternative clauses, and [G] is derivable
     only where [a > b].  A play [F(0,0) -> F(2,1) -> G(2,1)] asks the
     prover's ranking for the pair ((0,0), (2,1)); the region of that step,
     [a' = a + 2 /\ b' = b + 1], has no linear ranking (checked above in its
     shape), so the region filter drops it.  At [F(0,0)] the play passed over
     [G], whose losing condition is [a <= b]; the narrowed region must contain
     the pair, have a linear ranking, and admit [b - a].  The mutation that
     narrows with the taken choice's side -- where the passed-over [G] would
     win, [a > b] -- must be caught: it excludes the pair and has no
     ranking. *)
  let module P = MuStrat.PassedChoices in
  let pf = Ident.Pvar "U_F_" and pg = Ident.Pvar "U_G_" in
  let isorts n = List.init n ~f:(fun _ -> T_int.SInt) in
  let app pv ts = Atom.mk_pvar_app pv (isorts (List.length ts)) ts in
  let senv names =
    Map.Poly.of_alist_exn (List.map names ~f:(fun n -> (Ident.Tvar n, T_int.SInt)))
  in
  let x = vi "x" and y = vi "y" and c = vi "c" and d = vi "d" in
  let clauses : P.clause list =
    [
      (* U_F(x, y) <= U_G(x, y, x, y) *)
      ( senv [ "x"; "y" ], Set.Poly.singleton (app pf [ x; y ]),
        Set.Poly.singleton (app pg [ x; y; x; y ]), Formula.mk_false () );
      (* U_F(x, y) <= U_F(x + 2, y + 1) *)
      ( senv [ "x"; "y" ], Set.Poly.singleton (app pf [ x; y ]),
        Set.Poly.singleton
          (app pf [ T_int.mk_add x (i 2); T_int.mk_add y (i 1) ]),
        Formula.mk_false () );
      (* U_G(c, d, x, y) <= x > y *)
      ( senv [ "c"; "d"; "x"; "y" ], Set.Poly.singleton (app pg [ c; d; x; y ]),
        Set.Poly.empty, Formula.leq x y );
    ]
  in
  let qelim phi =
    Z3Smt.Z3interface.qelim ~timeout:(Some 5000) ~id:None ~fenv:(get_fenv ()) phi
  in
  let params = [ (Ident.Tvar "p", T_int.SInt); (Ident.Tvar "q", T_int.SInt) ] in
  let conds = P.losing_conditions ~qelim clauses pf params in
  let check name ok =
    if ok then (incr oks; printf "ok   passed %s\n" name)
    else (incr fails; printf "FAIL passed %s\n" name)
  in
  let valid phi =
    Z3Smt.Z3interface.is_valid ~timeout:(Some 5000) ~id:None (get_fenv ()) phi
  in
  let p = vi "p" and q = vi "q" in
  check
    (sprintf "one losing condition for F, equivalent to p <= q (got %s)"
       (String.concat_map_list ~sep:"; " conds ~f:Formula.str_of))
    (match conds with
     | [ l ] -> valid (Formula.mk_iff l (Formula.leq p q))
     | _ -> false);
  let st = [ (Ident.Tvar "a", T_int.SInt); (Ident.Tvar "b", T_int.SInt) ] in
  let st' = [ (Ident.Tvar "a2", T_int.SInt); (Ident.Tvar "b2", T_int.SInt) ] in
  let a2 = vi "a2" and b2 = vi "b2" in
  let kept = P.at_point conds params ~point:[ i 0; i 0 ] ~vars:st in
  check "the condition holds at F(0,0), where G was passed over"
    (List.length kept = 1);
  check "no condition at F(2,1), where G was taken"
    (List.is_empty (P.at_point conds params ~point:[ i 2; i 1 ] ~vars:st));
  (* [passed_choices_at_ranked_visits_only]: the same condition read at a
     node that is not a visit of the ranked predicate (an [Alt_k] node naming
     the checked side's term alternatives) is skipped under the field and
     kept without it; at a visit it is kept either way. *)
  let at_node ~visits_only ~visit =
    P.at_node ~visits_only ~visit conds params ~point:[ i 0; i 0 ] ~vars:st
  in
  check "visits only: a condition at an Alt_k node is skipped"
    (List.is_empty (at_node ~visits_only:true ~visit:false));
  check "without visits only: a condition at an Alt_k node is kept"
    (List.length (at_node ~visits_only:false ~visit:false) = 1);
  check "visits only: a condition at a visit of the ranked predicate is kept"
    (List.length (at_node ~visits_only:true ~visit:true) = 1);
  let step =
    [ Formula.eq a2 (T_int.mk_add a (i 2)); Formula.eq b2 (T_int.mk_add b (i 1)) ]
  in
  let narrowed = Formula.and_of (step @ kept) in
  let pair_in phi =
    Evaluator.eval
    @@ Evaluator.simplify
    @@ Formula.subst
         (Map.Poly.of_alist_exn
            [ (Ident.Tvar "a", i 0); (Ident.Tvar "b", i 0);
              (Ident.Tvar "a2", i 2); (Ident.Tvar "b2", i 1) ])
         phi
  in
  let wf phi =
    MuStrat.RankingCheck.region_has_linear_ranking ~timeout_ms:5000 st st' phi
  in
  check "the unnarrowed step region has no linear ranking"
    (Stdlib.( = ) (wf (Formula.and_of step)) (Some false));
  check "the narrowed region contains the play's pair" (pair_in narrowed);
  check "the narrowed region has a linear ranking"
    (Stdlib.( = ) (wf narrowed) (Some true));
  check "the narrowed region admits b - a (decreasing, bounded below)"
    (valid
       (Formula.mk_imply narrowed
          (Formula.and_of
             [
               Formula.lt (T_int.mk_sub b2 a2) (T_int.mk_sub b a);
               Formula.geq (T_int.mk_sub b a) (i 0);
             ])));
  (* the two-step segment F(0,0) -> F(2,1) -> F(4,2), conditions at both
     upper nodes, the middle state projected out *)
  let m1 = vi "m1" and m2 = vi "m2" in
  let mid = [ (Ident.Tvar "m1", T_int.SInt); (Ident.Tvar "m2", T_int.SInt) ] in
  let two =
    Formula.and_of
      ([
         Formula.eq m1 (T_int.mk_add a (i 2)); Formula.eq m2 (T_int.mk_add b (i 1));
         Formula.eq a2 (T_int.mk_add m1 (i 2)); Formula.eq b2 (T_int.mk_add m2 (i 1));
       ]
      @ P.at_point conds params ~point:[ i 0; i 1 ] ~vars:st
      @ P.at_point conds params ~point:[ i 2; i 2 ] ~vars:mid)
  in
  let two = Evaluator.simplify (qelim (Formula.exists mid two)) in
  check
    (sprintf "the narrowed two-step region %s has a linear ranking"
       (Formula.str_of two))
    (Stdlib.( = ) (wf two) (Some true));
  (* the mutation: narrow with the taken choice's side, where G wins *)
  let mutant =
    Formula.and_of
      (step
      @ List.map kept ~f:(fun l -> Evaluator.simplify (Formula.mk_neg l)))
  in
  check "mutation (taken choice's condition) is caught: pair excluded"
    (not (pair_in mutant));
  check "mutation (taken choice's condition) is caught: no linear ranking"
    (Stdlib.( = ) (wf mutant) (Some false));
  (* Part 5: a chain pair's region by model-based projection of its whole
     derivation segment ([MuStrat.MbpRegion.project], used under
     [chain_pair_regions_by_mbp]).  The segment constraint is built as the
     solver builds it: fresh variables for each node's arguments, the clause
     instance's head and premise equations, its pure body, a side premise's
     own derivation, and the passed-over alternative's losing condition at the
     visit; the model is the play's ground arguments. *)
  let check name ok =
    if ok then (incr oks; printf "ok   mbp %s\n" name)
    else (incr fails; printf "FAIL mbp %s\n" name)
  in
  let valid phi =
    Z3Smt.Z3interface.is_valid ~timeout:(Some 5000) ~id:None (get_fenv ()) phi
  in
  let ivar n = (Ident.Tvar n, T_int.SInt) in
  let at bindings phi =
    try
      Evaluator.eval @@ Evaluator.simplify
      @@ Formula.subst
           (Map.Poly.of_alist_exn
              (List.map bindings ~f:(fun (n, k) -> (Ident.Tvar n, i k))))
           phi
    with _ -> false
  in
  let project ~model ~kept phi =
    try
      MuStrat.MbpRegion.project
        ~model:
          (Map.Poly.of_alist_exn
             (List.map model ~f:(fun (n, k) -> (Ident.Tvar n, i k))))
        ~kept:(List.map kept ~f:ivar) phi
    with _ -> None
  in
  let closure kept phi =
    let kept = List.map kept ~f:(fun n -> Ident.Tvar n) in
    let elim =
      Set.to_list
      @@ Set.filter (Formula.term_sort_env_of phi) ~f:(fun (x, _) ->
          not (List.mem kept x ~equal:Stdlib.( = )))
    in
    Formula.exists elim phi
  in
  (* A partial assignment must remain compatible with the original formula
     even when simplification removes its last unassigned variable. *)
  let partial_x = vi "partial_x" and partial_y = vi "partial_y" in
  let partial_phi =
    Formula.mk_and
      (Formula.gt partial_y (i 0))
      (Formula.eq partial_x partial_x)
  in
  let partial_case name ~model ~want_some phi =
    let kept = [ "partial_y" ] in
    let region = project ~model ~kept phi in
    check name (Bool.equal (Option.is_some region) want_some);
    check (name ^ ": region implies the original existential closure")
      (match region with
      | None -> true
      | Some region -> valid (Formula.mk_imply region (closure kept phi)))
  in
  partial_case "incompatible partial model after a tautology disappears"
    ~model:[ ("partial_y", 0) ] ~want_some:false partial_phi;
  partial_case "compatible partial model after a tautology disappears"
    ~model:[ ("partial_y", 1) ] ~want_some:true partial_phi;
  partial_case "incompatible complete model is rejected"
    ~model:[ ("partial_y", 0); ("partial_x", 0) ] ~want_some:false partial_phi;
  partial_case "incompatible partial model with a genuine missing constraint"
    ~model:[ ("partial_y", 0) ] ~want_some:false
    (Formula.mk_and
       (Formula.gt partial_y (i 0))
       (Formula.geq partial_x (i 0)));

  (* lines1's F-step F(0,0) -> F(2,1): the clause U_F(gx, gy) <= U_F(gx + 2,
     gy + 1) /\ Alt(gx, gy), the side premise Alt derived by the checked
     side's alternative Alt(u, v) <= u >= -5, and G's losing condition a <= b
     at the visit *)
  let a = vi "a" and b = vi "b" and a2 = vi "a2" and b2 = vi "b2" in
  let gx = vi "gx" and gy = vi "gy" and s1 = vi "s1" and s2 = vi "s2" in
  let u = vi "u" and v = vi "v" in
  let path_part =
    [
      Formula.eq gx a; Formula.eq gy b;
      Formula.eq (T_int.mk_add gx (i 2)) a2; Formula.eq (T_int.mk_add gy (i 1)) b2;
      Formula.leq a b;
    ]
  in
  let side_part =
    [
      Formula.eq gx s1; Formula.eq gy s2;
      Formula.eq u s1; Formula.eq v s2; Formula.geq u (i (-5));
    ]
  in
  let seg = Formula.and_of (path_part @ side_part) in
  let seg_noside = Formula.and_of path_part in
  let kept = [ "a"; "b"; "a2"; "b2" ] in
  let play = [ ("a", 0); ("b", 0); ("a2", 2); ("b2", 1); ("s1", 0); ("s2", 0) ] in
  let pair = [ ("a", 0); ("b", 0); ("a2", 2); ("b2", 1) ] in
  let st = [ ivar "a"; ivar "b" ] and st' = [ ivar "a2"; ivar "b2" ] in
  let wf phi = MuStrat.RankingCheck.region_has_linear_ranking ~timeout_ms:5000 st st' phi in
  (* Cause B's constant-bound fit on lines1 (c = 4) *)
  let const_fit =
    Formula.and_of
      [
        Formula.leq (T_int.mk_add (T_int.mk_sub (i 4) a2) (i 1)) (T_int.mk_sub (i 4) a);
        Formula.geq (T_int.mk_sub (i 4) a) (i 0);
      ]
  in
  check "lines1: the play's model satisfies the segment" (at (play @ [ ("gx", 0); ("gy", 0); ("u", 0); ("v", 0) ]) seg);
  (match project ~model:play ~kept seg with
   | None -> check "lines1: a region is projected" false
   | Some r ->
       check (sprintf "lines1: a region is projected (%s)" (Formula.str_of r)) true;
       check "lines1: the region contains the play's pair" (at pair r);
       check "lines1: the region implies the segment's existential closure"
         (valid (Formula.mk_imply r (closure kept seg)));
       check "lines1: the region keeps the side derivation's literal (a >= -5)"
         (valid (Formula.mk_imply r (Formula.geq a (i (-5)))));
       (match project ~model:play ~kept seg_noside with
        | Some r0 ->
            check "lines1: the region with the side derivation is inside the one without"
              (valid (Formula.mk_imply r r0))
        | None -> check "lines1: a region without the side derivation" false);
       check "lines1: the region has a linear ranking" (Stdlib.( = ) (wf r) (Some true));
       check "lines1: the region admits b - a"
         (valid
            (Formula.mk_imply r
               (Formula.and_of
                  [
                    Formula.lt (T_int.mk_sub b2 a2) (T_int.mk_sub b a);
                    Formula.geq (T_int.mk_sub b a) (i 0);
                  ])));
       check "lines1: the region excludes the constant-bound fit"
         (not (valid (Formula.mk_imply r const_fit))));
  (* the mutations: project at a model that does not satisfy the segment *)
  check "mutation (a2 = 3, inconsistent with the step) is caught"
    (match
       project ~model:[ ("a", 0); ("b", 0); ("a2", 3); ("b2", 1); ("s1", 0); ("s2", 0) ] ~kept seg
     with
     | None -> true
     | Some r -> not (at [ ("a", 0); ("b", 0); ("a2", 3); ("b2", 1) ] r));
  check "mutation (a complete model with the clause variables wrong) is caught"
    (Option.is_none
       (project
          ~model:
            [ ("a", 0); ("b", 0); ("a2", 2); ("b2", 1); ("s1", 0); ("s2", 0);
              ("gx", 7); ("gy", 7); ("u", 7); ("v", 7) ]
          ~kept seg));
  (* Et3-rec's loop step (a, b, c) -> (a + b, b - 1, a + b) under a = c and
     a >= 1, at the play's pair (1, -1, 1) -> (0, -2, 0) *)
  let c = vi "c" and a3 = vi "a3" and b3 = vi "b3" and c3 = vi "c3" in
  let hx = vi "hx" and hy = vi "hy" and hz = vi "hz" in
  let et3 =
    Formula.and_of
      [
        Formula.eq hx a; Formula.eq hy b; Formula.eq hz c;
        Formula.eq hx hz; Formula.geq hx (i 1);
        Formula.eq a3 (T_int.mk_add hx hy); Formula.eq b3 (T_int.mk_sub hy (i 1));
        Formula.eq c3 (T_int.mk_add hx hy);
      ]
  in
  let kept3 = [ "a"; "b"; "c"; "a3"; "b3"; "c3" ] in
  let play3 = [ ("a", 1); ("b", -1); ("c", 1); ("a3", 0); ("b3", -2); ("c3", 0) ] in
  let wf3 phi =
    MuStrat.RankingCheck.region_has_linear_ranking ~timeout_ms:5000
      (List.map [ "a"; "b"; "c" ] ~f:ivar) (List.map [ "a3"; "b3"; "c3" ] ~f:ivar) phi
  in
  (match project ~model:play3 ~kept:kept3 et3 with
   | None -> check "Et3-rec: a region is projected" false
   | Some r ->
       check (sprintf "Et3-rec: a region is projected (%s)" (Formula.str_of r)) true;
       check "Et3-rec: the region contains the play's pair" (at play3 r);
       check "Et3-rec: the region implies the segment's existential closure"
         (valid (Formula.mk_imply r (closure kept3 et3)));
       check "Et3-rec: the region excludes the constant-bound fit 2 + b > 2 + b' >= ..."
         (not
            (valid
               (Formula.mk_imply r
                  (Formula.and_of
                     [
                       Formula.geq (T_int.mk_add (i 2) b) (T_int.mk_add (T_int.mk_add (i 2) b3) (i 1));
                       Formula.geq (T_int.mk_add (i 2) b) (i 0);
                     ]))));
       (* the step has only a multiphase ranking (b while b >= 0, then c): no
          linear one, so the solver drops this region and asks the ground pair *)
       check "Et3-rec: the region has no linear ranking (dropped; ground pair asked)"
         (Stdlib.( = ) (wf3 r) (Some false));
       (* with multiphase regions on, it is kept: a nested ranking of depth 2
          exists, and the order built from it contains the region *)
       let xs3 = List.map [ "a"; "b"; "c" ] ~f:ivar
       and ys3 = List.map [ "a3"; "b3"; "c3" ] ~f:ivar in
       match
         MuStrat.RankingCheck.region_nested_ranking ~timeout_ms:5000 ~depth:2 xs3
           ys3 r
       with
       | `Ranking fs ->
           check
             (sprintf "Et3-rec: the projected region has a depth-2 ranking %s"
                (MuStrat.RankingCheck.str_of_components fs))
             true;
           check "Et3-rec: its order contains the projected region"
             (valid
                (Formula.mk_imply r
                   (MuStrat.RankingCheck.template_order
                      (List.map [ "a"; "b"; "c" ] ~f:vi)
                      (List.map [ "a3"; "b3"; "c3" ] ~f:vi)
                      fs)))
       | `Infeasible | `Undecided ->
           check "Et3-rec: the projected region has a depth-2 ranking" false);
  (* Multiphase regions.  The twelve distinct regions a run of Et3-rec dropped
     as having no linear ranking, as rows [k . (x1, x2, x3, y1, y2, y3) <= b]
     over the upper visit [x] and the lower visit [y]: the one-step region
     [S] of the loop [(a, b, c) -> (a + b, b - 1, a + b)] under [a = c],
     [a >= 1] first, then its compositions with the intermediate guards.  [S]
     has no linear ranking (the second phase's measure [a] falls only once
     [b < 0]) and a nested one of depth 2; the order its certificate builds
     is transitive and so contains every composition; and the certificate of
     a longer composition does not contain [S]. *)
  let et3_regions =
    [
      [ ([(-1); (-1); 0; 0; 0; 1], 0);
        ([1; 1; 0; 0; 0; (-1)], 0);
        ([0; 1; 1; 0; 0; (-1)], 0);
        ([0; (-1); (-1); 0; 0; 1], 0);
        ([0; 0; 0; (-1); 0; 1], 0);
        ([0; 0; 0; 1; 0; (-1)], 0);
        ([1; 0; (-1); 0; 0; 0], 0);
        ([(-1); 0; 1; 0; 0; 0], 0);
        ([0; 1; 0; 0; (-1); 0], 1);
        ([0; (-1); 0; 0; 1; 0], (-1));
        ([0; 1; 0; 0; 0; (-1)], (-1));
        ([(-1); 0; 0; 0; 0; 0], (-1)) ];
      [ ([0; (-1); (-1); 0; (-1); 1], 1);
        ([0; 1; 1; 0; 1; (-1)], (-1));
        ([0; 0; 0; (-1); 0; 1], 0);
        ([0; 0; 0; 1; 0; (-1)], 0);
        ([1; 0; (-1); 0; 0; 0], 0);
        ([(-1); 0; 1; 0; 0; 0], 0);
        ([1; 0; (-1); 0; 0; 0], 0);
        ([0; 1; 1; 0; 1; (-1)], (-1));
        ([0; (-1); (-1); 0; (-1); 1], 1);
        ([0; 1; 0; 0; (-1); 0], 2);
        ([0; (-1); 0; 0; 1; 0], (-2));
        ([0; 0; 0; 0; 1; (-1)], (-2));
        ([0; (-1); (-1); 0; 0; 0], (-1));
        ([0; 0; (-1); 0; 0; 0], (-1));
        ([(-1); 0; 0; 0; 0; 0], (-1)) ];
      [ ([0; (-3); (-1); 0; 0; 1], (-3));
        ([0; 3; 1; 0; 0; (-1)], 3);
        ([0; 0; 0; (-1); 0; 1], 0);
        ([0; 0; 0; 1; 0; (-1)], 0);
        ([1; 0; (-1); 0; 0; 0], 0);
        ([(-1); 0; 1; 0; 0; 0], 0);
        ([1; 0; (-1); 0; 0; 0], 0);
        ([0; 3; 1; 0; 0; (-1)], 3);
        ([0; (-3); (-1); 0; 0; 1], (-3));
        ([0; 1; 0; 0; (-1); 0], 3);
        ([0; (-1); 0; 0; 1; 0], (-3));
        ([0; 1; 0; 0; 0; (-1)], 1);
        ([0; (-1); (-1); 0; 0; 0], (-1));
        ([0; (-2); (-1); 0; 0; 0], (-2));
        ([0; 0; (-1); 0; 0; 0], (-1));
        ([(-1); 0; 0; 0; 0; 0], (-1)) ];
      [ ([0; (-3); (-1); 0; (-1); 1], (-2));
        ([0; 3; 1; 0; 1; (-1)], 2);
        ([0; 0; 0; (-1); 0; 1], 0);
        ([0; 0; 0; 1; 0; (-1)], 0);
        ([1; 0; (-1); 0; 0; 0], 0);
        ([(-1); 0; 1; 0; 0; 0], 0);
        ([1; 0; (-1); 0; 0; 0], 0);
        ([0; 4; 1; 0; 0; (-1)], 6);
        ([0; (-4); (-1); 0; 0; 1], (-6));
        ([0; (-1); (-1); 0; 0; 0], (-1));
        ([0; (-2); (-1); 0; 0; 0], (-2));
        ([0; (-3); (-1); 0; 0; 0], (-4));
        ([0; 0; (-1); 0; 0; 0], (-1));
        ([(-1); 0; 0; 0; 0; 0], (-1)) ];
      [ ([0; (-4); (-1); 0; (-1); 1], (-5));
        ([0; 4; 1; 0; 1; (-1)], 5);
        ([0; 0; 0; (-1); 0; 1], 0);
        ([0; 0; 0; 1; 0; (-1)], 0);
        ([1; 0; (-1); 0; 0; 0], 0);
        ([(-1); 0; 1; 0; 0; 0], 0);
        ([1; 0; (-1); 0; 0; 0], 0);
        ([0; 5; 1; 0; 0; (-1)], 10);
        ([0; (-5); (-1); 0; 0; 1], (-10));
        ([0; (-1); (-1); 0; 0; 0], (-1));
        ([0; (-2); (-1); 0; 0; 0], (-2));
        ([0; (-3); (-1); 0; 0; 0], (-4));
        ([0; (-4); (-1); 0; 0; 0], (-7));
        ([0; 0; (-1); 0; 0; 0], (-1));
        ([(-1); 0; 0; 0; 0; 0], (-1)) ];
      [ ([0; (-5); (-1); 0; (-1); 1], (-9));
        ([0; 5; 1; 0; 1; (-1)], 9);
        ([(-1); 0; 1; 0; 0; 0], 0);
        ([1; 0; (-1); 0; 0; 0], 0);
        ([0; 0; 0; (-1); 0; 1], 0);
        ([0; 0; 0; 1; 0; (-1)], 0);
        ([1; 0; (-1); 0; 0; 0], 0);
        ([0; 6; 1; 0; 0; (-1)], 15);
        ([0; (-6); (-1); 0; 0; 1], (-15));
        ([0; (-1); (-1); 0; 0; 0], (-1));
        ([0; (-2); (-1); 0; 0; 0], (-2));
        ([0; (-3); (-1); 0; 0; 0], (-4));
        ([0; (-4); (-1); 0; 0; 0], (-7));
        ([0; (-5); (-1); 0; 0; 0], (-11));
        ([(-1); 0; 0; 0; 0; 0], (-1));
        ([0; 0; (-1); 0; 0; 0], (-1)) ];
      [ ([0; (-5); (-1); 0; (-1); 1], (-9));
        ([0; 5; 1; 0; 1; (-1)], 9);
        ([0; 0; 0; (-1); 0; 1], 0);
        ([0; 0; 0; 1; 0; (-1)], 0);
        ([1; 0; (-1); 0; 0; 0], 0);
        ([(-1); 0; 1; 0; 0; 0], 0);
        ([1; 0; (-1); 0; 0; 0], 0);
        ([0; 6; 1; 0; 0; (-1)], 15);
        ([0; (-6); (-1); 0; 0; 1], (-15));
        ([0; (-1); (-1); 0; 0; 0], (-1));
        ([0; (-2); (-1); 0; 0; 0], (-2));
        ([0; (-3); (-1); 0; 0; 0], (-4));
        ([0; (-4); (-1); 0; 0; 0], (-7));
        ([0; (-5); (-1); 0; 0; 0], (-11));
        ([0; 0; (-1); 0; 0; 0], (-1));
        ([(-1); 0; 0; 0; 0; 0], (-1)) ];
      [ ([0; (-6); (-1); 0; (-1); 1], (-14));
        ([0; 6; 1; 0; 1; (-1)], 14);
        ([0; 0; 0; (-1); 0; 1], 0);
        ([0; 0; 0; 1; 0; (-1)], 0);
        ([1; 0; (-1); 0; 0; 0], 0);
        ([(-1); 0; 1; 0; 0; 0], 0);
        ([1; 0; (-1); 0; 0; 0], 0);
        ([0; 7; 1; 0; 0; (-1)], 21);
        ([0; (-7); (-1); 0; 0; 1], (-21));
        ([0; (-1); (-1); 0; 0; 0], (-1));
        ([0; (-2); (-1); 0; 0; 0], (-2));
        ([0; (-3); (-1); 0; 0; 0], (-4));
        ([0; (-4); (-1); 0; 0; 0], (-7));
        ([0; (-5); (-1); 0; 0; 0], (-11));
        ([0; (-6); (-1); 0; 0; 0], (-16));
        ([0; 0; (-1); 0; 0; 0], (-1));
        ([(-1); 0; 0; 0; 0; 0], (-1)) ];
      [ ([0; (-7); (-1); 0; (-1); 1], (-20));
        ([0; 7; 1; 0; 1; (-1)], 20);
        ([0; 0; 0; (-1); 0; 1], 0);
        ([0; 0; 0; 1; 0; (-1)], 0);
        ([1; 0; (-1); 0; 0; 0], 0);
        ([(-1); 0; 1; 0; 0; 0], 0);
        ([1; 0; (-1); 0; 0; 0], 0);
        ([0; 8; 1; 0; 0; (-1)], 28);
        ([0; (-8); (-1); 0; 0; 1], (-28));
        ([0; (-1); (-1); 0; 0; 0], (-1));
        ([0; (-2); (-1); 0; 0; 0], (-2));
        ([0; (-3); (-1); 0; 0; 0], (-4));
        ([0; (-4); (-1); 0; 0; 0], (-7));
        ([0; (-5); (-1); 0; 0; 0], (-11));
        ([0; (-6); (-1); 0; 0; 0], (-16));
        ([0; (-7); (-1); 0; 0; 0], (-22));
        ([0; 0; (-1); 0; 0; 0], (-1));
        ([(-1); 0; 0; 0; 0; 0], (-1)) ];
      [ ([0; (-8); (-1); 0; (-1); 1], (-27));
        ([0; 8; 1; 0; 1; (-1)], 27);
        ([0; 0; 0; (-1); 0; 1], 0);
        ([0; 0; 0; 1; 0; (-1)], 0);
        ([1; 0; (-1); 0; 0; 0], 0);
        ([(-1); 0; 1; 0; 0; 0], 0);
        ([1; 0; (-1); 0; 0; 0], 0);
        ([0; 9; 1; 0; 0; (-1)], 36);
        ([0; (-9); (-1); 0; 0; 1], (-36));
        ([0; (-1); (-1); 0; 0; 0], (-1));
        ([0; (-2); (-1); 0; 0; 0], (-2));
        ([0; (-3); (-1); 0; 0; 0], (-4));
        ([0; (-4); (-1); 0; 0; 0], (-7));
        ([0; (-5); (-1); 0; 0; 0], (-11));
        ([0; (-6); (-1); 0; 0; 0], (-16));
        ([0; (-7); (-1); 0; 0; 0], (-22));
        ([0; (-8); (-1); 0; 0; 0], (-29));
        ([0; 0; (-1); 0; 0; 0], (-1));
        ([(-1); 0; 0; 0; 0; 0], (-1)) ];
      [ ([0; (-9); (-1); 0; (-1); 1], (-35));
        ([0; 9; 1; 0; 1; (-1)], 35);
        ([0; 0; 0; (-1); 0; 1], 0);
        ([0; 0; 0; 1; 0; (-1)], 0);
        ([1; 0; (-1); 0; 0; 0], 0);
        ([(-1); 0; 1; 0; 0; 0], 0);
        ([1; 0; (-1); 0; 0; 0], 0);
        ([0; 10; 1; 0; 0; (-1)], 45);
        ([0; (-10); (-1); 0; 0; 1], (-45));
        ([0; (-1); (-1); 0; 0; 0], (-1));
        ([0; (-2); (-1); 0; 0; 0], (-2));
        ([0; (-3); (-1); 0; 0; 0], (-4));
        ([0; (-4); (-1); 0; 0; 0], (-7));
        ([0; (-5); (-1); 0; 0; 0], (-11));
        ([0; (-6); (-1); 0; 0; 0], (-16));
        ([0; (-7); (-1); 0; 0; 0], (-22));
        ([0; (-8); (-1); 0; 0; 0], (-29));
        ([0; (-9); (-1); 0; 0; 0], (-37));
        ([0; 0; (-1); 0; 0; 0], (-1));
        ([(-1); 0; 0; 0; 0; 0], (-1)) ];
      [ ([0; (-10); (-1); 0; (-1); 1], (-44));
        ([0; 10; 1; 0; 1; (-1)], 44);
        ([0; 0; 0; (-1); 0; 1], 0);
        ([0; 0; 0; 1; 0; (-1)], 0);
        ([1; 0; (-1); 0; 0; 0], 0);
        ([(-1); 0; 1; 0; 0; 0], 0);
        ([1; 0; (-1); 0; 0; 0], 0);
        ([0; 11; 1; 0; 0; (-1)], 55);
        ([0; (-11); (-1); 0; 0; 1], (-55));
        ([0; (-1); (-1); 0; 0; 0], (-1));
        ([0; (-2); (-1); 0; 0; 0], (-2));
        ([0; (-3); (-1); 0; 0; 0], (-4));
        ([0; (-4); (-1); 0; 0; 0], (-7));
        ([0; (-5); (-1); 0; 0; 0], (-11));
        ([0; (-6); (-1); 0; 0; 0], (-16));
        ([0; (-7); (-1); 0; 0; 0], (-22));
        ([0; (-8); (-1); 0; 0; 0], (-29));
        ([0; (-9); (-1); 0; 0; 0], (-37));
        ([0; (-10); (-1); 0; 0; 0], (-46));
        ([0; 0; (-1); 0; 0; 0], (-1));
        ([(-1); 0; 0; 0; 0; 0], (-1)) ]
    ]
  in

  let xv = List.map [ "x1"; "x2"; "x3" ] ~f:ivar
  and yv = List.map [ "y1"; "y2"; "y3" ] ~f:ivar in
  let xt = List.map [ "x1"; "x2"; "x3" ] ~f:vi
  and yt = List.map [ "y1"; "y2"; "y3" ] ~f:vi in
  let formula_of rows =
    Formula.and_of
    @@ List.map rows ~f:(fun (ks, b) ->
        Formula.leq
          (T_int.mk_sum (i 0)
             (List.map2_exn ks (xt @ yt) ~f:(fun k t -> T_int.mk_mul (i k) t)))
          (i b))
  in
  let regions12 = List.map et3_regions ~f:formula_of in
  let s_region = List.hd_exn regions12 in
  let nested d phi =
    MuStrat.RankingCheck.region_nested_ranking ~timeout_ms:5000 ~depth:d xv yv phi
  in
  let contains fs phi =
    valid
      (Formula.mk_imply phi (MuStrat.RankingCheck.template_order xt yt fs))
  in
  let lam fs =
    Logic.ExtTerm.mk_lambda
      (List.map [ "x1"; "x2"; "x3"; "y1"; "y2"; "y3" ] ~f:(fun n ->
           (Ident.Tvar n, Logic.IntTerm.SInt)))
      (Logic.ExtTerm.of_old_formula (MuStrat.RankingCheck.template_order xt yt fs))
  in
  check "multiphase: S has no linear ranking"
    (Stdlib.( = )
       (MuStrat.RankingCheck.region_has_linear_ranking ~timeout_ms:5000 xv yv s_region)
       (Some false));
  check "multiphase: S has no nested ranking of depth 1"
    (match nested 1 s_region with `Infeasible -> true | _ -> false);
  List.iteri regions12 ~f:(fun k phi ->
      check (sprintf "multiphase: region %d has no linear ranking" k)
        (Stdlib.( = )
           (MuStrat.RankingCheck.region_has_linear_ranking ~timeout_ms:5000 xv yv phi)
           (Some false)));
  (match nested 2 s_region with
  | `Ranking fs ->
      check
        (sprintf "multiphase: S has a nested ranking of depth 2 %s"
           (MuStrat.RankingCheck.str_of_components fs))
        true;
      List.iteri regions12 ~f:(fun k phi ->
          check (sprintf "multiphase: S's order contains region %d" k) (contains fs phi));
      check "multiphase: S's order is transitive"
        (Result.is_ok (MuStrat.RankingCheck.check ~timeout_ms:5000 (lam fs)))
  | `Infeasible | `Undecided ->
      check "multiphase: S has a nested ranking of depth 2" false);
  (* the design's certificate, written out: (b + 1, a - 1) *)
  let f_design = [ ([ Z.zero; Z.one; Z.zero ], Z.one); ([ Z.one; Z.zero; Z.zero ], Z.minus_one) ] in
  List.iteri regions12 ~f:(fun k phi ->
      check (sprintf "multiphase: the order of (x2 + 1, x1 - 1) contains region %d" k)
        (contains f_design phi));
  check "multiphase: the order of (x2 + 1, x1 - 1) is transitive"
    (Result.is_ok (MuStrat.RankingCheck.check ~timeout_ms:5000 (lam f_design)));
  (* the same order over real states is transitive too *)
  check "multiphase: the order of (x2 + 1, x1 - 1) over reals is transitive"
    (let rv n = Term.mk_var (Ident.Tvar n) T_real.SReal in
     Result.is_ok
       (MuStrat.RankingCheck.check ~timeout_ms:5000
          (Logic.ExtTerm.mk_lambda
             (List.map [ "x1"; "x2"; "x3"; "y1"; "y2"; "y3" ] ~f:(fun n ->
                  (Ident.Tvar n, Logic.RealTerm.SReal)))
             (Logic.ExtTerm.of_old_formula
                (MuStrat.RankingCheck.template_order
                   (List.map [ "x1"; "x2"; "x3" ] ~f:rv)
                   (List.map [ "y1"; "y2"; "y3" ] ~f:rv)
                   f_design)))));
  (* a region with no floor has no nested ranking at any depth tried *)
  List.iter [ 1; 2; 3 ] ~f:(fun d ->
      check (sprintf "multiphase: y = x - 1 (no floor) has none at depth %d" d)
        (match
           MuStrat.RankingCheck.region_nested_ranking ~timeout_ms:5000 ~depth:d
             [ ivar "x" ] [ ivar "y" ]
             (Formula.eq (vi "y") (T_int.mk_sub (vi "x") (i 1)))
         with
        | `Infeasible -> true
        | _ -> false));
  (* mutant: the certificate of the five-step composition, (5 x2 - 9, x3 - 1),
     taken instead of S's, fails to contain S (at b = 0 or 1) *)
  let f_s5 = [ ([ Z.zero; Z.of_int 5; Z.zero ], Z.of_int (-9)); ([ Z.zero; Z.zero; Z.one ], Z.minus_one) ] in
  check "multiphase mutant: S^5's certificate does not contain S"
    (not (contains f_s5 s_region));
  (* mutant: the order without the condition on the earlier components (a
     union of two independent bounded decreases) is not transitive *)
  let unordered fs =
    let open MuStrat.RankingCheck in
    Formula.or_of
      (List.map fs ~f:(fun f -> template_order xt yt [ f ]))
  in
  (* not a mutant: dropping only the [f_1(x) >= f_1(y)] alternative of the
     earlier component's condition leaves an order that is still transitive
     (an earlier component must then stay at -1 under [max(t, -1)]), so the
     transitivity test cannot tell it apart; it is pinned here as transitive *)
  let below_only =
    let f1x = T_int.mk_add (vi "x2") (i 1) and f1y = T_int.mk_add (vi "y2") (i 1) in
    let f2x = T_int.mk_sub (vi "x1") (i 1) and f2y = T_int.mk_sub (vi "y1") (i 1) in
    Formula.or_of
      [
        Formula.and_of [ Formula.geq f1x (i 0); Formula.geq f1x (T_int.mk_add f1y (i 1)) ];
        Formula.and_of
          [
            Formula.geq f2x (i 0);
            Formula.geq f2x (T_int.mk_add f2y (i 1));
            Formula.leq f1x (i (-1));
            Formula.leq f1y (i (-1));
          ];
      ]
  in
  check "multiphase: the order with earlier components held below 0 only is still transitive"
    (Result.is_ok
       (MuStrat.RankingCheck.check ~timeout_ms:5000
          (Logic.ExtTerm.mk_lambda
             (List.map [ "x1"; "x2"; "x3"; "y1"; "y2"; "y3" ] ~f:(fun n ->
                  (Ident.Tvar n, Logic.IntTerm.SInt)))
             (Logic.ExtTerm.of_old_formula below_only))));
  check "multiphase mutant: dropping the earlier components' condition breaks transitivity"
    (Result.is_error
       (MuStrat.RankingCheck.check ~timeout_ms:5000
          (Logic.ExtTerm.mk_lambda
             (List.map [ "x1"; "x2"; "x3"; "y1"; "y2"; "y3" ] ~f:(fun n ->
                  (Ident.Tvar n, Logic.IntTerm.SInt)))
             (Logic.ExtTerm.of_old_formula (unordered f_design)))));
  (* LP candidates over a key's regions and pairs ([lex_ranking],
     [piecewise_ranking], [template_order_pieces]).
     tacas2013d: the eight regions a run printed for the ranking key [WF_I_]
     (positions x1..x3 the copy, y1..y3 the state; rows [k . z <= b]).  Every
     one has a linear ranking alone, and the order with components
     (x2, x3, x1) contains all eight; (x2, x1) contains six. *)
  let tacas_regions =
    List.map ~f:formula_of
      [
      [ ([0; 0; 0; 0; 0; 1], 1); ([0; 0; 0; 0; 1; 0], 1); ([1; 0; 0; 0; 0; 0], 1); ([0; -1; 0; 0; 1; 0], 0); ([0; 1; 0; 0; -1; 0], 0); ([0; 0; 1; 0; 0; -1], 1); ([0; 0; -1; 0; 0; 1], -1); ([0; 0; 0; 0; -1; 0], -1); ([0; 0; -1; 0; 0; 0], -1); ([0; -1; 0; 0; 0; 0], -1); ([-1; 0; 0; 0; 0; 0], -1); ([0; 0; -1; 0; 0; 0], -2); ([0; 0; 0; 1; 0; 0], 0); ([0; 0; 0; -1; 0; 0], 0) ];
      [ ([0; 0; 0; 0; 1; 0], 1); ([0; 0; 1; 0; 0; -1], 0); ([0; 0; -1; 0; 0; 1], 0); ([0; -1; 0; 0; 1; 0], 0); ([0; 1; 0; 0; -1; 0], 0); ([1; 0; 0; -1; 0; 0], 1); ([-1; 0; 0; 1; 0; 0], -1); ([0; 0; 0; 0; -1; 0], -1); ([0; 0; -1; 0; 0; 0], -1); ([0; -1; 0; 0; 0; 0], -1); ([-1; 0; 0; 0; 0; 0], -1); ([0; 0; -1; 0; 0; 0], -2) ];
      [ ([0; 0; 0; 0; 0; 1], 1); ([0; 0; 0; 0; 1; 0], 1); ([1; 0; 0; 0; 0; 0], 1); ([0; -1; 0; 0; 1; 0], 0); ([0; 1; 0; 0; -1; 0], 0); ([0; 0; 1; 0; 0; -1], 1); ([0; 0; -1; 0; 0; 1], -1); ([0; 0; 0; 0; -1; 0], -1); ([0; 0; 0; -1; 0; 0], -1); ([0; 0; 0; 1; 0; 0], 1); ([0; 0; -1; 0; 0; 0], -1); ([0; -1; 0; 0; 0; 0], -1); ([-1; 0; 0; 0; 0; 0], -1); ([0; 0; -1; 0; 0; 0], -2) ];
      [ ([0; -1; 0; 0; 1; 0], -1); ([0; 1; 0; 0; -1; 0], 1); ([0; 0; 0; 0; 1; 0], 1); ([1; 0; 0; 0; 0; 0], 1); ([1; 0; 0; -1; 0; 0], 1); ([-1; 0; 0; 1; 0; 0], -1); ([0; 0; 0; 0; 0; -1], -1); ([0; 0; 0; 0; 0; 1], 1); ([0; 0; 0; 0; -1; 0], -1); ([0; 0; -1; 0; 0; 0], -1); ([0; -1; 0; 0; 0; 0], -1); ([-1; 0; 0; 0; 0; 0], -1); ([0; 0; -1; 0; 0; 0], -2) ];
      [ ([0; 0; 0; 0; 1; 0], 2); ([0; 1; 0; 0; 0; 0], 2); ([0; 0; 0; 0; 0; 1], 1); ([1; 0; 0; 0; 0; 0], 1); ([0; 1; 0; 0; -1; 0], 0); ([0; -1; 0; 0; 1; 0], 0); ([0; 0; 1; 0; 0; -1], 1); ([0; 0; -1; 0; 0; 1], -1); ([0; 0; 0; 0; -1; 0], -1); ([0; 0; -1; 0; 0; 0], -1); ([0; -1; 0; 0; 0; 0], -1); ([-1; 0; 0; 0; 0; 0], -1); ([0; 0; 0; 0; -1; 0], -2); ([0; 0; -1; 0; 0; 0], -2); ([0; -1; 0; 0; 0; 0], -2); ([0; 0; 0; 1; 0; 0], 0); ([0; 0; 0; -1; 0; 0], 0) ];
      [ ([0; 0; 0; 0; 1; 0], 2); ([1; 0; 0; 0; 0; 0], 1); ([0; 0; 1; 0; 0; -1], 0); ([0; 0; -1; 0; 0; 1], 0); ([0; -1; 0; 0; 1; 0], 0); ([0; 1; 0; 0; -1; 0], 0); ([1; 0; 0; -1; 0; 0], 1); ([-1; 0; 0; 1; 0; 0], -1); ([0; 0; 0; 0; -1; 0], -1); ([0; 0; -1; 0; 0; 0], -1); ([0; -1; 0; 0; 0; 0], -1); ([-1; 0; 0; 0; 0; 0], -1); ([0; 0; 0; 0; -1; 0], -2); ([0; 0; -1; 0; 0; 0], -2) ];
      [ ([0; 0; 1; 0; 0; 0], 2); ([0; 1; 0; 0; 0; 0], 2); ([0; 0; 0; 0; 1; 0], 1); ([1; 0; 0; 0; 0; 0], 1); ([0; 1; 0; 0; -1; 0], 1); ([0; -1; 0; 0; 1; 0], -1); ([0; 0; 0; 0; 0; -1], -1); ([0; 0; 0; 0; 0; 1], 1); ([0; 0; 0; 0; -1; 0], -1); ([0; 0; 0; -1; 0; 0], -1); ([0; 0; 0; 1; 0; 0], 1); ([0; 0; -1; 0; 0; 0], -1); ([0; -1; 0; 0; 0; 0], -1); ([-1; 0; 0; 0; 0; 0], -1); ([0; 0; -1; 0; 0; 0], -2); ([0; -1; 0; 0; 0; 0], -2); ([0; 0; 0; 0; -1; 0], 0); ([0; 0; 0; -1; 0; 0], 0) ];
      [ ([0; 0; 0; 0; 1; 0], 2); ([0; 1; 0; 0; 0; 0], 2); ([0; 0; 0; 0; 0; 1], 1); ([1; 0; 0; 0; 0; 0], 1); ([0; 1; 0; 0; -1; 0], 0); ([0; -1; 0; 0; 1; 0], 0); ([0; 0; 1; 0; 0; -1], 1); ([0; 0; -1; 0; 0; 1], -1); ([0; 0; 0; 0; -1; 0], -1); ([0; 0; 0; -1; 0; 0], -1); ([0; 0; 0; 1; 0; 0], 1); ([0; 0; -1; 0; 0; 0], -1); ([0; -1; 0; 0; 0; 0], -1); ([-1; 0; 0; 0; 0; 0], -1); ([0; 0; 0; 0; -1; 0], -2); ([0; 0; -1; 0; 0; 0], -2); ([0; -1; 0; 0; 0; 0], -2) ];
      ]
  in
  let rows_of phi = Option.value_exn (MuStrat.RankingCheck.region_rows xv yv phi) in
  let tacas_rows = List.map tacas_regions ~f:rows_of in
  let contains_all fs = List.for_all tacas_regions ~f:(contains fs) in
  let comp ks c = (List.map ks ~f:Z.of_int, Z.of_int c) in
  check "lex: tacas2013d's eight regions are read as rows"
    (List.length tacas_rows = 8);
  check "lex: the order of (x2, x3, x1) contains all eight tacas2013d regions"
    (contains_all [ comp [ 0; 1; 0 ] 0; comp [ 0; 0; 1 ] 0; comp [ 1; 0; 0 ] 0 ]);
  check "lex mutant: the order of (x2, x1) does not contain all eight"
    (not (contains_all [ comp [ 0; 1; 0 ] 0; comp [ 1; 0; 0 ] 0 ]));
  List.iteri tacas_regions ~f:(fun k phi ->
      check (sprintf "lex: tacas2013d region %d has a linear ranking alone" k)
        (Stdlib.( = )
           (MuStrat.RankingCheck.region_has_linear_ranking ~timeout_ms:5000 xv yv phi)
           (Some true)));
  (* The eight regions are not the obstacle by themselves: one linear
     function ranks all of them jointly, so the construction stops at the
     first level (which is why the solver never offers a one-component
     candidate: the constraint solver's first shape is that). *)
  (match MuStrat.RankingCheck.lex_ranking ~timeout_ms:5000 ~depth:3 ~n:3 tacas_rows with
  | Some fs ->
      check
        (sprintf "lex: tacas2013d's eight regions get one joint linear ranking %s"
           (MuStrat.RankingCheck.str_of_components fs))
        (List.length fs = 1);
      check "lex: the built order contains all eight tacas2013d regions"
        (contains_all fs)
  | None -> check "lex: a ranking is built for tacas2013d's regions" false);
  (* A union of two regions that needs two levels: (p, q) -> (p - 1, q + 5)
     under p >= 0, and (p, q) -> (p, q - 1) under q >= 0.  No linear
     function ranks both (it would have to weigh q, which the first region
     raises without bound), and (p, q) does. *)
  let lex2 =
    let x1 = vi "x1" and x2 = vi "x2" and y1 = vi "y1" and y2 = vi "y2" in
    [
      Formula.and_of
        [ Formula.geq x1 (i 0); Formula.eq y1 (T_int.mk_sub x1 (i 1));
          Formula.eq y2 (T_int.mk_add x2 (i 5)) ];
      Formula.and_of
        [ Formula.geq x2 (i 0); Formula.eq y1 x1; Formula.eq y2 (T_int.mk_sub x2 (i 1)) ];
    ]
  in
  let xv2 = List.map [ "x1"; "x2" ] ~f:ivar and yv2 = List.map [ "y1"; "y2" ] ~f:ivar in
  let lex2_rows =
    List.map lex2 ~f:(fun phi -> Option.value_exn (MuStrat.RankingCheck.region_rows xv2 yv2 phi))
  in
  check "lex: the two-level union gets no ranking at depth 1"
    (Option.is_none
       (MuStrat.RankingCheck.lex_ranking ~timeout_ms:5000 ~depth:1 ~n:2 lex2_rows));
  (match MuStrat.RankingCheck.lex_ranking ~timeout_ms:5000 ~depth:2 ~n:2 lex2_rows with
  | Some fs ->
      check
        (sprintf "lex: the two-level union gets %s at depth 2"
           (MuStrat.RankingCheck.str_of_components fs))
        (List.length fs = 2);
      check "lex: its order contains both regions"
        (List.for_all lex2 ~f:(fun phi ->
             valid
               (Formula.mk_imply phi
                  (MuStrat.RankingCheck.template_order [ vi "x1"; vi "x2" ]
                     [ vi "y1"; vi "y2" ] fs))))
  | None -> check "lex: the two-level union gets a ranking at depth 2" false);
  check "lex mutant: the order of (q, p) does not contain the first region"
    (not
       (valid
          (Formula.mk_imply (List.hd_exn lex2)
             (MuStrat.RankingCheck.template_order [ vi "x1"; vi "x2" ]
                [ vi "y1"; vi "y2" ] [ comp [ 0; 1 ] 0; comp [ 1; 0 ] 0 ]))));
  (* Unit coefficients: (p, q) -> (p - 1, q + 1) under p, q >= 0, and
     (p, q) -> (p, q - 1) under p >= 0, q >= 1.  The single linear ranking
     needs a coefficient 2 (2 p + q); with coefficients in [-1, 1] the
     construction takes two levels, (p, q). *)
  let unit2 =
    let x1 = vi "x1" and x2 = vi "x2" and y1 = vi "y1" and y2 = vi "y2" in
    [
      Formula.and_of
        [ Formula.geq x1 (i 0); Formula.geq x2 (i 0);
          Formula.eq y1 (T_int.mk_sub x1 (i 1)); Formula.eq y2 (T_int.mk_add x2 (i 1)) ];
      Formula.and_of
        [ Formula.geq x1 (i 0); Formula.geq x2 (i 1); Formula.eq y1 x1;
          Formula.eq y2 (T_int.mk_sub x2 (i 1)) ];
    ]
  in
  let unit2_rows =
    List.map unit2 ~f:(fun phi -> Option.value_exn (MuStrat.RankingCheck.region_rows xv2 yv2 phi))
  in
  let contains2 fs =
    List.for_all unit2 ~f:(fun phi ->
        valid
          (Formula.mk_imply phi
             (MuStrat.RankingCheck.template_order [ vi "x1"; vi "x2" ]
                [ vi "y1"; vi "y2" ] fs)))
  in
  (match MuStrat.RankingCheck.lex_ranking ~timeout_ms:5000 ~depth:2 ~n:2 unit2_rows with
  | Some [ f ] ->
      check
        (sprintf "lex: unbounded, one linear ranking %s"
           (MuStrat.RankingCheck.str_of_components [ f ]))
        (contains2 [ f ])
  | _ -> check "lex: unbounded, one linear ranking" false);
  (match
     MuStrat.RankingCheck.lex_ranking ~timeout_ms:5000 ~coef_bound:Z.one ~depth:2 ~n:2
       unit2_rows
   with
  | Some ([ _; _ ] as fs) ->
      check
        (sprintf "lex: unit coefficients, two levels %s"
           (MuStrat.RankingCheck.str_of_components fs))
        (contains2 fs)
  | _ -> check "lex: unit coefficients, two levels" false);
  check "lex: unit coefficients and depth 1 build none"
    (Option.is_none
       (MuStrat.RankingCheck.lex_ranking ~timeout_ms:5000 ~coef_bound:Z.one ~depth:1
          ~n:2 unit2_rows));
  (* one region alone: a single component *)
  check "lex: one tacas2013d region alone gets one component"
    (match
       MuStrat.RankingCheck.lex_ranking ~timeout_ms:5000 ~depth:3 ~n:3
         [ List.hd_exn tacas_rows ]
     with
    | Some [ _ ] -> true
    | _ -> false);
  (* S (Et3-rec's step) has no linear ranking, so no level can take it *)
  check "lex: Et3-rec's S gets no lexicographic ranking (multiphase only)"
    (Option.is_none
       (MuStrat.RankingCheck.lex_ranking ~timeout_ms:5000 ~depth:3 ~n:3
          [ rows_of s_region ]));
  (* AlternatingGrowReduce's loop over (a1, a2): a1 cycles 0 -> 1 -> 2 -> 0,
     a2 falls by at least 7, then may rise by 2, then by 4.  No one-piece
     lexicographic ranking exists (each component must be constant on the
     loop); two pieces split on a1 do: 3 a2 for a1 <= 0, 3 a2 - 7 a1 + 27
     otherwise. *)
  let av = List.map [ "a1"; "a2" ] ~f:ivar and bv = List.map [ "b1"; "b2" ] ~f:ivar in
  let a1 = vi "a1" and a2 = vi "a2" and b1 = vi "b1" and b2 = vi "b2" in
  let agr =
    [
      Formula.and_of
        [ Formula.leq (T_int.mk_add b2 (i 7)) a2; Formula.gt a2 (i 6);
          Formula.gt b2 (i (-1)); Formula.eq a1 (i 0); Formula.eq b1 (i 1) ];
      Formula.and_of
        [ Formula.geq a2 (T_int.mk_sub b2 (i 2)); Formula.gt a2 (i 0);
          Formula.gt b2 (i 2); Formula.eq a1 (i 1); Formula.eq b1 (i 2) ];
      Formula.and_of
        [ Formula.leq (T_int.mk_sub b2 (i 4)) a2; Formula.gt a2 (i 0);
          Formula.gt b2 (i 4); Formula.eq a1 (i 2); Formula.eq b1 (i 0) ];
    ]
  in
  let agr_rows =
    List.map agr ~f:(fun phi -> Option.value_exn (MuStrat.RankingCheck.region_rows av bv phi))
  in
  let pieces_contain pw =
    List.for_all agr ~f:(fun phi ->
        valid
          (Formula.mk_imply phi
             (MuStrat.RankingCheck.template_order_pieces [ a1; a2 ] [ b1; b2 ]
                (MuStrat.RankingCheck.two_pieces ~n:2 pw))))
  in
  check "piecewise: AlternatingGrowReduce's loop gets no lexicographic ranking of depth 3"
    (Option.is_none
       (MuStrat.RankingCheck.lex_ranking ~timeout_ms:5000 ~depth:3 ~n:2 agr_rows));
  check "piecewise: the hand-built two pieces (3 a2 | 3 a2 - 7 a1 + 27) contain the loop"
    (pieces_contain (0, Z.zero, comp [ 0; 3 ] 0, comp [ -7; 3 ] 27));
  check "piecewise mutant: with 20 for 27 the two pieces do not contain the loop"
    (not (pieces_contain (0, Z.zero, comp [ 0; 3 ] 0, comp [ -7; 3 ] 20)));
  (match
     MuStrat.RankingCheck.piecewise_ranking ~timeout_ms:5000 ~n:2
       ~is_int:(fun _ -> true) agr_rows
   with
  | Some ((p, _, _, _) as pw) ->
      check
        (sprintf "piecewise: built %s, split on x1"
           (MuStrat.RankingCheck.str_of_two_pieces pw))
        (p = 0);
      check "piecewise: the built two pieces contain the loop" (pieces_contain pw)
  | None -> check "piecewise: a two-piece ranking is built for the loop" false);
  check "piecewise: no split without an integer position"
    (Option.is_none
       (MuStrat.RankingCheck.piecewise_ranking ~timeout_ms:5000 ~n:2
          ~is_int:(fun _ -> false) agr_rows));
  (* one piece with an empty discriminator is the one-piece order *)
  check "pieces: one piece with no discriminator is template_order"
    (let fs = [ comp [ 0; 1; 0 ] 0; comp [ 0; 0; 1 ] 0 ] in
     valid
       (Formula.mk_iff
          (MuStrat.RankingCheck.template_order xt yt fs)
          (MuStrat.RankingCheck.template_order_pieces xt yt [ ([], fs) ])));
  (* Opponent strategy values kept as variables
     ([chain_pair_regions_free_opponent_values]).  tacas2013d's three step
     shapes, guards x1, x2, x3 >= 1: A x1--; B x2-- with x3 := anything;
     C x3-- with x1 := anything.  With the opponent's havoc pinned to its
     current constant 0 (B: y3 = 0, C: y1 = 0) one linear function ranks all
     three; with the havoc free none does, and (x2, x3, x1) contains them. *)
  let x1 = vi "x1" and x2 = vi "x2" and x3 = vi "x3" in
  let y1 = vi "y1" and y2 = vi "y2" and y3 = vi "y3" in
  let guard = [ Formula.geq x1 (i 1); Formula.geq x2 (i 1); Formula.geq x3 (i 1) ] in
  let dec t = T_int.mk_sub t (i 1) in
  let step_a = Formula.and_of (guard @ [ Formula.eq y1 (dec x1); Formula.eq y2 x2; Formula.eq y3 x3 ]) in
  let freed_b = Formula.and_of (guard @ [ Formula.eq y1 x1; Formula.eq y2 (dec x2) ]) in
  let freed_c = Formula.and_of (guard @ [ Formula.eq y2 x2; Formula.eq y3 (dec x3) ]) in
  let pinned_b = Formula.and_of [ freed_b; Formula.eq y3 (i 0) ] in
  let pinned_c = Formula.and_of [ freed_c; Formula.eq y1 (i 0) ] in
  let freed = [ step_a; freed_b; freed_c ] and pinned = [ step_a; pinned_b; pinned_c ] in
  let rows phis = List.map phis ~f:rows_of in
  check "freed: each pinned shape implies its freed shape (dropping a conjunct widens)"
    (List.for_all2_exn pinned freed ~f:(fun p f -> valid (Formula.mk_imply p f)));
  check "freed: a freed shape holds a pair its pinned shape excludes (havoc 5)"
    (valid
       (Formula.mk_imply
          (Formula.and_of [ Formula.eq x1 (i 2); Formula.eq x2 (i 2); Formula.eq x3 (i 2);
                            Formula.eq y1 (i 2); Formula.eq y2 (i 1); Formula.eq y3 (i 5) ])
          (Formula.and_of [ freed_b; Formula.mk_neg pinned_b ])));
  (match MuStrat.RankingCheck.lex_ranking ~timeout_ms:5000 ~depth:1 ~n:3 (rows pinned) with
  | Some fs ->
      check
        (sprintf "freed: the pinned shapes get one linear ranking %s"
           (MuStrat.RankingCheck.str_of_components fs))
        (List.for_all pinned ~f:(contains fs))
  | None -> check "freed: the pinned shapes get one linear ranking" false);
  check "freed: the freed shapes get no linear ranking"
    (Option.is_none
       (MuStrat.RankingCheck.lex_ranking ~timeout_ms:5000 ~depth:1 ~n:3 (rows freed)));
  check "freed: the order of (x2, x3, x1) contains the three freed shapes"
    (List.for_all freed
       ~f:(contains [ comp [ 0; 1; 0 ] 0; comp [ 0; 0; 1 ] 0; comp [ 1; 0; 0 ] 0 ]));
  check "freed mutant: the order of (x3, x2, x1) does not contain them"
    (not
       (List.for_all freed
          ~f:(contains [ comp [ 0; 0; 1 ] 0; comp [ 0; 1; 0 ] 0; comp [ 1; 0; 0 ] 0 ])));
  (match
     MuStrat.RankingCheck.lex_ranking ~timeout_ms:5000 ~coef_bound:Z.one ~depth:3 ~n:3
       (rows freed)
   with
  | Some fs ->
      check
        (sprintf "freed: the unit-coefficient construction builds %s, containing them"
           (MuStrat.RankingCheck.str_of_components fs))
        (List.length fs = 3 && List.for_all freed ~f:(contains fs))
  | None -> check "freed: the unit-coefficient construction builds a ranking" false);
  (* [FreedValues.tag]: a key [K(x, r)] with the terms [r = 1] and [r = x + 2]
     occurring only as [not K(a, r)] is tagged, one tag per term, each
     defined by its term; a key occurring positively is left alone. *)
  let sx = (Ident.Tvar "fx", Logic.IntTerm.SInt) and sr = (Ident.Tvar "fr", Logic.IntTerm.SInt) in
  let kk = Ident.Tvar "K_freed" and kp = Ident.Tvar "K_pos" and rr = Ident.Tvar "R_freed" in
  let kq = Ident.Tvar "K_query" and pp = Ident.Tvar "P_freed" in
  let is_pred v = Ident.tvar_equal v rr || Ident.tvar_equal v pp in
  let to_l phi = Logic.ExtTerm.of_old_formula phi in
  let term1 = to_l (Formula.eq (vi "fr") (i 1)) in
  let term2 = to_l (Formula.eq (vi "fr") (T_int.mk_add (vi "fx") (i 2))) in
  let strat =
    Map.Poly.of_alist_exn
      [ (kk, ([ sx; sr ], Set.Poly.of_list [ term1; term2 ]));
        (kp, ([ sx; sr ], Set.Poly.of_list [ term1 ]));
        (kq, ([ sx; sr ], Set.Poly.of_list [ term1; term2 ])) ]
  in
  let a = Logic.ExtTerm.mk_var (Ident.Tvar "fa") and y = Logic.ExtTerm.mk_var (Ident.Tvar "fy") in
  let uni = Map.Poly.of_alist_exn
      [ (Ident.Tvar "fa", Logic.IntTerm.SInt); (Ident.Tvar "fy", Logic.IntTerm.SInt) ] in
  (* in CHC form (the problem's predicates negated) [P(a) <= K(a, y) /\ R(y)]:
     a clause with a head, where a chain segment can use the instance *)
  let clause_neg =
    Logic.BoolTerm.or_of
      [ Logic.BoolTerm.neg_of (Logic.ExtTerm.mk_var_app pp [ a ]);
        Logic.BoolTerm.neg_of (Logic.ExtTerm.mk_var_app kk [ a; y ]);
        Logic.ExtTerm.mk_var_app rr [ y ] ]
  in
  (* [false <= K_query(a, y) /\ R(y)]: a query, which no region reads *)
  let clause_query =
    Logic.BoolTerm.or_of
      [ Logic.BoolTerm.neg_of (Logic.ExtTerm.mk_var_app kq [ a; y ]);
        Logic.ExtTerm.mk_var_app rr [ y ] ]
  in
  let clause_pos =
    Logic.BoolTerm.or_of
      [ Logic.ExtTerm.mk_var_app kp [ a; y ]; Logic.ExtTerm.mk_var_app rr [ y ] ]
  in
  let strat', defs, tag_senv =
    MuStrat.FreedValues.tag
      ~dedup:(fun _ terms -> Set.to_list terms)
      ~taken:(fun _ -> false) ~is_pred
      [ (uni, clause_neg); (uni, clause_pos); (uni, clause_query) ] strat
  in
  check "tag: two tags for the key occurring only negatively, none for the positive one"
    (Map.Poly.length tag_senv = 2 && List.length defs = 2
     && Set.equal (snd (Map.Poly.find_exn strat' kp)) (snd (Map.Poly.find_exn strat kp)));
  (* sharing: two keys with the same term over different parameters get one
     tag, which keeps only the parameters the term mentions *)
  let ks1 = Ident.Tvar "K_share1" and ks2 = Ident.Tvar "K_share2" in
  let sw = (Ident.Tvar "fw", Logic.IntTerm.SInt) in
  let strat_sh =
    Map.Poly.of_alist_exn
      [ (ks1, ([ sx; sr ], Set.Poly.of_list [ term1 ]));
        (ks2, ([ sx; sw; sr ], Set.Poly.of_list [ term1; term2 ])) ]
  in
  let clause_of k args =
    Logic.BoolTerm.or_of
      [ Logic.BoolTerm.neg_of (Logic.ExtTerm.mk_var_app pp [ a ]);
        Logic.BoolTerm.neg_of (Logic.ExtTerm.mk_var_app k (args @ [ y ]));
        Logic.ExtTerm.mk_var_app rr [ y ] ]
  in
  let strat_sh', defs_sh, senv_sh =
    MuStrat.FreedValues.tag
      ~dedup:(fun _ terms -> Set.to_list terms)
      ~taken:(fun _ -> false) ~is_pred
      [ (uni, clause_of ks1 [ a ]); (uni, clause_of ks2 [ a; a ]) ] strat_sh
  in
  let tag_arities k =
    List.map (Set.to_list (snd (Map.Poly.find_exn strat_sh' k))) ~f:(fun t ->
        let v, args = Logic.Term.let_var_app t in
        (Ident.name_of_tvar v, List.length args))
  in
  check "tag: the same term of two keys shares one tag of the parameters it mentions"
    (Map.Poly.length senv_sh = 2 && List.length defs_sh = 2
     && (match (tag_arities ks1, List.sort ~compare:Stdlib.compare (tag_arities ks2)) with
        | [ (n1, 1) ], [ (m1, a1); (m2, a2) ] ->
            (* [r = 1] is unary and shared; [r = x + 2] keeps [x] *)
            List.mem [ (m1, a1); (m2, a2) ] (n1, 1) ~equal:Stdlib.( = )
            && List.mem [ a1; a2 ] 2 ~equal:Int.equal
        | _ -> false));
  check "tag: a key stated only in a query is left to the plain substitution"
    (Set.equal (snd (Map.Poly.find_exn strat' kq)) (snd (Map.Poly.find_exn strat kq)));
  check "has_head: a negated problem predicate is a head, a positive one a premise"
    (MuStrat.FreedValues.has_head ~is_pred clause_neg
     && (not (MuStrat.FreedValues.has_head ~is_pred clause_query))
     && not (MuStrat.FreedValues.has_head ~is_pred
               (Logic.BoolTerm.neg_of (Logic.ExtTerm.mk_var_app kk [ a; y ]))));
  check "has_head: a predicate under a quantifier counts as a head (the test errs towards true)"
    (MuStrat.FreedValues.has_head ~is_pred
       (Logic.BoolTerm.forall [ (Ident.Tvar "fz", Logic.IntTerm.SInt) ]
          (Logic.ExtTerm.mk_var_app rr [ Logic.ExtTerm.mk_var (Ident.Tvar "fz") ])));
  check "tag: every tag is recorded and its term set is the tag applications"
    (Map.Poly.for_alli tag_senv ~f:(fun ~key ~data:_ ->
         MuStrat.FreedValues.is_tag (Ident.name_of_tvar key))
     && Set.for_all (snd (Map.Poly.find_exn strat' kk)) ~f:(fun t ->
            match Logic.Term.let_apps t with
            | Logic.Var (v, _), _ :: _ -> Map.Poly.mem tag_senv v
            | _ -> false));
  let ready = Atomic.make 0 and go = Atomic.make false in
  let tag_worker () =
    Domain.spawn (fun () ->
        ignore (Atomic.fetch_and_add ready 1 : int);
        while not (Atomic.get go) do
          Domain.cpu_relax ()
        done;
        List.init 25 ~f:(fun _ ->
            let _, _, senv =
              MuStrat.FreedValues.tag
                ~dedup:(fun _ terms -> Set.to_list terms)
                ~taken:(fun _ -> false) ~is_pred
                [ (uni, clause_neg) ] strat
            in
            Map.Poly.key_set senv))
  in
  let workers = List.init 4 ~f:(fun _ -> tag_worker ()) in
  while Atomic.get ready < List.length workers do
    Domain.cpu_relax ()
  done;
  Atomic.set go true;
  let concurrent_tags =
    Set.Poly.union_list (List.concat_map workers ~f:Domain.join)
  in
  check "tag: concurrent builders register every fresh tag"
    (Set.length concurrent_tags = 200
    && Set.for_all concurrent_tags ~f:(fun key ->
           MuStrat.FreedValues.is_tag (Ident.name_of_tvar key)));
  (* each definition, with its tag read as the relation it defines, is the
     defining term: the definition [not t \/ T(x, r)] is valid under
     [T := t], and fails under [T := false] where [t] is satisfiable *)
  let defs_exact =
    List.for_all defs ~f:(fun (senv, def) ->
        let tag_app =
          List.find_exn (Logic.BoolTerm.disjuncts_of def) ~f:(fun d ->
              match Logic.Term.let_apps d with
              | Logic.Var (v, _), _ -> Map.Poly.mem tag_senv v
              | _ -> false)
        in
        let tag, targs = Logic.Term.let_var_app tag_app in
        (* a tag keeps only the parameters its term mentions, the result
           last: read [t] over the tag's own parameters by position *)
        let tvars =
          List.map targs ~f:(fun a ->
              match Logic.Term.let_var a with v, _ -> v)
        in
        let originals =
          if List.length tvars = 1 then [ fst sr ] else [ fst sx; fst sr ]
        in
        let under t =
          valid
            (Logic.ExtTerm.to_old_fml Map.Poly.empty senv
               (Logic.ExtTerm.subst
                  (Map.Poly.singleton tag
                     (Logic.ExtTerm.mk_lambda
                        (List.map tvars ~f:(fun v -> (v, Logic.IntTerm.SInt)))
                        (Logic.ExtTerm.rename
                           (Map.Poly.of_alist_exn (List.zip_exn originals tvars))
                           t)))
                  def))
        in
        List.exists [ term1; term2 ] ~f:under
        && not (under (Logic.BoolTerm.mk_bool false)))
  in
  check "tag: each definition is valid exactly under its tag read as its term" defs_exact;
  (* Long plays: the chain pairs of a segment are quadratic in its length.
     [ChainPairs.transitive_reduction] keeps a subset with the same
     transitive closure, which every ranking template instance (transitive)
     contains exactly when it contains all pairs; [window_ancestors] pairs a
     visit only with its nearest earlier visits when pairs become regions. *)
  (let check name ok =
     if ok then (incr oks; printf "ok   long play: %s\n" name)
     else (incr fails; printf "FAIL long play: %s\n" name)
   in
   let closure pairs =
     (* the transitive closure of a finite graph, by iteration *)
     let rec go s =
       let s' =
         Set.fold s ~init:s ~f:(fun acc (a, b) ->
             Set.fold s ~init:acc ~f:(fun acc (c, d) ->
                 if Stdlib.( = ) b c then Set.add acc (a, d) else acc))
       in
       if Set.length s' = Set.length s then s else go s'
     in
     go (Set.Poly.of_list pairs)
   in
   (* the pairs of one segment visiting [states] top first, as the region
      construction reads them: each visit with the earlier visits
      [window_ancestors] keeps *)
   let segment_pairs ~window states =
     List.fold states ~init:([], []) ~f:(fun (acc, ancestors) st ->
         ( acc
           @ List.map
               (MuStrat.ChainPairs.window_ancestors ~window ~equal:Stdlib.( = )
                  st ancestors)
               ~f:(fun a -> (a, st)),
           st :: ancestors ))
     |> fst
   in
   let len = 100 in
   let play = List.init len ~f:(fun k -> len - k) in
   let all = segment_pairs ~window:0 play in
   check "window 0 asks every pair (4950)" (List.length all = len * (len - 1) / 2);
   let w1 = segment_pairs ~window:1 play and w3 = segment_pairs ~window:3 play in
   check "window 1 asks the 99 adjacent pairs" (List.length w1 = len - 1);
   check "window 3 asks at most 3 pairs per visit" (List.length w3 <= 3 * (len - 1));
   check "windowed pairs are chain pairs"
     (List.for_all (w1 @ w3) ~f:(List.mem all ~equal:Stdlib.( = )));
   check "the adjacent pairs' closure is every pair"
     (Set.equal (closure w1) (Set.Poly.of_list all));
   (* a stutter (a visit repeating its predecessor's state) does not break
      the chain: the next visit is paired across it *)
   let stutter = [ 5; 4; 4; 3; 2; 2; 2; 1 ] in
   check "a stutter is skipped before the window counts"
     (Set.equal
        (closure (segment_pairs ~window:1 stutter))
        (Set.filter
           (Set.Poly.of_list (segment_pairs ~window:0 stutter))
           ~f:(fun (a, b) -> a <> b)));
   (* the window is kept for a play asking more pairs than the bound and
      dropped (0, every pair a region) for one asking at most that many;
      the count is not forced when it cannot matter *)
   let ew ~window ~min_pairs n =
     MuStrat.ChainPairs.effective_window ~window ~min_pairs ~pairs:(lazy n)
   in
   let forced = ref false in
   let untouched =
     lazy
       (forced := true;
        0)
   in
   check "min_pairs 0 keeps the window, without counting"
     (MuStrat.ChainPairs.effective_window ~window:1 ~min_pairs:0
        ~pairs:untouched
     = 1
     && not !forced);
   check "window 0 stays 0 under any bound, without counting"
     (MuStrat.ChainPairs.effective_window ~window:0 ~min_pairs:64
        ~pairs:untouched
     = 0
     && not !forced);
   check "a short play (6 pairs, bound 64) gets every pair as a region"
     (ew ~window:1 ~min_pairs:64 6 = 0);
   check "a play at the bound gets every pair as a region"
     (ew ~window:2 ~min_pairs:64 64 = 0);
   check "a long play (4950 pairs, bound 64) keeps the window"
     (ew ~window:1 ~min_pairs:64 (List.length all) = 1
     && ew ~window:3 ~min_pairs:64 65 = 3);
   let red = MuStrat.ChainPairs.transitive_reduction all in
   check "the reduction of a long play's pairs is its 99 adjacent pairs"
     (Set.equal (Set.Poly.of_list red) (Set.Poly.of_list w1));
   (* random acyclic graphs (edges from a larger to a smaller number) *)
   let rng = Random.State.make [| 7 |] in
   let random_ok = ref true and random_minimal = ref true in
   for _ = 1 to 200 do
     let n = 2 + Random.State.int rng 12 in
     let pairs =
       List.init (Random.State.int rng 40) ~f:(fun _ ->
           let a = Random.State.int rng n and b = Random.State.int rng n in
           (max a b, min a b))
       |> List.filter ~f:(fun (a, b) -> a <> b)
     in
     let red = MuStrat.ChainPairs.transitive_reduction pairs in
     if
       not
         (List.for_all red ~f:(List.mem pairs ~equal:Stdlib.( = ))
         && Set.equal (closure red) (closure pairs))
     then random_ok := false;
     (* no kept pair is implied by the others: dropping any one changes the
        closure (so a reduction that dropped one pair more would be caught) *)
     List.iter red ~f:(fun p ->
         let others = List.filter red ~f:(fun q -> not (Stdlib.( = ) p q)) in
         if Set.mem (closure others) p then random_minimal := false)
   done;
   check "random DAGs: the reduction is a subset with the same closure" !random_ok;
   (* the reduction as it was first written: every state's reach the union
      over all its successors, states compared inside polymorphic sets.  The
      numbered, topologically ordered version must return the very same list
      (same pairs, same order) on every graph, cyclic ones included *)
   let reference pairs =
     let pairs = List.dedup_and_sort ~compare:Stdlib.compare pairs in
     let succs =
       List.fold pairs ~init:Map.Poly.empty ~f:(fun m (a, b) ->
           Map.Poly.update m a ~f:(function None -> [ b ] | Some l -> b :: l))
     in
     let succs_of s = Option.value ~default:[] (Map.Poly.find succs s) in
     let reach = Hashtbl.Poly.create () in
     let on_path = Hash_set.Poly.create () in
     let exception Cyclic in
     let rec reach_of s =
       match Hashtbl.find reach s with
       | Some r -> r
       | None ->
           if Hash_set.mem on_path s then raise Cyclic;
           Hash_set.add on_path s;
           let r =
             List.fold (succs_of s) ~init:Set.Poly.empty ~f:(fun acc c ->
                 Set.union (Set.add acc c) (reach_of c))
           in
           Hash_set.remove on_path s;
           Hashtbl.set reach ~key:s ~data:r;
           r
     in
     match List.iter pairs ~f:(fun (a, _) -> ignore (reach_of a)) with
     | exception Cyclic -> pairs
     | () ->
         List.filter pairs ~f:(fun (a, b) ->
             not
               (List.exists (succs_of a) ~f:(fun c ->
                    (not (Stdlib.( = ) c b)) && Set.mem (reach_of c) b)))
   in
   let same_ok = ref true and cyclic_ok = ref true in
   for k = 1 to 400 do
     let n = 2 + Random.State.int rng 15 in
     let pairs =
       List.init (Random.State.int rng 60) ~f:(fun _ ->
           let a = Random.State.int rng n and b = Random.State.int rng n in
           (* every fourth graph may have cycles and self-loops *)
           if k % 4 = 0 then (a, b) else (max a b, min a b))
       |> List.filter ~f:(fun (a, b) -> k % 4 = 0 || a <> b)
       (* states that are lists, as plays' states are *)
       |> List.map ~f:(fun (a, b) -> ([ a; a * 7 ], [ b; b * 7 ]))
     in
     if
       not
         (Stdlib.( = ) (MuStrat.ChainPairs.transitive_reduction pairs)
            (reference pairs))
     then same_ok := false;
     (* [reduce_if_acyclic] is [None] exactly on a graph with a cycle: some
        state reaches itself in the closure *)
     let cyclic =
       Set.exists (closure pairs) ~f:(fun (a, b) -> Stdlib.( = ) a b)
     in
     if
       not
         (Bool.equal cyclic
            (Option.is_none (MuStrat.ChainPairs.reduce_if_acyclic pairs)))
     then cyclic_ok := false;
     (* [dedup_and_sort] is [List.dedup_and_sort], sorted input or not *)
     if
       not
         (Stdlib.( = )
            (MuStrat.ChainPairs.dedup_and_sort pairs)
            (List.dedup_and_sort ~compare:Stdlib.compare pairs)
         && Stdlib.( = )
              (MuStrat.ChainPairs.dedup_and_sort
                 (List.dedup_and_sort ~compare:Stdlib.compare pairs))
              (List.dedup_and_sort ~compare:Stdlib.compare pairs))
     then same_ok := false
   done;
   check "random graphs: reduce_if_acyclic is None exactly on a cycle" !cyclic_ok;
   check "random graphs: the reduction equals the first-written one, list for list"
     !same_ok;
   (* a deterministic play's chain segment: all ordered pairs of 300 visits *)
   let chain = List.init 300 ~f:(fun i -> [ 300 - i ]) in
   let rec all_pairs = function
     | [] -> []
     | x :: rest -> List.map rest ~f:(fun y -> (x, y)) @ all_pairs rest
   in
   let red300 = MuStrat.ChainPairs.transitive_reduction (all_pairs chain) in
   check "a 300-visit chain (44850 pairs) reduces to its 299 adjacent pairs"
     (List.length red300 = 299
     && List.for_all red300 ~f:(function
          | [ a ], [ b ] -> a = b + 1
          | _ -> false));
   check "random DAGs: the reduction is minimal" !random_minimal;
   (* mutant: dropping one more pair loses the closure *)
   check "mutant: a reduction missing one adjacent pair has a smaller closure"
     (not (Set.equal (closure (List.tl_exn red)) (Set.Poly.of_list all)));
   let cyclic = [ (1, 2); (2, 3); (3, 1); (3, 0) ] in
   check "a cyclic graph is returned as it is"
     (Stdlib.( = )
        (MuStrat.ChainPairs.transitive_reduction cyclic)
        (List.dedup_and_sort ~compare:Stdlib.compare cyclic));
   (* the exactness of the reduction rests on transitivity: the step
      relation y = x - 1 contains the adjacent pairs and not (3, 1) *)
   check "a non-transitive relation containing the reduction can miss a pair"
     (let step (a, b) = b = a - 1 in
      List.for_all (MuStrat.ChainPairs.transitive_reduction [ (3, 2); (2, 1); (3, 1) ])
        ~f:step
      && not (step (3, 1)));
   (* every instance of the ranking template is transitive: three pieces,
      three components, discriminators and rank terms free (each a state
      position of its own, so the values at three states are arbitrary) *)
   let np = 3 and nl = 3 in
   let width = np + (np * nl) in
   let unit p = (List.init width ~f:(fun q -> if q = p then Z.one else Z.zero), Z.zero) in
   let pieces =
     List.init np ~f:(fun pi ->
         ([ unit pi ], List.init nl ~f:(fun k -> unit (np + (pi * nl) + k))))
   in
   let template_transitive sort =
     let st name = List.init width ~f:(fun q -> Term.mk_var (Ident.Tvar (sprintf "%s%d" name q)) sort) in
     let x = st "tx" and y = st "ty" and z = st "tz" in
     let w a b = MuStrat.RankingCheck.template_order_pieces a b pieces in
     Z3Smt.Z3interface.is_valid ~timeout:(Some 20000) ~id:None (get_fenv ())
       (Formula.mk_imply (Formula.and_of [ w x y; w y z ]) (w x z))
   in
   check "every 3-piece, 3-component template instance is transitive (Int)"
     (template_transitive T_int.SInt);
   check "every 3-piece, 3-component template instance is transitive (Real)"
     (template_transitive T_real.SReal);
   (* mutant: asking ldec of SOME piece at the lower state instead of every
      one is not transitive *)
   check "mutant: some-piece-at-y instead of every piece is not transitive"
     (let st name = List.init width ~f:(fun q -> Term.mk_var (Ident.Tvar (sprintf "%s%d" name q)) T_int.SInt) in
      let x = st "mx" and y = st "my" and z = st "mz" in
      let w a b =
        Formula.or_of
          (List.concat_map pieces ~f:(fun (di, fi) ->
               List.map pieces ~f:(fun (dj, fj) ->
                   (* piece i at a, piece j at b, ldec between them: the
                      one-piece order over the concatenated components *)
                   let disc ts d =
                     Formula.and_of
                       (List.map d ~f:(fun (cs, _) ->
                            Formula.geq
                              (T_int.mk_sum (T_int.zero ())
                                 (List.map2_exn cs ts ~f:(fun c t -> T_int.mk_mul (T_int.mk_int c) t)))
                              (T_int.zero ())))
                   in
                   let pick ts fs =
                     List.map fs ~f:(fun (cs, _) ->
                         T_int.mk_sum (T_int.zero ())
                           (List.map2_exn cs ts ~f:(fun c t -> T_int.mk_mul (T_int.mk_int c) t)))
                   in
                   let fx = pick a fi and fy = pick b fj in
                   let one_piece =
                     MuStrat.RankingCheck.template_order fx fy
                       (List.init nl ~f:(fun l ->
                            ( List.init nl ~f:(fun q -> if q = l then Z.one else Z.zero),
                              Z.zero )))
                   in
                   Formula.and_of [ disc a di; disc b dj; one_piece ])))
      in
      not
        (Z3Smt.Z3interface.is_valid ~timeout:(Some 20000) ~id:None (get_fenv ())
           (Formula.mk_imply (Formula.and_of [ w x y; w y z ]) (w x z)))));
  (* The regions of a composed ground-goal play (split_ground_clause_heads,
     chain_pair_lex_candidate_skip_covered_pairs).  The two-phase loop
     [U x y]: exit when [x < 0]; [x] rises while [y <= 50] and falls above,
     [y] rising every step; the goal asks [U(1, 1)] and [U(0, 52)].  Each
     consecutive step of the derivation [GroundGoals] composes is projected
     onto its two states as a chain-pair region is, from the clause the
     counter-play states at the node. *)
  (let check name ok =
     if ok then (incr oks; printf "ok   heads %s\n" name)
     else (incr fails; printf "FAIL heads %s\n" name)
   in
   let module G = MuStrat.GroundGoals in
   let int = T_int.SInt in
   let u = Ident.Pvar "U_I_" in
   let x = vi "x" and y = vi "y" in
   let senv = [ (Ident.Tvar "x", int); (Ident.Tvar "y", int) ] in
   let uat args = (u, [ int; int ], args) in
   let step dx guard =
     {
       G.senv;
       head = Some (uat [ x; y ]);
       body = [ uat [ T_int.mk_add x (i dx); T_int.mk_add y (i 1) ] ];
       constr = Formula.and_of [ Formula.geq x (i 0); guard ];
     }
   in
   let clauses =
     [
       { G.senv; head = Some (uat [ x; y ]); body = []; constr = Formula.lt x (i 0) };
       step 1 (Formula.leq y (i 50));
       step (-1) (Formula.gt y (i 50));
       {
         G.senv = [];
         head = None;
         body = [ uat [ i 1; i 1 ]; uat [ i 0; i 52 ] ];
         constr = Formula.mk_true ();
       };
     ]
   in
   match G.split ~ask:G.ask_z3 ~budget:5000 clauses with
   | G.Derived { root; _ } ->
       (* every consecutive step (a node of [U_I_] over its [U_I_] child) *)
       let rec steps (n : G.node) =
         List.concat_map n.children ~f:(fun (c : G.node) ->
             (if
                Ident.pvar_equal n.pvar u && Ident.pvar_equal c.pvar u
              then [ (n, c) ]
              else [])
             @ steps c)
       in
       let steps = steps root in
       let gx = [ (Ident.Tvar "gx0", int); (Ident.Tvar "gx1", int) ]
       and gy = [ (Ident.Tvar "gy0", int); (Ident.Tvar "gy1", int) ] in
       let var (v, s) = Term.mk_var v s in
       (* the step's region from the clause stated at [n], as
          [chain_regions_of] builds one: the clause's variables renamed apart,
          its head's arguments equal to [gx], its premise's to [gy], its pure
          conjuncts kept, projected onto [gx @ gy] at the play's values *)
       let region ~own_heads ((n : G.node), (c : G.node)) =
         let phi = G.stated_clause ~own_heads n in
         let senv, body =
           if Formula.is_forall phi then
             let senv, body, _ = Formula.let_forall phi in
             (senv, body)
           else ([], phi)
         in
         let body =
           Formula.rename
             (Map.Poly.of_alist_exn
             @@ List.map senv ~f:(fun (v, _) ->
                 (v, Ident.mk_fresh_tvar ~prefix:(Some "TC_") ())))
             body
         in
         let ant, con, _ = Formula.let_imply body in
         let args_of phi =
           match fst (Formula.let_atom phi) with
           | Atom.App (_, args, _) -> args
           | _ -> []
         in
         let prems, pure =
           List.partition_tf (Formula.conjuncts_list_of ant) ~f:(fun phi ->
               Formula.is_atom phi && Atom.is_pvar_app (fst (Formula.let_atom phi)))
         in
         let eqs ts vs = List.map2_exn ts vs ~f:(fun t v -> Formula.eq t (var v)) in
         let phi =
           Formula.and_of
             (eqs (args_of con) gx
             @ List.concat_map prems ~f:(fun p -> eqs (args_of p) gy)
             @ pure)
         in
         let model =
           Map.Poly.of_alist_exn
             (List.map2_exn gx n.args ~f:(fun (v, _) t -> (v, t))
             @ List.map2_exn gy c.args ~f:(fun (v, _) t -> (v, t)))
         in
         MuStrat.MbpRegion.project ~model ~kept:(gx @ gy) phi
       in
       let linear r =
         Stdlib.( = )
           (MuStrat.RankingCheck.region_has_linear_ranking gx gy r)
           (Some true)
       in
       let own = List.map steps ~f:(region ~own_heads:true) in
       let old = List.map steps ~f:(region ~own_heads:false) in
       check
         (sprintf "the play has %d steps, each with a region under own heads"
            (List.length steps))
         (List.length steps > 100 && List.for_all own ~f:Option.is_some);
       check "under own heads every step's region has a linear ranking"
         (List.for_all own ~f:(Option.value_map ~default:false ~f:linear));
       (* the defect the field repairs: with the conclusion as the head, the
          upper state is pinned to the play's point and the lower one keeps
          only the guard's bound, which no linear ranking orders *)
       check "with the conclusion as the head some step's region has none"
         (List.exists old ~f:(function
           | Some r -> not (linear r)
           | None -> false));
       (* each own-head region implies the step relation of its clause: the
          later state is the earlier one moved by one step *)
       let implies_step r =
         let x0 = var (List.nth_exn gx 0) and y0 = var (List.nth_exn gx 1)
         and x1 = var (List.nth_exn gy 0) and y1 = var (List.nth_exn gy 1) in
         Z3Smt.Z3interface.is_valid ~timeout:(Some 5000) ~id:None (get_fenv ())
           (Formula.mk_imply r
              (Formula.and_of
                 [
                   Formula.eq y1 (T_int.mk_add y0 (i 1));
                   Formula.geq x0 (i 0);
                   Formula.or_of
                     [
                       Formula.and_of
                         [ Formula.leq y0 (i 50); Formula.eq x1 (T_int.mk_add x0 (i 1)) ];
                       Formula.and_of
                         [ Formula.gt y0 (i 50); Formula.eq x1 (T_int.mk_sub x0 (i 1)) ];
                     ];
                 ]))
       in
       let distinct =
         List.filter_opt own
         |> List.map ~f:(fun r -> (Formula.str_of r, r))
         |> List.dedup_and_sort ~compare:(fun (a, _) (b, _) -> String.compare a b)
         |> List.map ~f:snd
       in
       check
         (sprintf "the %d distinct own-head regions imply the loop's step"
            (List.length distinct))
         (List.for_all distinct ~f:implies_step);
       (* every play pair is a point of some region: the premise of leaving
          such pairs out of the lexicographic construction *)
       let holds r ((n : G.node), (c : G.node)) =
         Formula.is_true @@ Evaluator.simplify
         @@ Formula.subst
              (Map.Poly.of_alist_exn
                 (List.map2_exn (gx @ gy) (n.args @ c.args) ~f:(fun (v, _) t -> (v, t))))
              r
       in
       check "every play pair is held by some region"
         (List.for_all steps ~f:(fun p -> List.exists distinct ~f:(fun r -> holds r p)));
       let rows =
         List.filter_map distinct ~f:(MuStrat.RankingCheck.region_rows gx gy)
       in
       check "no linear function ranks the regions together (depth 1)"
         (Option.is_none (MuStrat.RankingCheck.lex_ranking ~coef_bound:Z.one ~depth:1 ~n:2 rows));
       (match MuStrat.RankingCheck.lex_ranking ~coef_bound:Z.one ~depth:3 ~n:2 rows with
        | Some fs ->
            let order a b =
              MuStrat.RankingCheck.template_order (List.map a ~f:var) (List.map b ~f:var) fs
            in
            check
              (sprintf "the regions alone give a lexicographic ranking %s"
                 (MuStrat.RankingCheck.str_of_components fs))
              (List.length fs >= 2);
            (* it contains every pair left out of its construction *)
            check "that ranking contains every play pair"
              (List.for_all steps ~f:(fun p -> holds (order gx gy) p))
        | None -> check "the regions alone give a lexicographic ranking" false)
   | _ -> check "the ground goals of the two-phase loop are derived" false);
  ignore (c, c3);
  (* The LP candidate's cheaper questions and the single linear ranking past
     the template's bounds (MuStrat's [chain_pair_lex_candidate_direct_points],
     [chain_pair_lex_candidate_single_first],
     [chain_pair_lex_candidate_linear_above]).  A ground chain pair read as a
     region is one integer point; stating each implication about it by its
     value there must leave every linear question's answer as it was, so the
     greedy construction keeps the same regions at every level and returns
     the same number of components. *)
  (let check name ok =
     if ok then incr oks
     else (
       incr fails;
       printf "FAIL %s\n" name)
   in
   let ivar n = (Ident.Tvar n, T_int.SInt) in
   let var (v, s) = Term.mk_var v s in
   let names pre k = List.init k ~f:(fun j -> ivar (sprintf "%s%d" pre (j + 1))) in
   let point_rows gx gy (a, b) =
     Option.value_exn
       (MuStrat.RankingCheck.region_rows gx gy
          (Formula.and_of
             (List.map2_exn (gx @ gy) (a @ b) ~f:(fun v k -> Formula.eq (var v) (i k)))))
   in
   let holds gx gy fs (a, b) =
     Formula.is_true @@ Evaluator.simplify
     @@ Formula.subst
          (Map.Poly.of_alist_exn
             (List.map2_exn (gx @ gy) (a @ b) ~f:(fun (v, _) k -> (v, i k))))
          (MuStrat.RankingCheck.template_order (List.map gx ~f:var)
             (List.map gy ~f:var) fs)
   in
   (* integer_point *)
   let gx = names "px" 2 and gy = names "py" 2 in
   let r = point_rows gx gy ([ 3; -1 ], [ 2; 0 ]) in
   check "integer_point: a pair's equalities are its point"
     (Stdlib.( = ) (MuStrat.RankingCheck.integer_point ~n:2 r)
        (Some (List.map [ 3; -1; 2; 0 ] ~f:Z.of_int)));
   check "integer_point: a row excluding the point leaves no point (empty region)"
     (Option.is_none
        (MuStrat.RankingCheck.integer_point ~n:2
           (r @ [ (List.map [ 1; 0; 0; 0 ] ~f:Z.of_int, Z.of_int 2) ])));
   check "integer_point: a region that is not one point"
     (Option.is_none
        (MuStrat.RankingCheck.integer_point ~n:2
           (List.filteri r ~f:(fun j _ -> j <> 0))));
   (* exceeds_bound: the template's two measures *)
   let comp ks c = (List.map ks ~f:Z.of_int, Z.of_int c) in
   let b3 = Z.of_int 3 in
   check "exceeds_bound: coefficient 1024" (MuStrat.RankingCheck.exceeds_bound b3 (comp [ 1024; 0 ] 0));
   check "exceeds_bound: four unit coefficients sum past 3"
     (MuStrat.RankingCheck.exceeds_bound b3 (comp [ 1; -1; 1; 1 ] 0));
   check "exceeds_bound: constant 4" (MuStrat.RankingCheck.exceeds_bound b3 (comp [ 0; 1 ] (-4)));
   check "exceeds_bound: -2 x + 3 is within 3"
     (not (MuStrat.RankingCheck.exceeds_bound b3 (comp [ 0; -2 ] 3)));
   (* random point sets: Farkas and direct questions, and the first-question
      options, agree on every construction *)
   let st = Random.State.make [| 20261015 |] in
   let t_farkas = ref 0. and t_direct = ref 0. in
   let timed r f =
     let t = Common.PhaseTime.now () in
     let v = f () in
     r := !r +. (Common.PhaseTime.now () -. t);
     v
   in
   let len = Option.map ~f:List.length in
   for trial = 1 to 40 do
     let n = 2 + Random.State.int st 2 in
     let m = 3 + Random.State.int st 8 in
     let gx = names "qx" n and gy = names "qy" n in
     let state () = List.init n ~f:(fun _ -> Random.State.int st 9 - 4) in
     (* half chains along the first position, so that rankings exist *)
     let pairs =
       if trial % 2 = 0 then
         List.init m ~f:(fun k ->
             let a = state () and b = state () in
             ((m - k) :: List.tl_exn a, (m - k - 1 - Random.State.int st 2) :: List.tl_exn b))
       else List.init m ~f:(fun _ -> (state (), state ()))
     in
     let rows = List.map pairs ~f:(point_rows gx gy) in
     List.iter [ None; Some Z.one ] ~f:(fun coef_bound ->
         let fk =
           timed t_farkas (fun () ->
               MuStrat.RankingCheck.lex_ranking ~timeout_ms:5000 ?coef_bound ~depth:3 ~n rows)
         in
         let dr =
           timed t_direct (fun () ->
               MuStrat.RankingCheck.lex_ranking ~timeout_ms:5000 ?coef_bound
                 ~direct_points:true ~depth:3 ~n rows)
         in
         let tag = sprintf "trial %d (n %d, %d pairs, bound %b)" trial n m (Option.is_some coef_bound) in
         check (tag ^ ": direct and Farkas questions build the same number of components")
           (Stdlib.( = ) (len fk) (len dr));
         Option.iter dr ~f:(fun fs ->
             check (tag ^ ": the direct construction's order contains every pair")
               (List.for_all pairs ~f:(holds gx gy fs)));
         let first =
           MuStrat.RankingCheck.lex_ranking ~timeout_ms:5000 ?coef_bound ~direct_points:true
             ~first_ask_only:true ~depth:3 ~n rows
         in
         (match first with
          | Some fs ->
              check (tag ^ ": the first question alone gives one component") (List.length fs = 1);
              check (tag ^ ": and then the whole construction gives one too")
                (Stdlib.( = ) (len dr) (Some 1))
          | None ->
              let rest =
                MuStrat.RankingCheck.lex_ranking ~timeout_ms:5000 ?coef_bound
                  ~direct_points:true ~skip_first_ask:true ~depth:3 ~n rows
              in
              check (tag ^ ": skipping a first question answered no gives the same construction")
                (Stdlib.( = ) (len rest) (len dr)));
         if Option.is_none coef_bound then
           let is_int _ = true in
           check (tag ^ ": the two-piece construction agrees under direct questions")
             (Stdlib.( = )
                (Option.is_some (MuStrat.RankingCheck.piecewise_ranking ~timeout_ms:5000 ~n ~is_int rows))
                (Option.is_some
                   (MuStrat.RankingCheck.piecewise_ranking ~timeout_ms:5000 ~direct_points:true ~n
                      ~is_int rows))))
   done;
   (* one warehouse-sized key: six positions, 40 pairs along a chain whose
      ranking needs the coefficient -2 on the last position *)
   let gx = names "wx" 6 and gy = names "wy" 6 in
   let pairs =
     List.init 40 ~f:(fun k ->
         let noise () = List.init 5 ~f:(fun _ -> Random.State.int st 7 - 3) in
         (noise () @ [ k ], noise () @ [ k + 1 ]))
   in
   let rows = List.map pairs ~f:(point_rows gx gy) in
   let tf = ref 0. and td = ref 0. in
   (* The Farkas form of this key's first question is an integer program over
      about 2,900 unknowns, and Z3 5.1.0 can stay in its simplex on it -- each
      pivot slower than the last as the tableau's rationals grow -- with
      neither its timeout nor a resource limit stopping it.  Whether it does
      is a draw on the solver's internal state, which is not a function of the
      questions asked before it: the OCaml collector releasing Z3 objects
      moves it, and a minor heap of 1M words (OCAMLRUNPARAM=s=1M) turned a run
      that answers in 1.2 s into one that ran until killed.  Killing a process
      is the one bound that holds, so this question is asked in a forked copy
      killed after 30 s, with no Z3 timer armed in the copy (its timer thread
      does not exist there), and a killed question is reported and not
      compared.  The direct form is a handful of unknowns and is asked here. *)
   let fk =
     timed tf (fun () ->
         PCSatCommon.ForkedQuery.run ~ms:30000 (fun () ->
             MuStrat.RankingCheck.lex_ranking ~timeout_ms:0 ~coef_bound:Z.one ~depth:3 ~n:6
               rows))
   in
   let dr = timed td (fun () -> MuStrat.RankingCheck.lex_ranking ~timeout_ms:5000 ~coef_bound:Z.one ~direct_points:true ~depth:3 ~n:6 rows) in
   (match fk with
    | Some fk ->
        check "warehouse-sized key: the same construction either way" (Stdlib.( = ) (len fk) (len dr))
    | None -> printf "note warehouse-sized key: the Farkas question was killed after 30 s; not compared\n");
   Option.iter dr ~f:(fun fs ->
       check "warehouse-sized key: the direct construction's order contains every pair"
         (List.for_all pairs ~f:(holds gx gy fs)));
   printf "lp: 40 random point sets, Farkas %.2f s, direct %.2f s; 40 pairs over 6 positions (unit bound), Farkas %.2f s%s, direct %.2f s\n"
     !t_farkas !t_direct !tf (if Option.is_none fk then " (killed)" else "") !td);
  (* The sign-cell construction ([sign_cell_ranking]): a ranking split on the
     signs of discriminators read off the regions' rows.  A robot moving
     towards a target [(tx, ty)] one step at a time, in either coordinate,
     needs [|x - tx| + |y - ty|]: four sign cells over two discriminators.
     No lexicographic order of linear functions ranks it (the first component
     must not increase on any move, and the moves of [x] towards [tx] from
     either side are opposite), and no position is fixed by every region, so
     the existing constructions give nothing. *)
  (let check name ok =
     if ok then (incr oks; printf "ok   %s\n" name)
     else (incr fails; printf "FAIL %s\n" name)
   in
   let valid phi =
     match
       Z3Smt.Z3interface.check_valid ~timeout:(Some 5000) ~id:None
         (LogicOld.get_fenv ()) phi
     with
     | `Valid -> true
     | _ -> false
   in
   let ints pre k =
     List.init k ~f:(fun j -> (Ident.Tvar (sprintf "%s%d" pre (j + 1)), T_int.SInt))
   in
   let tm (v, s) = Term.mk_var v s in
   let contains ~n regions pieces =
     let xs = List.map (ints "sx" n) ~f:tm and ys = List.map (ints "sy" n) ~f:tm in
     List.for_all regions ~f:(fun phi ->
         valid
           (Formula.mk_imply (phi xs ys)
              (MuStrat.RankingCheck.template_order_pieces xs ys pieces)))
   in
   let rows_of ~n phi =
     let xs = List.map (ints "sx" n) ~f:tm and ys = List.map (ints "sy" n) ~f:tm in
     Option.value_exn
       (MuStrat.RankingCheck.region_rows (ints "sx" n) (ints "sy" n) (phi xs ys))
   in
   let at l j = List.nth_exn l j in
   (* the robot over (x, y, tx, ty): one move per region *)
   let same xs ys js = List.map js ~f:(fun j -> Formula.eq (at ys j) (at xs j)) in
   let move ~coord ~dir guard xs ys =
     let other = 1 - coord in
     Formula.and_of
       (guard xs
       :: Formula.eq (at ys coord) (T_int.mk_add (at xs coord) (i dir))
       :: same xs ys [ other; 2; 3 ])
   in
   let robot =
     [
       move ~coord:0 ~dir:1 (fun xs -> Formula.lt (at xs 0) (at xs 2));
       move ~coord:0 ~dir:(-1) (fun xs -> Formula.gt (at xs 0) (at xs 2));
       move ~coord:1 ~dir:1 (fun xs -> Formula.lt (at xs 1) (at xs 3));
       move ~coord:1 ~dir:(-1) (fun xs -> Formula.gt (at xs 1) (at xs 3));
     ]
   in
   let rows = List.map robot ~f:(rows_of ~n:4) in
   let is_int _ = true in
   check "sign cells: the robot gets no lexicographic ranking of depth 3"
     (Option.is_none (MuStrat.RankingCheck.lex_ranking ~timeout_ms:5000 ~depth:3 ~n:4 rows));
   check "sign cells: the robot gets no two-piece ranking on a fixed position"
     (Option.is_none (MuStrat.RankingCheck.piecewise_ranking ~timeout_ms:5000 ~n:4 ~is_int rows));
   check "sign cells: the discriminators read are x - tx and y - ty"
     (let ds = List.map (MuStrat.RankingCheck.sign_directions ~n:4 ~is_int rows) ~f:fst in
      List.length ds = 2
      && List.for_all ds ~f:(fun a ->
             List.mem
               [ [ Z.one; Z.zero; Z.minus_one; Z.zero ]; [ Z.zero; Z.one; Z.zero; Z.minus_one ] ]
               a ~equal:Stdlib.( = )));
   let comp4 l c = (List.map l ~f:Z.of_int, Z.of_int c) in
   (* the hand-built Manhattan distance, and a mutant with one cell's sign of
      [y - ty] flipped *)
   let manhattan flip =
     let dx = ([ Z.one; Z.zero; Z.minus_one; Z.zero ], Z.zero)
     and dy = ([ Z.zero; Z.one; Z.zero; Z.minus_one ], Z.zero) in
     List.map [ (true, true); (true, false); (false, true); (false, false) ]
       ~f:(fun (px, py) ->
         let sx = if px then 1 else -1 and sy = if py then 1 else -1 in
         let sy = if flip && px && py then -sy else sy in
         ( MuStrat.RankingCheck.sign_cell_atoms [ dx; dy ] [ px; py ],
           [ comp4 [ sx; sy; -sx; -sy ] 0 ] ))
   in
   check "sign cells: the hand-built |x - tx| + |y - ty| contains every move"
     (contains ~n:4 robot (manhattan false));
   check "sign cells mutant: with one cell's sign flipped it does not"
     (not (contains ~n:4 robot (manhattan true)));
   (List.iter [ false; true ] ~f:(fun rational ->
        match
          MuStrat.RankingCheck.sign_cell_ranking ~timeout_ms:5000 ~rational ~n:4 ~is_int rows
        with
        | Some pieces ->
            check
              (sprintf "sign cells (%s): built %s"
                 (if rational then "rational" else "integer")
                 (MuStrat.RankingCheck.str_of_sign_cells pieces))
              (List.length pieces = 4);
            check "sign cells: the built pieces contain every move" (contains ~n:4 robot pieces)
        | None -> check "sign cells: a ranking is built for the robot" false));
   (* staying put has no ranking, so adding it leaves nothing to build *)
   check "sign cells: no ranking once a region stays put"
     (Option.is_none
        (MuStrat.RankingCheck.sign_cell_ranking ~timeout_ms:5000 ~n:4 ~is_int
           (rows @ [ rows_of ~n:4 (fun xs ys -> Formula.and_of (same xs ys [ 0; 1; 2; 3 ])) ])));
   check "sign cells: no discriminator without an integer position"
     (Option.is_none
        (MuStrat.RankingCheck.sign_cell_ranking ~timeout_ms:5000 ~n:4 ~is_int:(fun _ -> false) rows));
   (* random targets and move sets over (x, y): each region moves one
      coordinate by 1 or 2 towards a constant target (a, b) from a side where
      it does not overshoot, perhaps with the other coordinate's side fixed
      too, and perhaps ground pairs along such moves; |x - a| + |y - b| ranks
      every such set, so a ranking must be built, and whatever is built must
      contain every region (checked by Z3) *)
   let st = Random.State.make [| 20261017 |] in
   let built = ref 0 and contained = ref 0 and tries = 40 in
   for _ = 1 to tries do
     let a = Random.State.int st 7 - 3 and b = Random.State.int st 7 - 3 in
     let target = [| a; b |] in
     let region () =
       let coord = Random.State.int st 2 and k = 1 + Random.State.int st 2 in
       let up = Random.State.bool st in
       let other = 1 - coord in
       let side = Random.State.int st 3 in
       fun xs ys ->
         let t = i target.(coord) in
         let guard =
           if up then Formula.leq (T_int.mk_add (at xs coord) (i k)) t
           else Formula.geq (T_int.mk_sub (at xs coord) (i k)) t
         in
         let oguard =
           match side with
           | 0 -> []
           | 1 -> [ Formula.geq (at xs other) (i target.(other)) ]
           | _ -> [ Formula.lt (at xs other) (i target.(other)) ]
         in
         Formula.and_of
           ((guard :: oguard)
           @ [ Formula.eq (at ys coord) (T_int.mk_add (at xs coord) (i (if up then k else -k)));
               Formula.eq (at ys other) (at xs other) ])
     in
     let point () =
       let x = a + Random.State.int st 9 - 4 and y = b + Random.State.int st 9 - 4 in
       let step v t = if v > t then v - 1 else if v < t then v + 1 else v in
       let x', y' = if x <> a then (step x a, y) else (x, step y b) in
       fun xs ys ->
         Formula.and_of
           [ Formula.eq (at xs 0) (i x); Formula.eq (at xs 1) (i y);
             Formula.eq (at ys 0) (i x'); Formula.eq (at ys 1) (i y') ]
     in
     let regions =
       List.init (3 + Random.State.int st 4) ~f:(fun _ -> region ())
       @ List.filter_map (List.init (Random.State.int st 4) ~f:Fn.id) ~f:(fun _ ->
             let p = point () in
             (* a ground pair that stays put has no ranking; skip it *)
             let xs = List.map (ints "sx" 2) ~f:tm and ys = List.map (ints "sy" 2) ~f:tm in
             if valid (Formula.mk_imply (p xs ys) (Formula.and_of (same xs ys [ 0; 1 ])))
             then None
             else Some p)
     in
     let rows = List.map regions ~f:(rows_of ~n:2) in
     match
       MuStrat.RankingCheck.sign_cell_ranking ~timeout_ms:5000 ~rational:(Random.State.bool st)
         ~direct_points:(Random.State.bool st) ~n:2 ~is_int rows
     with
     | Some pieces ->
         incr built;
         if contains ~n:2 regions pieces then incr contained
         else printf "FAIL random sign cells: %s does not contain its regions\n"
             (MuStrat.RankingCheck.str_of_sign_cells pieces)
     | None -> printf "note random sign cells: none built for target (%d, %d)\n" a b
   done;
   check (sprintf "sign cells: random move sets, %d of %d built" !built tries) (!built = tries);
   check (sprintf "sign cells: random move sets, %d of %d built contain their regions" !contained !built)
     (!contained = !built));
  printf "%d ok, %d violations\n" !oks !fails;
  if !fails > 0 then exit 1
