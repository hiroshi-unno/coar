(* Does the self-loop depth bound cap every chain at the bound, and no lower?
 *
 * The resolver can push decided examples one step through the problem's self-loop clauses and keep
 * the results.  A loop whose step is total in the direction of the push never stops: every example
 * the validator returns starts a chain that grows by one example per round, so the examples added
 * per round grow with the round number.  The depth bound records, per example, how many self-loop
 * steps derived it and resolves only from examples below the bound.  What the bookkeeping must
 * guarantee, stated without a solver by simulating the loop step on integers:
 *   - an example never recorded has depth 0; a step at level d adds at depth d + 1;
 *   - over any number of rounds each chain contributes exactly [bound] derived examples once enough
 *     rounds have passed -- not more (the cut) and not fewer (a bound that cut below itself would
 *     lose the one-step derivation the site exists for);
 *   - within one call, an example added at one level is not a source at the next level, so a
 *     chain grows by at most one step per round;
 *   - a depth only decreases: an example re-derived at a larger depth keeps the smaller one;
 *   - [withheld] counts exactly the sources at or beyond the bound;
 *   - a bound of 0 derives nothing, and without the bound the simulated chains grow one step per
 *     round each, which is the growth the bound exists to stop;
 *   - with a per-source bound ([bound_of], what [problem_clause_self_loop_depth_arrays] sets for
 *     the examples whose predicate reaches an array), a chain rooted at an "array" example is
 *     unrolled to its own bound and an "array-free" one stops at the ordinary bound, and a
 *     constant per-source bound makes exactly the step calls the single bound makes;
 *   - an array is reachable from a sort that is one or holds one in a tuple field, and not from
 *     a scalar or a tuple of scalars;
 *   - with [problem_clause_self_loop_depth_arrays_program_only], a [Bool]-valued array that every
 *     clause passes to the predicate as one and the same variable (a universal relation, the
 *     shape a dependency set gives) does not count as an array the predicate reaches, while an
 *     array beside it, a relation renamed or written along a clause, an [Int]-valued array and
 *     any array of a predicate applied nowhere still count; with no universal position the test
 *     is exactly the one the switch-off path makes.
 * No benchmark can state this: which examples a run adds is recorded by no input.
 *
 * Build and run with
 *   dune build test/loop_depth.exe && ./_build/default/test/loop_depth.exe *)

open Core
open Resolution

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

(* A chain is identified by its root r (a multiple of 1000); its k-th step is r - k, standing for
   the predecessor of a counter one loop step back.  The validator returns one new root per round.
   The state is the set of examples present. *)
let step_back present srcs =
  let added =
    Set.Poly.filter_map srcs ~f:(fun x ->
        let y = x - 1 in
        if Set.mem present y then None else Some y)
  in
  (Set.union present added, added)

let run_rounds ?bound_of ?(step = step_back) ~bound ~rounds () =
  List.fold (List.range 0 rounds) ~init:(Set.Poly.empty, LoopDepth.empty)
    ~f:(fun (present, depths) r ->
      let present = Set.add present (1000 * (r + 1)) in
      let present, depths =
        LoopDepth.unroll ?bound_of ~bound ~key:Fn.id ~step depths present
          present
      in
      (present, depths))

(* the unbounded protocol: every example is a source every round *)
let run_unbounded ~rounds =
  List.fold (List.range 0 rounds) ~init:Set.Poly.empty ~f:(fun present r ->
      let present = Set.add present (1000 * (r + 1)) in
      fst (step_back present present))

let chain_len present root =
  Set.count present ~f:(fun x -> x <= root && x > root - 1000) - 1

let () =
  check "an unrecorded example has depth 0"
    (LoopDepth.depth LoopDepth.empty 42 = 0);
  (* one level, one source *)
  let _, d =
    LoopDepth.unroll ~bound:3 ~key:Fn.id ~step:step_back LoopDepth.empty
      (Set.Poly.singleton 10) (Set.Poly.singleton 10)
  in
  check "one call adds one step per chain, at depth 1"
    (LoopDepth.depth d 9 = 1 && LoopDepth.depth d 8 = 0 && Map.Poly.length d = 1);
  (* the cut and its tightness *)
  List.iter [ 1; 2; 3 ] ~f:(fun bound ->
      let rounds = 12 in
      let present, depths = run_rounds ~bound ~rounds () in
      let roots = List.map (List.range 0 rounds) ~f:(fun r -> 1000 * (r + 1)) in
      check
        (sprintf "bound %d: no chain longer than the bound" bound)
        (List.for_all roots ~f:(fun r -> chain_len present r <= bound));
      check
        (sprintf "bound %d: a chain old enough reaches exactly the bound" bound)
        (List.for_all roots ~f:(fun r ->
             let age = rounds - (r / 1000) + 1 in
             chain_len present r = min bound age));
      check
        (sprintf "bound %d: no recorded depth exceeds the bound" bound)
        (Map.Poly.for_all depths ~f:(fun d -> d >= 1 && d <= bound)));
  let unb = run_unbounded ~rounds:12 in
  check
    "unbounded: the oldest chain grows one step per round (12 derived after 12 \
     rounds)"
    (chain_len unb 1000 = 12);
  let p0, d0 = run_rounds ~bound:0 ~rounds:5 () in
  check "bound 0 derives nothing" (Set.length p0 = 5 && Map.Poly.is_empty d0);
  (* a depth only decreases *)
  let t = LoopDepth.record LoopDepth.empty ~level:0 (Set.Poly.singleton 7) in
  let t = LoopDepth.record t ~level:4 (Set.Poly.singleton 7) in
  check "re-derived deeper keeps the smaller depth" (LoopDepth.depth t 7 = 1);
  let t =
    LoopDepth.record
      (LoopDepth.record LoopDepth.empty ~level:4 (Set.Poly.singleton 7))
      ~level:0 (Set.Poly.singleton 7)
  in
  check "re-derived shallower takes the smaller depth" (LoopDepth.depth t 7 = 1);
  (* withheld *)
  let t =
    LoopDepth.record LoopDepth.empty ~level:1 (Set.Poly.of_list [ 1; 2 ])
  in
  let t = LoopDepth.record t ~level:0 (Set.Poly.singleton 3) in
  check "withheld counts the sources at or beyond the bound"
    (LoopDepth.withheld ~bound:2 ~key:Fn.id t (Set.Poly.of_list [ 1; 2; 3; 4 ])
     = 2
    && LoopDepth.withheld ~bound:1 ~key:Fn.id t
         (Set.Poly.of_list [ 1; 2; 3; 4 ])
       = 3);
  (* a per-source bound: chains rooted at an even multiple of 1000 stand for examples whose
     predicate reaches an array and get 5, the others the ordinary 2 *)
  let root x = (x + 999) / 1000 * 1000 in
  let arrays x = root x / 1000 mod 2 = 0 in
  let bound_of x = if arrays x then 5 else 2 in
  let rounds = 12 in
  let present, depths = run_rounds ~bound_of ~bound:2 ~rounds () in
  let roots = List.map (List.range 0 rounds) ~f:(fun r -> 1000 * (r + 1)) in
  let age r = rounds - (r / 1000) + 1 in
  check "arrays bound: an array-reaching chain old enough is unrolled to the arrays bound"
    (List.for_all roots ~f:(fun r ->
         (not (arrays r)) || chain_len present r = min 5 (age r)));
  check "arrays bound: an array-free chain stops at the ordinary bound"
    (List.for_all roots ~f:(fun r ->
         arrays r || chain_len present r = min 2 (age r)));
  check "arrays bound: no recorded depth exceeds its chain's bound"
    (Map.Poly.for_alli depths ~f:(fun ~key ~data -> data >= 1 && data <= bound_of key));
  check "arrays bound: withheld counts each source against its own bound"
    (let t = LoopDepth.record LoopDepth.empty ~level:2 (Set.Poly.of_list [ 1999; 2999 ]) in
     LoopDepth.withheld ~bound_of ~bound:2 ~key:Fn.id t (Set.Poly.of_list [ 1999; 2999 ]) = 1);
  (* without a per-source bound, and with a constant one equal to the bound, the calls to the
     step are the same sets in the same order and the results are equal *)
  let logged calls present srcs =
    calls := srcs :: !calls;
    step_back present srcs
  in
  List.iter [ 0; 1; 2; 3 ] ~f:(fun bound ->
      let c1 = ref [] and c2 = ref [] in
      let p1, d1 = run_rounds ~step:(logged c1) ~bound ~rounds:8 () in
      let p2, d2 =
        run_rounds ~bound_of:(fun _ -> bound) ~step:(logged c2) ~bound ~rounds:8 ()
      in
      check
        (sprintf "bound %d: a constant per-source bound makes the same steps as none" bound)
        (List.equal Set.equal !c1 !c2 && Set.equal p1 p2 && Map.Poly.equal Int.equal d1 d2));
  (* which sorts reach an array *)
  let open Ast.LogicOld in
  let arr = T_array.SArray (T_int.SInt, T_int.SInt) in
  check "an array sort reaches an array" (PCSatCommon.CellQual.reaches_array arr);
  check "a tuple holding an array reaches an array"
    (PCSatCommon.CellQual.reaches_array (T_tuple.STuple [ T_int.SInt; T_tuple.STuple [ arr ] ]));
  check "a scalar and a tuple of scalars reach no array"
    ((not (PCSatCommon.CellQual.reaches_array T_int.SInt))
    && not
         (PCSatCommon.CellQual.reaches_array (T_tuple.STuple [ T_int.SInt; T_bool.SBool ])));
  (* which positions hold a universal relation, and whether the arrays bound then applies
     ([problem_clause_self_loop_depth_arrays_program_only]): a [Bool]-valued array passed as one
     variable at every application of the predicate is a contract parameter, not state *)
  let int = T_int.SInt in
  let rel = T_array.SArray (int, T_bool.SBool) in
  let var x s = Term.mk_var (Ast.Ident.Tvar x) s in
  let app sorts xs =
    Formula.mk_atom (Atom.mk_pvar_app (Ast.Ident.Pvar "I") sorts xs)
  in
  (* I(r, a, i) => I(r', a', i'): a loop step with the first argument given by [r'] *)
  let step sorts ~r' ~a' =
    Formula.mk_imply
      (app sorts [ var "r" (List.nth_exn sorts 0); var "a" (List.nth_exn sorts 1); var "i" int ])
      (app sorts [ r'; a'; var "i2" int ])
  in
  let params sorts = List.mapi sorts ~f:(fun k s -> (Ast.Ident.Tvar (sprintf "p%d" k), s)) in
  let positions sorts phis =
    PCSatCommon.CellQual.universal_array_positions ~pvar:(Ast.Ident.Pvar "I") ~params:(params sorts)
      phis
  in
  let reaches sorts phis =
    PCSatCommon.CellQual.reaches_program_array ~universal:(positions sorts phis) sorts
  in
  let s_rel_int = [ rel; int; int ] and s_rel_arr = [ rel; arr; int ] in
  let fact sorts =
    Formula.mk_imply (Formula.mk_true ())
      (app sorts [ var "r" (List.hd_exn sorts); var "a" (List.nth_exn sorts 1); T_int.zero () ])
  in
  let unchanged sorts = [ fact sorts; step sorts ~r':(var "r" rel) ~a':(var "a" (List.nth_exn sorts 1)) ] in
  check "a relation passed unchanged by every clause is universal"
    (List.equal Int.equal (positions s_rel_int (unchanged s_rel_int)) [ 0 ]);
  check "a predicate whose only array is a universal relation reaches no program array"
    (not (reaches s_rel_int (unchanged s_rel_int)));
  check "beside a universal relation, a program array still counts"
    (List.equal Int.equal (positions s_rel_arr (unchanged s_rel_arr)) [ 0 ]
    && reaches s_rel_arr (unchanged s_rel_arr));
  check "a relation renamed along a clause is not universal and counts"
    (let phis = [ fact s_rel_int; step s_rel_int ~r':(var "r2" rel) ~a':(var "a" int) ] in
     List.is_empty (positions s_rel_int phis) && reaches s_rel_int phis);
  check "a relation written along a clause is not universal and counts"
    (let phis =
       [ fact s_rel_int;
         step s_rel_int
           ~r':(T_array.mk_store int T_bool.SBool (var "r" rel) (T_int.zero ())
                  (T_bool.mk_false ()))
           ~a':(var "a" int) ]
     in
     List.is_empty (positions s_rel_int phis) && reaches s_rel_int phis);
  check "an Int-valued array passed unchanged is not a relation and counts"
    (let s = [ arr; int; int ] in
     List.is_empty (positions s (unchanged s)) && reaches s (unchanged s));
  check "a predicate applied nowhere has no universal position, so every array counts"
    (List.is_empty (positions s_rel_int []) && reaches s_rel_int []);
  check "with no universal position the test is [reaches_array] on some argument"
    (List.for_all [ s_rel_int; s_rel_arr; [ int; int ]; [ T_tuple.STuple [ arr ]; int ] ]
       ~f:(fun sorts ->
         Bool.equal
           (PCSatCommon.CellQual.reaches_program_array ~universal:[] sorts)
           (List.exists sorts ~f:PCSatCommon.CellQual.reaches_array)));
  printf "%d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
