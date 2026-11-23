(* Does MuVal's violation path hold to its contract?

   Part 1 (no solver).  The replay gate: a hand-made refutation tree of a
   problem the direct LLVM translation gives is accepted, with the steps in
   execution order, each step's binders and children interleaved as its body
   nests them, and the error step and its false literal (which [reach_error]
   call was reached); the same tree with one nondeterministic value changed, a
   child at the wrong values, or a loop path started one iteration late is
   rejected.  The lines are read off the value.

   Part 1b (Z3, no MuVal).  Lassos of termination problems: a hand-made lasso
   is accepted with its back edge and rejected one value off or under the
   safety replay; a cycle through a greatest fixpoint or with no least
   fixpoint is rejected; the cycle head exists exactly for one least
   fixpoint the query reaches (one behind a constantly false branch does not
   count); the lasso search finds the repeated configuration, and on a
   counter that grows forever finds none.

   Part 1c (Z3, no MuVal, no dual solution).  The walk finds a lasso of
   period 12 that the unfolding cannot reach; a counter that grows forever
   gets a checked recurrent set and a replayed stem into it; a terminating
   loop gets no recurrent set.

   Part 1d (Z3, no MuVal).  The linear lasso search: lassos with a stem of a
   hundred rounds, a round of two hundred steps reading return summaries, an
   array rewritten in the round, a recursion; none for a terminating loop or
   a growing counter; arrays compared extensionally.

   Part 1e (Z3, no MuVal).  The certificate check and its weakening: an
   assignment that holds of every state a one-step-unfolded query reaches,
   and not of the received query's own application, is refuted; one
   weakening round ([Certificate.weaken]) makes it pass; on an integer
   counter and on an array written in a loop, as the optimizer's unfolding
   of a query leaves them.

   Part 2 (with a MuVal configuration as the argument, one whose primal alone
   answers and records its refutation): each problem is solved, the verdict
   is NO, and the path handed out is the expected one (asserted on the values
   and the error, never on an iteration count).

   Run from the repository root:
     dune build test/muval_witness.exe
     ./_build/default/test/muval_witness.exe test/muval_witness/primal_only.json *)
open Core
open Ast
open Ast.LogicOld
module V = MuVal.Violation
module W = MuVal.Witness

let passed = ref 0
let total = ref 0

let check name ok =
  incr total;
  if ok then incr passed;
  printf "%s: %s\n%!" (if ok then "ok" else "FAILED") name

let load name =
  Or_error.ok_exn
    (MuCLP.Util.from_file
       ~print:(fun _ -> ())
       ("test/muval_witness/violation_" ^ name ^ ".hes"))

let i n = Value.Int (Z.of_int n)

let node ?(binders = []) p vals children =
  V.
    {
      cpred = Ident.Pvar p;
      cvals = List.map vals ~f:i;
      binders =
        Map.Poly.of_alist_exn
          (List.map binders ~f:(fun (x, v) -> (Ident.Tvar x, i v)));
      children;
    }

let root roots = V.{ qbinders = Map.Poly.empty; roots }

let nondets (v : W.violation) =
  List.map (W.bindings_in_order v) ~f:(fun b ->
      (Ident.name_of_tvar b.var, Term.str_of b.value))

let part1 () =
  (* call: x = nondet(); if (f(x) == 5) reach_error(); with f(a) = a + 1 *)
  let call = load "call" in
  let good =
    root
      [
        node "S_main_0" []
          ~binders:[ ("n1", 4); ("n2", 5) ]
          [ node "T_f_0" [ 4; 5 ] [] ];
      ]
  in
  (match V.replay ~source:"test" call good with
  | Error why -> check ("call: accepted (" ^ why ^ ")") false
  | Ok v ->
      check "call: accepted" true;
      check "call: two steps, the callee's summary second"
        (List.length v.steps = 2
        && String.equal
             (Ident.name_of_pvar (List.nth_exn v.steps 1).pred)
             "T_f_0");
      check "call: the nondet and the returned value in execution order"
        (Stdlib.( = ) (nondets v) [ ("n1", "4"); ("n2", "5") ]);
      check "call: the return-summary child comes after both binders"
        (match (List.hd_exn v.steps).events with
        | [ W.Bind _; W.Bind _; W.Child 1 ] -> true
        | _ -> false);
      check "call: the error is in main, the second false literal"
        (v.error.estep = 0 && Stdlib.( = ) v.error.leaf (Some 1));
      check "call: the lines carry the error"
        (List.mem
           (W.lines { (W.empty W.Primal) with violation = Some v })
           "(error 0 S_main_0 (leaf 1))" ~equal:String.equal));
  check "call: a changed nondet is rejected"
    (Result.is_error
       (V.replay ~source:"test" call
          (root
             [
               node "S_main_0" []
                 ~binders:[ ("n1", 3); ("n2", 5) ]
                 [ node "T_f_0" [ 4; 5 ] [] ];
             ])));
  check "call: a summary that f cannot return is rejected"
    (Result.is_error
       (V.replay ~source:"test" call
          (root
             [
               node "S_main_0" []
                 ~binders:[ ("n1", 3); ("n2", 5) ]
                 [ node "T_f_0" [ 3; 5 ] [] ];
             ])));
  (* two errors: only the second is reachable, at x == 7 *)
  let two = load "two_errors" in
  (match
     V.replay ~source:"test" two
       (root
          [
            node "S_main_0" []
              ~binders:[ ("n1", 7) ]
              [ node "S_main_3" [ 7 ] [] ];
          ])
   with
  | Error why -> check ("two errors: accepted (" ^ why ^ ")") false
  | Ok v ->
      check "two errors: the error is the second call (S_main_3, literal 0)"
        (v.error.estep = 1
        && String.equal
             (Ident.name_of_pvar (List.nth_exn v.steps 1).pred)
             "S_main_3"
        && Stdlib.( = ) v.error.leaf (Some 0)));
  check "two errors: x = 3 is rejected"
    (Result.is_error
       (V.replay ~source:"test" two
          (root
             [
               node "S_main_0" []
                 ~binders:[ ("n1", 3) ]
                 [ node "S_main_3" [ 3 ] [] ];
             ])));
  (* loop: i = 0; while (i < 10) i++; if (i == 10) reach_error(); *)
  let loop = load "loop" in
  let rec chain k last =
    if k > last then [] else [ node "S_main_1" [ k ] (chain (k + 1) last) ]
  in
  (match
     V.replay ~source:"test" loop (root [ node "S_main_0" [] (chain 0 10) ])
   with
  | Error why -> check ("loop: accepted (" ^ why ^ ")") false
  | Ok v ->
      check "loop: twelve steps, the error at i = 10"
        (List.length v.steps = 12
        && v.error.estep = 11
        && List.exists (List.nth_exn v.steps 11).args ~f:(fun b ->
            String.equal (Term.str_of b.value) "10")));
  check "loop: a path entering the loop at i = 1 is rejected"
    (Result.is_error
       (V.replay ~source:"test" loop (root [ node "S_main_0" [] (chain 1 10) ])));
  check "loop: a path stopping at i = 9 is rejected"
    (Result.is_error
       (V.replay ~source:"test" loop (root [ node "S_main_0" [] (chain 0 9) ])))

(* the problem in [test/muval_witness/nonterm_NAME.hes], with the predicates
   [fix] names read as [fix] (the problem language has no spelling for it) *)
let load_nonterm ?(fix = []) name =
  let p =
    Or_error.ok_exn
      (MuCLP.Util.from_file
         ~print:(fun _ -> ())
         ("test/muval_witness/nonterm_" ^ name ^ ".hes"))
  in
  MuCLP.Problem.
    {
      p with
      preds =
        List.map p.preds ~f:(fun (q : MuCLP.Pred.t) ->
            if List.mem fix (Ident.name_of_pvar q.name) ~equal:String.equal then
              MuCLP.Pred.make Predicate.MuOrNu q.name q.args q.body
            else q);
    }

(* Part 1b: lassos of termination problems.  The replay with a back edge
   (no solver), the conditions on the cycle it closes, the cycle head, and
   the lasso search (Z3, no MuVal). *)
let part1_nonterm () =
  (* i = nondet(); while (i > 0) { if (i != 5) i--; } *)
  let lasso = load_nonterm ~fix:[ "W_main_0"; "W_main_4" ] "lasso" in
  let cand i =
    root
      [
        node "W_main_0" [] ~binders:[ ("n1", i) ]
          [ node "W_main_1" [ i ] [ node "W_main_4" [ i ] [] ] ];
      ]
  in
  (match V.replay_lasso ~source:"test" lasso (cand 5) with
  | Error why -> check ("lasso: accepted (" ^ why ^ ")") false
  | Ok v ->
      check "lasso: three steps, the cycle from the loop head back to it"
        (List.length v.steps = 3
        && Stdlib.( = ) v.cycle_from (Some 1)
        && v.error.estep = 2);
      check "lasso: the lines"
        (let ls = W.lines { (W.empty W.Primal) with violation = Some v } in
         List.mem ls "(violation nontermination (source test) (status replayed))"
           ~equal:String.equal
         && List.mem ls "(cycle-from 1 (back-edge-at 2))" ~equal:String.equal));
  check "lasso: at i = 4 (no repetition) it is rejected"
    (Result.is_error (V.replay_lasso ~source:"test" lasso (cand 4)));
  check "lasso: the safety replay reads no back edge"
    (Result.is_error (V.replay ~source:"test" lasso (cand 5)));
  check "lasso: the cycle head is the one least fixpoint"
    (match V.cycle_head lasso with
    | Ok w -> String.equal (Ident.name_of_pvar w.name) "W_main_1"
    | Error _ -> false);
  check "lasso: three least fixpoints have no cycle head"
    (Result.is_error (V.cycle_head (load_nonterm "lasso")));
  (* a loop that never exits (its exit branch has the constant condition
     not (0 < 4)): the least fixpoint after it is reached by no execution,
     so the loop's is the one cycle head *)
  check "dead loop: the unreachable least fixpoint does not count"
    (match V.cycle_head (load_nonterm "dead_loop") with
    | Ok w -> String.equal (Ident.name_of_pvar w.name) "W_test_1"
    | Error _ -> false);
  (* a cycle through a return summary (a greatest fixpoint) *)
  let summary = load_nonterm ~fix:[ "W_main_0" ] "summary_cycle" in
  check "summary cycle: rejected"
    (match
       V.replay_lasso ~source:"test" summary
         (root
            [
              node "W_main_0" [] ~binders:[ ("n1", 3) ]
                [ node "W_main_1" [ 3 ] [ node "T_g_0" [ 3 ] [] ] ];
            ])
     with
    | Error why -> String.is_substring why ~substring:"greatest fixpoint"
    | Ok _ -> false);
  (* a cycle of fix predicates alone (no cut point) *)
  let fixc = load_nonterm ~fix:[ "W_main_0"; "F_0" ] "fix_cycle" in
  check "fix cycle: rejected"
    (match
       V.replay_lasso ~source:"test" fixc
         (root [ node "W_main_0" [] ~binders:[ ("n1", 1) ] [ node "F_0" [ 1 ] [] ] ])
     with
    | Error why -> String.is_substring why ~substring:"no cut point"
    | Ok _ -> false);
  (* the search *)
  (match V.of_nontermination ~id:None ~received:lasso ~solved:None None with
  | Ok (`Lasso v) ->
      check "search: a lasso at i = 5"
        (Option.is_some v.cycle_from
        && List.exists v.steps ~f:(fun s ->
            String.equal (Ident.name_of_pvar s.pred) "W_main_1"
            && List.for_all s.args ~f:(fun b ->
                String.equal (Term.str_of b.value) "5")))
  | _ -> check "search: a lasso" false);
  (* x grows without bound in the Int reading: no lasso; two cut points *)
  let growing = load_nonterm ~fix:[ "W_main_0" ] "growing" in
  check "search: no lasso and no cycle head for two growing cut points"
    (match V.of_nontermination ~id:None ~received:growing ~solved:None None with
    | Error ("no-lasso-found", detail) ->
        String.is_substring detail ~substring:"several-cut-points"
    | _ -> false);
  check "search: one growing cut point gets the cycle head"
    (match
       V.of_nontermination ~id:None
         ~received:
           MuCLP.Problem.
             {
               growing with
               preds =
                 List.filter growing.preds ~f:(fun (q : MuCLP.Pred.t) ->
                     not (String.equal (Ident.name_of_pvar q.name) "W_main_3"))
                 |> List.map ~f:(fun (q : MuCLP.Pred.t) ->
                     if String.equal (Ident.name_of_pvar q.name) "W_main_0" then
                       MuCLP.Pred.make Predicate.MuOrNu q.name q.args
                         (Formula.mk_forall
                            [ (Ident.Tvar "n1", T_int.SInt) ]
                            (Formula.mk_atom
                               (Atom.mk_pvar_app (Ident.Pvar "W_main_1")
                                  [ T_int.SInt ]
                                  [ Term.mk_var (Ident.Tvar "n1") T_int.SInt ])))
                     else q);
             }
         ~solved:None None
     with
    | Ok (`Head (w, _)) -> String.equal (Ident.name_of_pvar w.name) "W_main_1"
    | _ -> false)

(* Part 1c: the walk and recurrent sets (Z3, no MuVal, no dual solution) *)
let part1_recurrent () =
  let module N = MuVal.Nontermination in
  (* i = 0; while (1) { if (i == 11) i = 0; else i++; }: period 12, too deep
     for the unfolding (two branches per round), found by the walk *)
  let period = load_nonterm ~fix:[ "W_main_0" ] "period" in
  check "walk: a lasso of period 12"
    (match N.walk period N.empty_dual ~seed:1 with
    | Ok (cand, _) -> (
        match V.replay_lasso ~source:"walk" period cand with
        | Ok v -> List.length v.steps = 13 && Stdlib.( = ) v.cycle_from (Some 1)
        | Error _ -> false)
    | Error _ -> false);
  (* x = nondet(); while (x > 0) x++;  (Int reading): no lasso; the set
     x > 0 is found by one strengthening of [true], and the stem enters it *)
  let counter = load_nonterm ~fix:[ "W_main_0" ] "counter" in
  let w1 p =
    List.find_exn p.MuCLP.Problem.preds ~f:(fun (q : MuCLP.Pred.t) ->
        String.equal (Ident.name_of_pvar q.name) "W_main_1")
  in
  (match N.recurrent ~id:None ~print:(fun _ -> ()) counter N.empty_dual (w1 counter) with
  | Ok (d, _) -> (
      check "recurrent: a set for the counter"
        (not (Set.is_empty (Formula.tvs_of d)));
      match N.stem ~id:None ~print:(fun _ -> ()) counter (w1 counter) d with
      | Ok (v, entry) ->
          check "recurrent: a replayed stem into it"
            (v.error.estep = 0
            && List.for_all entry ~f:(fun e ->
                match e with Value.Int z -> Z.gt z Z.zero | _ -> false))
      | Error why -> check ("recurrent: a stem (" ^ why ^ ")") false)
  | Error why -> check ("recurrent: a set for the counter (" ^ why ^ ")") false);
  check "recurrent: the whole witness is a recurrent set"
    (match
       N.witness ~id:None ~received:counter ~solved:None ~refutation:None
         ~solution:None ()
     with
    | Ok (N.Recurrent _, _) -> true
    | _ -> false);
  (* x = nondet(); while (x > 0) x--;  terminates: no set passes the check *)
  let term = load_nonterm ~fix:[ "W_main_0" ] "terminating" in
  check "recurrent: none for a terminating loop"
    (Result.is_error
       (N.recurrent ~id:None ~print:(fun _ -> ()) term N.empty_dual (w1 term)))

(* Part 1d: the linear lasso search (Z3, no MuVal).  It finds the lassos
   whose stem or round is too long for the unfolding search: a stem of a
   hundred rounds of a loop with two exits, a round of about two hundred
   steps that reads a return summary at every inner step (each discharged by
   a finite tree), a round that writes an array element it already holds
   (the back edge compares arrays extensionally), and a recursion whose
   round reads a return summary of another function; it finds none for a
   loop that terminates or a counter that grows forever.  Every lasso it
   returns has been replayed; a returned lasso with one value changed is
   rejected by the replay. *)
let part1_lasso_path () =
  let module L = MuVal.LassoPath in
  let search p = L.search ~id:None ~print:(fun _ -> ()) p in
  let back_to name (v : W.violation) =
    match v.cycle_from with
    | Some k ->
        String.equal (Ident.name_of_pvar (List.nth_exn v.steps k).pred) name
    | None -> false
  in
  let long = load_nonterm "long_stem" in
  check "lasso path: the unfolding search does not reach the long stem"
    (Result.is_error
       (V.search_lasso ~id:None ~print:(fun _ -> ()) ~source:"t" long
          (Hashtbl.Poly.create ())));
  check "lasso path: a lasso after a stem of 100 rounds"
    (match search long with
    | Ok v ->
        back_to "W_main_3" v
        && List.exists v.steps ~f:(fun s ->
            String.equal (Ident.name_of_pvar s.pred) "W_main_2"
            && List.exists s.args ~f:(fun b ->
                match b.value with
                | Term.FunApp (T_int.Int n, [], _) -> Z.geq n (Z.of_int 100)
                | _ -> false))
    | Error _ -> false);
  check "lasso path: a round of about 200 steps with return summaries"
    (match search (load_nonterm "call_period") with
    | Ok v ->
        (back_to "W_main_1" v || back_to "W_main_2" v)
        && List.exists v.steps ~f:(fun s ->
            String.equal (Ident.name_of_pvar s.pred) "T_check_0")
    | Error _ -> false);
  check "lasso path: a round that rewrites an array element"
    (match search (load_nonterm "array_lasso") with
    | Ok v -> back_to "W_main_2" v
    | Error _ -> false);
  check "lasso path: a recursion through a return summary"
    (match search (load_nonterm "recursion_lasso") with
    | Ok v -> back_to "W_rec2_0" v
    | Error _ -> false);
  check "lasso path: none for a terminating loop"
    (Result.is_error (search (load_nonterm "terminating")));
  check "lasso path: none for a counter that grows forever"
    (Result.is_error (search (load_nonterm "counter")));
  (* a stem of 600 deterministic steps, then a round with a call: the walk
     stops in the callee, and the search from the walk's last spine
     configuration finds the round; the whole candidate, the walk's stem
     included, is replayed *)
  (let module N = MuVal.Nontermination in
   let wc = load_nonterm ~fix:[ "W_tick_0" ] "walk_call" in
   match N.walk wc N.empty_dual ~seed:1 with
   | Ok _ -> check "walk then path: the walk alone stops at the call" false
   | Error (_, _, None) -> check "walk then path: the walk got past the query" false
   | Error (_, _, Some stuck) -> (
       match N.walk_frontier (L.spine wc) stuck with
       | None -> check "walk then path: a spine configuration on the walk" false
       | Some ((p, _, _) as from) ->
           check "walk then path: the start is the looping cut point"
             (String.equal (Ident.name_of_pvar p) "W_main_2");
           check "walk then path: a lasso after a stem of 600 steps"
             (match L.search ~from ~id:None ~print:(fun _ -> ()) wc with
             | Ok v ->
                 back_to "W_main_2" v
                 && List.length v.steps > 600
                 && String.equal v.source "walk-lasso-path"
             | Error _ -> false)));
  check "lasso path: arrays compared extensionally"
    (let a0 = Value.Arr (i 0, i 0, Map.Poly.of_alist_exn [ (i 1, i 5) ]) in
     let a1 =
       Value.Arr (i 0, i 0, Map.Poly.of_alist_exn [ (i 1, i 5); (i 2, i 0) ])
     in
     let a2 = Value.Arr (i 0, i 0, Map.Poly.of_alist_exn [ (i 1, i 6) ]) in
     V.veq a0 a1 && not (V.veq a0 a2))

(* Part 1e: the check of a read-back assignment and one weakening round
   (Z3, no MuVal).  Each problem's query applies P at x = 0; the assignment
   given P is what a solution of the problem with that application unfolded
   once (P at x = 1) may say: true there, false at x = 0. *)
let part1_repair () =
  let id = None in
  let load_repair name =
    Or_error.ok_exn
      (MuCLP.Util.from_file
         ~print:(fun _ -> ())
         ("test/muval_witness/repair_" ^ name ^ ".hes"))
  in
  let pred (p : MuCLP.Problem.t) n =
    List.find_exn p.preds ~f:(fun (q : MuCLP.Pred.t) ->
        String.equal (Ident.name_of_pvar q.name) n)
  in
  let passes p invs =
    match MuVal.Certificate.check ~id p invs with Ok () -> true | Error _ -> false
  in
  let refuted p invs =
    match MuVal.Certificate.check ~id p invs with
    | Error (`Failed _) -> true
    | _ -> false
  in
  let repaired p invs =
    match MuVal.Certificate.weaken invs with
    | Some weaker -> passes p weaker
    | None -> false
  in
  (* counter: I(P) = x >= 1 *)
  let p = load_repair "unfolded_counter" in
  let pp = pred p "P" and s0 = pred p "S_main_0" in
  let x = match pp.args with [ (x, s) ] -> Term.mk_var x s | _ -> assert false in
  let invs = [ (pp, Formula.geq x (T_int.mk_int Z.one)); (s0, Formula.mk_true ()) ] in
  check "repair, counter: the unfolded solution is refuted" (refuted p invs);
  check "repair, counter: one weakening round passes" (repaired p invs);
  check "repair, counter: the closed assignment x >= 0 passes as it is"
    (passes p [ (pp, Formula.geq x (T_int.mk_int Z.zero)); (s0, Formula.mk_true ()) ]);
  (* array: I(P) = m[0] = 42 /\ forall j. j < 0 \/ x <= j \/ m[j] = 42 *)
  let p = load_repair "unfolded_array" in
  let pp = pred p "P" and s0 = pred p "S_main_0" in
  let x, m, sa =
    match pp.args with
    | [ (x, sx); (m, sm) ] -> (Term.mk_var x sx, Term.mk_var m sm, sm)
    | _ -> assert false
  in
  ignore sa;
  let sel t = T_array.mk_select T_int.SInt T_int.SInt m t in
  let j = Ident.mk_fresh_tvar () in
  let jt = Term.mk_var j T_int.SInt in
  let fortytwo = T_int.mk_int (Z.of_int 42) in
  let inv =
    Formula.and_of
      [
        Formula.eq (sel (T_int.mk_int Z.zero)) fortytwo;
        Formula.forall
          [ (j, T_int.SInt) ]
          (Formula.or_of
             [
               Formula.lt jt (T_int.mk_int Z.zero); Formula.leq x jt; Formula.eq (sel jt) fortytwo;
             ]);
      ]
  in
  let invs = [ (pp, inv); (s0, Formula.mk_true ()) ] in
  check "repair, array: the unfolded solution is refuted" (refuted p invs);
  check "repair, array: one weakening round passes" (repaired p invs)

let part2 config_file =
  match CoAR.Solver.Config.load_config config_file with
  | Error e -> check ("config: " ^ Error.to_string_hum e) false
  | Ok (CoAR.Solver.Config.MuVal cfg) ->
      let module M = MuVal.Solver.Make (struct
        let config = cfg
      end) in
      let expect name ~steps ~nondet ~error =
        match M.solve_witnessed (load name) with
        | Error e ->
            check (name ^ ": solved (" ^ Error.to_string_hum e ^ ")") false
        | Ok (verdict, _, _, w) -> (
            check (name ^ ": NO") (Stdlib.( = ) verdict Common.Verdict.Invalid);
            match w with
            | Some { violation = Some v; _ } ->
                check (name ^ ": a replayed path") true;
                check
                  (sprintf "%s: %d steps" name steps)
                  (List.length v.steps = steps);
                check
                  (name ^ ": its nondeterministic values")
                  (List.for_all nondet ~f:(fun (x, value) ->
                       List.mem (nondets v) (x, value) ~equal:Stdlib.( = )));
                check (name ^ ": its error")
                  (let s = List.nth_exn v.steps v.error.estep in
                   String.equal (Ident.name_of_pvar s.pred) (fst error)
                   && Stdlib.( = ) v.error.leaf (Some (snd error)))
            | Some w ->
                List.iter (W.lines w) ~f:print_endline;
                check (name ^ ": a replayed path") false
            | None -> check (name ^ ": a witness value") false)
      in
      expect "nondet" ~steps:1 ~nondet:[ ("n1", "42") ] ~error:("S_main_0", 0);
      expect "loop" ~steps:12 ~nondet:[] ~error:("S_main_1", 0);
      expect "call" ~steps:2
        ~nondet:[ ("n1", "4"); ("n2", "5") ]
        ~error:("S_main_0", 1);
      expect "two_errors" ~steps:2 ~nondet:[ ("n1", "7") ] ~error:("S_main_3", 0)
  | Ok _ -> check "a MuVal configuration" false

let () =
  part1 ();
  part1_nonterm ();
  part1_recurrent ();
  part1_lasso_path ();
  part1_repair ();
  (match Sys.get_argv () with
  | [| _; config |] -> part2 config
  | _ -> eprintf "no config: part 2 not run\n%!");
  printf "DONE: %d of %d\n" !passed !total
