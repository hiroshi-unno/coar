(* Is the question [Z3interface.incr_check_sat_unsat_core ~fresh_labels] asks
 * of a fresh solver the question the incremental solver is asked?
 *
 * [synthesis_solver = Fresh_per_check] asks every check of the synthesis
 * solver of a fresh solver holding the incremental solver's assertions,
 * under the labels tracked so far as assumptions;
 * [Fresh_after_undecided] asks the incremental solver first
 * and the fresh one only when it is undecided.  Over random rounds of linear
 * integer constraints, each round adding tracked constraints to one solver
 * per mode (and sometimes untracked ones for that round only), checked here:
 *   - the three modes give the same kind of answer each round;
 *   - a [sat] answer's model satisfies every tracked constraint so far and
 *     the round's untracked ones (asked of Z3 with the model's values fixed);
 *   - an [unsat] answer's core names only labels tracked so far, and the
 *     constraints it names, with the round's untracked ones, are
 *     unsatisfiable;
 *   - every mode leaves its solver with the same number of assertions (the
 *     fresh solver is a copy; the incremental one still accumulates);
 *   - the label list holds exactly the labels tracked so far.
 * Mutation: a fresh solver asked without the assumptions answers [sat] where
 * the tracked constraints are unsatisfiable, which the core check catches.
 *
 *   dune build test/synthesis_fresh_check.exe &&
 *   ./_build/default/test/synthesis_fresh_check.exe *)

open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let check name b =
  if b then incr ok
  else (
    incr bad;
    printf "FAILED: %s\n" name)

let vars = [ "fc_x"; "fc_y"; "fc_z" ]
let var v = Term.mk_var (Ident.Tvar v) T_int.SInt
let int n = T_int.mk_int (Z.of_int n)

let random_atom rnd =
  let lhs =
    T_int.mk_sum (int 0)
      (List.map vars ~f:(fun v ->
           T_int.mk_mul (int (Random.State.int rnd 5 - 2)) (var v)))
  in
  let c = int (Random.State.int rnd 11 - 5) in
  match Random.State.int rnd 3 with
  | 0 -> Formula.leq lhs c
  | 1 -> Formula.geq lhs c
  | _ -> Formula.neq lhs c

let random_constr rnd =
  if Random.State.int rnd 4 = 0 then
    Formula.or_of [ random_atom rnd; random_atom rnd ]
  else random_atom rnd

let satisfiable phis =
  match Z3Smt.Z3interface.check_sat ~id:None Map.Poly.empty phis with
  | `Sat _ -> Some true
  | `Unsat -> Some false
  | _ -> None

(* A dump prefix below a regular file fails synchronously after the temporary
   assertion is added. The next call must retain only the permanent constraint,
   including when the actual check uses a fresh copy of the caller's solver. *)
let check_exception_scope () =
  let module Zi = Z3Smt.Z3interface in
  let ctx = Z3.mk_context [ ("model", "true") ] in
  let blocker = Stdlib.Filename.temp_file "coar-scope-control" ".tmp" in
  Fun.protect ~finally:(fun () -> Stdlib.Sys.remove blocker) (fun () ->
    for mode = 0 to 2 do
      let solver = Z3.Solver.mk_solver ctx None in
      let labels = ref [] in
      let tracking_state = Zi.create_core_tracking_state () in
      let ask ?(non_tracked = Set.Poly.empty) map =
        Zi.incr_check_sat_unsat_core ~tracking_state ~id:None ~non_tracked
          ?fresh_labels:(if mode = 0 then None else Some labels)
          ~fresh_after_undecided:(mode = 2) solver ctx Map.Poly.empty
          Set.Poly.empty map
      in
      let is_sat = function `Sat _ -> true | _ -> false in
      let permanent = Formula.eq (var "exception_scope_x") (int 7) in
      check (sprintf "mode %d: permanent assertion is satisfiable" mode)
        (is_sat (ask (Map.Poly.singleton "scope_keep" permanent)));
      let before = Z3.Solver.get_assertions solver in
      let scopes_before = Z3.Solver.get_num_scopes solver in
      let failed =
        try
          ignore
            (Zi.with_query_dump (blocker ^ "/query") (fun () ->
                 ask ~non_tracked:(Set.Poly.singleton (Formula.mk_false ()))
                   Map.Poly.empty));
          false
        with Sys_error message -> String.is_substring message ~substring:blocker
      in
      check (sprintf "mode %d: dump fails after temporary assertion" mode) failed;
      let after = Z3.Solver.get_assertions solver in
      check (sprintf "mode %d: failure closes its temporary scope" mode)
        (Z3.Solver.get_num_scopes solver = scopes_before);
      check (sprintf "mode %d: failure preserves exactly permanent assertions" mode)
        (List.equal Z3.Expr.equal before after);
      check (sprintf "mode %d: later query stays satisfiable" mode)
        (is_sat (ask Map.Poly.empty));
      check (sprintf "mode %d: permanent assertion survives failure" mode)
        (match
           ask
             ~non_tracked:
               (Set.Poly.singleton (Formula.neq (var "exception_scope_x") (int 7)))
             Map.Poly.empty
         with
        | `Unsat _ -> true
        | _ -> false)
    done)

let () =
  let rnd = Random.State.make [| 20261012 |] in
  let ctx = Z3.mk_context [ ("model", "true") ] in
  let label_id = ref 0 in
  for _trial = 1 to 40 do
    let solvers = Array.init 3 ~f:(fun _ -> Z3.Solver.mk_solver ctx None) in
    let labels = Array.init 3 ~f:(fun _ -> ref []) in
    let tracking = Array.init 3 ~f:(fun _ -> Z3Smt.Z3interface.create_core_tracking_state ()) in
    let tracked = ref [] in
    let rounds = 1 + Random.State.int rnd 5 in
    for _round = 1 to rounds do
      let fresh_map =
        Map.Poly.of_alist_exn
        @@ List.init
             (1 + Random.State.int rnd 3)
             ~f:(fun _ ->
               incr label_id;
               (sprintf "#FC%d" !label_id, random_constr rnd))
      in
      tracked := Map.Poly.to_alist fresh_map @ !tracked;
      let temp =
        if Random.State.bool rnd then Set.Poly.singleton (random_constr rnd)
        else Set.Poly.empty
      in
      let ask i =
        let fresh_labels, fresh_after_undecided =
          match i with
          | 0 -> (None, false)
          | 1 -> (Some labels.(1), false)
          | _ -> (Some labels.(2), true)
        in
        Z3Smt.Z3interface.incr_check_sat_unsat_core ~tracking_state:tracking.(i) ~id:None
          ~timeout:(Some 5000) ~non_tracked:temp ?fresh_labels
          ~fresh_after_undecided solvers.(i) ctx Map.Poly.empty Set.Poly.empty
          fresh_map
      in
      let answers = Array.init 3 ~f:ask in
      let kind = function
        | `Sat _ -> "sat"
        | `Unsat _ -> "unsat"
        | `Timeout -> "timeout"
        | `Unknown _ -> "unknown"
      in
      check "same kind of answer in every mode"
        (String.equal (kind answers.(0)) (kind answers.(1))
        && String.equal (kind answers.(0)) (kind answers.(2)));
      let all = List.map !tracked ~f:snd @ Set.to_list temp in
      Array.iteri answers ~f:(fun i -> function
        | `Sat model ->
            let fixed =
              List.filter_map model ~f:(fun ((v, _), t) ->
                  match t with
                  | Some t
                    when List.mem vars (Ident.name_of_tvar v)
                           ~equal:String.equal ->
                      Some (Formula.eq (Term.mk_var v T_int.SInt) t)
                  | _ -> None)
            in
            check
              (sprintf "mode %d: the model satisfies the query" i)
              (Option.equal Bool.equal (satisfiable (all @ fixed)) (Some true))
        | `Unsat keys ->
            (* The tracking registry restores exact caller IDs, without
               SMT-LIB quoting or native printed-symbol spelling. *)
            let core = keys in
            check
              (sprintf "mode %d: the core names tracked labels" i)
              (List.for_all core ~f:(fun k ->
                   List.Assoc.mem !tracked ~equal:String.equal k));
            let named =
              List.filter_map core ~f:(List.Assoc.find !tracked ~equal:String.equal)
            in
            check
              (sprintf "mode %d: the core is unsatisfiable" i)
              (Option.equal Bool.equal
                 (satisfiable (named @ Set.to_list temp))
                 (Some false))
        | _ -> ());
      let count s = List.length (Z3.Solver.get_assertions s) in
      check "every mode accumulates the same assertions"
        (count solvers.(0) = count solvers.(1)
        && count solvers.(0) = count solvers.(2));
      check "the label list holds every tracked label"
        (List.length !(labels.(1)) = List.length !tracked)
    done
  done;
  check_exception_scope ();
  printf "synthesis_fresh_check: %d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
