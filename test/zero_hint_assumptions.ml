(* Does [Z3interface.incr_check_sat_unsat_core ~hint_assumptions] ask the
 * question under the hints without changing the question asked after it?
 *
 * The synthesis query's zero-coefficient hints ([zero_coefficient_hints])
 * ask each query first with formulas assumed (each as [h => phi] in the
 * call's scope, [h] passed to the check), use a [sat] model, and otherwise ask
 * the same solver the plain query with [~asserted:true].  Checked here, in
 * each of the three solver modes the synthesis query uses (incremental, a
 * fresh solver per check, a fresh solver after an undecided check):
 *   - hints that fix every variable of a satisfiable question: [sat], and
 *     the model gives each hinted variable the hinted value;
 *   - hints that contradict the tracked constraints: never [`Unsat] (an
 *     unsat under hints is not a refutation of the question), and the plain
 *     ask afterwards is [sat], with the solver's scopes and assertions as
 *     they were after the hinted call's tracked constraints were added;
 *   - an unsatisfiable question asked under hints: not [`Unsat]; asked plain
 *     afterwards: [`Unsat] with a core of tracked labels only;
 *   - over random rounds of linear integer constraints, with random zero
 *     hints: a hinted [sat] model satisfies every tracked constraint so far
 *     and every hint, and the plain answer after a hinted attempt has the
 *     same kind as the answer of a solver that was never given hints.
 * Mutation: answering an unsat under hints with its core, or leaving the
 * hint implications outside the popped scope, fails checks here.
 *
 *   dune build test/zero_hint_assumptions.exe &&
 *   ./_build/default/test/zero_hint_assumptions.exe *)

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

module Zi = Z3Smt.Z3interface

let vars = [ "zh_x"; "zh_y"; "zh_z" ]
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

let kind = function
  | `Sat _ -> "sat"
  | `Unsat _ -> "unsat"
  | `Timeout -> "timeout"
  | `Unknown _ -> "unknown"

(* the formulas hold at the model's values (each variable the model leaves
   out at 0, which is how Z3 completes a model) *)
let holds model phis =
  let sub =
    Map.Poly.of_alist_exn
    @@ List.map vars ~f:(fun v ->
        ( Ident.Tvar v,
          match
            List.find_map model ~f:(fun ((x, _), t) ->
                if String.equal (Ident.name_of_tvar x) v then t else None)
          with
          | Some t -> t
          | None -> int 0 ))
  in
  match
    Zi.check_sat ~id:None Map.Poly.empty
      [ Formula.mk_neg (Formula.and_of (List.map phis ~f:(Formula.subst sub))) ]
  with
  | `Unsat -> true
  | _ -> false

let modes =
  [ (0, "incremental"); (1, "fresh per check"); (2, "fresh after undecided") ]

(* [enable]: whether the tracked constraints are tracked for a core, as the
   synthesis query does unless it is asked without one ([~ucore:false]) *)
let fresh_solver ?(enable = true) ctx mode =
  let solver = Z3.Solver.mk_solver ctx None in
  let labels = ref [] in
  let tracking_state = Zi.create_core_tracking_state () in
  let ask ?(hints = []) ?(asserted = false) map =
    Zi.incr_check_sat_unsat_core ~tracking_state ~id:None ~enable
      ~timeout:(Some 5000) ~hint_assumptions:hints ~asserted
      ?fresh_labels:(if mode = 0 then None else Some labels)
      ~fresh_after_undecided:(mode = 2) solver ctx Map.Poly.empty Set.Poly.empty
      map
  in
  (solver, ask)

let fixed_cases ctx =
  List.iter modes ~f:(fun (mode, name) ->
      (* hints that fix every variable *)
      let _, ask = fresh_solver ctx mode in
      let tracked =
        Map.Poly.of_alist_exn
          [
            ( "#ZH1",
              Formula.leq (T_int.mk_add (var "zh_x") (var "zh_y")) (int 5) );
            ("#ZH2", Formula.geq (var "zh_z") (int 2));
          ]
      in
      let hints =
        [ Formula.eq (var "zh_x") (int 0); Formula.eq (var "zh_y") (int 0) ]
      in
      (match ask ~hints tracked with
      | `Sat model ->
          check
            (sprintf "%s: hinted model keeps the hints" name)
            (holds model (hints @ Map.Poly.data tracked))
      | r ->
          check
            (sprintf "%s: hinted question is sat, got %s" name (kind r))
            false);
      (* hints against the tracked constraints *)
      let solver, ask = fresh_solver ctx mode in
      let tracked =
        Map.Poly.of_alist_exn [ ("#ZH3", Formula.geq (var "zh_x") (int 1)) ]
      in
      let scopes = Z3.Solver.get_num_scopes solver in
      let hinted = ask ~hints:[ Formula.eq (var "zh_x") (int 0) ] tracked in
      check
        (sprintf "%s: unsat under hints is not an unsat (%s)" name (kind hinted))
        (match hinted with `Unsat _ -> false | _ -> true);
      check
        (sprintf "%s: hinted call closes its scope" name)
        (Z3.Solver.get_num_scopes solver = scopes);
      let after_hint = Z3.Solver.get_assertions solver in
      (match ask ~asserted:true tracked with
      | `Sat model ->
          check
            (sprintf "%s: fallback model satisfies the question" name)
            (holds model (Map.Poly.data tracked))
      | r -> check (sprintf "%s: fallback is sat, got %s" name (kind r)) false);
      check
        (sprintf "%s: fallback asserts nothing new" name)
        (List.equal Z3.Expr.equal after_hint (Z3.Solver.get_assertions solver));
      (* the hint implications went with the scope: the solver holds what a
         solver that never saw hints holds after the same question *)
      let never, ask_never = fresh_solver ctx mode in
      ignore (ask_never tracked);
      check
        (sprintf "%s: hints leave no assertion behind" name)
        (List.length (Z3.Solver.get_assertions solver)
        = List.length (Z3.Solver.get_assertions never));
      (* without a core: an unsat under hints is still not an unsat *)
      let _, ask = fresh_solver ~enable:false ctx mode in
      let hinted = ask ~hints:[ Formula.eq (var "zh_x") (int 0) ] tracked in
      check
        (sprintf "%s, no core: unsat under hints is not an unsat (%s)" name
           (kind hinted))
        (match hinted with `Unsat _ -> false | _ -> true);
      (match ask ~asserted:true tracked with
      | `Sat _ -> check (sprintf "%s, no core: fallback is sat" name) true
      | r ->
          check
            (sprintf "%s, no core: fallback is sat, got %s" name (kind r))
            false);
      (* an unsatisfiable question *)
      let _, ask = fresh_solver ctx mode in
      let tracked =
        Map.Poly.of_alist_exn
          [
            ("#ZH4", Formula.geq (var "zh_x") (int 1));
            ("#ZH5", Formula.leq (var "zh_x") (int 0));
            ("#ZH6", Formula.geq (var "zh_y") (int 0));
          ]
      in
      let hinted = ask ~hints:[ Formula.eq (var "zh_y") (int 0) ] tracked in
      check
        (sprintf "%s: unsat question under hints is not an unsat (%s)" name
           (kind hinted))
        (match hinted with `Unsat _ -> false | _ -> true);
      match ask ~asserted:true tracked with
      | `Unsat core ->
          check
            (sprintf "%s: fallback core names tracked labels" name)
            (List.for_all core ~f:(fun l -> Map.Poly.mem tracked l)
            && List.mem core "#ZH4" ~equal:String.equal
            && List.mem core "#ZH5" ~equal:String.equal)
      | r -> check (sprintf "%s: fallback is unsat, got %s" name (kind r)) false)

let random_rounds ctx =
  let rnd = Random.State.make [| 20261114 |] in
  let label_id = ref 0 in
  for _trial = 1 to 30 do
    List.iter modes ~f:(fun (mode, name) ->
        let _, hinted_ask = fresh_solver ctx mode in
        let _, plain_ask = fresh_solver ctx mode in
        let tracked = ref [] in
        for _round = 1 to 1 + Random.State.int rnd 4 do
          let fresh_map =
            Map.Poly.of_alist_exn
            @@ List.init
                 (1 + Random.State.int rnd 3)
                 ~f:(fun _ ->
                   incr label_id;
                   (sprintf "#ZHR%d" !label_id, random_atom rnd))
          in
          tracked := Map.Poly.to_alist fresh_map @ !tracked;
          let hints =
            List.filter_map vars ~f:(fun v ->
                if Random.State.bool rnd then Some (Formula.eq (var v) (int 0))
                else None)
          in
          let plain = plain_ask fresh_map in
          let answer =
            match hinted_ask ~hints fresh_map with
            | `Sat model ->
                check
                  (sprintf "%s: random hinted model" name)
                  (holds model (hints @ List.map !tracked ~f:snd));
                `Sat model
            | _ -> hinted_ask ~asserted:true fresh_map
          in
          check
            (sprintf "%s: random answer kind %s vs %s" name (kind answer)
               (kind plain))
            (String.equal (kind answer) (kind plain))
        done)
  done

let () =
  let ctx = Z3.mk_context [ ("model", "true") ] in
  fixed_cases ctx;
  random_rounds ctx;
  printf "zero_hint_assumptions: %d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
