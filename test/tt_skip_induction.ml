(* Does [PCSatCommon.TruthTable.skip_induction_cells] keep its contract?
 * What is held:
 *   - [Evaluator.unfold_rec_apps_why] reports the guard it stopped at
 *     ([add2(1, 2 + p)] stops at a guard reading [p]), a completed unfolding
 *     as [Ok], and the other give-ups ([down(-1)]: the fuel) as [Stop_other];
 *   - with the switch on, a parametric cell whose qualifier applies a
 *     recursive function and whose unfolding stops at a guard reading one of
 *     the example's parameters is undecided and the solver is not asked;
 *   - with the switch off, the same cell is asked (under a short budget here,
 *     since without one the question does not return);
 *   - with the switch on, a ground cell, a parametric cell whose unfolding
 *     completes, a parametric cell whose qualifier applies no defined
 *     function, and a cell whose guard reads a free variable that is not a
 *     parameter of the example are evaluated as with it off (same value, same
 *     number of solver questions).
 * Solver questions are counted by the truth table's own census
 * ([COAR_RECQUAL_CENSUS]; a run started with the census disabled re-executes itself
 * with it enabled), which counts the cells whose qualifier applies a defined function; the non-recursive cell is
 * compared by value only.
 *
 * Build and run from the repository root with
 *   dune build test/tt_skip_induction.exe && ./_build/default/test/tt_skip_induction.exe *)

open Core
open Ast
open Ast.LogicOld
module TT = PCSatCommon.TruthTable

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n%!" name)
  else (
    incr bad;
    printf "FAIL %s\n%!" name)

let fixture =
  {|(set-logic HORN)
(define-fun-rec add2 ((x Int) (k Int)) Int (ite (<= k 0) x (+ (add2 x (- k 1)) 2)))
(define-fun-rec down ((n Int)) Int (ite (= n 0) 0 (+ 1 (down (- n 1)))))
(declare-fun inv (Int) Bool)
(assert (forall ((x Int)) (=> (= x 0) (inv x))))
(assert (forall ((x Int)) (=> (inv x) (inv (+ x 1)))))
(check-sat)
|}

let parse_fixture () =
  let file = Filename_unix.temp_file "tt_skip_induction" ".smt2" in
  Out_channel.write_all file ~data:fixture;
  Exn.protect
    ~f:(fun () ->
      ignore
        (PCSP.Parser.from_smt2_file
           ~print:(fun _ -> ())
           ~inline:true ~skolem_pred:true file
          : PCSP.Problem.t))
    ~finally:(fun () -> Sys_unix.remove file)

let tvar s = Ident.Tvar s

let app name args =
  let params, sret, _, _, _ = Map.Poly.find_exn (get_fenv ()) (tvar name) in
  Term.mk_fsym_app (FVar (tvar name, List.map params ~f:snd, sret)) args

let int n = T_int.mk_int (Z.of_int n)

(* solver questions asked so far for cells applying a defined function, both
   classes (the census's slots 4 and 12) *)
let solver_calls () =
  Atomic.get TT.RecQualCensus.counts.(4) + Atomic.get TT.RecQualCensus.counts.(12)

let skipped () =
  Atomic.get TT.RecQualCensus.counts.(7) + Atomic.get TT.RecQualCensus.counts.(15)

let show = function Some true -> "true" | Some false -> "false" | None -> "undecided"

let () =
  (* the census reads its variable once, when the library is initialised,
     which is before this line runs: so a process started with it disabled is
     replaced by one started with it enabled *)
  if not (Lazy.force TT.RecQualCensus.on) then (
    Core_unix.putenv ~key:"COAR_RECQUAL_CENSUS" ~data:"1";
    never_returns
      (Core_unix.exec ~prog:Stdlib.Sys.executable_name
         ~argv:(Array.to_list (Sys.get_argv ())) ()));
  parse_fixture ();
  let policy on =
    TT.make_policy ~eval_ground_qualifiers:on ~skip_induction:on
      ~seq_length_form:on ~instantiate_ints:on
      ~long_sequence:(if on then Some 7 else None)
      ~deep_unfolding:(if on then Some 11 else None) ()
  in
  let policy_on = policy true and policy_off = policy false in
  check "truth-table policies keep each solver's complete configuration"
    (policy_on.eval_ground_qualifiers && policy_on.skip_induction
    && policy_on.seq_length_form && policy_on.instantiate_ints
    && policy_on.long_sequence = 7 && policy_on.deep_unfolding = 11
    && not policy_off.eval_ground_qualifiers
    && not policy_off.skip_induction && not policy_off.seq_length_form
    && not policy_off.instantiate_ints && policy_off.long_sequence = 0
    && policy_off.deep_unfolding = 0);
  let arith_policy ask =
    ArithShape.{ ask_bound_questions = ask; ask_result_qelim = ask }
  in
  Atomic.set ArithShape.ask_bound_questions true;
  Atomic.set ArithShape.ask_result_qelim true;
  ArithShape.with_policy (arith_policy false) (fun () ->
      check "an explicit arithmetic-shape policy overrides legacy globals"
        (not (ArithShape.asks_bound_questions ())
        && not (ArithShape.asks_result_qelim ()));
      ArithShape.with_policy (arith_policy true) (fun () ->
          check "a nested arithmetic-shape policy is restored on return"
            (ArithShape.asks_bound_questions ()
            && ArithShape.asks_result_qelim ()));
      check "the enclosing arithmetic-shape policy is restored"
        (not (ArithShape.asks_bound_questions ())
        && not (ArithShape.asks_result_qelim ())));
  Atomic.set ArithShape.ask_bound_questions false;
  Atomic.set ArithShape.ask_result_qelim false;
  let x = tvar "x" and p = tvar "p" in
  let xv = Term.mk_var x T_int.SInt and pv = Term.mk_var p T_int.SInt in
  let params = [ (x, T_int.SInt) ] in
  let pvar = Ident.Pvar "inv" in
  let fenv =
    Map.Poly.filter_keys (get_fenv ()) ~f:(fun f ->
        String.equal (Ident.name_of_tvar f) "add2")
  in
  (* the reason the unfolding gives up *)
  (match
     Evaluator.unfold_rec_apps_why
       (Formula.mk_atom (T_int.mk_gt (app "add2" [ int 1; T_int.mk_add (int 2) pv ]) (int 0)))
   with
  | Error (Evaluator.Stop_at_guard c) ->
      check
        (sprintf "add2(1, 2 + p) > 0 stops at the guard %s, which reads p" (Term.str_of c))
        (Set.mem (Term.tvs_of c) p)
  | _ -> check "add2(1, 2 + p) > 0 stops at a guard" false);
  check "down(-1) = 0 gives up for another reason (the fuel)"
    (match Evaluator.unfold_rec_apps_why (Formula.eq (app "down" [ int (-1) ]) (int 0)) with
    | Error Evaluator.Stop_other -> true
    | _ -> false);
  check "add2(3, 2) = 7 unfolds completely"
    (match Evaluator.unfold_rec_apps_why (Formula.eq (app "add2" [ int 3; int 2 ]) (int 7)) with
    | Ok phi -> Formula.is_true phi
    | Error _ -> false);
  let cell policy qual atom =
    TT.with_valid_budget (Some 1000) (fun () ->
        TT.eval_pred ~policy ~print:(fun _ -> ()) ~id:None fenv Map.Poly.empty
          (params, qual) atom)
  in
  let parametric arg cond =
    ExAtom.PPApp ((Map.Poly.singleton p T_int.SInt, cond), ((pvar, [ T_int.SInt ]), [ arg ]))
  in
  (* runs [cell] with the switch at [on]: value, solver questions, skips *)
  let run on qual atom =
    let c0 = solver_calls () and s0 = skipped () in
    let v = cell (policy on) qual atom in
    (v, solver_calls () - c0, skipped () - s0)
  in
  (* the induction-needing cell: [x := 2 + p], [p >= 0] *)
  let induction_qual = Formula.mk_atom (T_int.mk_gt (app "add2" [ int 1; xv ]) (int 0)) in
  let induction_atom =
    parametric (T_int.mk_add (int 2) pv) (Formula.mk_atom (T_int.mk_geq pv (int 0)))
  in
  let v_off, calls_off, skip_off = run false induction_qual induction_atom in
  check
    (sprintf "off: the induction cell is asked (%d questions, %s, %d skipped)" calls_off
       (show v_off) skip_off)
    (calls_off > 0 && skip_off = 0);
  let v_on, calls_on, skip_on = run true induction_qual induction_atom in
  check
    (sprintf "on: the induction cell is skipped (%d questions, %s, %d skipped)" calls_on
       (show v_on) skip_on)
    (calls_on = 0 && skip_on = 1 && Option.is_none v_on);
  (* every other cell: as before.  The evaluator remembers every answer, so
     each arm gets its own copy of the cell, with the parameter (or free
     variable) named apart, for its questions to be counted afresh. *)
  let n = ref 0 in
  let same name mk =
    let fresh () =
      incr n;
      let v = tvar (sprintf "p%d" !n) in
      (v, Term.mk_var v T_int.SInt)
    in
    let qual0, atom0 = mk (fresh ()) and qual1, atom1 = mk (fresh ()) in
    let v0, c0, _ = run false qual0 atom0 in
    let v1, c1, s1 = run true qual1 atom1 in
    check
      (sprintf "%s: off %s/%d questions, on %s/%d questions/%d skipped" name (show v0) c0
         (show v1) c1 s1)
      (Option.equal Bool.equal v0 v1 && c0 = c1 && s1 = 0)
  in
  let parametric_at v arg cond =
    ExAtom.PPApp ((Map.Poly.singleton v T_int.SInt, cond), ((pvar, [ T_int.SInt ]), [ arg ]))
  in
  same "ground cell add2(x, x) > 5 at x = 3" (fun _ ->
      ( Formula.mk_atom (T_int.mk_gt (app "add2" [ xv; xv ]) (int 5)),
        ExAtom.PApp ((pvar, [ T_int.SInt ]), [ int 3 ]) ));
  same "parametric cell add2(x, 2) = x + 4 at x = p (the unfolding completes)"
    (fun (v, vt) ->
      ( Formula.eq (app "add2" [ xv; int 2 ]) (T_int.mk_add xv (int 4)),
        parametric_at v vt (Formula.mk_true ()) ));
  same "non-recursive parametric cell x > 0 at x = p, p >= 1" (fun (v, vt) ->
      ( Formula.mk_atom (T_int.mk_gt xv (int 0)),
        parametric_at v vt (Formula.mk_atom (T_int.mk_geq vt (int 1))) ));
  same "a guard reading a free variable that is not a parameter (x = q, q free)"
    (fun (_, qt) ->
      ( Formula.mk_atom (T_int.mk_geq (app "add2" [ int 1; xv ]) (int 1)),
        ExAtom.PApp ((pvar, [ T_int.SInt ]), [ qt ]) ));
  printf "tt_skip_induction: %d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
