(* Does the truth tables' validity budget keep its contract?
 *
 * [TruthTable.with_valid_budget] sets, for the duration of a call, a budget in
 * milliseconds for each validity question [TruthTable.eval_pred_aux] asks (the
 * labeler's [truth_table_valid_timeout_ms]).  Checked here:
 *   - [None] leaves the budget unset; [Some ms] sets it inside and restores
 *     the previous value on return, on raise and when nested;
 *   - the budget is per domain: a domain spawned while it is set sees none;
 *   - with a generous budget the cells are decided as without one: a ground
 *     cell (decided by evaluation), a guarded cell true, one false, one
 *     undecided;
 *   - with a one-millisecond budget a cell the solver needs work for is
 *     either undecided or decided as without the budget, never the other
 *     way, and a cell left undecided by the budget is not recorded as "not
 *     valid": asked afterwards without a budget it is decided.
 *
 *   dune build test/truth_table_budget.exe && ./_build/default/test/truth_table_budget.exe *)

open Core
open Ast
open Ast.LogicOld
open PCSatCommon

let ok = ref 0
let bad = ref 0

let check name b =
  if b then incr ok
  else (
    incr bad;
    printf "FAILED: %s\n" name)

let int n = T_int.mk_int (Z.of_int n)

let () =
  let open TruthTable in
  check "unset by default" (Option.is_none (valid_budget_ms ()));
  with_valid_budget None (fun () ->
      check "None leaves it unset" (Option.is_none (valid_budget_ms ())));
  with_valid_budget (Some 50) (fun () ->
      check "set inside"
        (Option.equal Int.equal (valid_budget_ms ()) (Some 50));
      with_valid_budget (Some 7) (fun () ->
          check "nested set"
            (Option.equal Int.equal (valid_budget_ms ()) (Some 7)));
      check "outer restored after nested"
        (Option.equal Int.equal (valid_budget_ms ()) (Some 50));
      with_valid_budget None (fun () ->
          check "None inside keeps the outer"
            (Option.equal Int.equal (valid_budget_ms ()) (Some 50)));
      let other = Domain.spawn (fun () -> valid_budget_ms ()) in
      check "another domain sees no budget"
        (Option.is_none (Domain.join other)));
  check "restored after return" (Option.is_none (valid_budget_ms ()));
  (try with_valid_budget (Some 5) (fun () -> failwith "raised")
   with Failure _ -> ());
  check "restored after raise" (Option.is_none (valid_budget_ms ()));
  (* cells: one qualifier [x >= 0] read at a ground and at guarded atoms *)
  let x = Ident.mk_fresh_tvar () in
  let qual = Formula.geq (Term.mk_var x T_int.SInt) (T_int.zero ()) in
  let eval qual atom =
    eval_pred_aux
      ~print:(fun _ -> ())
      ~id:None Map.Poly.empty Map.Poly.empty
      ([ (x, T_int.SInt) ], qual)
      atom
  in
  let guarded mk_cond =
    let y = Ident.mk_fresh_tvar () in
    let vy = Term.mk_var y T_int.SInt in
    (Map.Poly.singleton y T_int.SInt, mk_cond vy, [ T_int.SInt ], [ vy ])
  in
  let ground n = (Map.Poly.empty, Formula.mk_true (), [ T_int.SInt ], [ int n ]) in
  let same a b = Option.equal Bool.equal a b in
  List.iter
    [
      ("ground true", (fun () -> ground 1), Some true);
      ("ground false", (fun () -> ground (-1)), Some false);
      ("guarded true", (fun () -> guarded (fun v -> Formula.geq v (int 2))), Some true);
      ("guarded false", (fun () -> guarded (fun v -> Formula.leq v (int (-3)))), Some false);
      ("guarded undecided", (fun () -> guarded (fun v -> Formula.geq v (int (-4)))), None);
    ]
    ~f:(fun (name, atom, expected) ->
      check ("no budget: " ^ name) (same (eval qual (atom ())) expected);
      check ("generous budget: " ^ name)
        (same (with_valid_budget (Some 60_000) (fun () -> eval qual (atom ()))) expected));
  (* a cell the solver has to work for: [x <> 0] read at [y^3 + z^3 - w^3]
     under [1 <= y, z, w <= b], valid (Fermat's case n = 3) and decided by
     Z3 in tens of milliseconds, so one millisecond does not suffice.  The
     cell is asked first under the budget (a fresh question: the evaluator
     records every decided answer) and then without it *)
  let lost = ref 0 in
  List.iter [ 8; 9; 10; 11 ] ~f:(fun b ->
      let q = Formula.neq (Term.mk_var x T_int.SInt) (T_int.zero ()) in
      let v () = Term.mk_var (Ident.mk_fresh_tvar ()) T_int.SInt in
      let y = v () and z = v () and w = v () in
      let cube t = T_int.mk_mul (T_int.mk_mul t t) t in
      let senv =
        Map.Poly.of_alist_exn
          (List.map [ y; z; w ] ~f:(fun t ->
               match t with Term.Var (x, _, _) -> (x, T_int.SInt) | _ -> assert false))
      in
      let cond =
        Formula.and_of
        @@ List.concat_map [ y; z; w ] ~f:(fun t ->
               [ Formula.geq t (int 1); Formula.leq t (int b) ])
      in
      let a =
        (senv, cond, [ T_int.SInt ],
         [ T_int.mk_sub (T_int.mk_add (cube y) (cube z)) (cube w) ])
      in
      let budgeted = with_valid_budget (Some 1) (fun () -> eval q a) in
      let unbudgeted = eval q a in
      if Option.is_none budgeted then incr lost;
      check
        (sprintf "hard cell %d: budgeted undecided or as without the budget" b)
        (Option.is_none budgeted || same budgeted unbudgeted);
      check
        (sprintf "hard cell %d: decided without the budget" b)
        (same unbudgeted (Some true)));
  check "the 1 ms budget left some hard cell undecided" (!lost > 0);
  printf "truth_table_budget: %d ok, %d failed (%d hard cells lost to the 1 ms budget)\n"
    !ok !bad !lost;
  if !bad > 0 then exit 1
