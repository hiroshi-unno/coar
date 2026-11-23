(* Whether a Z3 question asked with no budget of its own is held to the run's
   armed [Common.Timer] budget, and only to it.

   [Z3.Solver.check] and the optimiser's check run in native code with the
   runtime released, where the budget's alarm cannot raise: a question Z3 does
   not decide holds the run past its budget until the alarm can be delivered,
   which is when the call returns.  [Z3interface.armed_budget_ms] hands the
   time left of the budget to such a call as Z3's own [timeout].

   Both directions are asserted.  A question that is decided is answered
   under an armed budget exactly as without one (an optimum is still found).
   A question Z3 does not decide -- an optimisation over a nonlinear integer
   system with no model -- returns, and the budget's [Timeout] reaches the
   caller, within a second of the budget; the control asks the same question
   with an explicit budget longer than the armed one and shows the call
   outliving the armed budget, which is what every site without a budget did.

   Prints one line per check and the tally; exits 1 on a failure. *)

open Core
open Ast
open Ast.LogicOld

let checks = ref 0
let failures = ref 0

let report name ok detail =
  Int.incr checks;
  if ok then printf "ok    %-52s %s\n%!" name detail
  else (
    Int.incr failures;
    printf "FAIL  %-52s %s\n%!" name detail)

let var x = Term.mk_var (Ident.Tvar x) T_int.SInt
let int n = T_int.mk_int (Z.of_int n)
let cube t = T_int.mk_mul t (T_int.mk_mul t t)

(* x^3 + y^3 = z^3 over positive integers: no model (Fermat, n = 3), and Z3's
   nonlinear integer reasoning does not establish that *)
let fermat3 =
  [
    Formula.gt (var "x") (int 0);
    Formula.gt (var "y") (int 0);
    Formula.gt (var "z") (int 0);
    Formula.eq (T_int.mk_add (cube (var "x")) (cube (var "y"))) (cube (var "z"));
  ]

let budget_s = 3

(* runs [f] under an armed budget of [budget_s] seconds; the elapsed seconds
   and whether it ended with the budget's [Timeout] or a value *)
let under_budget f =
  let t0 = Core_unix.gettimeofday () in
  let r =
    Common.Timer.enable_timeout budget_s Fn.id ignore
      (fun () -> `Returned (f ()))
      (fun _ r -> r)
      (fun _ -> function Common.Timer.Timeout -> `Timed_out | e -> raise e)
  in
  (Core_unix.gettimeofday () -. t0, r)

let () =
  report "no budget armed: no bound"
    (Option.is_none (Z3Smt.Z3interface.armed_budget_ms ()))
    "";
  (let _, r = under_budget (fun () -> Z3Smt.Z3interface.armed_budget_ms ()) in
   match r with
   | `Returned (Some ms) ->
       report "a budget armed: the time left of it"
         (ms > 0 && ms <= budget_s * 1000)
         (sprintf "%d ms" ms)
   | _ -> report "a budget armed: the time left of it" false "none");
  (* decided: an optimum, as without a budget *)
  (let elapsed, r =
     under_budget (fun () ->
         Z3Smt.Z3interface.check_opt ~id:None Map.Poly.empty
           [ Formula.geq (var "x") (int 3) ]
           ~max:false (var "x"))
   in
   match r with
   | `Returned (Some (_, _, model)) ->
       let x =
         List.find_map model ~f:(fun ((v, _), t) ->
             if String.equal (Ident.name_of_tvar v) "x" then t else None)
       in
       report "decided optimisation is answered under a budget"
         (match x with
         | Some t -> String.equal (Term.str_of t) "3"
         | None -> false)
         (sprintf "x = %s in %.2f s"
            (Option.value_map x ~default:"?" ~f:Term.str_of)
            elapsed)
   | _ -> report "decided optimisation is answered under a budget" false "no optimum");
  (* undecided: bounded by the armed budget *)
  let bounded name f =
    let elapsed, r = under_budget f in
    report name
      (Float.( <= ) elapsed (Float.of_int budget_s +. 1.0))
      (sprintf "%s after %.2f s (budget %d s)"
         (match r with `Timed_out -> "timed out" | `Returned _ -> "returned")
         elapsed budget_s)
  in
  bounded "undecided optimisation stops at the budget" (fun () ->
      ignore
        (Z3Smt.Z3interface.check_opt ~id:None Map.Poly.empty fermat3 ~max:false
           (var "z")));
  bounded "undecided check_sat at armed_budget_ms stops" (fun () ->
      ignore
        (Z3Smt.Z3interface.check_sat
           ~timeout:(Z3Smt.Z3interface.armed_budget_ms ())
           ~id:None Map.Poly.empty fermat3));
  (* the control: an explicit budget longer than the armed one is Z3's, and
     the call outlives the armed budget, as a call with no budget did *)
  (let control_ms = (budget_s + 3) * 1000 in
   let elapsed, _ =
     under_budget (fun () ->
         ignore
           (Z3Smt.Z3interface.check_opt ~timeout:(Some control_ms) ~id:None
              Map.Poly.empty fermat3 ~max:false (var "z")))
   in
   report "control: a longer explicit budget outlives the armed one"
     Float.(elapsed > of_int budget_s +. 2.0)
     (sprintf "%.2f s (explicit %d ms)" elapsed control_ms));
  printf "\n%d checks, %d failures\n" !checks !failures;
  if !failures > 0 then exit 1
