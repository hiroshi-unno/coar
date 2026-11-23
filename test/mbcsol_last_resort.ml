(* The effect-constraint solver's last resort, under its two settings.

   When no rule implied by the constraints applies, [Guess] assigns the pure
   effect to every effect variable with a one-element composition left, and
   the empty closed signature to every row variable whose lower bound mentions
   it.  [Forced_shape] makes the same assignments except where every solution
   disagrees with them: an effect variable that an impure effect reaches
   through a row's lower and upper bounds is impure in every solution, and a
   row variable must contain every operation its upper bounds list.  The
   claim checked here is the one the setting rests on: [Forced_shape] differs
   from [Guess] only where [Guess] fails, and on a constraint set where [Guess]
   ends in a solution both end in the same one.  A second, smaller claim at
   the end is about how a row variable's assignment joins rows.

   Build and run with
     dune build test/mbcsol_last_resort.exe && ./_build/default/test/mbcsol_last_resort.exe
   Expected output: a final line "mbcsol_last_resort: N passed, 0 failed". *)
open Core
open Ast
open Ast.LogicOld

let config last_resort : RCaml.MBcsol.Config.t =
  {
    (Common.Util.config_default RCaml.MBcsol.Config.of_yojson "{}") with
    last_resort;
  }

module Guess = RCaml.MBcsol.Make (struct
  let config = config RCaml.MBcsol.Config.Guess
end)

module Forced = RCaml.MBcsol.Make (struct
  let config = config RCaml.MBcsol.Config.Forced_shape
end)

let passed = ref 0
let failed = ref 0

let check name result =
  if result then incr passed
  else (
    incr failed;
    printf "FAIL %s\n" name)

type outcome = Solved of Sort.e list * bool list | Failed of string

(* What a solution says about the given effect and row variables: each
   effect, and whether each row's domain is empty (fresh names differ between
   two runs, so solutions are compared by shape). *)
let shape_of_guess evs rvs effs rows =
  match Guess.solve effs rows with
  | sol ->
      Solved
        ( List.map evs ~f:(fun ev ->
              Option.value ~default:Sort.Pure (Map.Poly.find sol.etheta ev)),
          List.map rvs ~f:(fun rv ->
              match Map.Poly.find sol.otheta rv with
              | Some (Sort.OpSig (m, _)) -> List.is_empty m
              | _ -> true) )
  | exception Guess.Solve_failure reason -> Failed reason

let shape_of_forced evs rvs effs rows =
  match Forced.solve effs rows with
  | sol ->
      Solved
        ( List.map evs ~f:(fun ev ->
              Option.value ~default:Sort.Pure (Map.Poly.find sol.etheta ev)),
          List.map rvs ~f:(fun rv ->
              match Map.Poly.find sol.otheta rv with
              | Some (Sort.OpSig (m, _)) -> List.is_empty m
              | _ -> true) )
  | exception Forced.Solve_failure reason -> Failed reason

let same_shape a b =
  match (a, b) with
  | Solved (es1, rs1), Solved (es2, rs2) ->
      List.equal
        (fun e1 e2 -> Bool.equal (Sort.is_pure e1) (Sort.is_pure e2))
        es1 es2
      && List.equal Bool.equal rs1 rs2
  | Failed _, Failed _ -> true
  | _ -> false

let is_solved = function Solved _ -> true | Failed _ -> false

let comp ?(eff = Sort.Pure) s =
  Sort.{ op_sig = empty_closed_opsig; val_type = s; cont_eff = eff }

let closed ops = Sort.OpSig (Common.Util.ALMap.of_alist_exn ops, None)
let open_ rv = Sort.OpSig (Common.Util.ALMap.empty, Some rv)
let impure () = Sort.Eff (comp T_int.SInt, comp T_int.SInt)

let () =
  (* 1. An impure effect reaches [e] through a row: the lower bound gives Op
     an impure result, the upper bound gives it the result effect [e], and [e]
     also has a recursive bound, which only the last resort decides.  [e] is
     impure in every solution; [Guess] makes it pure and fails when the row is
     later closed, [Forced_shape] makes it impure and solves. *)
  let e = Ident.mk_fresh_evar () in
  let r = Ident.mk_fresh_rvar () and r3 = Ident.mk_fresh_rvar () in
  let f_imp = Sort.SArrow (T_int.SInt, comp ~eff:(impure ()) T_int.SInt) in
  let f_var = Sort.SArrow (T_int.SInt, comp ~eff:(Sort.EVar e) T_int.SInt) in
  (* a recursive bound: [e] below an effect whose final answer has effect [e] *)
  let effs =
    Set.Poly.singleton
      ( [ Sort.EVar e ],
        Sort.Eff (comp T_int.SInt, comp ~eff:(Sort.EVar e) T_int.SInt) )
  in
  (* the upper bound's tail [r3] has a lower bound mentioning itself, which
     keeps [r] from being closed before the effect variables are guessed *)
  let callback3 =
    Sort.SArrow
      ( T_int.SInt,
        Sort.{ op_sig = open_ r3; val_type = T_int.SInt; cont_eff = Pure } )
  in
  let rows =
    Set.Poly.of_list
      [
        (closed [ ("Op", f_imp) ], open_ r);
        ( open_ r,
          Sort.OpSig (Common.Util.ALMap.of_alist_exn [ ("Op", f_var) ], Some r3)
        );
        (closed [ ("Op9", Sort.SArrow (callback3, comp T_int.SInt)) ], open_ r3);
      ]
  in
  let g = shape_of_guess [ e ] [ r ] effs rows in
  let f = shape_of_forced [ e ] [ r ] effs rows in
  check "row-mediated impurity: Guess fails" (not (is_solved g));
  check "row-mediated impurity: Forced_shape solves" (is_solved f);
  (match f with
  | Solved (e_sol :: _, _) ->
      check "row-mediated impurity: the forced variable is impure"
        (not (Sort.is_pure e_sol))
  | _ -> ());
  (* 2. A row whose lower bound mentions itself (in the argument of Op's
     argument, so a finite solution exists) and whose upper bound lists Op:
     [Guess] closes it empty and fails on the upper bound, [Forced_shape] gives
     it Op. *)
  let r = Ident.mk_fresh_rvar () in
  let callback =
    Sort.SArrow
      ( T_int.SInt,
        Sort.{ op_sig = open_ r; val_type = T_int.SInt; cont_eff = Pure } )
  in
  let rows =
    Set.Poly.of_list
      [
        (closed [ ("Op", Sort.SArrow (callback, comp T_int.SInt)) ], open_ r);
        ( open_ r,
          closed
            [
              ( "Op",
                Sort.SArrow
                  (Sort.SArrow (T_int.SInt, comp T_int.SInt), comp T_int.SInt)
              );
            ] );
      ]
  in
  let g = shape_of_guess [] [ r ] Set.Poly.empty rows in
  let f = shape_of_forced [] [ r ] Set.Poly.empty rows in
  check "required domain: Guess fails" (not (is_solved g));
  check "required domain: Forced_shape solves" (is_solved f);
  (* 3. The upper bound requires Op2, which the closed lower bound does not
     list: no solution; [Forced_shape] says why. *)
  let r = Ident.mk_fresh_rvar () in
  let f_rec =
    Sort.SArrow
      ( T_int.SInt,
        Sort.{ op_sig = open_ r; val_type = T_int.SInt; cont_eff = Pure } )
  in
  let rows =
    Set.Poly.of_list
      [
        (closed [ ("Op", f_rec) ], open_ r);
        (open_ r, closed [ ("Op2", T_int.SInt) ]);
      ]
  in
  let g = shape_of_guess [] [ r ] Set.Poly.empty rows in
  let f = shape_of_forced [] [ r ] Set.Poly.empty rows in
  check "required not allowed: Guess fails" (not (is_solved g));
  check "required not allowed: Forced_shape fails with the domain reason"
    (match f with
    | Failed reason -> String.is_substring reason ~substring:"do not allow"
    | Solved _ -> false);
  (* 4. Sets on which Guess succeeds: both settings agree. *)
  let e = Ident.mk_fresh_evar () and e2 = Ident.mk_fresh_evar () in
  let e3 = Ident.mk_fresh_evar () in
  let r = Ident.mk_fresh_rvar () and r2 = Ident.mk_fresh_rvar () in
  let f_rec =
    Sort.SArrow
      ( T_int.SInt,
        Sort.{ op_sig = open_ r; val_type = T_int.SInt; cont_eff = Pure } )
  in
  let cases =
    [
      ( "recursive effect",
        Set.Poly.singleton ([ Sort.EVar e ], Sort.EVar e),
        Set.Poly.empty );
      ( "chain of effect variables",
        Set.Poly.of_list
          [ ([ Sort.EVar e ], Sort.EVar e2); ([ Sort.EVar e2 ], Sort.EVar e3) ],
        Set.Poly.empty );
      ( "impure bound below a variable",
        Set.Poly.of_list
          [ ([ impure () ], Sort.EVar e2); ([ Sort.EVar e ], Sort.EVar e2) ],
        Set.Poly.empty );
      ( "recursive effect bound decided by the last resort",
        Set.Poly.singleton
          ( [ Sort.EVar e ],
            Sort.Eff (comp T_int.SInt, comp ~eff:(Sort.EVar e) T_int.SInt) ),
        Set.Poly.empty );
      ( "recursive row without required operations",
        Set.Poly.empty,
        Set.Poly.singleton (closed [ ("Op", f_rec) ], open_ r) );
      ( "row below a row",
        Set.Poly.singleton ([ Sort.EVar e ], Sort.EVar e2),
        Set.Poly.of_list
          [ (closed [ ("Op", f_rec) ], open_ r); (open_ r, open_ r2) ] );
    ]
  in
  List.iter cases ~f:(fun (name, effs, rows) ->
      let g = shape_of_guess [ e; e2; e3 ] [ r; r2 ] effs rows in
      let f = shape_of_forced [ e; e2; e3 ] [ r; r2 ] effs rows in
      check (name ^ ": Guess solves") (is_solved g);
      check (name ^ ": same solution shape") (same_shape g f))

(* A second claim, about rows rather than the last resort: assigning a row
   variable joins the operations listed beside it with the assigned row's,
   an operation listed on both sides with the same signature is kept once,
   and one listed with two different signatures makes the solver fail with
   [Solve_failure] naming the operation, never with an internal [Failure]
   that its callers would not report as a refusal. *)
let () =
  let r = Ident.mk_fresh_rvar () and r2 = Ident.mk_fresh_rvar () in
  let row_a s = closed [ ("A", s) ] in
  (* the substitution itself: same signature kept once, different refused *)
  let open_with s rv =
    Sort.OpSig (Common.Util.ALMap.of_alist_exn [ ("A", s) ], Some rv)
  in
  let open_a = open_with T_int.SInt r in
  (match
     Term.subst_opsigs_opsig (Map.Poly.singleton r (row_a T_int.SInt)) open_a
   with
  | Sort.OpSig (m, None) ->
      check "join: a shared operation with one signature is kept once"
        (List.length m = 1)
  | _ -> check "join: a shared operation with one signature is kept once" false);
  check "join: a shared operation with two signatures is a row conflict"
    (match
       Term.subst_opsigs_opsig
         (Map.Poly.singleton r (row_a T_bool.SBool))
         open_a
     with
    | _ -> false
    | exception Failure msg ->
        String.is_prefix msg ~prefix:row_conflict_prefix
        && String.is_substring msg ~substring:" A ");
  (* through the solver: [r] is exactly {A : int} (its two bounds), and [r2]
     is equal to {A : bool | r} (its two bounds), which gives [r2] a binding
     that mentions [r]; assigning [r] then asks the join of A : bool with
     A : int.  Under the join there is no solution, so a refusal is right
     (taking the explicit entry, [r2] = {A : bool} would do: the refusal is a
     completeness cost of the join, not an error). *)
  let rows =
    Set.Poly.of_list
      [
        (open_ r, row_a T_int.SInt);
        (row_a T_int.SInt, open_ r);
        (open_ r2, open_with T_bool.SBool r);
        (open_with T_bool.SBool r, open_ r2);
      ]
  in
  let name = "row conflict through the solver: a refusal naming A" in
  match Guess.solve Set.Poly.empty rows with
  | _ -> check (name ^ " (solved instead)") false
  | exception Guess.Solve_failure reason ->
      check name
        (String.is_substring reason ~substring:"A with two different signatures")

let () =
  printf "mbcsol_last_resort: %d passed, %d failed\n" !passed !failed;
  if !failed > 0 then exit 1
