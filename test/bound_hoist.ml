(* Do the two exact rewrites behind [refute_by_unfolding.solve_linear] and
 * [refute_by_unfolding.hoist_bounds] keep their contracts?
 *   - [BoundHoist.norm_term] (flat integer sums) gives a term equal to its
 *     input in every model, on random integer terms with opaque subterms
 *     (asked of Z3), and folds [(x - 1) - 1] to a term no larger than
 *     [x - 2];
 *   - every bound [BoundHoist.implied_bounds] reads off a random formula
 *     (literals over three integers, conjunction, disjunction, negation and
 *     quantifiers) is implied by it, at both polarities, and [hoist] and
 *     [hoist_valid] return formulas equivalent to their input (asked of Z3);
 *     the bounds of a disjunction are those every disjunct implies, and a
 *     variable one disjunct leaves free gets none;
 *   - [UnfoldRefute.close_exists ~solve_linear] removes a bound variable an
 *     integer equation fixes with coefficient 1 or -1 over other variables and
 *     a literal, leaves one with coefficient 2 or one whose equation has a
 *     non-arithmetic summand (an accumulator), and is
 *     equivalent to the explicit existential (asked of Z3);
 *   - the unfolding of a bounded counter with [solve_linear] has no
 *     quantifier, is equivalent to the one without, and every disjunct of it
 *     bounds the counter, so its range is read at the top, where the
 *     unfolding without it gives none;
 *   - the refutation with both switches refutes the unsatisfiable counter
 *     problems the default refutes and refutes no satisfiable one.
 *
 * Build and run from the repository root with
 *   dune build test/bound_hoist.exe && ./_build/default/test/bound_hoist.exe *)

open Core
open Common.Ext
open Ast
open Ast.LogicOld
module U = PCSatCommon.UnfoldRefute
module B = PCSatCommon.BoundHoist

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

let int n = T_int.mk_int (Z.of_int n)
let si = T_int.SInt
let var x s = Term.mk_var (Ident.Tvar x) s
let x = var "x" si
let y = var "y" si
let z = var "z" si
let valid phi = Z3Smt.Z3interface.is_valid ~id:None (get_fenv ()) phi
let rnd = Random.State.make [| 20261005 |]
let pick l = List.nth_exn l (Random.State.int rnd (List.length l))

let rec rand_term d =
  if d = 0 || Random.State.int rnd 4 = 0 then
    pick [ x; y; z; int (Random.State.int rnd 7 - 3) ]
  else
    match Random.State.int rnd 6 with
    | 0 -> T_int.mk_add (rand_term (d - 1)) (rand_term (d - 1))
    | 1 -> T_int.mk_sub (rand_term (d - 1)) (rand_term (d - 1))
    | 2 -> T_int.mk_neg (rand_term (d - 1))
    | 3 -> T_int.mk_mul (int (Random.State.int rnd 5 - 2)) (rand_term (d - 1))
    | 4 -> T_int.mk_abs (rand_term (d - 1))
    | _ -> T_int.mk_mul (rand_term (d - 1)) (int (Random.State.int rnd 3))

let norm_terms () =
  let n = 150 in
  let good = ref 0 in
  for _ = 1 to n do
    let t = rand_term 5 in
    if valid (Formula.eq t (B.norm_term t)) then incr good
  done;
  check (sprintf "norm_term: equal to its input on %d of %d random terms" !good n)
    (!good = n);
  let t = T_int.mk_sub (T_int.mk_sub x (int 1)) (int 1) in
  check "norm_term: (x - 1) - 1 is no larger than x - 2"
    (Term.ast_size (B.norm_term t) <= Term.ast_size (T_int.mk_sub x (int 2)))

let rand_lit () =
  let c = int (Random.State.int rnd 11 - 5) in
  let t =
    pick [ x; y; z; T_int.mk_sub x y; T_int.mk_neg x; T_int.mk_add z (int 2) ]
  in
  pick [ Formula.leq t c; Formula.geq t c; Formula.lt t c; Formula.gt t c;
         Formula.eq t c; Formula.neq t c ]

let rec rand_formula d =
  if d = 0 || Random.State.int rnd 5 = 0 then rand_lit ()
  else
    match Random.State.int rnd 7 with
    | 0 | 1 -> Formula.mk_and (rand_formula (d - 1)) (rand_formula (d - 1))
    | 2 | 3 -> Formula.mk_or (rand_formula (d - 1)) (rand_formula (d - 1))
    | 4 -> Formula.mk_neg (rand_formula (d - 1))
    | 5 -> Formula.exists [ (Ident.Tvar "z", si) ] (rand_formula (d - 1))
    | _ -> Formula.forall [ (Ident.Tvar "z", si) ] (rand_formula (d - 1))

let implied () =
  let n = 150 in
  let implied_ok = ref 0 and equiv_ok = ref 0 and nonvacuous = ref 0 in
  for _ = 1 to n do
    let phi = rand_formula 4 in
    let pos = B.bounds_atoms (B.implied_bounds ~pos:true phi) in
    let neg = B.bounds_atoms (B.implied_bounds ~pos:false phi) in
    if not (List.is_empty pos && List.is_empty neg) then incr nonvacuous;
    if
      List.for_all pos ~f:(fun a -> valid (Formula.mk_imply phi a))
      && List.for_all neg ~f:(fun a ->
          valid (Formula.mk_imply (Formula.mk_neg phi) a))
    then incr implied_ok;
    if
      valid (Formula.mk_iff phi (fst (B.hoist phi)))
      && valid (Formula.mk_iff phi (fst (B.hoist_valid phi)))
    then incr equiv_ok
  done;
  check
    (sprintf "implied_bounds: every bound implied on %d of %d random formulas" !implied_ok n)
    (!implied_ok = n);
  check
    (sprintf "hoist, hoist_valid: equivalent to the input on %d of %d" !equiv_ok n)
    (!equiv_ok = n);
  check (sprintf "implied_bounds: some bound read on %d of %d (not vacuous)" !nonvacuous n)
    (!nonvacuous >= n / 4);
  (* a disjunction: x = 0 \/ (2 <= x /\ x <= 5 /\ y = 1) bounds x by [0, 5]
     and y not at all *)
  let phi =
    Formula.mk_or (Formula.eq x (int 0))
      (Formula.and_of [ Formula.geq x (int 2); Formula.leq x (int 5); Formula.eq y (int 1) ])
  in
  let m = B.implied_bounds ~pos:true phi in
  check "implied_bounds: the hull of the disjuncts' bounds of x is [0, 5]"
    (match Map.Poly.find m (Ident.Tvar "x") with
    | Some (Some lo, Some hi) -> Z.equal lo Z.zero && Z.equal hi (Z.of_int 5)
    | _ -> false);
  check "implied_bounds: a variable one disjunct leaves free gets no bound"
    (not (Map.Poly.mem m (Ident.Tvar "y")));
  (* the validity form reads the negation: not (x < 0 \/ x > 9) gives [0, 9] *)
  let m = B.implied_bounds ~pos:false (Formula.mk_or (Formula.lt x (int 0)) (Formula.gt x (int 9))) in
  check "implied_bounds ~pos:false: the negation of x < 0 \\/ x > 9 gives [0, 9]"
    (match Map.Poly.find m (Ident.Tvar "x") with
    | Some (Some lo, Some hi) -> Z.equal lo Z.zero && Z.equal hi (Z.of_int 9)
    | _ -> false)

let close () =
  let xs = [ (Ident.Tvar "x", si) ] in
  (* [close_exists] binds every variable other than the parameters *)
  let explicit conjs =
    Formula.exists
      (Set.to_list
         (Set.filter (Formula.term_sort_env_of (Formula.and_of conjs))
            ~f:(fun (v, _) -> not (Ident.tvar_equal v (Ident.Tvar "x")))))
      (Formula.and_of conjs)
  in
  let case name conjs ~removed =
    let closed = U.close_exists ~solve_linear:true xs conjs [] in
    check (sprintf "close_exists ~solve_linear: %s: y %s" name
             (if removed then "removed" else "kept"))
      (Bool.equal removed (Formula.number_of_quantifiers closed = 0));
    check (sprintf "close_exists ~solve_linear: %s: equivalent to the explicit existential" name)
      (valid (Formula.mk_iff closed (explicit conjs)))
  in
  case "x = y + 1" [ Formula.eq x (T_int.mk_add y (int 1)); Formula.lt y (int 3) ] ~removed:true;
  case "x = 3 - y" [ Formula.eq x (T_int.mk_sub (int 3) y); Formula.gt y (int 0) ] ~removed:true;
  case "x = 2y" [ Formula.eq x (T_int.mk_mul (int 2) y); Formula.gt y (int 0) ] ~removed:false;
  case "x = y + |y|" [ Formula.eq x (T_int.mk_add y (T_int.mk_abs y)); Formula.gt y (int 0) ] ~removed:false;
  case "x = y + |z| (a summand that is not a variable)"
    [ Formula.eq x (T_int.mk_add y (T_int.mk_abs z)); Formula.gt y (int 0) ] ~removed:false;
  check "close_exists without solve_linear keeps y in x = y + 1"
    (Formula.number_of_quantifiers
       (U.close_exists xs [ Formula.eq x (T_int.mk_add y (int 1)); Formula.lt y (int 3) ] [])
    > 0)

let app p sorts ts = Atom.mk_pvar_app (Ident.Pvar p) sorts ts
let p t = app "P" [ si ] [ t ]
let unknowns = Set.Poly.of_list [ Ident.Tvar "P" ]

let clause ?(ps = []) ?(ns = []) phi : ClauseOld.t =
  let env =
    Set.Poly.union_list
      (Formula.term_sort_env_of phi :: List.map (ps @ ns) ~f:Atom.term_sort_env_of)
  in
  (Map.of_set_exn (Logic.of_old_sort_env_set env), Set.Poly.of_list ps, Set.Poly.of_list ns, phi)

(* P(0); P(x) /\ x < 20 => P(x + 1); goal *)
let counter goal =
  [
    clause ~ps:[ p x ] (Formula.neq x (int 0));
    clause ~ps:[ p (T_int.mk_add x (int 1)) ] ~ns:[ p x ] (Formula.geq x (int 20));
    clause ~ns:[ p x ] goal;
  ]

let unfold () =
  let unf solve_linear =
    let m =
      U.unfoldings ~solve_linear ~linear:true ~depth:5 ~max_copies:4096 unknowns
        (counter (Formula.mk_true ()))
    in
    Map.Poly.find_exn m (Ident.Pvar "P")
  in
  let xs1, l1 = unf true and xs0, l0 = unf false in
  check "unfolding with solve_linear: no quantifier"
    (Formula.number_of_quantifiers l1 = 0);
  check "unfolding without it: quantified" (Formula.number_of_quantifiers l0 > 0);
  let l0' =
    Formula.subst
      (Map.Poly.of_alist_exn
         (List.map2_exn xs0 xs1 ~f:(fun (a, _) (b, s) -> (a, Term.mk_var b s))))
      l0
  in
  check "unfolding with solve_linear: equivalent to the one without"
    (valid (Formula.mk_iff l1 l0'));
  let x1 = fst (List.hd_exn xs1) in
  check "unfolding with solve_linear: its counter is bounded by [0, 4] at the top"
    (match Map.Poly.find (B.implied_bounds ~pos:true l1) x1 with
    | Some (Some lo, Some hi) -> Z.equal lo Z.zero && Z.equal hi (Z.of_int 4)
    | _ -> false);
  check "unfolding without it: no bound of the counter is read"
    (not (Map.Poly.mem (B.implied_bounds ~pos:true l0') x1));
  let refutes ~on goal =
    let ask phi = U.ask ~hoist:on ~timeout:(Some 10000) ~id:None phi in
    match
      U.refute ~solve_linear:on ~counter_cap:30 ~linear:true ~depth:4
        ~max_copies:4096 ~expired:(fun () -> false) ~ask unknowns (counter goal)
    with
    | _, Some _ -> true
    | _, None -> false
  in
  List.iter [ false; true ] ~f:(fun on ->
      let s = if on then "both switches" else "default" in
      check (sprintf "refute (%s): P x => x < 20 refuted" s) (refutes ~on (Formula.lt x (int 20)));
      check (sprintf "refute (%s): P x => x <= 20 not refuted" s)
        (not (refutes ~on (Formula.leq x (int 20))));
      check (sprintf "refute (%s): P x => x >= 0 not refuted" s)
        (not (refutes ~on (Formula.geq x (int 0)))))

let () =
  norm_terms ();
  implied ();
  close ();
  unfold ();
  printf "%d ok, %d failed\n" !ok !bad;
  exit (if !bad = 0 then 0 else 1)
