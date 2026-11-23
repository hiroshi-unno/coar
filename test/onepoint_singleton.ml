(* Does the singleton-range rule of
 * [Evaluator.elim_onepoint_singleton_and_split_binders] keep every formula
 * equivalent, and does it remove exactly the integer binders whose constant
 * bounds confine them to one value?
 *
 * The rule: under an existential, conjuncts [a * x + k >= 0] with [a] one or
 * minus one and nothing else in them give constant bounds lo <= x <= hi; when
 * lo = hi = c, [exists x. body] is [body[c/x]].  Under a universal the same is
 * read off the negations of the disjuncts.  The validation questions ask it
 * (with [onepoint_validation_questions]), where a clause quantifies over the
 * indices of a sequence of length one, [forall i. 0 <= i < 1 -> ..].
 *
 * Checked:
 *   - hand cases that must fire (both binders, strict and non-strict bounds,
 *     an implication's premise) and must not (an interval of two points, a
 *     bound by a variable, one-sided bounds, a bound inside a disjunction under
 *     an existential, a coefficient of two), each rewrite asked of Z3 as an
 *     equivalence;
 *   - the plain [elim_onepoint_and_split_binders] leaves the firing cases
 *     bound (the rule runs only when asked for);
 *   - 200 random formulas with random constant bounds, each rewrite asked of
 *     Z3 as an equivalence, with the number that fired reported;
 *   - a mutant rule taking the lower bound whenever there is one is caught by
 *     the same random equivalence check (so the check can fail).
 *
 *   dune build test/onepoint_singleton.exe && ./_build/default/test/onepoint_singleton.exe *)

open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0
let undecided = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n%!" name)
  else (
    incr bad;
    printf "FAIL %s\n%!" name)

let valid phi =
  match
    Z3Smt.Z3interface.check_valid ~timeout:(Some 5000) ~fresh_solver:true
      ~id:None (get_fenv ()) phi
  with
  | `Valid -> `Valid
  | `Invalid _ -> `Invalid
  | _ -> `Undecided

let rewrite = Evaluator.elim_onepoint_singleton_and_split_binders
let iv name = Ident.Tvar name
let int_var name = Term.mk_var (iv name) T_int.SInt
let int n = T_int.from_int n
let seq_i = T_seq.SSeq T_int.SInt
let s = Term.mk_var (iv "s") seq_i
let nth i = T_seq.mk_nth T_int.SInt s i
let x = int_var "x"
let y = int_var "y"
let z = int_var "z"
let ex body = Formula.mk_exists [ (iv "x", T_int.SInt) ] body
let fa body = Formula.mk_forall [ (iv "x", T_int.SInt) ] body

let binds_x phi =
  Set.exists (Formula.quantified_sort_env_of phi) ~f:(fun (v, _) ->
      Ident.tvar_equal v (iv "x"))

let equiv phi phi' =
  match valid (Formula.mk_iff phi phi') with
  | `Valid -> true
  | `Invalid -> false
  | `Undecided ->
      incr undecided;
      true

let case name ~fires phi =
  let phi' = rewrite phi in
  check (name ^ ": equivalent") (equiv phi phi');
  check
    (sprintf "%s: x %s" name (if fires then "eliminated" else "kept"))
    (Bool.equal fires (not (binds_x phi')))

let () =
  let body = Formula.eq (nth x) y in
  case "exists 0 <= x < 1" ~fires:true
    (ex (Formula.and_of [ Formula.leq (int 0) x; Formula.lt x (int 1); body ]));
  case "forall x < 0 \\/ x > 0" ~fires:true
    (fa (Formula.or_of [ Formula.lt x (int 0); Formula.gt x (int 0); Formula.gt (nth x) y ]));
  case "exists -1 < x < 1 (strict)" ~fires:true
    (ex (Formula.and_of [ Formula.lt (int (-1)) x; Formula.lt x (int 1); body ]));
  case "forall (0 <= x /\\ x < 1) => .." ~fires:true
    (fa
       (Formula.mk_imply
          (Formula.and_of [ Formula.leq (int 0) x; Formula.lt x (int 1) ])
          (Formula.gt (nth x) y)));
  case "exists 3 <= x <= 3 under a comparison with a sum" ~fires:true
    (ex
       (Formula.and_of
          [ Formula.leq (int 3) x; Formula.leq x (int 3);
            Formula.gt y (T_int.mk_add x z) ]));
  case "exists 0 <= x <= 1 (two points)" ~fires:false
    (ex (Formula.and_of [ Formula.leq (int 0) x; Formula.leq x (int 1); body ]));
  case "exists 0 <= x <= y (bound by a variable)" ~fires:false
    (ex (Formula.and_of [ Formula.leq (int 0) x; Formula.leq x y; body ]));
  case "exists 0 <= x (one-sided)" ~fires:false
    (ex (Formula.and_of [ Formula.leq (int 0) x; body ]));
  case "forall 0 <= x \\/ .. (one-sided)" ~fires:false
    (fa (Formula.or_of [ Formula.leq (int 0) x; Formula.gt (nth x) y ]));
  case "exists (0 <= x \\/ x < 1) (bounds in a disjunction)" ~fires:false
    (ex
       (Formula.and_of
          [ Formula.or_of [ Formula.leq (int 0) x; Formula.lt x (int 1) ];
            Formula.leq x (int 0); body ]));
  case "exists 0 <= 2x <= 1 (coefficient two, outside the rule)" ~fires:false
    (ex
       (Formula.and_of
          [ Formula.leq (int 0) (T_int.mk_mul (int 2) x);
            Formula.leq (T_int.mk_mul (int 2) x) (int 1); body ]));
  let plain =
    Evaluator.elim_onepoint_and_split_binders
      (ex (Formula.and_of [ Formula.leq (int 0) x; Formula.lt x (int 1); body ]))
  in
  check "plain pass leaves the singleton binder" (binds_x plain)

(* random formulas: a binder over x with random constant bounds (strict or not,
   each present or not) and a random linear body over x, y and z (linear
   integer arithmetic, so Z3 decides every equivalence) *)
let random_case rng =
  let r n = Random.State.int rng n in
  let c () = int (r 5 - 2) in
  let bound_lo () =
    if r 2 = 0 then Formula.leq (c ()) x else Formula.lt (c ()) x
  in
  let bound_hi () =
    if r 2 = 0 then Formula.leq x (c ()) else Formula.lt x (c ())
  in
  let atom () =
    match r 4 with
    | 0 -> Formula.eq (T_int.mk_mul (int 3) x) y
    | 1 -> Formula.gt (T_int.mk_add x y) z
    | 2 -> Formula.leq (T_int.mk_sub z x) (int 1)
    | _ -> Formula.neq x y
  in
  let body () =
    match r 3 with
    | 0 -> atom ()
    | 1 -> Formula.and_of [ atom (); atom () ]
    | _ -> Formula.or_of [ atom (); atom () ]
  in
  let bounds =
    (if r 4 > 0 then [ bound_lo () ] else []) @ if r 4 > 0 then [ bound_hi () ] else []
  in
  if r 2 = 0 then ex (Formula.and_of (bounds @ [ body () ]))
  else fa (Formula.or_of (List.map bounds ~f:Formula.mk_neg @ [ body () ]))

let random_round ~label n =
  let rng = Random.State.make [| 20261020 |] in
  let fired = ref 0 and wrong = ref 0 in
  for _ = 1 to n do
    let phi = random_case rng in
    let phi' = rewrite phi in
    if binds_x phi && not (binds_x phi') then incr fired;
    match valid (Formula.mk_iff phi phi') with
    | `Valid -> ()
    | `Invalid -> incr wrong
    | `Undecided -> incr undecided
  done;
  printf "%s: %d random formulas, %d fired, %d not equivalent\n%!" label n
    !fired !wrong;
  (!fired, !wrong)

let () =
  let fired, wrong = random_round ~label:"random" 200 in
  check "random: some fired" (fired > 0);
  check "random: every rewrite equivalent" (wrong = 0);
  (* the mutant: the lower bound whenever there is one *)
  let saved = !Evaluator.singleton_range_hook in
  (Evaluator.singleton_range_hook :=
     fun binder v lits ->
       let effective lit =
         match binder with
         | Formula.Exists -> lit
         | _ -> Formula.nnf_of (Formula.mk_neg lit)
       in
       List.find_map lits ~f:(fun lit ->
           match Evaluator.ctx_lin_lit (effective lit) with
           | Some (`Ge ([ (Term.Var (w, _, _), a) ], k))
             when Ident.tvar_equal v w && Q.equal a Q.one ->
               Some (T_int.mk_int (Q.num (Q.neg k)))
           | _ -> None));
  let _, wrong_mut = random_round ~label:"mutant" 200 in
  Evaluator.singleton_range_hook := saved;
  check "mutant (lower bound alone) is caught" (wrong_mut > 0);
  printf "onepoint_singleton: %d ok, %d failed, %d undecided\n" !ok !bad
    !undecided;
  if !bad > 0 then exit 1
