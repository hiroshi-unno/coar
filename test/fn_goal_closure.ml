(* Does [SolutionTemplate.FnGoalClosure.close] keep its contract?  It is how
   the synthesis query states a goal clause over functional predicates under
   [parametric.fn_goal_constraint = Universal]: the clause's own variables left after
   the template substitution are bound universally, a template parameter is
   left free.

   Per case: (1) no variable the clause environment names is free in the
   result; (2) the free variables outside that environment are those of the
   input; (3) the result implies the input in every model (asked of Z3);
   (4) an input with no clause variable comes back physically unchanged.
   And the case the switch exists for: [x > p] with [x] a clause variable is
   satisfiable as it stands (a free [x] is existential to the solver), while
   its closure [forall x. x > p] is not, for any [p].  A mutant that binds
   nothing must be caught by (1) and by that case. *)
open Core
open Ast
open Ast.LogicOld
open Common.Combinator
module FGC = Synthesis.SolutionTemplate.FnGoalClosure

let ok = ref 0
let bad = ref 0
let quiet = ref false

let check name b =
  if b then incr ok
  else (
    incr bad;
    if not !quiet then printf "VIOLATION: %s\n" name)

let tv s = Ident.Tvar s
let iv name = Term.mk_var (tv name) T_int.SInt
let n k = T_int.mk_int (Z.of_int k)
let valid phi = Z3Smt.Z3interface.is_valid ~id:None Map.Poly.empty phi

let sat phi =
  match Z3Smt.Z3interface.check_sat ~id:None Map.Poly.empty [ phi ] with
  | `Sat _ -> true
  | _ -> false

(* the clause environment: x and y; p and q are template parameters *)
let uni_senv =
  Map.Poly.of_alist_exn
    [ (tv "x", Logic.IntTerm.SInt); (tv "y", Logic.IntTerm.SInt) ]

let free_names phi =
  Set.Poly.map (Formula.term_sort_env_of phi) ~f:(fst >> Ident.name_of_tvar)

let cases =
  let x = iv "x" and y = iv "y" and p = iv "p" and q = iv "q" in
  [
    ("x > p", Formula.gt x p);
    ("x + y = p /\\ y >= 0", Formula.and_of [ Formula.eq (T_int.mk_add x y) p; Formula.geq y (n 0) ]);
    ("x = y => p >= q", Formula.mk_imply (Formula.eq x y) (Formula.geq p q));
    ("p >= q (no clause variable)", Formula.geq p q);
    ( "exists y. y > x \\/ p = 0",
      Formula.or_of
        [
          Formula.mk_exists [ (tv "y", T_int.SInt) ] (Formula.gt y x);
          Formula.eq p (n 0);
        ] );
  ]

let run ~close =
  List.iter cases ~f:(fun (name, phi) ->
      let c = close phi in
      let fc = free_names c and fp = free_names phi in
      check (name ^ ": no clause variable free")
        (Set.for_all fc ~f:(fun v -> not (String.equal v "x" || String.equal v "y")));
      check (name ^ ": other free variables kept")
        (Set.equal fc (Set.filter fp ~f:(fun v -> not (String.equal v "x" || String.equal v "y"))));
      check (name ^ ": closure implies the input") (valid (Formula.mk_imply c phi));
      if Set.for_all fp ~f:(fun v -> not (String.equal v "x" || String.equal v "y"))
      then check (name ^ ": unchanged without clause variables") (phys_equal c phi));
  let phi = Formula.gt (iv "x") (iv "p") in
  check "x > p satisfiable as it stands" (sat phi);
  check "forall x. x > p unsatisfiable" (not (sat (close phi)))

(* [FnGoalClosure.is_fn_goal_clause]: which clauses the synthesis query
   states as functional goals.  A clause with no atom (it mentions no unknown)
   is not one: it names no template parameter, so its pure part selects no
   candidate, and asserting it asked the solver an unrelated, possibly
   undecidable satisfiability question on every query.  The mutant without
   the non-empty test accepts it and must be caught. *)
let goal_cases ~is_goal =
  let fn = tv "F" and ord = tv "P" in
  let is_fn v = Ident.tvar_equal v fn in
  let app f x = Logic.Term.mk_var_app f [ Logic.Term.mk_var (tv x) ] in
  let app2 f x y =
    Logic.Term.mk_var_app f [ Logic.Term.mk_var (tv x); Logic.Term.mk_var (tv y) ]
  in
  let set = Set.Poly.of_list in
  check "unknown-free clause is not a functional goal"
    (not (is_goal ~is_fn (set [], set [])));
  check "functional application in the body is one"
    (is_goal ~is_fn (set [], set [ app fn "x" ]));
  check "two functional applications are one"
    (is_goal ~is_fn (set [], set [ app fn "x"; app fn "y" ]));
  check "an ordinary unknown in the body is not"
    (not (is_goal ~is_fn (set [], set [ app fn "x"; app ord "y" ])));
  check "a head atom is not"
    (not (is_goal ~is_fn (set [ app ord "y" ], set [ app fn "x" ])));
  check "an application to two arguments is not"
    (not (is_goal ~is_fn (set [], set [ app2 fn "x" "y" ])))

let () =
  goal_cases ~is_goal:FGC.is_fn_goal_clause;
  let goal_ok = !ok and goal_bad = !bad in
  ok := 0;
  bad := 0;
  quiet := true;
  goal_cases ~is_goal:(fun ~is_fn (pos, neg) ->
      Set.is_empty pos
      && Set.for_all neg ~f:(fun t ->
             match Logic.Term.let_apps t with
             | Logic.Var (v, _), [ Logic.Var _ ] -> is_fn v
             | _ -> false));
  let goal_mutant_caught = !bad > 0 in
  printf "fn goal clauses: %d ok, %d violations; mutant (empty body accepted) %s\n"
    goal_ok goal_bad
    (if goal_mutant_caught then "caught" else "NOT caught");
  if goal_bad > 0 || not goal_mutant_caught then exit 1;
  ok := 0;
  bad := 0;
  quiet := false;
  run ~close:(FGC.close ~uni_senv);
  let real_ok = !ok and real_bad = !bad in
  ok := 0;
  bad := 0;
  quiet := true;
  (* the mutant binds nothing: it must be caught *)
  run ~close:Fn.id;
  let mutant_caught = !bad > 0 in
  printf "fn_goal_closure: %d ok, %d violations; mutant (no binding) %s\n"
    real_ok real_bad
    (if mutant_caught then "caught" else "NOT caught");
  if real_bad > 0 || not mutant_caught then exit 1
