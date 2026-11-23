(* [PCSatCommon.LawPinInstance.instance] instantiates a free relation [r] over [S] and [Int] at
   [lambda x i. i = f(x)], [f] the only free function over [S] to [Int], writing each
   application [r(a, b)] as [b = f(a)], and only where that is a substitution instance of the
   formula.  Held here, on hand-made formulas (no solver):
   (1) on [r(y, j) => j >= 0 /\ f(y) >= 0] it fires: [r] is no longer free, [f] is, the
       application is written [j = f(y)], and the definition it returns is [r] with its sort;
   (2) it does not fire when [r] occurs unapplied, when [r] or [f] is bound somewhere in the
       formula, when [f] has another sort, when no function of the sort is free, or when two are;
   (3) with two relations over different index sorts, one of them unapplied, it instantiates
       the other only;
   each case printing FAIL with its name when it does not hold.  Run from anywhere. *)
open Core
open Ast
open Ast.LogicOld

let failures = ref 0
let checks = ref 0

let check name b =
  incr checks;
  if not b then (
    incr failures;
    printf "FAIL %s\n%!" name)

let s_rel = T_array.SArray (T_int.SInt, T_array.SArray (T_int.SInt, T_bool.SBool))
let s_fun = T_array.SArray (T_int.SInt, T_int.SInt)
let r = Ident.Tvar "R"
let f = Ident.Tvar "F"
let r2 = Ident.Tvar "R2"
let g = Ident.Tvar "G"
let y = Term.mk_var (Ident.Tvar "y") T_int.SInt
let j = Term.mk_var (Ident.Tvar "j") T_int.SInt

let app rel a b =
  Formula.of_bool_term
    (T_array.mk_select T_int.SInt T_bool.SBool
       (T_array.mk_select T_int.SInt
          (T_array.SArray (T_int.SInt, T_bool.SBool))
          (Term.mk_var rel s_rel) a)
       b)

let goal = Formula.geq j (T_int.zero ())
let base = Formula.mk_imply (app r y j) goal
let free phi = Formula.tvs_of phi
let instance phi = PCSatCommon.LawPinInstance.instance phi

let f_ge0 =
  Formula.geq
    (T_array.mk_select T_int.SInt T_int.SInt (Term.mk_var f s_fun) y)
    (T_int.zero ())

let () =
  match instance (Formula.mk_and base f_ge0) with
  | None -> check "fires on r(y, j) => j >= 0 /\\ f(y) >= 0" false
  | Some (phi', defs) ->
      check "r no longer free" (not (Set.mem (free phi') r));
      check "f free" (Set.mem (free phi') f);
      check "one definition, for r at its sort"
        (match defs with
        | [ ((x, s), _) ] -> Ident.tvar_equal x r && Stdlib.( = ) s s_rel
        | _ -> false);
      let expected =
        Formula.mk_imply
          (Formula.mk_atom @@ Atom.of_bool_term
             (T_bool.of_formula
                (Formula.eq j
                   (T_array.mk_select T_int.SInt T_int.SInt
                      (Term.mk_var f s_fun) y))))
          goal
      in
      let expected = Formula.mk_and expected f_ge0 in
      check "the application written as j = f(y)"
        (String.equal (Formula.str_of phi') (Formula.str_of expected))

let with_f phi =
  (* [f] free in the formula at its sort, as the input's clauses have it *)
  Formula.mk_and phi
    (Formula.geq
       (T_array.mk_select T_int.SInt T_int.SInt (Term.mk_var f s_fun) y)
       (T_int.zero ()))

let () =
  check "fires with f mentioned elsewhere" (Option.is_some (instance (with_f base)));
  let unapplied =
    Formula.mk_or (with_f base)
      (Formula.eq (Term.mk_var r s_rel) (Term.mk_var r2 s_rel))
  in
  check "r unapplied: none" (Option.is_none (instance unapplied));
  let r_bound =
    Formula.mk_and (with_f base)
      (Formula.mk_forall [ (r, s_rel) ] (app r j y))
  in
  check "r bound somewhere: none" (Option.is_none (instance r_bound));
  let f_bound =
    Formula.mk_and (with_f base)
      (Formula.mk_forall [ (f, s_fun) ]
         (Formula.geq
            (T_array.mk_select T_int.SInt T_int.SInt (Term.mk_var f s_fun) j)
            (T_int.zero ())))
  in
  check "f bound somewhere: none" (Option.is_none (instance f_bound));
  let f_other_sort =
    Formula.mk_and base
      (Formula.of_bool_term
         (T_array.mk_select T_int.SInt T_bool.SBool
            (Term.mk_var f (T_array.SArray (T_int.SInt, T_bool.SBool)))
            y))
  in
  check "f at another sort: none" (Option.is_none (instance f_other_sort));
  check "no function of the sort: none" (Option.is_none (instance base));
  let two_functions =
    Formula.mk_and (with_f base)
      (Formula.geq
         (T_array.mk_select T_int.SInt T_int.SInt (Term.mk_var g s_fun) y)
         (T_int.zero ()))
  in
  check "two functions of the sort: none" (Option.is_none (instance two_functions));
  (* two relations: R over Int, fully applied; R2 over Bool, compared as a whole array *)
  let s_rel2 = T_array.SArray (T_bool.SBool, T_array.SArray (T_int.SInt, T_bool.SBool)) in
  let s_fun2 = T_array.SArray (T_bool.SBool, T_int.SInt) in
  let two =
    Formula.mk_and (with_f base)
      (Formula.mk_and
         (Formula.eq (Term.mk_var r2 s_rel2) (Term.mk_var r2 s_rel2))
         (Formula.geq
            (T_array.mk_select T_bool.SBool T_int.SInt (Term.mk_var g s_fun2)
               (T_bool.mk_true ()))
            (T_int.zero ())))
  in
  match instance two with
  | None -> check "two relations, one usable: fires" false
  | Some (phi', defs) ->
      check "two relations: r instantiated" (not (Set.mem (free phi') r));
      check "two relations: r2 left as it was" (Set.mem (free phi') r2);
      check "two relations: one definition" (List.length defs = 1)

let () =
  printf "%d checks, %d failures\n" !checks !failures;
  if !failures > 0 then exit 1
