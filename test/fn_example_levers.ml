(* Do the two example-side levers for functional witnesses keep their
 * contracts?
 *
 * [ExClause.simplify_totpvs ~with_positives:true] over a functional unknown's
 * input positions drops a body atom [FN(a, $v)] from an example clause with a
 * head exactly when the parameter [$v] occurs nowhere else: not among the
 * atom's inputs, not in another atom (head or body), and the atom carries no
 * guard -- since [forall v. not FN(a, v) \/ R] with [v] not in [R] says [R].
 * Without [~with_positives] a clause with a head is left as it was.
 *
 * [ExClauseSet.settle_pure_disjuncts] drops a clause's predicate-free
 * disjuncts only when the discharge proves their disjunction false for every
 * value (here Z3), and leaves a satisfiable one, and a clause with none.
 *
 * Mutation: a discharge that answers "valid" for everything makes the second
 * check fail, so the test can fail.
 *
 * Build and run with
 *   dune build test/fn_example_levers.exe && ./_build/default/test/fn_example_levers.exe *)

open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

let tv s = Ident.Tvar s
let vi s = Term.mk_var (tv s) T_int.SInt
let ci n = T_int.mk_int (Z.of_int n)
let fn = Ident.Pvar "FN_w"
let h = Ident.Pvar "H"
let params l = Map.Poly.of_alist_exn (List.map l ~f:(fun x -> (tv x, T_int.SInt)))

let atom ?(cond = Formula.mk_true ()) pv ps args =
  ExAtom.mk_ppapp (params ps, cond) pv
    (List.map args ~f:(fun _ -> T_int.SInt))
    args

let clause pos neg =
  ExClause.canon
    { ExClause.positive = Set.Poly.of_list pos; negative = Set.Poly.of_list neg }

let totpvs = Map.Poly.singleton (Ident.pvar_to_tvar fn) [ 0 ]
let simp cl = ExClause.simplify_totpvs ~with_positives:true totpvs cl
let heads_only cl = Set.is_empty (simp cl).negative

let () =
  let head = atom h [] [ ci 0 ] in
  check "FN(a, $v) => H(0) becomes H(0)"
    (heads_only (clause [ head ] [ atom fn [ "v" ] [ ci 1; vi "v" ] ]));
  check "kept when $v occurs in the head"
    (not
       (heads_only
          (clause [ atom h [ "v" ] [ vi "v" ] ] [ atom fn [ "v" ] [ ci 1; vi "v" ] ])));
  check "kept when $v is also the atom's input"
    (not (heads_only (clause [ head ] [ atom fn [ "v" ] [ vi "v"; vi "v" ] ])));
  check "kept when the result is a value, not a parameter"
    (not (heads_only (clause [ head ] [ atom fn [] [ ci 1; ci 7 ] ])));
  check "kept when the atom is guarded"
    (not
       (heads_only
          (clause [ head ]
             [
               atom ~cond:(Formula.mk_atom (T_int.mk_geq (vi "v") (ci 0))) fn [ "v" ]
                 [ ci 1; vi "v" ];
             ])));
  check "kept when $v occurs in another body atom"
    (not
       (heads_only
          (clause [ head ]
             [ atom fn [ "v" ] [ ci 1; vi "v" ]; atom h [ "v" ] [ vi "v" ] ])));
  check "without ~with_positives a clause with a head is unchanged"
    (let cl = clause [ head ] [ atom fn [ "v" ] [ ci 1; vi "v" ] ] in
     ExClause.equal cl (ExClause.simplify_totpvs totpvs cl));
  (* settling the pure disjuncts *)
  let discharge cond =
    match
      Z3Smt.Z3interface.check_valid ~timeout:(Some 2000) ~id:None
        (LogicOld.get_fenv ()) cond
    with
    | `Valid -> `Sat
    | _ -> `Unknown
  in
  let papp = Formula.mk_atom (Atom.mk_pvar_app h [ T_int.SInt ] [ vi "x" ]) in
  let unsat_pure =
    Formula.mk_and
      (Formula.mk_atom (T_int.mk_leq (ci 0) (T_int.mk_sub (ci (-1)) (vi "x"))))
      (Formula.mk_atom (T_int.mk_geq (vi "x") (ci 0)))
  in
  let sat_pure = Formula.mk_atom (T_int.mk_geq (vi "x") (ci 0)) in
  let settled phi = ExClauseSet.settle_pure_disjuncts ~discharge phi in
  check "a pure disjunct false for every value is dropped"
    (Stdlib.( = ) (settled (Formula.mk_or unsat_pure papp)) papp);
  check "a satisfiable pure disjunct is kept"
    (let phi = Formula.mk_or sat_pure papp in
     Stdlib.( = ) (settled phi) phi);
  check "a clause without pure disjuncts is unchanged"
    (Stdlib.( = ) (settled papp) papp);
  check "mutation: a discharge that proves everything drops a satisfiable disjunct"
    (let phi = Formula.mk_or sat_pure papp in
     not
       (Stdlib.( = )
          (ExClauseSet.settle_pure_disjuncts ~discharge:(fun _ -> `Sat) phi)
          phi));
  printf "%d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
