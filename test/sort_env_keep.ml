(* Is [Formula.term_sort_env_of ~keep phi] the set [Formula.term_sort_env_of
 * phi] restricted to the variables [keep] holds of?
 *
 * The transition-system conversion's weakest precondition asks, at every step,
 * which free variables of the precondition are nondet choices; it now collects
 * only those ([~keep]) instead of collecting every variable and filtering.  The
 * two must give the same set, binders, lets, nested formulas inside terms and
 * function applications included.
 *
 * 2,000 random formulas over integer variables, half of them named like nondet
 * choices (prefix "#nondet"), with nested universal and existential binders
 * (binding a nondet name or not), lets, implications, conjunctions,
 * disjunctions, negations, if-then-else terms (a formula inside a term) and
 * applications of an uninterpreted function: for each, the two sets must be
 * equal for the nondet filter, for its complement and for the filter that keeps
 * nothing.  A mutant [keep] that is ignored must be told apart.
 *
 *   dune build test/sort_env_keep.exe && ./_build/default/test/sort_env_keep.exe *)

open Core
open Ast
open Ast.LogicOld

let int_s = T_int.SInt
let names = [| "x"; "y"; "#nondet1"; "#nondet2"; "#nondet3_8_s"; "z" |]
let pick a = a.(Random.int (Array.length a))
let v n = Term.mk_var (Ident.Tvar n) int_s
let num i = T_int.mk_int (Z.of_int i)

let rec term d =
  match if d <= 0 then Random.int 2 else Random.int 5 with
  | 0 -> v (pick names)
  | 1 -> num (Random.int 3)
  | 2 -> T_int.mk_add (term (d - 1)) (term (d - 1))
  | 3 -> T_bool.ifte (formula (d - 1)) (term (d - 1)) (term (d - 1))
  | _ -> Term.mk_fvar_app (Ident.Tvar "f") [ int_s ] int_s [ term (d - 1) ]

and formula d =
  match if d <= 0 then 0 else Random.int 8 with
  | 0 -> Formula.geq (term (d - 1)) (term (d - 1))
  | 1 -> Formula.mk_and (formula (d - 1)) (formula (d - 1))
  | 2 -> Formula.mk_or (formula (d - 1)) (formula (d - 1))
  | 3 -> Formula.mk_imply (formula (d - 1)) (formula (d - 1))
  | 4 -> Formula.mk_neg (formula (d - 1))
  | 5 -> Formula.mk_forall [ (Ident.Tvar (pick names), int_s) ] (formula (d - 1))
  | 6 -> Formula.mk_exists [ (Ident.Tvar (pick names), int_s) ] (formula (d - 1))
  | _ ->
      Formula.mk_let_formula (Ident.Tvar (pick names)) int_s (term (d - 1))
        (formula (d - 1))

let is_nondet x = String.is_prefix (Ident.name_of_tvar x) ~prefix:"#nondet"

let () =
  Random.init 20261027;
  let n = 2000 and bad = ref 0 and mutant_caught = ref false and nonempty = ref 0 in
  for _ = 1 to n do
    let phi = formula 5 in
    let all = Formula.term_sort_env_of phi in
    List.iter
      [ is_nondet; Fn.non is_nondet; Fn.const false ]
      ~f:(fun keep ->
        let expected = Set.filter all ~f:(fun (x, _) -> keep x) in
        let got = Formula.term_sort_env_of ~keep phi in
        if not (Set.equal expected got) then (
          incr bad;
          printf "MISMATCH on %s\n" (Formula.str_of phi)));
    let expected = Set.filter all ~f:(fun (x, _) -> is_nondet x) in
    if not (Set.is_empty expected) then incr nonempty;
    (* the mutant: the restriction ignored *)
    if not (Set.equal expected all) then mutant_caught := true
  done;
  printf "formulas: %d, with a free nondet: %d, mismatches: %d, mutant told apart: %b\n"
    n !nonempty !bad !mutant_caught;
  if !bad > 0 || not !mutant_caught then exit 1
