(* Does the predicate eliminator's postponement of pure clauses' validity
 * questions ([PvarEliminator.PureToVerdict], switched by
 * [preprocessor.elimination.questions.defer_pure]'s [Defer_to_verdict] and
 * [Defer_to_round_end]) ask exactly the questions
 * it should, and read only what it may?
 *
 * Contract checked, over every combination of the flags, three answers of the
 * elimination's own question and two of the words question, for a pure clause
 * and one with a predicate application:
 *   - switched off, or for a clause with a predicate application, the
 *     elimination's own question is asked as without it, and its answer kept;
 *   - switched on, a pure clause is asked nothing at a simplification that is
 *     not a round's last one, and is kept whole;
 *   - at a round's last one with an unknown remaining ([defer] off), the
 *     elimination's own question is asked;
 *   - at a round's last one with no unknown left ([defer] on), the words-only
 *     mode asks only the words question, drops the clause only on its proof
 *     and never turns it into [false] (an [`Invalid] is read from the
 *     elimination's own question only); the round-end mode asks the
 *     elimination's own question.
 * Checked through [ClauseOld.simplify] with counting stand-ins for the two
 * questions.
 *
 * Build and run with
 *   dune build test/pure_to_verdict.exe && ./_build/default/test/pure_to_verdict.exe *)

open Core
open Ast
open Ast.LogicOld
module PV = Preprocessing.PvarEliminator.PureToVerdict

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    printf "FAIL %s\n" name)

let vi n = Term.mk_var (Ident.Tvar n) T_int.SInt

let pure_phi prefix n =
  Formula.or_of
  @@ List.init n ~f:(fun i ->
      Formula.mk_atom
        (T_int.mk_gt (vi (sprintf "%s%d" prefix i)) (T_int.mk_int (Z.of_int i))))

let pure : ClauseOld.t =
  (Map.Poly.empty, Set.Poly.empty, Set.Poly.empty, pure_phi "x" 3)

let papp = Atom.mk_pvar_app (Ident.Pvar "P") [ T_int.SInt ] [ vi "y" ]

let with_atom : ClauseOld.t =
  (Map.Poly.empty, Set.Poly.singleton papp, Set.Poly.empty, pure_phi "z" 3)

let unknowns = Set.Poly.singleton (Ident.Tvar "P")

let str_ans = function
  | `Valid -> "valid"
  | `Invalid -> "invalid"
  | `Unknown -> "unknown"

(* what [ClauseOld.simplify] returns: [`Dropped], [`Kept n] (n disjuncts),
   [`False] *)
let shape = function
  | None -> `Dropped
  | Some (_, _, _, phi) ->
      if Formula.is_false phi then `False
      else `Kept (Set.length (Formula.disjuncts_of phi))

let () =
  List.iter [ false; true ] ~f:(fun on ->
  List.iter [ false; true ] ~f:(fun words_only ->
  List.iter [ false; true ] ~f:(fun final ->
  List.iter [ false; true ] ~f:(fun defer ->
  List.iter [ `Valid; `Invalid; `Unknown ] ~f:(fun full_ans ->
  List.iter [ false; true ] ~f:(fun words_ans ->
  List.iter [ ("pure", pure, true); ("atom", with_atom, false) ]
    ~f:(fun (cname, cl, is_pure) ->
      let fulls = ref 0 and wordss = ref 0 in
      let full _ =
        incr fulls;
        full_ans
      in
      let words _ =
        incr wordss;
        words_ans
      in
      let cv = PV.wrap ~on ~words_only ~final ~defer ~full ~words cl in
      let r = shape (ClauseOld.simplify unknowns cv cl) in
      let base = shape (ClauseOld.simplify unknowns full cl) in
      let name =
        sprintf "on=%b words_only=%b final=%b defer=%b full=%s words=%b %s" on
          words_only final defer (str_ans full_ans) words_ans cname
      in
      (* [base] asked [full] once more; take that ask off *)
      let fulls = !fulls - 1 in
      if (not on) || not is_pure then (
        check (name ^ ": as without the switch") (Stdlib.( = ) r base);
        check (name ^ ": own question asked once") (fulls = 1 && !wordss = 0))
      else if not final then (
        check (name ^ ": nothing asked") (fulls = 0 && !wordss = 0);
        check (name ^ ": kept whole") (Stdlib.( = ) r (`Kept 3)))
      else if defer && words_only then (
        check (name ^ ": only the words asked") (fulls = 0 && !wordss = 1);
        check
          (name ^ ": dropped exactly on the words' proof, never false")
          (Stdlib.( = ) r (if words_ans then `Dropped else `Kept 3)))
      else (
        check (name ^ ": own question asked once") (fulls = 1 && !wordss = 0);
        check (name ^ ": as without the switch") (Stdlib.( = ) r base)))))))));
  printf "pure_to_verdict: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
