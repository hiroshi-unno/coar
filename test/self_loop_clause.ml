(* Which clauses count as self-loops?
 *
 * The resolver's problem-clause site can be told to resolve through a self-loop clause only from
 * parametric decided examples: a ground point pushed through a loop step [P(x) /\ c -> P(x')]
 * yields one more point of the same predicate, which the next round pushes again, so the loop is
 * unrolled one step per round and the example set grows by points no refutation needs.  The test
 * that selects those clauses is [Clause.is_self_loop], and what it must answer is exactly "does
 * some predicate occur both in the head and in the body":
 *   - a loop step, also one with a second body predicate, is a self-loop;
 *   - a clause whose head and body predicates differ is not, even when the body repeats one
 *     predicate twice (a join such as P(x) /\ P(y) -> Q(x, y));
 *   - a fact (no body) and a goal clause (no head) are not, and neither is a goal whose body
 *     repeats a predicate, since nothing is derived of the same predicate there;
 *   - a clause with two heads is a self-loop when either head occurs in the body.
 * A test that asked only whether the clause mentions one predicate twice, or only whether the
 * head predicate occurs somewhere, would pass the first bullet and fail another.
 *
 * No benchmark can state this: the classification decides which resolvents a run adds, which no
 * input records, so the clauses are built here.
 *
 * Build and run with
 *   dune build test/self_loop_clause.exe && ./_build/default/test/self_loop_clause.exe *)

open Core
open Ast
open Ast.Logic

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

let x = Term.mk_var (Ident.Tvar "x")
let y = Term.mk_var (Ident.Tvar "y")
let app p args = Term.mk_var_app (Ident.Tvar p) args
let clause ps ns : Clause.t =
  (Map.Poly.empty, Set.Poly.of_list ps, Set.Poly.of_list ns, BoolTerm.mk_bool false)

let () =
  check "loop step P(x) -> P(y)" (Clause.is_self_loop (clause [ app "P" [ y ] ] [ app "P" [ x ] ]));
  check "loop step with a second body predicate P(x) /\\ Q(x) -> P(y)"
    (Clause.is_self_loop (clause [ app "P" [ y ] ] [ app "P" [ x ]; app "Q" [ x ] ]));
  check "two heads, one of them in the body"
    (Clause.is_self_loop (clause [ app "Q" [ y ]; app "P" [ y ] ] [ app "P" [ x ] ]));
  check "step between two predicates P(x) -> Q(x) is not"
    (not (Clause.is_self_loop (clause [ app "Q" [ x ] ] [ app "P" [ x ] ])));
  check "join P(x) /\\ P(y) -> Q(x, y) is not"
    (not (Clause.is_self_loop (clause [ app "Q" [ x; y ] ] [ app "P" [ x ]; app "P" [ y ] ])));
  check "fact -> P(x) is not" (not (Clause.is_self_loop (clause [ app "P" [ x ] ] [])));
  check "goal P(x) -> false is not" (not (Clause.is_self_loop (clause [] [ app "P" [ x ] ])));
  check "goal P(x) /\\ P(y) -> false is not"
    (not (Clause.is_self_loop (clause [] [ app "P" [ x ]; app "P" [ y ] ])));
  printf "%d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
