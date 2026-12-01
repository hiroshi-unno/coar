open Core
open Ast

(* Whether every unknown of a problem takes only SCALAR arguments: integers,
   reals, Booleans and bit-vectors.

   A shape test on the problem's signature, decided once and asking no solver,
   for the mechanisms of the learning loop whose gain lives in the structure of
   an unknown's arguments and whose cost is paid everywhere:

   - finding a conflict between a positive and a negative example by asking
     whether their arguments can be made equal, where intersecting their ground
     instances finds none: the conflicts that only this finds pair two examples
     whose parameters sit inside constructor terms, arrays or elements of an
     uninterpreted sort, where the one instance the instantiation picks per
     example never coincides with the other's;
   - resolving decided examples one step against the problem's own clauses,
     whose refutations come from a parametric example instantiated at the
     standard dummy of a structured sort -- a constant array, an arbitrary
     constructor term -- meeting a goal clause.

   On a scalar problem both still act (an integer parameter unifies, a ground
   point resolves) but add solver calls per labeling and examples per round,
   which is where they were seen to cost answers on linear-arithmetic inputs.

   Contract: [true] exactly when each unknown of [senv_of pcsp] -- predicate or
   function -- has a curried sort whose argument sorts are all [Int], [Real],
   [Bool] or a bit-vector sort.  A polymorphic unknown ([SForAll]) counts as
   non-scalar, and so does every sort this match does not name (a datatype, an
   uninterpreted sort, a sort variable, an array, a sequence, a tuple, a
   string), which is the direction that keeps a guarded mechanism on: [Sort.t]
   is an extensible variant, and a sort added elsewhere then switches nothing
   off silently.  A problem with no unknown is scalar. *)

let is_scalar_sort = function
  | Logic.IntTerm.SInt | Logic.RealTerm.SReal | Logic.BoolTerm.SBool
  | Logic.BVTerm.SBV _ ->
      true
  | _ -> false

let unknown_is_scalar = function
  | Logic.Sort.SForAll _ -> false
  | sort -> List.for_all (Logic.Sort.args_of sort) ~f:is_scalar_sort

let unknowns_take_only_scalars pcsp =
  Map.Poly.for_all (PCSP.Problem.senv_of pcsp) ~f:unknown_is_scalar

(* Whether a problem has ONE INITIAL STATE per fact: at least one clause has
   a head atom and no body atom, every such fact's head arguments are ground
   terms (no variable occurs in them), so each fact holds of exactly one tuple
   whatever its guard says, and at least one fact has an argument at all.

   The last condition is what keeps the test from holding vacuously.  A
   problem whose facts are all nullary names no data state in them: every
   data state enters through a clause whose head arguments are clause
   variables, that is a region.  The reduction of a transition system to a
   fixpoint problem has exactly this shape when its query is a nullary start
   predicate whose body draws every variable from a nondeterministic value;
   there the ground positives are samples of regions, and pushing each of them
   every round through a self-loop that leaves an argument free makes every
   sample a region again, instantiated at a fresh solver model each round.

   Why it matters, for the same mechanisms: on such a problem the only
   positive examples the counterexamples can supply directly are those
   tuples, and every other reachable state is a chain of resolution steps
   away from them -- a loop counted down from a constant, then the rest of
   the program from the state it exits in.  Resolving decided ground
   positives one step against the problem's clauses is then the derivation
   itself, where on a problem whose facts are regions the counterexamples
   sample positives from the region and the same resolvents only add points.

   Contract: [true] exactly when the clause set of [pcsp] ([clauses_of_opt];
   [false] when it is not in clause form) has a clause with one positive
   atom and no negative one, every clause of that shape has a head atom
   whose arguments have no free variable, and at least one of those head
   atoms has one argument or more.  A clause with more than one
   positive atom is not a fact and is not looked at.  Syntactic: a head
   argument that is a variable fixed by an equation of the guard counts as
   open, which can only answer [false]. *)
let facts_are_ground pcsp =
  match PCSP.Problem.clauses_of_opt pcsp with
  | None -> false
  | Some cls ->
      let facts =
        Set.filter cls ~f:(fun (_, ps, ns, _) ->
            Set.is_empty ns && Set.length ps = 1)
      in
      let args_of atm = snd (Logic.Term.let_var_app atm) in
      Set.for_all facts ~f:(fun (_, ps, _, _) ->
          Set.for_all ps ~f:(fun atm ->
              List.for_all (args_of atm) ~f:(fun t ->
                  Set.is_empty (Logic.Term.fvs_of t))))
      (* a fact of positive arity also makes [facts] non-empty *)
      && Set.exists facts ~f:(fun (_, ps, _, _) ->
             Set.exists ps ~f:(fun atm -> not (List.is_empty (args_of atm))))
