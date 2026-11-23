(* The dynamic form of choosing between a recursive function's two forms in a
   problem: a clause that applies a counted recursive function stays as it is
   (the function a definition the solver unfolds) until validation leaves it
   undecided; then it is replaced by its encoding with a graph unknown
   ([PCSP.RecFunGraph.encode_clauses]) and the problem is solved again.  An
   SMT solver does no induction, so a clause whose check needs one is left
   undecided with the function as a definition, while as an unknown the
   induction is an invariant the loop synthesises; a clause whose check needs
   none is cheaper left alone, since a graph unknown is recursive and has to
   be synthesised.

   PROTOCOL.  [solve] arms the registry with the clauses it may encode, runs
   the given solve, and reads back the clauses the validator reported
   ([note_undecided]) while armed.  The validator, seeing a report pending at
   the end of a round that rejected every candidate, answers [Undecided]
   (the loop ends with [unknown]) instead of returning the vacuous
   counterexample an undecided clause otherwise gives.

   CONTRACT of [solve ~candidates p].
   - Pre: [candidates] are clauses of [p] in clause form; nothing else is
     ever encoded, and each of them at most once, so there are at most
     [|candidates|] restarts (each restart encodes at least one).
   - Each problem solved is equisatisfiable with [p]: every step replaces
     some clauses by their encodings, each equisatisfiable on its own with the
     other unknowns fixed (the argument of [PCSP.RecFunGraph]), so a
     solution of the step's result restricted to [p]'s unknowns solves [p]
     and a solution of [p] extended by the graphs solves the result.  Hence
     a [sat] of any problem solved is one of [p] (its extra entries are the
     graph unknowns) and an [unsat] of it is an [unsat] of [p].
   - The answer is the first one that is not an [unknown] with a report
     pending, or that [unknown] when the encoding changes nothing.
   - Examples carried across a restart.  The solver context keeps, from one
     solve to the next, the examples whose derivations name only clauses the
     new problem still has, and drops those derived from a clause that is
     gone, with everything derived from them; a refutation found after a
     restart therefore rests only on clauses of the problem it was found for,
     which is the problem its witness records.  The function environment is
     kept whole ([keep_functions]), so an example that mentions a counted
     function's terms keeps reading them as its definition.  An example of a
     problem is a consequence of that problem's clauses over its unknowns,
     and the encoding changes neither those unknowns' solutions nor the
     clauses the example came from, so a kept example stays sound.

   The registry is scoped dynamically to one solve and one domain.  The
   validator is built below the coordinator boundary and therefore reads the
   current domain's registry; nested solves install a fresh registry and
   restore the enclosing one on return. *)

open Core
open Common.Ext
open Ast

(* the clauses the current solve may encode, and those the validator found
   undecided among them *)
type t = {
  encodable : ClauseSet.t Atomic.t;
  pending : ClauseSet.t Atomic.t;
}

let create () =
  { encodable = Atomic.make Set.Poly.empty; pending = Atomic.make Set.Poly.empty }

let state_key : t option Domain.DLS.key =
  Domain.DLS.new_key ~split_from_parent:Fn.id (fun () -> None)

let with_state state f =
  let saved = Domain.DLS.get state_key in
  Domain.DLS.set state_key (Some state);
  Exn.protect ~f ~finally:(fun () -> Domain.DLS.set state_key saved)

(* how many restarts [solve] has made in this process: an instrument for
   tests; nothing reads it to decide *)
let restarts = Atomic.make 0

(* [COAR_RECFUN_DYNAMIC_TRACE] set: one line on stderr per restart (a
   diagnostic; nothing reads it) *)
let trace = Option.is_some (Sys.getenv "COAR_RECFUN_DYNAMIC_TRACE")

let rec add_pending state cl =
  let old = Atomic.get state.pending in
  if not (Atomic.compare_and_set state.pending old (Set.add old cl)) then
    add_pending state cl

(* [cl]: a clause the validator asked about and the solver neither confirmed
   nor refuted on the candidate *)
let note_undecided (cl : Clause.t) =
  match Domain.DLS.get state_key with
  | Some state when Set.mem (Atomic.get state.encodable) cl ->
      add_pending state cl
  | Some _ | None -> ()

let has_pending () =
  match Domain.DLS.get state_key with
  | Some state -> not (Set.is_empty (Atomic.get state.pending))
  | None -> false

let solve ?guarded_counter ~(solve : PCSP.Problem.t -> State.output Or_error.t)
    ~(candidates : ClauseSet.t) (p : PCSP.Problem.t) =
  let state = create () in
  let rec loop p remaining =
    let armed =
      PCSP.RecFunGraph.encodable_clauses ?guarded_counter
        (PCSP.Problem.params_of p) remaining
    in
    Atomic.set state.encodable armed;
    Atomic.set state.pending Set.Poly.empty;
    let disarm () =
      let chosen = Atomic.get state.pending in
      Atomic.set state.encodable Set.Poly.empty;
      Atomic.set state.pending Set.Poly.empty;
      chosen
    in
    let r =
      match with_state state (fun () -> solve p) with
      | r -> r
      | exception e ->
          ignore (disarm () : ClauseSet.t);
          raise e
    in
    let chosen = disarm () in
    match r with
    | Ok (PCSP.Problem.Unknown, _) when not (Set.is_empty chosen) ->
        let p', added =
          PCSP.RecFunGraph.encode_clauses ?guarded_counter ~only:(Set.mem chosen)
            ~keep_functions:true p
        in
        if List.is_empty added then r
        else (
          Atomic.incr restarts;
          if trace then
            eprintf
              "[recfun-dynamic] restart %d: %d clause(s) encoded, %d \
               unknown(s) introduced\n\
               %!"
              (Atomic.get restarts) (Set.length chosen) (List.length added);
          loop p' (Set.diff remaining chosen))
    | r -> r
  in
  loop p candidates
