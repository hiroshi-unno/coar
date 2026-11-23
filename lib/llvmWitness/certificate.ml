(* The evidence for a verdict on the direct LLVM translation's problem that a
   witness is built from, as the side that decided the verdict gives it: in
   the terms of the problem as the translation built it, predicates under
   their names and formulas over their parameters under their names.

   For a YES:
   - an invariant of a greatest-fixpoint predicate (a safety cut point [S_*])
     is a formula over its parameters that holds of every state its
     predicate is applied to on a reachable path: a post-fixpoint of its
     equation, given the others' invariants, that the query implies;
   - a transition of a least-fixpoint cut point (a termination loop head
     [W_*]) is a formula over its parameters [x] (a visit) and their copies
     [prev_name x] (an earlier visit of the same loop head, on the same
     execution, with no return to the head's function's caller between):
     a transitive relation containing every such pair, and well founded.
     The composer writes it as a loop transition invariant, which a
     validator checks for exactly these two properties.
   A predicate absent from a map has nothing to say; that only weakens the
   witness.

   For a NO, the path: the applications of the predicates along one
   execution that violates the property, in the order the execution makes
   them, from the query's, each with the value of every parameter as a
   numeral (an integer or bit-vector constant) or a Boolean constant.  A
   step may not simply be left out: a witness waypoint matches the FIRST
   time its location is reached after the previous one, so with a step
   inside a loop removed, the next kept one can match an earlier iteration
   than the execution's.  A step may be dropped only when the part of the
   execution it would end cannot reach the next kept step's location;
   otherwise the path is cut there (the steps before it are a prefix of the
   execution, still true).  The violation is the end of the path: after the
   last step, the property's failure is reachable without passing another
   predicate.  [violated_in], when given, is the predicate whose body the
   failure is in: not always the last step's, since a call's return summary
   is a step that comes after the call in the path and before the caller
   goes on to fail.  Without it the violation is looked for in the last
   step's function.

   A step's [binds] are the universally bound variables of the problem that
   take their values from the start of that step to the start of the next
   one in the path (to the violation, for the last step), in execution
   order: the nondeterministic values and the values called functions
   return, under their names in the problem, each a constant as the
   arguments are.  The first step's also begin with those the query binds
   before it.  A side that cannot tell them leaves them empty, which only
   weakens the witness.

   A step's [parent], when given, is the position (from 0) of the step whose
   body made the application: of the caller's step for a call's entry or
   return summary, of the previous visit for a loop's next one.  Positions
   count the path for [Fails] and the stem followed by the cycle for
   [Cycles].  So a failure inside a helper that the program calls from
   several places is located at the call its parent step made.  [None] for
   the query's own applications and where the side cannot tell. *)

open Ast
open Ast.LogicOld

type step = {
  pred : Ident.pvar;
  args : (Ident.tvar * Term.t) list;
  binds : (Ident.tvar * Term.t) list;
  parent : int option;
}

type t =
  | Holds of {
      invariants : (Ident.pvar, Formula.t) Core.Map.Poly.t;
      transitions : (Ident.pvar, Formula.t) Core.Map.Poly.t;
    }
  | Fails of { path : step list; violated_in : Ident.pvar option }
  | Cycles of {
      stem : step list;
      cycle : step list;
      recurrent : (Ident.pvar * Formula.t) option;
    }
      (** a NO of a termination problem: an infinite execution. [stem] then
          [cycle] are the predicates' applications in execution order, as in
          [Fails]; the execution is the stem followed by the cycle repeated
          forever, the cycle ending where its first step began (a lasso). The
          cycle's last step's [binds] run up to that return to the loop head.
          [cycle = []] says only that the execution passes the stem's LAST
          step's predicate (a loop head) infinitely often: its [args] are empty
          and nothing is claimed of the values. [recurrent], when given, is a
          set of states of that loop head the execution stays in at every visit
          (not produced yet). *)

(* The name of the copy of parameter [x] that holds its value at an earlier
   visit, in a transition. *)
let prev_name x = x ^ "__prev"

(* Invariants only, the evidence of a backend that solves the safety problem
   and nothing else. *)
let of_invariants invariants =
  Holds { invariants; transitions = Core.Map.Poly.empty }

(* -- A path from a refutation ------------------------------------------------ *)

let key (Ident.Pvar p, args) =
  p ^ "(" ^ String.concat "," (List.map Term.str_of args) ^ ")"

let ground_app = function
  | ExAtom.PApp ((p, _), args) -> Some (p, args)
  | _ -> None

(* The path of a refutation that PCSat recorded for the pCSP a safety problem
   [preds] (each greatest-fixpoint predicate with its parameters) reduces to,
   where each predicate [p] is the unknown [Ident.uninterp_pvar p].

   The refutation's examples are read as a graph over ground atoms: an
   example [=> P(a)] makes P(a) a start, [P(a) => Q(b)] an edge, [P(a) =>]
   P(a) an end; examples of any other shape are ignored.  A derived example
   [=> Q(b)] with a premise [=> P(a)] is an edge too, from P(a) to Q(b): the
   step the derivation took by resolving with an instance of a clause that
   is not itself recorded; and so is a derived [P(a) =>] with a premise
   [Q(b) =>], from P(a) to Q(b).  The path is a
   shortest one, by breadth-first search, from a start no edge enters to an
   end no edge leaves, else from any start to any end: the examples derived
   by propagation are starts and ends part of the way along an execution,
   and such a start or end would cut the path short.  Each atom on it whose
   unknown is one of [preds], at its arity, is a step, its arguments being
   that predicate's parameters' values.  Every edge is an instance of a
   clause, so consecutive steps are consecutive predicate applications of
   one execution; no path, when the refutation has none (one found by
   preprocessing that eliminated the predicates records no example), is the
   empty list. *)
let path_of_refutation ~(preds : (Ident.pvar * Ident.tvar list) list)
    (r : PCSP.Refutation.t) =
  let starts = (* global-ok: local to one call *) Hashtbl.create 16
  and ends = Hashtbl.create 16
  and edges = Hashtbl.create 64 in
  let atoms = (* global-ok: local to one call *) Hashtbl.create 64
  and entered = Hashtbl.create 64
  and left = Hashtbl.create 64 in
  let note a = Hashtbl.replace atoms (key a) a in
  let shape (n : PCSP.Refutation.node) =
    let pos =
      Core.Set.to_list n.example.positive |> List.filter_map ground_app
    in
    let neg =
      Core.Set.to_list n.example.negative |> List.filter_map ground_app
    in
    if
      Core.Set.length n.example.positive = List.length pos
      && Core.Set.length n.example.negative = List.length neg
    then
      match (neg, pos) with
      | [], [ b ] -> `Fact b
      | [ a ], [] -> `Goal a
      | _ -> `Other
    else `Other
  in
  let by_id = (* global-ok: local to one call *) Hashtbl.create 64 in
  List.iter
    (fun (n : PCSP.Refutation.node) -> Hashtbl.replace by_id n.id (shape n))
    r.nodes;
  let add_edge a b =
    note a;
    note b;
    let ka = key a and kb = key b in
    if ka <> kb then (
      Hashtbl.replace edges ka
        (kb :: Option.value ~default:[] (Hashtbl.find_opt edges ka));
      Hashtbl.replace entered kb ();
      Hashtbl.replace left ka ())
  in
  List.iter
    (fun (n : PCSP.Refutation.node) ->
      List.iter
        (fun id ->
          match (Hashtbl.find_opt by_id n.id, Hashtbl.find_opt by_id id) with
          | Some (`Fact b), Some (`Fact a) -> add_edge a b
          | Some (`Goal a), Some (`Goal b) -> add_edge a b
          | _ -> ())
        n.premises)
    r.nodes;
  List.iter
    (fun (n : PCSP.Refutation.node) ->
      let pos =
        Core.Set.to_list n.example.positive |> List.filter_map ground_app
      in
      let neg =
        Core.Set.to_list n.example.negative |> List.filter_map ground_app
      in
      if
        Core.Set.length n.example.positive = List.length pos
        && Core.Set.length n.example.negative = List.length neg
      then
        match (neg, pos) with
        | [], [ b ] ->
            note b;
            Hashtbl.replace starts (key b) ()
        | [ a ], [] ->
            note a;
            Hashtbl.replace ends (key a) ()
        | [ a ], [ b ] -> add_edge a b
        | _ -> ())
    r.nodes;
  let search starts is_end =
    let parent = Hashtbl.create 64 in
    let queue = Queue.create () in
    List.iter
      (fun k ->
        Hashtbl.replace parent k None;
        Queue.add k queue)
      starts;
    let rec go () =
      if Queue.is_empty queue then None
      else
        let k = Queue.pop queue in
        if is_end k then Some k
        else (
          List.iter
            (fun k' ->
              if not (Hashtbl.mem parent k') then (
                Hashtbl.replace parent k' (Some k);
                Queue.add k' queue))
            (List.rev (Option.value ~default:[] (Hashtbl.find_opt edges k)));
          go ())
    in
    let rec back k acc =
      match Hashtbl.find parent k with
      | None -> k :: acc
      | Some k' -> back k' (k :: acc)
    in
    Option.map (fun k -> back k []) (go ())
  in
  let keys tbl =
    Hashtbl.fold (fun k () acc -> k :: acc) tbl [] |> List.sort compare
  in
  let path =
    match
      search
        (List.filter (fun k -> not (Hashtbl.mem entered k)) (keys starts))
        (fun k -> Hashtbl.mem ends k && not (Hashtbl.mem left k))
    with
    | Some p -> p
    | None -> Option.value ~default:[] (search (keys starts) (Hashtbl.mem ends))
  in
  let unknowns =
    List.map (fun (p, params) -> (Ident.uninterp_pvar p, (p, params))) preds
  in
  List.filter_map
    (fun k ->
      let p, args = Hashtbl.find atoms k in
      match List.assoc_opt p unknowns with
      | Some (pred, params) when List.length params = List.length args ->
          Some
            { pred; args = List.combine params args; binds = []; parent = None }
      | _ -> None)
    path

(* The name of a predicate a labelled error event of the direct translation
   is reached through: this prefix, the label, [__] and a number.  It is no
   function's predicate. *)
let error_event_pred_prefix = "Error_event_"

(* The label of a labelled error event's predicate, [None] for any other. *)
let error_event_of_pred (Ident.Pvar name) =
  let n = String.length error_event_pred_prefix in
  if
    String.length name > n
    && String.equal (String.sub name 0 n) error_event_pred_prefix
  then
    let rest = String.sub name n (String.length name - n) in
    (* the label is what precedes the last [__] *)
    let rec last_sep i =
      if i < 0 then None
      else if
        Char.equal rest.[i] '_'
        && i + 1 < String.length rest
        && Char.equal rest.[i + 1] '_'
      then Some i
      else last_sep (i - 1)
    in
    match last_sep (String.length rest - 2) with
    | Some i when i > 0 -> Some (String.sub rest 0 i)
    | _ -> Some rest
  else None

(* The function a predicate of the direct translation belongs to, from its
   name [S_<function>_<point>] (also [W_] and [T_]); [None] for a labelled
   error event's predicate. *)
let function_of_pred (Ident.Pvar name as p) =
  match error_event_of_pred p with
  | Some _ -> None
  | None -> (
      match (String.index_opt name '_', String.rindex_opt name '_') with
      | Some i, Some j when j > i -> Some (String.sub name (i + 1) (j - i - 1))
      | _ -> None)
