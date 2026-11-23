(* A caller's template tier table: for some predicates of a muCLP problem, a
   tier per argument position, lower to be read first by the constraint
   solver's first candidate solutions.  Only the order of the tiers matters,
   not their values.  It is a hint: no answer depends on it, and every use of
   it in the solver changes only which candidates are proposed first, each of
   which is checked against the problem like any other.

   The table is received with positions in the problem as given, and the
   problem is then rewritten before it reaches the constraint solver: the
   optimizer removes predicates and argument positions, and the reduction
   renames every formal parameter apart.  So the table is kept by formal
   parameter NAME of each predicate ([t]), which the optimizer's argument
   removals keep, and read back as positions ([positions]) on the problem the
   reduction receives, just before it renames.  A predicate the rewriting
   removed has no entry left to read; a parameter whose name the table does
   not know (one the rewriting added) is given the predicate's lowest tier,
   so it is readable from the start.  Reading positions off names is exact as
   long as the steps between keep the names of the parameters they keep; if
   one renamed them, its predicates would lose their entries, which only
   makes the run the one without a table. *)
open Core
open Common.Ext
open Ast

(* as received: a predicate, and a tier per argument position *)
type received = (Ident.pvar * int list) list

(* per predicate, its parameters' tiers by name *)
type t = (Ident.pvar, (Ident.tvar, int) Map.Poly.t) Map.Poly.t

let empty : t = Map.Poly.empty
let is_empty (t : t) = Map.Poly.is_empty t

(* [uniform ts]: every tier of [ts] is the same, so the entry restricts
   nothing and is dropped *)
let uniform = function [] -> true | t0 :: ts -> List.for_all ts ~f:(( = ) t0)

(* [of_received muclp tiers]: the entries of [tiers] that fit [muclp] -- a
   predicate it defines, with as many tiers as it has parameters, not all
   equal -- by parameter name.  Guarantees: every key is a predicate of
   [muclp], and its map's keys are that predicate's parameters.  An entry that
   does not fit is dropped (the table is a hint, and the caller's problem is
   what the positions were written for). *)
let of_received (muclp : MuCLP.Problem.t) (tiers : received) : t =
  List.fold tiers ~init:Map.Poly.empty ~f:(fun acc (pvar, ts) ->
      match
        List.find muclp.preds ~f:(fun (q : MuCLP.Pred.t) ->
            Ident.pvar_equal q.name pvar)
      with
      | Some q when List.length q.args = List.length ts && not (uniform ts) ->
          Map.Poly.set acc ~key:pvar
            ~data:
              (Map.Poly.of_alist_reduce ~f:Int.min
              @@ List.map2_exn q.args ts ~f:(fun (x, _) r -> (x, r)))
      | _ -> acc)

(* [thread_names muclp]: the table the LLVM frontend gives a concurrent
   safety problem, read off the parameter names it mints: tier 0 for the
   shared variables and main's, 1 for another thread's position [t<k>_pc],
   2 for that thread's other locals [t<k>_*] ([k >= 1]).  Empty for a
   problem with no such parameter. *)
let thread_names (muclp : MuCLP.Problem.t) : received =
  let tier x =
    if not (VarRefine.is_worker_param x) then 0
    else
      let s = Ident.name_of_tvar x in
      match String.lsplit2 s ~on:'_' with Some (_, "pc") -> 1 | _ -> 2
  in
  List.filter_map muclp.preds ~f:(fun (q : MuCLP.Pred.t) ->
      let ts = List.map q.args ~f:(fun (x, _) -> tier x) in
      if uniform ts then None else Some (q.name, ts))

(* [positions t muclp]: for each predicate of [muclp] with an entry in [t],
   the tiers of its parameters in order, keyed by the name of the unknown the
   reduction makes of it ([U_<name>_]); parameters [t] does not name get the
   entry's lowest tier, and an entry left uniform is dropped.  The caller
   keeps only the keys whose unknown has exactly that arity: a reduction that
   extends an unknown's arguments (a least fixpoint's) has no reading of
   these positions. *)
let positions (t : t) (muclp : MuCLP.Problem.t) :
    (Ident.tvar, int list) Map.Poly.t =
  if is_empty t then Map.Poly.empty
  else
    Map.Poly.of_alist_exn
    @@ List.filter_map muclp.preds ~f:(fun (q : MuCLP.Pred.t) ->
        match Map.Poly.find t q.name with
        | None -> None
        | Some by_name ->
            let low =
              Map.Poly.fold by_name ~init:Int.max_value
                ~f:(fun ~key:_ ~data m -> Int.min m data)
            in
            let ts =
              List.map q.args ~f:(fun (x, _) ->
                  Option.value ~default:low (Map.Poly.find by_name x))
            in
            if uniform ts then None
            else Some (Ident.pvar_to_tvar (Ident.uninterp_pvar q.name), ts))
