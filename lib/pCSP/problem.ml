(* Predicate constraint satisfaction problems (pfwCSP), the representation
   that nearly every input class and solver in this tool reduces to.

   A problem is a set of constraints over unknown predicates and functions,
   held either as quantified formulas ([Raw]) or as clauses ([Cnf]), together
   with parameters ([Params.t]): the unknowns and their sorts, each unknown's
   kind (ordinary, well-founded, functional, non-empty, ...), the datatype and
   function environments, and the solver bookkeeping (dependencies,
   eliminated predicates and how to recover their solutions).  Semantics: a
   problem is satisfiable when every model of the background theory admits an
   interpretation of the unknowns, of the kinds declared, under which every
   constraint holds; a solver answers [Sat] by exhibiting one solution valid
   in every model, and [Unsat] by a refutation.

   Beside the accessors and printers, this module holds the transformations
   that run on every problem: conversion to negation and clausal normal form,
   [normalize], substitution of (partial) solutions, removal of unused
   parameters, the elimination of trivially satisfiable or unsatisfiable kinded
   predicates, and [make], which builds a problem from SMT-LIB assertions and
   Skolemises the existentials an unknown lies under.  [check_valid] checks a
   candidate solution clause by clause with the validity test it is given.
   [refuse_non_ord_kinds] is how a backend that cannot honour a predicate kind
   declines the problem as an unsupported input rather than answering a
   weaker question. *)
open Core
open Graph
open Common.Ext
open Common.Combinator
open Ast
open Ast.Logic

type t =
  | Raw of (sort_env_map * term) Set.Poly.t * Params.t
  | Cnf of ClauseSet.t * Params.t

(* A counterexample of PPDP 2009's procedure (Unno and Kobayashi,
   "Dependent Type Inference with Interpolants"): the unsatisfiable system
   unfolded along one derivation.  Each node is a clause instance: its head
   and body applications and its formula part, with the clause's variables
   renamed to the instance's own; a node's [i]-th child is the instance
   whose head derives the node's [i]-th body application, the two argument
   lists equal under [model].  [model] gives every variable of the
   derivation a value under which every instance holds, so no assignment of
   relations to the predicates satisfies the clauses ([counterexample_holds]
   checks it by evaluation).  [condition] is the refuted goal's body under
   the least solution, projected onto [vocabulary] (the goal's own
   variables, or those asked for); [model] restricted to [vocabulary]
   satisfies it.  [expansion] names the unfolding that was refuted. *)
type cex_node = {
  head : (Ident.pvar * LogicOld.Term.t list) option;
  body : (Ident.pvar * LogicOld.Term.t list) list;
  constr : LogicOld.Formula.t;
  sources : string list;
      (** where the clause was generated, when its producer recorded it *)
  children : cex_node list;
}

type counterexample = {
  condition : LogicOld.Formula.t;
  vocabulary : LogicOld.sort_env_list;
  model : (LogicOld.sort_bind * LogicOld.Term.t) list;
  derivation : cex_node;
  expansion : string;
}

type refutation =
  | Formula of LogicOld.Formula.t
  | Proof of Refutation.t
  | External of string
  | Counterexample of counterexample

type solution =
  | Sat of term_subst_map
  | Unsat of refutation option
  | Unknown
  | OutSpace of Ident.tvar list
  | Timeout

type oracle = CandSolOld.t option

let lts_str_of_solution = function
  | Sat _ -> "YES"
  | Unsat _ -> "NO"
  | Unknown | OutSpace _ | Timeout -> "MAYBE"

type bounds = (Ident.tvar, int * (sort_env_map * term)) Map.Poly.t

(* [GroundSeeds]' payload: each seed is a binder's name and its values;
   each atom a predicate's name and a value (or nothing) per argument, an
    application the seeds make ground where the binders' names are lost;
   [choice_values] are the values of every other integer variable;
   [atom_budget] and [max_combos] bound the instances the receiver builds;
   [trace] asks the receiver for a stderr line per seed message and per
   refutation holding seeded examples; [synthesis_reads] says whether the
   receiver's template synthesis reads the instances and what is derived
   from them (when false only resolution and labeling do);
   [refutation_cone] says whether the receiver keeps only the instances a
   labeling refutation of the message's instances can use;
   [stop_after_fruitless] ([Some k]) asks the receiver to unfold no further
   message once [k] consecutive messages kept no instance. *)
type ground_seeds = {
  seeds : (string * Ast.Value.t list) list;
  atoms : (string * Ast.Value.t option list) list;
  choice_values : Ast.Value.t list;
  atom_budget : int;
  max_combos : int;
  trace : bool;
  synthesis_reads : bool;
  refutation_cone : bool;
  stop_after_fruitless : int option;
}

type Common.Messenger.info +=
  | CandidateSolution of
      (term_subst_map
      * term_subst_map
      * ClauseSet.t
      * ClauseSet.t
      * (sort_env_map * LogicOld.FunEnv.t * (Ident.tvar, term) Hashtbl.Poly.t)
        option)
  | LowerBounds of bounds
  | UpperBounds of bounds
  | GroundSeeds of ground_seeds
      (** values for some of the problem's variables, named by the binders
          they came from, proposed by another solver (the primal-dual
          exchange's dual side): the receiver may hold ground instances of
          its own clauses at those values as examples, and nothing else.  Sent
          only by a configuration that asks for it. *)

module type ProblemType = sig
  val problem : t
end

let of_formulas ?(params = Params.empty) phis = Raw (phis, params)

let of_old_formulas ?(params = Params.empty) =
  Set.Poly.map ~f:ExtTerm.of_old >> of_formulas ~params

let of_clauses ?(params = Params.empty) cs = Cnf (cs, params)
let params_of = function Raw (_, params) | Cnf (_, params) -> params
let arg_original_names_of pcsp = (params_of pcsp).Params.arg_original_names
let senv_of pcsp = (params_of pcsp).Params.senv
let kind_map_of pcsp = (params_of pcsp).Params.kind_map
let kind_of pcsp = Map.Poly.find_exn (kind_map_of pcsp)

let kindpvs_of_aux pcsp is_kind =
  Map.key_set
  @@ Map.Poly.filter_keys ~f:(Map.Poly.mem (senv_of pcsp))
  @@ Map.Poly.filter ~f:is_kind @@ (params_of pcsp).Params.kind_map

(* The predicates whose kind a backend that solves ordinary Horn clauses cannot
   honour, with the kind, so that a refusal can name what it refused.

   Asking the question the other way round -- listing the kinds to refuse -- is
   what left DWF and non-emptiness accepted: the two CHC backends consulted only the
   well-founded and functional accessors, and a problem carrying either of the
   other kinds was converted into ordinary Horn relations with the kind's
   obligation silently dropped, so a non-empty predicate that must not be false
   everywhere, and a disjunctively well-founded one that must not contain a self
   loop, both came back sat.  Every kind but [Ord] is an obligation the clauses do
   not state, so [Ord] is the one to name and the rest follow from it -- including
   a kind added later, which is the point. *)
let non_ord_kinds_of pcsp =
  Map.Poly.to_alist
  @@ Map.Poly.filter_keys ~f:(Map.Poly.mem (senv_of pcsp))
  @@ Map.Poly.filter ~f:(Kind.is_ord >> not)
  @@ (params_of pcsp).Params.kind_map

let fnpvs_of pcsp = kindpvs_of_aux pcsp Kind.is_fn
let uniqpvs_of pcsp = kindpvs_of_aux pcsp Kind.is_uniq
let totpvs_of pcsp = kindpvs_of_aux pcsp Kind.is_tot
let wfpvs_of pcsp = kindpvs_of_aux pcsp Kind.is_wf
let dwfpvs_of pcsp = kindpvs_of_aux pcsp Kind.is_dwf
let nwfpvs_of pcsp = kindpvs_of_aux pcsp Kind.is_nwf
let paritypvs_of pcsp = kindpvs_of_aux pcsp Kind.is_parity
let admpvs_of pcsp = kindpvs_of_aux pcsp Kind.is_adm
let integpvs_of pcsp = kindpvs_of_aux pcsp Kind.is_integ

let fnpvs_senv_of pcsp =
  let fnpvs = fnpvs_of pcsp in
  Map.Poly.filter_keys (senv_of pcsp) ~f:(Set.mem fnpvs)

(* Every predicate single-valued at a known position, with that position: an
   [FN] predicate at its last argument, a [Uniq] one at its declared one.  The
   mechanisms that use only single-valuedness (the labeling's conflict learner,
   the witness checker's functionality query) read this rather than
   [fnpvs_senv_of], so a [Uniq] predicate reaches them and a totality-using
   mechanism never sees it. *)
let single_valued_pvs_of pcsp =
  let kind_map = kind_map_of pcsp in
  Map.Poly.filter_mapi (senv_of pcsp) ~f:(fun ~key ~data:sort ->
      match Map.Poly.find kind_map key with
      | Some Kind.FN -> Some (sort, List.length (Sort.args_of sort) - 1)
      | Some (Kind.Uniq (j, _)) -> Some (sort, j)
      | _ -> None)

let totpvs_senv_of pcsp =
  let totpvs = totpvs_of pcsp in
  Map.Poly.filter_keys (senv_of pcsp) ~f:(Set.mem totpvs)

(* The universally quantified positions of every total predicate: what the
   totality-using mechanisms need besides the name, since [Tot []] and
   [Tot (all but last)] are different obligations. *)
let tot_positions_of pcsp =
  let kind_map = kind_map_of pcsp in
  Map.Poly.filter_mapi (senv_of pcsp) ~f:(fun ~key ~data:_ ->
      Option.bind (Map.Poly.find kind_map key) ~f:Kind.tot_positions_of)

let wfpvs_senv_of pcsp =
  let wfpvs = wfpvs_of pcsp in
  Map.Poly.filter_keys (senv_of pcsp) ~f:(Set.mem wfpvs)

let dwfpvs_senv_of pcsp =
  let dwfpvs = dwfpvs_of pcsp in
  Map.Poly.filter_keys (senv_of pcsp) ~f:(Set.mem dwfpvs)

let nwfpvs_senv_of pcsp =
  Map.Poly.filter_mapi (senv_of pcsp) ~f:(fun ~key ~data:_ ->
      match Map.Poly.find (kind_map_of pcsp) key with
      | Some (Kind.NWF (nwf, (idl, idr))) ->
          Some
            ( nwf.name,
              nwf.sorts_shared,
              idl,
              Hashtbl.Poly.find_exn nwf.sorts_map idl,
              idr,
              Hashtbl.Poly.find_exn nwf.sorts_map idr )
      | _ -> None)

let paritypvs_senv_of pcsp =
  Map.Poly.filter_mapi (senv_of pcsp) ~f:(fun ~key ~data:_ ->
      match Map.Poly.find (kind_map_of pcsp) key with
      | Some (Kind.Parity (nwf, (idl, idr))) ->
          Some
            ( nwf,
              idl,
              Hashtbl.Poly.find_exn nwf.sorts_map idl,
              idr,
              Hashtbl.Poly.find_exn nwf.sorts_map idr )
      | _ -> None)

let npfvs_of pcsp =
  Set.Poly.filter_map
    (Map.to_set @@ senv_of pcsp)
    ~f:(fun (x, s) ->
      if Fn.non BoolTerm.is_bool_sort @@ Sort.ret_of s then Some x else None)

let pvs_of pcsp =
  Set.Poly.filter_map
    (Map.to_set @@ senv_of pcsp)
    ~f:(fun (x, s) ->
      if BoolTerm.is_bool_sort @@ Sort.ret_of s then Some x else None)

let dtenv_of pcsp = (params_of pcsp).Params.dtenv
let fenv_of pcsp = (params_of pcsp).Params.fenv
let sol_space_of pcsp = (params_of pcsp).Params.sol_space
let messenger_of pcsp = (params_of pcsp).Params.messenger
let sol_for_eliminated_of pcsp = (params_of pcsp).Params.sol_for_eliminated
let elimination_reasons_of pcsp = (params_of pcsp).Params.elimination_reasons
let sol_for_resolved_of pcsp = (params_of pcsp).Params.sol_for_resolved
let erasure_trail_of pcsp = (params_of pcsp).Params.erasure_trail
let args_record_of pcsp = (params_of pcsp).Params.args_record
let stable_clauses_of pcsp = (params_of pcsp).Params.stable_clauses
let partial_sol_targets_of pcsp = (params_of pcsp).Params.partial_sol_targets
let dep_graph_of pcsp = (params_of pcsp).Params.dep_graph
let id_of pcsp = (params_of pcsp).id

(* the KIND alone, like every other [is_*_pred] below *)
let is_ord_kind pcsp = Params.is_kind (params_of pcsp) Kind.is_ord

(* and the sort, which is a separate question: an unknown of kind [Ord] whose
   return sort is not [bool] is not a predicate at all -- an SMT-LIB
   [declare-const] of a bit-vector or integer sort read as a constrained Horn
   problem is one, and it has no template. *)
let is_bool_valued pcsp x =
  match Map.Poly.find (senv_of pcsp) x with
  | None -> false
  | Some s -> BoolTerm.is_bool_sort @@ Sort.ret_of s

(* Both, and the name says both on purpose.  This used to be [is_ord_pred],
   which names only the kind while conjoining the sort test, and every sibling
   on the chain it heads ([is_fn_pred], [is_tot_pred], [is_wf_pred], ...) is the
   kind alone -- so the one that carried a second conjunct was the one that did
   not look like it.  What that cost: an unknown of kind [Ord] returning a
   bit-vector fell through every arm of the template dispatch and the failure
   reported its KIND as unsupported, which is the half that is fine, sending a
   reader to the kind table where everything is in order.

   Every caller wants the conjunction -- the eliminator, because its rules
   assign [true] or [false] to the predicate and that is only a value if it is
   bool-valued; the template dispatch, because a template is what the sort
   decides; the partial-solution targets, for the same reason -- so the two
   halves are exposed beside it rather than spelled at four call sites. *)
let is_bool_valued_ord_pred pcsp x = is_ord_kind pcsp x && is_bool_valued pcsp x

let is_fn_pred pcsp = Params.is_kind (params_of pcsp) Kind.is_fn
let is_uniq_pred pcsp = Params.is_kind (params_of pcsp) Kind.is_uniq
let is_tot_pred pcsp = Params.is_kind (params_of pcsp) Kind.is_tot
let is_wf_pred pcsp = Params.is_kind (params_of pcsp) Kind.is_wf
let is_dwf_pred pcsp = Params.is_kind (params_of pcsp) Kind.is_dwf
let is_nwf_pred pcsp = Params.is_kind (params_of pcsp) Kind.is_nwf
let is_parity_pred pcsp = Params.is_kind (params_of pcsp) Kind.is_parity
let is_adm_pred pcsp = Params.is_kind (params_of pcsp) Kind.is_adm

let is_adm_pred_with_cond pcsp =
  Params.is_kind (params_of pcsp) Kind.is_adm_with_cond

(* the truth-value domain of an admissible unknown; [None] for another kind
   or an unknown without one *)
let adm_of pcsp tvar =
  Option.bind (Map.Poly.find (params_of pcsp).Params.kind_map tvar) ~f:Kind.adm_of

let is_integ_pred pcsp = Params.is_kind (params_of pcsp) Kind.is_integ

let is_int_fun pcsp x =
  Params.is_kind (params_of pcsp) Kind.is_int_fun x
  &&
  (*ToDo*)
  match Map.Poly.find (senv_of pcsp) x with
  | None -> false
  | Some s -> IntTerm.is_int_sort @@ Sort.ret_of s

let is_real_fun pcsp x =
  Params.is_kind (params_of pcsp) Kind.is_real_fun x
  &&
  match Map.Poly.find (senv_of pcsp) x with
  | None -> false
  | Some s -> ExtTerm.is_real_sort @@ Sort.ret_of s

let is_regex pcsp x =
  Params.is_kind (params_of pcsp) Kind.is_regex x
  &&
  (*ToDo*)
  match Map.Poly.find (senv_of pcsp) x with
  | None -> false
  | Some s -> RegexTerm.is_regex_sort s

(* The problem's clauses, with the stable ones unless [~full_clauses:false].
   Precondition: the problem is in its [Cnf] form. That is a state of the value,
   not a property of the input: it holds after [to_cnf] and [make], and not
   when a reader has just returned one. On a [Raw] problem this raises, and the
   message is kept as it is because diagnostics are keyed on it.
   [clauses_of_opt] is the total form, for a caller that cannot know which
   state it holds. *)
let clauses_of ?(full_clauses = true) = function
  | Raw _ -> failwith "The pfwCSP is not of CNF @ clauses_of"
  | Cnf (cnf, params) ->
      if full_clauses then Set.union cnf params.Params.stable_clauses else cnf

let clauses_of_opt ?(full_clauses = true) = function
  | Raw _ -> None
  | pcsp -> Some (clauses_of ~full_clauses pcsp)

let formulas_of ?(full_clauses = true) = function
  | Raw (phis, params) ->
      Set.union phis @@ ClauseSet.to_formulas
      @@ if full_clauses then params.Params.stable_clauses else Set.Poly.empty
  | Cnf (cnf, params) ->
      Set.union (ClauseSet.to_formulas cnf)
      @@ ClauseSet.to_formulas
      @@ if full_clauses then params.Params.stable_clauses else Set.Poly.empty

let formula_of ?(full_clauses = true) pcsp =
  let senvs, ts = Set.unzip @@ formulas_of ~full_clauses pcsp in
  ( Map.force_merge_list @@ Set.to_list @@ senvs,
    BoolTerm.and_of @@ Set.to_list ts )

let old_formulas_of ?(full_clauses = true) = function
  | Raw (phis, params) ->
      Set.union
        (Set.Poly.map
           ~f:(Tuple2.uncurry @@ ExtTerm.to_old_fml params.senv)
           phis)
      @@ Set.Poly.map ~f:(Clause.to_old_formula params.senv)
      @@ if full_clauses then params.Params.stable_clauses else Set.Poly.empty
  | Cnf (cnf, params) ->
      ClauseSetOld.to_formulas
      @@ ClauseSet.to_old_clause_set params.senv
      @@ Set.union cnf
      @@ if full_clauses then params.Params.stable_clauses else Set.Poly.empty

let old_formula_of ?(full_clauses = true) pcsp =
  LogicOld.Formula.and_of @@ Set.to_list @@ old_formulas_of ~full_clauses pcsp

(* [reads_open_term pcsp]: whether a formula of [pcsp] reads a value the
   background theory leaves open -- a division or remainder whose divisor is
   not a non-zero literal, a selector of a datatype with several constructors
   not guarded by its own tester, a sequence read, an exponentiation, a
   floating-point operation the standard leaves underspecified -- so that the
   formula can be true in one model of the theory and false in another.
   Contract: [false] means every formula of [pcsp] has, at each valuation of
   its variables and unknowns, one truth value in every model, so a
   refutation of [pcsp] -- an unsatisfiable answer, with or without a
   derivation -- holds in every model.  [true] promises nothing; it
   over-approximates: every formula counts, not only those a refutation
   uses, a selector guarded only by an [ite] on its tester counts, and a
   formula that cannot be converted counts.  An application of a defined
   function ([FVar]) counts only with [~definitions:true], and then when the
   body of a function applied (directly or through another applied body) in
   [params.fenv] reads an open value, or when the function is applied but
   not in [params.fenv]; with the default [false] such applications are not
   counted, which is right only for a caller whose defined functions are
   total and fixed by the theory (the strategy checks of the
   strategy-synthesis solver apply only generated size functions of
   datatypes, fixed by the constructor equations of their definition).
   Why it is asked: a solver's [Unsat] says only that no interpretation of
   the unknowns satisfies [pcsp] in every model at once, or that one model
   admits none; once a value is open, each model may have its own
   interpretation, so a caller that needs "in every model there is none"
   (the side that answers for the negation of the query) must not read
   [Unsat] that way when this holds.  Reads the stable clauses too. *)
let reads_open_term ?(definitions = false) pcsp =
  let applied = Hash_set.Poly.create () in
  let open_at_root = function
    | LogicOld.Term.FunApp
        ((LogicOld.T_int.Div _ | LogicOld.T_int.Rem _ | LogicOld.T_real.RDiv),
          [ _; b ],
          _ ) ->
        not (ClauseOld.nonzero_literal b)
    (* an embedded formula's own terms are visited by the traversal *)
    | LogicOld.Term.FunApp (LogicOld.FVar (f, _, _), _, _) ->
        if definitions then Hash_set.add applied f;
        false
    | LogicOld.Term.FunApp (LogicOld.T_bool.Formula _, _, _) -> false
    | LogicOld.Term.FunApp (sym, _, _) -> ClauseOld.theory_open_symbol sym
    | _ -> false
  in
  let exi_senv = senv_of pcsp in
  Set.exists (formulas_of pcsp) ~f:(fun (uni_senv, phi) ->
      try
        let phi =
          ClauseOld.settle_guarded_selector_reads
            (ExtTerm.to_old_fml exi_senv uni_senv phi)
        in
        let found = ref false in
        LogicOld.Formula.iter_term phi ~f:(fun t ->
            if (not !found) && open_at_root t then found := true);
        !found
      with exn when not (Common.Timer.is_async exn) -> true)
  || definitions
     &&
     (* the bodies of the applied defined functions, closed under the
        functions their bodies apply; each body is read once *)
     let fenv = (params_of pcsp).Params.fenv in
     let read = Hash_set.Poly.create () in
     let rec body_reads () =
       match
         Hash_set.find applied ~f:(fun f -> not (Hash_set.mem read f))
       with
       | None -> false
       | Some f -> (
           Hash_set.add read f;
           match Map.Poly.find fenv f with
           | None -> true
           | Some (_, _, body, _, _) ->
               let found = ref false in
               (try
                  LogicOld.Term.iter_term body ~f:(fun t ->
                      if (not !found) && open_at_root t then found := true)
                with exn when not (Common.Timer.is_async exn) ->
                  found := true);
               !found || body_reads ())
     in
     body_reads ()

let num_constrs pcsp = Set.length @@ formulas_of pcsp
let num_pvars pcsp = Set.length @@ pvs_of pcsp
let num_unknowns pcsp = Map.Poly.length @@ senv_of pcsp

let dtenv_of_def pcsp =
  let exi_senv = (params_of pcsp).senv in
  Set.fold ~init:Map.Poly.empty (formulas_of pcsp) ~f:(fun ret ->
      Tuple2.uncurry @@ ExtTerm.to_old_fml exi_senv
      >> LogicOld.DTEnv.of_formula
      >> LogicOld.DTEnv.force_merge ret)

(* [datatypes_used pcsp]: the datatypes [pcsp]'s constraints mention
   ([dtenv_of_def], stable clauses included) and those its unknowns' sorts
   mention, an argument or the result of each.  Unlike [dtenv_of], which a
   reader fills and a problem a solver builds from formulas leaves empty, this
   is computed from the problem itself, so it holds every datatype a solver
   context must declare to convert the problem's constraints and the
   templates of its unknowns; and unlike the process-global environment it
   holds nothing the problem does not mention (that environment carries
   datatypes seeded into every process and those of every input read).  A
   datatype is given with its definition, so declaring it declares its
   mutually recursive group and the datatypes its constructors' fields need.
   Raises as [LogicOld.DTEnv.force_merge] when two occurrences under one
   instance key are different datatypes. *)
let datatypes_used pcsp =
  let sort_terms =
    Map.Poly.fold (senv_of pcsp) ~init:[] ~f:(fun ~key:_ ~data acc ->
        let args, ret = Sort.args_ret_of data in
        List.fold (args @ [ ret ]) ~init:acc ~f:(fun acc sort ->
            let sort = ExtTerm.to_old_sort sort in
            let t = LogicOld.Term.mk_var (Ident.Tvar "dt_probe") sort in
            LogicOld.Formula.eq t t :: acc))
  in
  LogicOld.DTEnv.force_merge (dtenv_of_def pcsp)
    (LogicOld.DTEnv.of_formulas sort_terms)

let map_params ~f = function
  | Raw (phis, params) -> Raw (phis, f params)
  | Cnf (cls, params) -> Cnf (cls, f params)

let update_params pcsp params =
  match pcsp with
  | Raw (phis, _) -> Raw (phis, params)
  | Cnf (cls, _) -> Cnf (cls, params)

let update_params_dtenv pcsp =
  update_params pcsp
    {
      (params_of pcsp) with
      dtenv = LogicOld.DTEnv.force_merge (dtenv_of pcsp) @@ dtenv_of_def pcsp;
    }

(* [with_used_datatypes pcsp]: [pcsp] whose datatype environment also holds
   [datatypes_used pcsp] and the datatypes of the process-global function
   environment's definitions.  For a problem a solver builds from formulas,
   whose environment a reader never filled: a consumer that declares only
   [dtenv_of] -- a solver context, a printer, a CHC backend -- then sees the
   datatypes the constraints, the unknowns and the size functions it also
   declares are over.  Only declarations are added: the constraints, the
   unknowns and their kinds are unchanged.  Nothing else of the
   process-global datatype environment is added, since that environment
   holds datatypes seeded into every process, and a solver context declaring
   datatypes it never uses is a different context to search in. *)
let with_used_datatypes pcsp =
  let used =
    LogicOld.DTEnv.force_merge (datatypes_used pcsp)
      (LogicOld.datatypes_of_fenv (LogicOld.get_fenv ()))
  in
  update_params pcsp
    {
      (params_of pcsp) with
      dtenv = LogicOld.DTEnv.force_merge (dtenv_of pcsp) used;
    }

let set_params_sol_space pcsp sol_space =
  update_params pcsp { (params_of pcsp) with sol_space }

(* [pcsp] with its function environment ([Params.fenv]) restricted to the
   definitions its constraints (stable clauses included) reach -- applied
   directly, or through the body or the recorded property of another reached
   definition -- and the datatypes' size functions, which are kept whatever
   applies them. Reachability does not certify that omitted recursive
   equations impose no constraint: reusing this restricted environment as the
   complete background context needs a model-extension precondition, which
   this walk does not check. What it changes here is what reads the
   environment as vocabulary: the template hypothesis space applies
   every non-size function of [Params.fenv] to the parameters' terms, so an
   unused recursive definition becomes qualifiers whose truth at a parametric
   example is a question about the recursion.  The process-global environment
   ([LogicOld.get_fenv]) is left as it is.  Returns [pcsp] itself (physically)
   when nothing is dropped. *)
(* The functions a reconstruction pass added to the environment as
   vocabulary: applied by no clause, they are read by the hypothesis space
   only, so the pruning below keeps them as roots.  Written once, before
   solving, by the solver that runs the pass. *)
let reconstructed_functions : Ident.tvar Set.Poly.t Atomic.t =
  Atomic.make Set.Poly.empty

(* The functions of the environment a reconstruction pass found equal to a
   function it reconstructed (its [reuse_equal]): already in the environment,
   so not among [reconstructed_functions] and kept in the hypothesis space
   whatever [reconstructed_fun_terms] says, but read, like the names there,
   by the bounded reconstructed-function vocabulary and kept as roots by the
   pruning below.  Written once, before solving, by the solver that runs the
   pass. *)
let reconstruction_aliases : Ident.tvar Set.Poly.t Atomic.t =
  Atomic.make Set.Poly.empty

(* The functions of [fenv] that [term] reads, and with [~applied_only:true]
   only those it applies to at least one argument: the names its old-language
   conversion turns into [FVar] applications (a nullary one becomes a
   variable).  Read on the term itself, because that conversion resolves a
   name the unknowns and the universal variables do not bind through the
   PROCESS-GLOBAL function environment, and so raises on a caller that
   restored that environment without these definitions (an API caller that
   parsed under a saved environment), where the problem's own [fenv] still
   holds them.  [bound] holds the names that shadow a function: the unknowns,
   the formula's universal variables and the binders above the subterm. *)
let known_functions_read ~applied_only fenv ~bound term =
  let known bound var = (not (Set.mem bound var)) && Map.Poly.mem fenv var in
  let rec aux bound acc = function
    | Var (var, _) -> if (not applied_only) && known bound var then Set.add acc var else acc
    | Con _ -> acc
    | App (t1, t2, _) ->
        let acc =
          match t1 with
          | Var (var, _) when known bound var -> Set.add acc var
          | _ -> acc
        in
        aux bound (aux bound acc t1) t2
    | Bin (_, var, _, body, _) -> aux (Set.add bound var) acc body
    | Let (var, _, def, body, _) ->
        aux bound (aux (Set.add bound var) acc body) def
    | TyApp (t, _, _) | TyLam (_, t, _) -> aux bound acc t
  in
  aux bound Set.Poly.empty term

(* [known_functions_read] over every constraint of [pcsp], stable clauses
   included, each under its own universal variables and the unknowns *)
let known_functions_read_by_constraints ~applied_only fenv pcsp =
  let unknowns = Map.key_set (senv_of pcsp) in
  Set.Poly.union_list
  @@ List.map ~f:(fun (uni_senv, phi) ->
         known_functions_read ~applied_only fenv
           ~bound:(Set.union unknowns (Map.key_set uni_senv))
           phi)
  @@ Set.to_list @@ formulas_of pcsp

(* [prune_unreached_definitions pcsp]: [pcsp] with its own function
   environment cut to the definitions its constraints reach (and the size
   functions); run when PCSat's [recursive_functions.definitions.prune_unreached]
   is set.  Not meaning-preserving in general: an omitted recursive definition
   can constrain a symbol the constraints use without applying the function (an
   unused [b x = (b x xor p)] forces [p] false), so a solution of the pruned
   problem is one of the original, but a refutation of it (a counterexample
   model, an [unsat]) need not be.  Preservation needs a model of the omitted
   equations extending every model of the kept ones; this walk does not check
   it, so a caller that reads a refutation of the result checks it first (PCSat
   keeps the original unless [Z3interface.omission_extends_models] holds). *)
let prune_unreached_definitions pcsp =
  let params = params_of pcsp in
  let fenv = params.Params.fenv in
  if Map.Poly.is_empty fenv then pcsp
  else
    let called syms =
      Set.Poly.filter_map syms ~f:(function
        | LogicOld.FVar (v, _, _) when Map.Poly.mem fenv v -> Some v
        | _ -> None)
    in
    let rec close seen frontier =
      if Set.is_empty frontier then seen
      else
        let seen = Set.union seen frontier in
        let next =
          Set.Poly.union_list
          @@ List.map (Set.to_list frontier) ~f:(fun v ->
                 let _, _, def, _, property = Map.Poly.find_exn fenv v in
                 called
                   (Set.union
                      (LogicOld.Term.funsyms_of def)
                      (LogicOld.Formula.funsyms_of property)))
        in
        close seen (Set.diff next seen)
    in
    let roots =
      Set.union
        (Set.Poly.filter_map (Map.key_set fenv) ~f:(fun v ->
             if
               Ident.is_size_fun_var v
               || Set.mem (Atomic.get reconstructed_functions) v
               || Set.mem (Atomic.get reconstruction_aliases) v
             then Some v
             else None))
        (known_functions_read_by_constraints ~applied_only:true fenv pcsp)
    in
    let used = close Set.Poly.empty roots in
    if Set.length used = Map.Poly.length fenv then pcsp
    else
      update_params pcsp
        { params with fenv = Map.Poly.filter_keys fenv ~f:(Set.mem used) }

(* The synthesizer has no template for an unknown of this kind at this sort --
   an SMT-LIB [declare-const] of a bit-vector or integer sort read as a
   constrained Horn problem is one, the unknown being an ordinary predicate that
   does not return [bool].  It carries its own name because it is an UNSUPPORTED
   INPUT rather than an internal error: the caller reports [unknown], which is an
   ordinary answer, where a [failwith] reaches the user as a backtrace and a
   corpus sweep as a crash. *)
exception NoTemplate of string

(* Refuse a problem whose predicate kinds this backend cannot carry, as an
   UNSUPPORTED INPUT and not as an internal error.  Six backends reduce a
   predicate constraint problem to something that has no place for a kind --
   fixpoint logic, ordinary Horn relations -- so the obligation a kind states
   would be silently dropped and the answer would be about a different problem.

   It raises rather than returning, and it raises the exception the caller turns
   into an ordinary [unknown]: a [failwith] here reached the user as a backtrace
   with nothing on the verdict stream, and every harness in this tree reads a
   non-zero exit with no verdict as the tool CRASHING rather than declining --
   which is the one outcome a dispatch check exists to catch, earned by a
   backend behaving correctly.  The message is built here rather than at each
   site because six copies of it differing only in a name is how a refusal comes
   to be worded six ways. *)
let refuse_non_ord_kinds ~backend pcsp =
  let unsupported = non_ord_kinds_of pcsp in
  if not (List.is_empty unsupported) then
    raise
      (NoTemplate
         (sprintf
            "%s reduces a predicate constraint problem to fixpoint logic, \
             which carries no predicate kinds, but this problem has %d \
             predicate(s) of another kind: %s.  Use PCSat."
            backend
            (List.length unsupported)
            (String.concat_map_list ~sep:", " unsupported ~f:(fun (v, k) ->
                 sprintf "%s (%s)" (Ident.name_of_tvar v) (Kind.str_of k)))))

let is_raw = function Raw _ -> true | Cnf _ -> false
let is_cnf = function Raw _ -> false | Cnf _ -> true

(* [_exn] because this one refuses a problem that has already been clausified,
   and the refusal is an exception rather than a verdict.  It used to be called
   [map_if_raw], whose "if raw" promises the opposite -- a reader surprised by
   it once added a second function rather than correcting the first, and the
   pass that goes through it raised on a clausal problem while a catch-all
   above silently returned the problem unreduced.  A caller that would rather
   pass such a problem through untouched wants [map_if_raw]. *)
let map_raw_exn ~f = function
  | Raw (phis, params) ->
      (* [params] is read before [f] runs, so that the problem given is not
         kept reachable for the field read after [f] returns: [f] usually
         builds a new formula set from [phis], and the input's is then
         collectable while [f] still runs *)
      let params = Stdlib.Sys.opaque_identity params in
      Raw (f phis, params)
  | _cnf -> failwith "cnf not supported"

(* maps a raw problem and returns a clausified one unchanged, which is what
   "if raw" says *)
let map_if_raw ~f = function
  | Raw (phis, params) -> Raw (f phis, params)
  | cnf -> cnf

(* the same refusal as [map_raw_exn], which it is built on, with the two term
   representations converted on the way in and out *)
let map_raw_old_exn ~f pcsp =
  let exi_senv = (params_of pcsp).senv in
  let f =
    (fun phis ->
      Common.PhaseTime.with_phase "to-old" @@ fun () ->
      ExtTerm.with_shared_term_conversion @@ fun () ->
      Set.Poly.map phis ~f:(fun (uni_senv, phi) ->
          ( Map.of_set_exn @@ Map.to_set @@ to_old_sort_env_map uni_senv,
            ExtTerm.to_old_fml exi_senv uni_senv phi )))
    >> f
    >> fun phis ->
    Common.PhaseTime.with_phase "of-old" @@ fun () ->
    ExtTerm.with_shared_term_conversion @@ fun () ->
    Set.Poly.map phis ~f:ExtTerm.of_old
  in
  map_raw_exn ~f pcsp

(* Merging the clauses of a specification copies whatever premise they share, and
   each copy arrives with its own bound variable names, so a disjunct that is
   the *same* premise is not recognised as one: on a two-device contract whose
   three obligations each assume the same two-conjunct interference model, the
   merged clause carries thirty-two existential disjuncts of which six are
   distinct once the bound names are ignored, and the eight-fold copies are
   carried through every SMT query of every CEGIS round.  Deduplicating them is
   free of meaning -- a disjunction does not care how often a disjunct appears --
   and it has to happen before any pass that expands a quantifier, or the copies
   are expanded too.  The key renames each disjunct's binders by position, so
   alpha-equivalent disjuncts share it. *)
(* A clause's body may carry a premise the specification states with a
   quantifier -- [forall c. p(c) \/ p(c + 1)], say -- and the obligation it
   supports is at the clause's own terms.  In negation normal form that premise
   is an existential disjunct of the clause, so an instance of its body is a
   *consequence* of it and adding the instance as one more disjunct leaves the
   clause equivalent.  It is worth adding because everything downstream reads
   quantifier-free formulas better than quantified ones: the SMT queries no
   longer have to instantiate the premise themselves (the shape
   [forall c. a[c] \/ a[c + 1]] is an array property with an offset, outside the
   fragment a decision procedure covers), and the qualifier extractor, which
   keeps an atom only when the unknown's arguments cover its variables, sees the
   premise at those arguments.  Instantiated at the argument terms of the
   unknowns the clause applies, capped, and only for a body that mentions no
   unknown itself -- duplicating an unknown application would grow the problem
   rather than explain it. *)
let instantiate_quantified_premises ?(max_instances = 4) pcsp =
  (* the conversion to the first-order representation and back costs a walk over
     every clause, so do not pay it for a problem that states no premise with a
     quantifier -- which is every ordinary CHC *)
  let has_a_quantifier =
    let rec aux = function
      | Logic.Bin ((Logic.Forall | Logic.Exists), _, _, _, _) -> true
      | Logic.Bin (_, _, _, t, _) -> aux t
      | Logic.App (t1, t2, _) -> aux t1 || aux t2
      | Logic.Let (_, _, t1, t2, _) -> aux t1 || aux t2
      | _ -> false
    in
    match pcsp with
    | Raw (phis, _) -> Set.exists phis ~f:(snd >> aux)
    | Cnf _ -> false
  in
  if not has_a_quantifier then pcsp
  else
    let exi_senv = (params_of pcsp).senv in
    let is_unknown pvar = Map.Poly.mem exi_senv (Ident.pvar_to_tvar pvar) in
    map_raw_old_exn pcsp
      ~f:
        (Set.Poly.map ~f:(fun (uni_senv, phi) ->
             let cand =
               (* The terms the clause hands to its unknowns.  Keep the
                  atom/argument traversal order: a term can carry [SPoly], so
                  putting it in [Set.Poly] follows that sort's comparator
                  closure. *)
               Set.to_list (fst @@ LogicOld.Formula.atoms_of phi)
               |> List.concat_map ~f:(function
                    | LogicOld.Atom.App
                        (LogicOld.Predicate.Var (pvar, _), args, _)
                      when is_unknown pvar ->
                        args
                    | _ -> [])
               |> List.dedup_keep_last ~equal:Ast.Evaluator.equal_terms
             in
             let rec aux phi =
               match phi with
               | LogicOld.Formula.BinaryOp (op, phi1, phi2, info) ->
                   LogicOld.Formula.mk_binop ~info op (aux phi1) (aux phi2)
               | LogicOld.Formula.UnaryOp (op, phi1, info) ->
                   LogicOld.Formula.mk_unop ~info op (aux phi1)
               | LogicOld.Formula.Bind (LogicOld.Formula.Exists, bounds, body, _)
                 when (not @@ Set.is_empty @@ Set.Poly.of_list bounds)
                      && List.length bounds <= 2
                      && Set.is_empty (LogicOld.Formula.pvs_of body)
                      && (Fn.non LogicOld.Formula.is_bind) body ->
                   let subs =
                     List.fold bounds ~init:[ Map.Poly.empty ]
                       ~f:(fun subs (v, sort) ->
                         List.concat_map subs ~f:(fun sub ->
                             List.filter_map cand ~f:(fun t ->
                                 if
                                   Ast.Evaluator.equal_sorts
                                     (LogicOld.Term.sort_of t) sort
                                   && (not @@ Set.mem (LogicOld.Term.tvs_of t) v)
                                 then Some (Map.Poly.set sub ~key:v ~data:t)
                                 else None)))
                     |> List.filter ~f:(Fn.non Map.Poly.is_empty)
                   in
                   let subs =
                     (* A polymorphic map stores its comparator as a closure;
                        compare bindings through the term equality instead of
                        structurally comparing or sorting the maps. *)
                     List.take
                       (List.dedup_keep_last subs
                          ~equal:
                            (Map.Poly.equal Ast.Evaluator.equal_terms))
                       max_instances
                   in
                   if List.is_empty subs then phi
                   else
                     LogicOld.Formula.or_of
                       (phi
                       :: List.map subs ~f:(fun sub ->
                           LogicOld.Formula.subst sub body))
               | phi -> phi
             in
             (uni_senv, aux phi)))

let map ~f = function
  | Raw (phis, params) -> Raw (Set.Poly.map ~f phis, params)
  | Cnf (cls, params) -> Cnf (ClauseSet.map_formula ~f cls, params)

let map_old ~f pcsp =
  let exi_senv = (params_of pcsp).senv in
  let f =
    (fun (uni_senv, phi) ->
      Common.PhaseTime.with_phase "to-old" @@ fun () ->
      ( Map.of_set_exn @@ Map.to_set @@ to_old_sort_env_map uni_senv,
        ExtTerm.to_old_fml exi_senv uni_senv phi ))
    >> f
    >> fun x -> Common.PhaseTime.with_phase "of-old" (fun () -> ExtTerm.of_old x)
  in
  (* one datatype-conversion scope for the round trip of every formula, so each
     datatype is converted once in each direction rather than once per
     occurrence; with [share_term_conversion_terms], one term-conversion scope
     too, so formulas that share subterms convert to formulas that share their
     images (same values, same fresh names) *)
  ExtTerm.with_shared_datatype_conversion @@ fun () ->
  if ExtTerm.term_conversion_terms_enabled () then
    ExtTerm.with_shared_term_conversion @@ fun () -> map ~f pcsp
  else map ~f pcsp

(* [map_old_list ~f pcsp]: [map_old] with [f] given the whole list of
   converted formulas at once, in the order [map_old] visits them (ascending
   in the problem's set), and returning their images in the same positions.
   Every formula is converted to the old representation, then [f] runs, then
   every image is converted back, each step in that order; the result set is
   built by adding the images in that order, as [Set.Poly.map] builds it, so
   it has the same tree shape.  Each of the two conversion steps has its own
   conversion scopes of [map_old]'s kind (a datatype-conversion scope, and a
   term-conversion scope under [share_term_conversion_terms]): the two
   directions keep separate tables, so one scope around both shared nothing
   between them, and a scope that ended with the first step lets its tables,
   and the old images only they still hold, go before [f] runs.  Contract:
   [f] returns a list as long as its argument.  With an [f] that maps each
   element on its own, the result equals [map_old]'s up to the order in which
   fresh names are drawn (the same when only one step draws any).

   Why: a pipeline of passes run formula by formula keeps, under a memo scope
   that spans the whole problem, every intermediate formula of every pass for
   every formula alive until the last formula is done; given the list, the
   caller can run the passes one at a time over all formulas and let each
   pass's intermediates go before the next pass starts. *)
let map_old_list ~f pcsp =
  let exi_senv = (params_of pcsp).senv in
  let to_old (uni_senv, phi) =
    Common.PhaseTime.with_phase "to-old" @@ fun () ->
    ( Map.of_set_exn @@ Map.to_set @@ to_old_sort_env_map uni_senv,
      ExtTerm.to_old_fml exi_senv uni_senv phi )
  in
  let of_old x =
    Common.PhaseTime.with_phase "of-old" (fun () -> ExtTerm.of_old x)
  in
  (* left to right, whatever [List.map]'s evaluation order *)
  let in_order g l = List.rev @@ List.fold l ~init:[] ~f:(fun acc x -> g x :: acc) in
  let scoped g =
    ExtTerm.with_shared_datatype_conversion @@ fun () ->
    if ExtTerm.term_conversion_terms_enabled () then
      ExtTerm.with_shared_term_conversion g
    else g ()
  in
  let run items =
    let olds = scoped (fun () -> in_order to_old items) in
    let images = f olds in
    if List.length images <> List.length olds then
      failwith "map_old_list: the function changed the number of formulas";
    scoped (fun () -> in_order of_old images)
  in
  match pcsp with
  | Raw (phis, params) ->
      let images = run (Set.to_list phis) in
      Raw (List.fold images ~init:Set.Poly.empty ~f:Set.add, params)
  | Cnf (cls, params) ->
      let cls = Set.to_list cls in
      let images =
        run (List.map cls ~f:(fun (uni_senv, _, _, phi) -> (uni_senv, phi)))
      in
      Cnf
        ( List.fold2_exn cls images ~init:Set.Poly.empty
            ~f:(fun acc (_, ps, ns, _) (uni_senv, phi) ->
              Set.add acc (uni_senv, ps, ns, phi)),
          params )

(* [map_old_where ~touch ~f] is [map_old ~f] on the formulas [touch] holds of
   and the identity on the others, whose round trip through the other term
   representation is not made.  It equals [map_old ~f] exactly when, for every
   formula [touch] rejects, [map_old]'s round trip with [f] would have returned
   it unchanged: [touch] is the caller's claim that [f] cannot change that
   formula. *)
let map_old_where ~touch ~f pcsp =
  let exi_senv = (params_of pcsp).senv in
  let g =
    (fun (uni_senv, phi) ->
      ( Map.of_set_exn @@ Map.to_set @@ to_old_sort_env_map uni_senv,
        ExtTerm.to_old_fml exi_senv uni_senv phi ))
    >> f >> ExtTerm.of_old
  in
  ExtTerm.with_shared_datatype_conversion @@ fun () ->
  map pcsp ~f:(fun c -> if touch c then g c else c)

(* [map_old_changed ~f pcsp]: [map_old] for an [f] that returns [None] on a
   formula it leaves as it is.  Such a formula is kept as it was, without the
   conversion back, and when [f] changes nothing the problem itself is
   returned, so a rewrite that rarely applies does not move the
   representation of every problem it is run on. *)
let map_old_changed ~f pcsp =
  let exi_senv = (params_of pcsp).senv in
  let changed = ref false in
  let g ((uni_senv, phi) as c) =
    match
      f
        ( Map.of_set_exn @@ Map.to_set @@ to_old_sort_env_map uni_senv,
          ExtTerm.to_old_fml exi_senv uni_senv phi )
    with
    | None -> c
    | Some x ->
        changed := true;
        ExtTerm.of_old x
  in
  (* in one exact term-conversion scope ([ExtTerm.with_exact_term_conversion]):
     equal formulas and the same fresh-name draws, with a subterm the clauses
     share converted once; converting each clause of a reduced fixpoint
     problem as a tree held gigabytes (an SV-COMP termination input, in the
     tester normal form) *)
  let pcsp' =
    ExtTerm.with_exact_term_conversion @@ fun () -> map pcsp ~f:g
  in
  if !changed then pcsp' else pcsp

(* [alpha_canonical_key phi] is a string such that two formulas get the same
   key only if they are alpha-equivalent (assuming, as the dedup below does,
   that two formulas printed alike are equal), and alpha-variants get the same
   key when their bound names are the only difference among quantifier, [let]
   and [define-fun-rec] argument binders.  It prints [phi] with those binders
   renamed by a counter in traversal order.  The renaming is alpha-preserving
   only when no counter name already occurs in [phi]; a formula whose printed
   form mentions the counter's prefix anywhere (a free variable, an array
   lambda's binder, which is not renamed, or a string) gets its own printed
   form under a different tag instead, which equals another key only for a
   formula printed identically. *)
let alpha_canonical_key phi =
  let prefix = "#dk" in
  let raw = LogicOld.Formula.str_of phi in
  if String.is_substring raw ~substring:prefix then "raw " ^ raw
  else
    let cnt = ref 0 in
    "norm "
    ^ LogicOld.Formula.str_of
        (LogicOld.Formula.aconv_tvar_norm
           (fun () ->
             Int.incr cnt;
             Ident.Tvar (sprintf "%s%d" prefix !cnt))
           phi)

(* [alpha_canonical_size phi]: the node count ([LogicOld.Formula.ast_size]) of
   [phi] with its binders renamed as [alpha_canonical_key] renames them, with
   the sum of a structural hash of each of its atoms (each hash reads at most
   100 meaningful nodes of one atom, so the sum sees every atom however large
   the formula).  Two formulas with the same [alpha_canonical_key] have the
   same pair, under the key's own assumption that two formulas printed alike
   are equal: a "norm" key is the print of the renamed formula, so the renamed
   formulas are equal; a "raw" key is the print of the formula itself, so the
   formulas are equal and so are their renamings (the renaming is a function
   of the formula: its counter starts afresh at each call).  A walk of the
   formula, without the printing that is most of a key's cost.  A size alone
   was too coarse: clauses generated from one shape differ in a constant or a
   symbol and have equal sizes, so nearly every key was printed anyway. *)
let alpha_canonical_size phi =
  let cnt = ref 0 in (* global-ok: local to one call *)
  let renamed =
    LogicOld.Formula.aconv_tvar_norm
      (fun () ->
        Int.incr cnt;
        Ident.Tvar (sprintf "#dk%d" !cnt))
      phi
  in
  let sum = ref 0 in (* global-ok: local to one call *)
  LogicOld.Formula.iter_atom renamed ~f:(fun a ->
      sum := !sum + Stdlib.Hashtbl.hash_param 100 1000 a);
  (LogicOld.Formula.ast_size renamed, !sum)

(* [keep_first_per_key ~fingerprint ~key xs]: the elements of [xs], in order,
   whose [key] no earlier kept element has -- what folding [xs] with the set
   of kept keys gives -- with [key x] computed only for an element whose
   [fingerprint] some earlier kept element shares (each kept element's key at
   most once, when it is first needed).
   Contract: the plain fold's list whenever two elements with equal keys have
   equal fingerprints ([alpha_canonical_size] beside [alpha_canonical_key]);
   [fingerprint] is called once per element, [key] at most once per element.
   Why: the keys of the alpha-variant dedups print each formula twice, and on a
   Rust-derived problem of 1,284 large clauses the two dedups of one
   preprocessing spent 27 s printing keys that no other clause shared. *)
let keep_first_per_key ~fingerprint ~key xs =
  let buckets = Hashtbl.Poly.create () in (* global-ok: local to one call *)
  List.filter xs ~f:(fun x ->
      let fp = fingerprint x in
      match Hashtbl.find buckets fp with
      | None ->
          Hashtbl.set buckets ~key:fp ~data:[ lazy (key x) ];
          true
      | Some ks ->
          let k = key x in
          if List.exists ks ~f:(fun l -> String.equal (Lazy.force l) k) then
            false
          else (
            Hashtbl.set buckets ~key:fp ~data:(Lazy.from_val k :: ks);
            true))

let rec has_a_quantifier_in = function
  | Logic.Bin ((Logic.Forall | Logic.Exists), _, _, _, _) -> true
  | Logic.Bin (_, _, _, t, _) -> has_a_quantifier_in t
  | Logic.App (t1, t2, _) -> has_a_quantifier_in t1 || has_a_quantifier_in t2
  | Logic.Let (_, _, t1, t2, _) ->
      has_a_quantifier_in t1 || has_a_quantifier_in t2
  | _ -> false

(* [dedup_formula ~print exi_senv (uni_senv, phi0)]: [phi0] with every
   disjunct dropped that is an alpha-variant of an earlier one (by
   [alpha_canonical_key], in the order of [LogicOld.Formula.disjuncts_of] on
   its conversion to the old representation).  A formula that loses no
   disjunct, or has no quantifier, is returned physically as it came.  A
   function of its arguments alone: whatever conversion scopes are open,
   the value is the same (they change only sharing). *)
let dedup_formula ~print exi_senv =
  let canonical_key = alpha_canonical_key in
  let check = Option.is_some (Sys.getenv "COAR_CHECK_DEDUP_ROUND_TRIP") in
  let round_trip uni_senv phi =
    ExtTerm.of_old
      ( Map.of_set_exn @@ Map.to_set @@ to_old_sort_env_map uni_senv,
        ExtTerm.to_old_fml exi_senv uni_senv phi )
  in
  (* a formula that loses no disjunct is returned as it came, not as its
     round trip through the other term representation; on a formula with
     no quantifier the round trip is not made at all, as for a problem with
     none above.  [COAR_CHECK_DEDUP_ROUND_TRIP] compares each such formula
     with its round trip and reports how many differ. *)
  let unchanged uni_senv phi =
    if check then
      Common.PhaseTime.event
        (let senv', phi' = round_trip uni_senv phi in
         if
           Map.Poly.equal Stdlib.( = ) senv' uni_senv
           && Stdlib.( = ) phi' phi
         then
           "dedup-round-trip-identical"
         else "dedup-round-trip-differs");
    (uni_senv, phi)
  in
  fun (uni_senv, phi0) ->
    if not (has_a_quantifier_in phi0) then unchanged uni_senv phi0
    else
      let old_senv, phi =
        Common.PhaseTime.with_phase "to-old" @@ fun () ->
        ( Map.of_set_exn @@ Map.to_set @@ to_old_sort_env_map uni_senv,
          ExtTerm.to_old_fml exi_senv uni_senv phi0 )
      in
      let disjuncts = Set.to_list @@ LogicOld.Formula.disjuncts_of phi in
      if List.length disjuncts <= 1 then unchanged uni_senv phi0
      else
        (* the first disjunct of each key, in order; a key is printed only
           for a disjunct whose renamed size an earlier kept one shares *)
        let kept =
          keep_first_per_key ~fingerprint:alpha_canonical_size
            ~key:canonical_key disjuncts
        in
        if List.length kept = List.length disjuncts then
          unchanged uni_senv phi0
        else (
          print
          @@ lazy
               (sprintf
                  "dropped %d of %d disjuncts that differ only in binder \
                   names"
                  (List.length disjuncts - List.length kept)
                  (List.length disjuncts));
          Common.PhaseTime.with_phase "of-old" (fun () ->
              ExtTerm.of_old (old_senv, LogicOld.Formula.or_of kept)))

let with_dedup_scopes f =
  ExtTerm.with_shared_datatype_conversion @@ fun () ->
  (if ExtTerm.term_conversion_terms_enabled () then
     ExtTerm.with_shared_term_conversion
   else fun f -> f ())
    f

let dedup_alpha_equivalent_disjuncts_of_formula ?(print = fun _ -> ())
    exi_senv senv_phi =
  with_dedup_scopes @@ fun () -> dedup_formula ~print exi_senv senv_phi

let dedup_alpha_equivalent_disjuncts ?(print = fun _ -> ()) pcsp =
  (* the walk costs a round trip through the other term representation, so do
     not pay it for a problem that states no premise with a quantifier, which is
     every ordinary CHC *)
  let has_a_quantifier =
    match pcsp with
    | Raw (phis, _) -> Set.exists phis ~f:(snd >> has_a_quantifier_in)
    | Cnf (cls, _) ->
        Set.exists cls ~f:(fun (_, _, _, phi) -> has_a_quantifier_in phi)
  in
  if not has_a_quantifier then pcsp
  else
    let exi_senv = (params_of pcsp).senv in
    with_dedup_scopes @@ fun () ->
    map pcsp ~f:(dedup_formula ~print exi_senv)

(* [dedup_alpha_equivalent_clauses pcsp] is [(pcsp', n)]: [pcsp] in clausal
   form with [n] clauses removed, each of which prints, with its sort
   environment, exactly as a kept clause does once the binders of its formula
   are renamed by [alpha_canonical_key]; the kept clause of each such class is
   the first in the set's order.  A [Raw] problem, or one with no two such
   clauses, is returned as it is with [n = 0].  The stable clauses are not
   touched.
   Contract: exact in every model, since two alpha-equivalent clauses state
   the same constraint and a conjunction does not change when a conjunct is
   repeated; the unknowns, the parameters and the stable clauses are as
   before, and every unknown of a removed clause occurs in the clause kept in
   its place.  Assumes, as [alpha_canonical_key] does, that two formulas
   printed alike are equal.
   Why: the predicate elimination and the argument sharing can produce one
   clause several times along different paths, each copy with its own bound
   variable names; a clause set compares its elements structurally, so the
   copies survive, and every phase that asks a question per clause asks it
   once per copy.  On a Rust-derived loop entry, seven copies of one goal
   clause made each validation round ask the same undecided quantified
   question seven times, at the full five-second budget each. *)
let dedup_alpha_equivalent_clauses pcsp =
  match pcsp with
  | Raw _ -> (pcsp, 0)
  | Cnf (cls, params) ->
      (* each clause with its sort environment's print; its key is that print
         joined to its formula's [alpha_canonical_key] in the old
         representation, and its fingerprint that print with the renamed
         formula's size, equal for two clauses of equal keys
         ([alpha_canonical_size]).  The formula is converted again for a key,
         rather than kept from the fingerprint, so that no more than one
         converted formula is alive at a time, as before *)
      let items =
        List.map (Set.to_list cls) ~f:(fun ((uni_senv, _, _, _) as c) ->
            ( c,
              String.concat ~sep:";"
              @@ List.map (Map.Poly.to_alist uni_senv) ~f:(fun (x, s) ->
                     Ident.name_of_tvar x ^ ":" ^ ExtTerm.str_of_sort s) ))
      in
      let kept =
        keep_first_per_key items
          ~fingerprint:(fun (c, senv) ->
            (senv, alpha_canonical_size (Clause.to_old_formula params.senv c)))
          ~key:(fun (c, senv) ->
            senv ^ "|"
            ^ alpha_canonical_key (Clause.to_old_formula params.senv c))
      in
      let dropped = List.length items - List.length kept in
      if dropped = 0 then (pcsp, 0)
      else
        ( Cnf (ClauseSet.canon (Set.Poly.of_list (List.map kept ~f:fst)), params),
          dropped )

let concat_map ~f = function
  | Raw (phis, params) -> Raw (Set.concat_map ~f phis, params)
  | Cnf (cls, params) -> Cnf (ClauseSet.concat_map_formula ~f cls, params)

let concat_map_old ~f pcsp =
  let exi_senv = (params_of pcsp).senv in
  let f =
    (fun (uni_senv, phi) ->
      ( Map.of_set_exn @@ Map.to_set @@ to_old_sort_env_map uni_senv,
        ExtTerm.to_old_fml exi_senv uni_senv phi ))
    >> f
    >> Set.Poly.map ~f:ExtTerm.of_old
  in
  ExtTerm.with_shared_datatype_conversion @@ fun () -> concat_map ~f pcsp

type pcsp = { clauses : string list; unknowns : (string * string) list }
[@@deriving to_yojson]

let to_yojson pcsp =
  let exi_senv = (params_of pcsp).senv in
  {
    clauses =
      pcsp |> formulas_of
      |> Set.Poly.map ~f:(Tuple2.uncurry (ExtTerm.str_of_formula exi_senv))
      |> Set.to_list;
    unknowns =
      senv_of pcsp |> Map.Poly.to_alist
      |> List.map ~f:(fun (Ident.Tvar name, sort) ->
          (name, ExtTerm.str_of_sort sort));
  }
  |> pcsp_to_yojson

let str_of pcsp =
  sprintf
    "%s\n\n\
     sort env: %s\n\n\
     original arg names: %s\n\n\
     datatype env:\n\
     %s\n\n\
     fun env:\n\
     %s\n\n\
     sol_space: %s"
    (String.concat_map_set ~sep:"\n" (formulas_of pcsp)
       ~f:(fun (uni_senv, phi) ->
         String.bracket (string_of_int (Map.Poly.length uni_senv))
         ^ " "
         ^ ExtTerm.str_of_formula (params_of pcsp).senv uni_senv phi))
    (str_of_sort_env_list (fun (s, k) ->
         ExtTerm.str_of_sort s ^ " @ " ^ Kind.short_str_of k)
    @@ Map.Poly.to_alist
    @@ Map.Poly.mapi ~f:(fun ~key ~data ->
        (data, try kind_of pcsp key with exn_ when not (Common.Timer.is_async exn_) -> Kind.Ord (*ToDo*)))
    @@ senv_of pcsp)
    (Params.str_of_arg_original_names ~pvar_sep:"\n" ~tvar_sep:" "
       ~pvar_tvar_delim:": "
    @@ arg_original_names_of pcsp)
    (LogicOld.DTEnv.str_of @@ dtenv_of pcsp)
    (LogicOld.FunEnv.str_of @@ fenv_of pcsp)
    (SolSpace.str_of @@ sol_space_of pcsp)
(*let str_of_senv pcsp = "sort env: " ^ str_of_sort_env_map ExtTerm.str_of_sort @@ senv_of pcsp*)

let str_of_info pcsp =
  sprintf "number of unknowns: %d, number of constraints: %d"
    (num_unknowns pcsp) (num_constrs pcsp)

let str_of_solution ?(print_witness = false) = function
  | Sat subst ->
      "sat"
      ^
      if print_witness then
        " where\n" ^ Logic.str_of_term_subst ExtTerm.str_of subst
      else ""
  | Unsat r ->
      "unsat"
      ^
      if print_witness then
        match r with
        | None -> ""
        | Some (Formula phi) -> " where\n" ^ LogicOld.Formula.str_of phi
        | Some (Proof r) -> " where\n" ^ Refutation.str_of r
        | Some (External s) -> " where\n(external \"" ^ s ^ "\")"
        | Some (Counterexample c) ->
            " where\n" ^ LogicOld.Formula.str_of c.condition
      else ""
  | Unknown -> "unknown"
  | OutSpace pvs ->
      sprintf "out_space: %s"
      @@ String.concat_map_list ~sep:"," pvs ~f:Ident.name_of_tvar
  | Timeout -> "timeout"

(* A one-word account of an [Unsat] payload, for diagnostics: which case it
   is, and for a recorded refutation its conclusion and its number of nodes.
   Total; reads nothing but the payload's tags and the node list's length. *)
let str_of_refutation_kind = function
  | None -> "none"
  | Some (Formula _) -> "formula"
  | Some (External _) -> "external"
  | Some (Counterexample _) -> "counterexample"
  | Some (Proof r) ->
      sprintf "proof:%s:%d-nodes"
        (match r.Refutation.conclusion with
        | Refutation.Conflict _ -> "conflict"
        | Refutation.Labeling -> "labeling"
        | Refutation.Propagation _ -> "propagation"
        | Refutation.FalseConstraint _ -> "false-constraint"
        | Refutation.Countermodel _ -> "countermodel"
        | Refutation.External _ -> "external")
        (List.length r.nodes)

(* [counterexample_holds c]: every instance of [c.derivation] holds under
   [c.model] -- its formula part, and each body application's arguments
   equal to its child's head arguments, with each child's head on the body
   application's predicate -- and the root is a goal.  Evaluation only (a
   variable [model] leaves out takes a dummy value of its sort); [false] when
   evaluation fails. *)
let counterexample_holds (c : counterexample) =
  let value t =
    match t with
    | LogicOld.Term.Var (x, _, _) -> (
        match
          List.find_map c.model ~f:(fun ((y, _), v) ->
              if Ident.tvar_equal x y then Some v else None)
        with
        | Some v -> v
        | None -> t)
    | _ -> t
  in
  let holds phi =
    try
      let env =
        Map.Poly.of_alist_reduce ~f:(fun a _ -> a)
          (List.map
             (Set.to_list (LogicOld.Formula.term_sort_env_of phi))
             ~f:(fun (x, srt) ->
               let v = value (LogicOld.Term.mk_var x srt) in
               let v =
                 if LogicOld.Term.is_var v then LogicOld.Term.mk_dummy srt else v
               in
               (x, Evaluator.eval_term v)))
      in
      Evaluator.eval ~env phi
    with exn when not (Common.Timer.is_async exn) -> false
  in
  let rec node (n : cex_node) =
    holds n.constr
    && List.length n.body = List.length n.children
    && List.for_all2_exn n.body n.children ~f:(fun (p, args) child ->
        match child.head with
        | Some (q, args') ->
            Ident.pvar_equal p q
            && List.length args = List.length args'
            && List.for_all2_exn args args' ~f:(fun t u ->
                holds (LogicOld.Formula.eq t u))
            && node child
        | None -> false)
  in
  Option.is_none c.derivation.head && node c.derivation

(* the counterexample as lines: its condition, the model on the vocabulary,
   and the derivation, one clause instance per line with its applications
   at the model's values *)
let str_of_counterexample (c : counterexample) =
  let value t =
    let fvs = LogicOld.Term.term_sort_env_of t in
    let sub =
      Map.Poly.of_alist_reduce ~f:(fun a _ -> a)
        (List.filter_map c.model ~f:(fun ((x, _), v) ->
             if Set.exists fvs ~f:(fun (y, _) -> Ident.tvar_equal x y) then
               Some (x, v)
             else None))
    in
    LogicOld.Term.str_of
      (Evaluator.simplify_term (LogicOld.Term.subst sub t))
  in
  let app (p, args) =
    sprintf "%s(%s)" (Ident.name_of_pvar p)
      (String.concat ~sep:", " (List.map args ~f:value))
  in
  let rec lines indent (n : cex_node) =
    (sprintf "%s%s <= %s%s" indent
      (match n.head with Some a -> app a | None -> "goal")
      (String.concat ~sep:" /\\ " (List.map n.body ~f:app)
      ^ if List.is_empty n.body then "" else " /\\ ")
      (LogicOld.Formula.str_of n.constr)
    ^ (if List.is_empty n.sources then ""
       else sprintf "   [%s]" (String.concat ~sep:"; " n.sources)))
    :: List.concat_map n.children ~f:(lines (indent ^ "  "))
  in
  let model =
    List.filter_map c.vocabulary ~f:(fun (x, _) ->
        List.find_map c.model ~f:(fun ((y, _), v) ->
            if Ident.tvar_equal x y then
              Some (Ident.name_of_tvar x ^ " = " ^ LogicOld.Term.str_of v)
            else None))
  in
  [
    sprintf "counterexample (%s): %s" c.expansion
      (LogicOld.Formula.str_of c.condition);
    "  model: " ^ String.concat ~sep:", " model;
    "  derivation:";
  ]
  @ lines "    " c.derivation

let str_of_sol_with_witness = str_of_solution ~print_witness:true
let str_of_solution = str_of_solution ~print_witness:false

(* [expand_bool_exists xs body] is [exists xs. body] for boolean-sorted [xs],
   written as the disjunction over both values of each variable; asserts
   that every variable in [xs] is boolean. *)
let rec expand_bool_exists xs body =
  let open Ast.LogicOld in
  match xs with
  | [] -> body
  | (x, sort) :: xs' ->
      assert (Term.is_bool_sort sort);
      let body = expand_bool_exists xs' body in
      Formula.or_of
        [
          Formula.apply_pred (x, body) @@ T_bool.mk_true ();
          Formula.apply_pred (x, body) @@ T_bool.mk_false ();
        ]

let add_non_emptiness (pvar, sorts) =
  let open Ast.LogicOld in
  function
  | Raw (phis, p_params) ->
      let params = sort_env_list_of_sorts sorts in
      let bool_params, arith_params =
        List.partition_tf params ~f:(snd >> Term.is_bool_sort)
      in
      let pvs =
        List.map arith_params ~f:(fun (tvar, sort) ->
            let pvar =
              Ident.Pvar ("FN" ^ Ident.divide_flag ^ Ident.name_of_tvar tvar)
            in
            ( ExtTerm.of_old_sort_bind @@ Term.pred_to_sort_bind (pvar, [ sort ]),
              Formula.mk_atom @@ Atom.pvar_app_of_senv pvar [ (tvar, sort) ] ))
      in
      let phis =
        Set.add phis
          ( Map.Poly.of_alist_exn @@ of_old_sort_env_list params,
            BoolTerm.elim_imp @@ ExtTerm.of_old_formula @@ Evaluator.simplify
            @@ Formula.mk_imply (Formula.and_of @@ List.map pvs ~f:snd)
            @@ expand_bool_exists bool_params @@ Formula.mk_atom
            @@ Atom.mk_pvar_app pvar sorts (Term.of_sort_env params) )
      in
      let p_params =
        let fnpv_senv = Map.Poly.of_alist_exn @@ List.map pvs ~f:fst in
        {
          p_params with
          senv = Map.force_merge p_params.senv fnpv_senv;
          kind_map =
            Kind.add_kinds (Map.key_set fnpv_senv) Kind.FN p_params.kind_map;
        }
      in
      Raw (phis, p_params)
  | Cnf (_, _) -> failwith "add_non_emptiness"

let add_formula (senv, phi) = function
  | Raw (phis, params) ->
      Raw (Set.add phis (senv, BoolTerm.elim_imp phi), params)
  | Cnf (_, _) -> failwith "add_formula"

let add_formulas senv_phis = function
  | Raw (phis, params) ->
      Raw
        ( Set.union phis
            (Set.Poly.map senv_phis ~f:(fun (senv, phi) ->
                 (senv, BoolTerm.elim_imp phi))),
          params )
  | Cnf (_, _) -> failwith "add_formula"

let add_clause clause = function
  | Raw (_, _) -> failwith "The pfwCSP is not of CNF @ add_clause"
  | Cnf (cnf, params) -> Cnf (Set.add cnf (Clause.canon clause), params)

let add_clauses clauses = function
  | Raw (_, _) -> failwith "The pfwCSP is not of CNF @ add_clauses"
  | Cnf (cnf, params) -> Cnf (Set.union cnf (ClauseSet.canon clauses), params)

(* under [ExtTerm.share_term_conversion], one scope of [with_shared_nnf_cnf]
   for the whole problem: a subformula many formulas share is put in normal
   form, and tested for unknowns, once (the same results) *)
let with_shared_normal_forms f =
  if ExtTerm.term_conversion_formulas_enabled () then
    ExtTerm.with_shared_nnf_cnf f
  else f ()

let to_nnf = function
  | Raw (phis, params) ->
      with_shared_normal_forms @@ fun () ->
      Raw
        ( Set.Poly.map phis ~f:(fun (senv, phi) -> (senv, BoolTerm.nnf_of phi)),
          params )
  | cnf -> cnf

let to_cnf = function
  | Raw (phis, params) ->
      with_shared_normal_forms @@ fun () ->
      Cnf (ClauseSet.of_formulas params.senv phis, params)
  | cnf -> cnf

(* The image of [to_cnf]'s clauses read by [BoolTerm.cnf_body_names_heads_of]
   per formula (see there for why it is exact), with the ids put back to
   names and a single head atom replaced by the unknown it applies. *)
let cnf_body_names_heads_of = function
  | Cnf _ -> None
  | Raw (phis, params) -> (
      let ids = Hashtbl.Poly.create () and names = Hashtbl.Poly.create () in
      let id_of x =
        match Hashtbl.find ids x with
        | Some i -> i
        | None ->
            let i = Hashtbl.length ids in
            Hashtbl.set ids ~key:x ~data:i;
            Hashtbl.set names ~key:i ~data:x;
            i
      in
      match
        Option.all
          (List.map (Set.to_list phis) ~f:(fun (uni_senv, phi) ->
               BoolTerm.cnf_body_names_heads_of id_of params.Params.senv
                 uni_senv phi))
      with
      | None -> None
      | Some images ->
          Some
            (List.map
               (Set.to_list (Set.Poly.union_list images))
               ~f:(fun (ns, h) ->
                 ( Set.Poly.of_list
                     (List.map ns ~f:(Hashtbl.find_exn names)),
                   match h with
                   | `Zero -> `Zero
                   | `Many -> `Many
                   | `One a -> `One (Term.pvar_of_atom a) ))))

(* Encode every disjunctive head by a choice witness, so that the problem is
   Horn in its heads and the choice is a functional unknown the solver must
   synthesise rather than a disjunction it reasons about.  A clause
   [body -> G_0 \/ ... \/ G_{k-1} \/ phi] with k >= 2 unknown atoms in its head
   becomes, for a fresh [W] of kind [FN] over the clause's variables and an
   integer selector [z] (the result, last),

     body /\ W(x, z) -> G_i \/ phi \/ z <> i                 for i < k-1
     body /\ W(x, z) -> G_{k-1} \/ phi \/ z = 0 \/ ... \/ z = k-2

   Equisatisfiable (argued): a solution of the original chooses, per value of
   the clause variables, a true disjunct, and its index is a total
   single-valued [W]; conversely a total [W] gives a [z] at which one of the
   new clauses forces its [G_i] or [phi].  This is the existential-witness
   encoding of a disjunctive head (Bjorner, Gurfinkel, McMillan and
   Rybalchenko's survey, Proposition 5) with the witness already skolemised.
   It exists to measure what the encoding costs against keeping the
   disjunction; it is not an optimisation. *)
let encode_head_disjunctions pcsp =
  let pcsp = to_cnf pcsp in
  let params = params_of pcsp in
  let new_senv = ref Map.Poly.empty in
  let clauses =
    Set.concat_map (clauses_of pcsp) ~f:(fun ((uni_senv, ps, ns, phi) as cl) ->
        if Set.length ps < 2 then Set.Poly.singleton cl
        else
          let xs = Map.Poly.to_alist uni_senv in
          (* A prefixed fresh name is the prefix plus a global counter, so it
             can coincide with a name the input already uses: a selector drawn
             as [z1] in a clause over the program's own [z1] replaced that
             variable in [uni_senv], and the encoded clause became vacuous
             wherever the choice differed from it -- a weaker problem, whose
             [sat] was not a solution of the original.  Draw again until the
             name is new to the clause and to the problem's unknowns. *)
          let w =
            Ident.mk_fresh_tvar_avoiding ~prefix:"FN_choice"
              ~taken:(fun v ->
                Map.Poly.mem params.Params.senv v || Map.Poly.mem !new_senv v)
              ()
          in
          let z =
            Ident.mk_fresh_tvar_avoiding ~prefix:"z"
              ~taken:(Map.Poly.mem uni_senv) ()
          in
          new_senv :=
            Map.Poly.set !new_senv ~key:w
              ~data:
                (Logic.Sort.mk_fun
                   (List.map xs ~f:snd @ [ Logic.IntTerm.SInt; Logic.BoolTerm.SBool ]));
          let uni_senv' = Map.Poly.set uni_senv ~key:z ~data:Logic.IntTerm.SInt in
          let w_atom =
            Logic.Term.mk_var_app w
              (List.map xs ~f:(fst >> Logic.Term.mk_var) @ [ Logic.Term.mk_var z ])
          in
          let zt = Logic.Term.mk_var z in
          let eq i = Logic.BoolTerm.eq_of Logic.IntTerm.SInt zt (Logic.IntTerm.mk_int (Z.of_int i)) in
          let heads = Set.to_list ps in
          let k = List.length heads in
          Set.Poly.of_list
          @@ List.mapi heads ~f:(fun i g ->
              let side =
                if i < k - 1 then Logic.BoolTerm.neg_of (eq i)
                else Logic.BoolTerm.or_of (List.init (k - 1) ~f:eq)
              in
              ( uni_senv',
                Set.Poly.singleton g,
                Set.add ns w_atom,
                Logic.BoolTerm.or_of [ phi; side ] )))
  in
  let params =
    {
      params with
      Params.senv = Map.force_merge params.Params.senv !new_senv;
      kind_map =
        Kind.add_kinds (Map.Poly.key_set !new_senv) Kind.FN params.Params.kind_map;
    }
  in
  (* Returned as formulas, not as clauses: predicate elimination resolves
     unknowns away only on a problem that is not yet in clause form, so a
     clause-form result would also switch elimination off, and the encoded
     arm would differ from the kept one in more than the disjunction. *)
  of_formulas ~params (ClauseSet.to_formulas clauses)

let divide pcsp =
  pcsp |> to_nnf |> to_cnf |> function
  | Raw (_, _) -> failwith "The pfwCSP is not of CNF @ divide"
  | Cnf (cnf, params) ->
      let cnf1, cnf2 =
        Set.partition_tf cnf
          ~f:(Clause.is_query (wfpvs_of pcsp) (fnpvs_of pcsp))
      in
      Set.to_list
      @@ Set.Poly.map cnf1 ~f:(fun c -> Cnf (Set.add cnf2 c, params))

let merge_sols _pcsp sols =
  let merge _s s' =
    s'
    (* ToDo *)
  in
  let rec inner sol = function
    | [] -> Sat sol
    | Sat sol' :: sols -> inner (merge sol sol') sols
    | Unsat cex :: _sols -> Unsat cex
    | Unknown :: _sols -> Unknown
    | OutSpace pvs :: _sols -> OutSpace pvs
    | Timeout :: _sols -> Timeout
  in
  inner Map.Poly.empty sols

(* The solutions recorded for predicates eliminated during preprocessing may
   mention predicates eliminated later or solved by the solver (a predicate
   removed by resolution is defined by the bodies of its clauses); closing the
   map under substitution makes every entry pure.

   Contract: every entry of the result is its entry of [subst] with each key it
   mentions replaced by that key's closed entry (beta-reduced, binders renamed
   apart), so an entry whose dependencies do not reach a cycle mentions no key;
   an entry that reaches a cycle of definitions still mentions a key, which is
   what [prune_impure] then drops.  The result is the fixpoint of substituting
   the whole map into every entry, up to the names of bound variables.

   Each entry is closed once, depth first, and a closed entry is remembered and
   substituted as it is into every entry that mentions it.  Substituting the
   whole map into every entry until nothing changed took one round per link of
   the longest chain of definitions, and each round rebuilt every entry --
   renaming all its binders -- and compared the old map with the new one
   structurally: with two hundred predicates eliminated by resolution in one
   chain that was the whole of a 300 s budget after the elimination itself had
   finished.  A key met again while its own closure is under way is on a cycle
   and is left as it is, so the closure terminates without the chain bound the
   rounds needed.  Every entry goes through one substitution even when it
   mentions no key, as it did in the first round, so a redex already in a
   definition is reduced as before. *)
let close_subst subst =
  let keys = Map.key_set subst in
  let closed = Hashtbl.Poly.create () in
  let in_progress = Hash_set.Poly.create () in
  let rec close key term =
    match Hashtbl.find closed key with
    | Some t -> t
    | None ->
        Hash_set.add in_progress key;
        let env =
          Set.fold (ExtTerm.fvs_of term) ~init:Map.Poly.empty ~f:(fun env x ->
              if Set.mem keys x && not (Hash_set.mem in_progress x) then
                Map.Poly.set env ~key:x
                  ~data:(close x (Map.Poly.find_exn subst x))
              else env)
        in
        (* [subst] with the empty map first reduces any redex the
           definition already holds, as the first round of the earlier
           procedure did; the closed entries are then substituted in one
           traversal that renames a binder only where it could capture, since
           [subst] renamed every binder of a substituted body once per
           enclosing binder and application, which on definitions inlined
           two hundred deep was most of the time left *)
        let t =
          let t = ExtTerm.subst Map.Poly.empty term in
          if Map.Poly.is_empty env then t
          else ExtTerm.subst_rename_on_capture env t
        in
        Hash_set.remove in_progress key;
        Hashtbl.set closed ~key ~data:t;
        t
  in
  Map.Poly.mapi subst ~f:(fun ~key ~data -> close key data)

(* drop the recorded definitions that still mention a predicate after
   closure (its solution was never produced, e.g. it belongs to another
   solver in an exchange); consumers expect pure formulas *)
let prune_impure subst =
  Map.Poly.filter subst ~f:(fun term ->
      let params, body = ExtTerm.let_lam term in
      Set.is_subset (ExtTerm.fvs_of body)
        ~of_:(Set.Poly.of_list @@ List.map ~f:fst params))

let extend_sol sol sol' =
  match sol with
  | Sat sol ->
      Sat
        (prune_impure @@ close_subst
        @@ Map.Poly.merge sol sol' ~f:(fun ~key:_ -> function
          | `Left v | `Right v -> Some v
          | `Both (v, _) -> Some v))
  | Unsat _ | Unknown | OutSpace _ | Timeout -> sol

(* The answer in the SyGuS output format.

   A [Sat] solution maps the unknowns of the problem the solver finally
   solved, closed over the definitions of those preprocessing eliminated;
   that includes auxiliaries the input never declared (a copy of a predicate
   with its constant arguments dropped, for one), and its entries may be
   written through each other.  Given the [signature] of the SyGuS input
   (its [synth-fun]s and [synth-inv]s with their sorts), the answer defines
   exactly the functions it requests, each by its entry closed under all the
   others -- so an
   auxiliary a requested function is written through is substituted in, never
   printed on its own -- and each must then mention only its own parameters
   and have the declared arity.  A predicate's body is printed as a formula
   and any other function's as a term of its declared return sort.  If a
   requested function has no such definition, or its definition cannot be
   printed, no solution is printed at all: the reason goes to stderr and the
   answer is the format's line for no answer, since a partial or
   foreign-named solution would be a wrong answer.  Without a signature (the
   problem was not read from a SyGuS file), every entry is printed, after
   closing its dependencies and checking that only its parameters remain
   free: an entry whose body is Boolean as a predicate, any other as a term
   of its body's sort.

   Assumes: the solution's entries are closed lambda terms once
   [close_subst] has run, or are refused here.  Guarantees: the result is
   either one [define-fun] per printed entry, each mentioning only its own
   parameters, the theory symbols and the sorts, constructors, selectors and
   testers of the input's declarations, or the format's no-answer line with
   the reason on stderr; a definition this printer cannot write (a sort or a
   symbol it does not know, an open body, an unresolved template choice)
   makes the whole answer the no-answer line, never a partial solution and
   never an uncaught exception that would discard the verdict. *)
let str_of_sygus_solution ?(signature : SyGuS.Printer.signature option)
    = function
  | Sat sol -> (
      try
      match signature with
      | None ->
          let closed = close_subst sol in
          let definition_of (key, data) =
            let params, body = ExtTerm.let_lam data in
            if
              not
              @@ Set.is_subset (ExtTerm.fvs_of body)
                   ~of_:(Set.Poly.of_list @@ List.map ~f:fst params)
            then
              failwith
                (sprintf "the definition of %s mentions free variables"
                   (Ident.name_of_tvar key));
            (* the entry's own body says whether it is a predicate: a
               function of another return sort (an unknown term, a nullary
               constant) is printed as a term of that sort, as the signature
               path does with the declared one.  The sort is read off the
               body's spine: a quantified formula is Boolean, and the full
               [sort_of] refuses a quantifier binder, which would discard a
               closed answer whose predicate body quantifies *)
            let rec ret_sort senv = function
              | Bin ((Forall | Exists), _, _, _, _) -> BoolTerm.SBool
              | Let (v, s, _, t2, _) ->
                  ret_sort (Map.Poly.set senv ~key:v ~data:s) t2
              | t -> ExtTerm.head_sort_of senv t
            in
            let ret = ret_sort (Map.Poly.of_alist_exn params) body in
            if ExtTerm.is_bool_sort ret then
              let Ident.Pvar x, (ps, phi) = CandSolOld.of_fundef (key, data) in
              (Ident.Tvar x, ps, SyGuS.Printer.Pred phi)
            else
              let x, (ps, term) = CandSolOld.of_term_fundef (key, data) in
              (x, ps, SyGuS.Printer.Fun (ExtTerm.to_old_sort ret, term))
          in
          SyGuS.Printer.str_of_definitions
          @@ List.map ~f:definition_of @@ Map.Poly.to_alist closed
      | Some requested -> (
          let closed = close_subst sol in
          let definition_of (f, sort) =
            let name = Ident.name_of_tvar f in
            match Map.Poly.find closed f with
            | None -> Error (sprintf "the solution has no definition of %s" name)
            | Some t ->
                let params, body = ExtTerm.let_lam t in
                let ret = Sort.ret_of sort in
                if List.length params <> List.length (Sort.args_of sort) then
                  Error
                    (sprintf "the definition of %s has %d parameters, not %d"
                       name (List.length params)
                       (List.length (Sort.args_of sort)))
                else if
                  not
                  @@ Set.is_subset (ExtTerm.fvs_of body)
                       ~of_:(Set.Poly.of_list @@ List.map ~f:fst params)
                then
                  Error
                    (sprintf "the definition of %s mentions %s" name
                       (String.concat_set ~sep:", "
                       @@ Set.Poly.map ~f:Ident.name_of_tvar
                       @@ Set.diff (ExtTerm.fvs_of body)
                            (Set.Poly.of_list @@ List.map ~f:fst params)))
                else if ExtTerm.is_bool_sort ret then
                  let Ident.Pvar x, (ps, phi) = CandSolOld.of_fundef (f, t) in
                  Ok (Ident.Tvar x, ps, SyGuS.Printer.Pred phi)
                else
                  let x, (ps, term) = CandSolOld.of_term_fundef (f, t) in
                  Ok (x, ps, SyGuS.Printer.Fun (ExtTerm.to_old_sort ret, term))
          in
          let definition_of fs =
            try definition_of fs
            with exn_ when not (Common.Timer.is_async exn_) ->
              Error (Exn.to_string exn_)
          in
          match
            Result.all @@ List.map ~f:definition_of @@ Map.Poly.to_alist requested
          with
          | Error msg ->
              prerr_endline ("[SyGuS printing] no solution printed: " ^ msg);
              SyGuS.Printer.str_of_unknown ()
          | Ok defs -> (
              try SyGuS.Printer.str_of_definitions defs
              with exn_ when not (Common.Timer.is_async exn_) ->
                prerr_endline
                  ("[SyGuS printing] no solution printed: " ^ Exn.to_string exn_);
                SyGuS.Printer.str_of_unknown ()))
      with exn_ when not (Common.Timer.is_async exn_) ->
        prerr_endline
          ("[SyGuS printing] no solution printed: " ^ Exn.to_string exn_);
        SyGuS.Printer.str_of_unknown ())
  | Unsat _ -> SyGuS.Printer.str_of_unsat ()
  | Unknown -> SyGuS.Printer.str_of_unknown ()
  | OutSpace pvs ->
      sprintf "out_space: %s"
      @@ String.concat_map_list ~sep:"," pvs ~f:Ident.name_of_tvar
  | Timeout -> "timeout" (*ToDo*)

let svs_of = function
  | Raw (phis, _params) ->
      Set.concat_map phis
        ~f:(snd >> Term.svs_of ExtTerm.svs_of_sym ExtTerm.svs_of_sort)
  | Cnf (cnf, _params) -> ClauseSet.svs_of cnf

(* every sort variable of the clauses becomes [Int], except the universally
   quantified sorts recorded in the problem's [dq_universals]: those stand for
   every non-empty type, and instantiating one would solve a special case.

   The substitution is applied to each clause's universal sort environment as
   well as to its formula.  A clause's variables take their sorts from that
   environment when the clause is converted back from the old representation
   ([map_old]), so substituting only in the formula left a variable at the
   sort variable while the symbols applied to it -- a datatype tester or
   constructor whose datatype carries the sort variable as a parameter --
   moved to [Int]: a program whose datatype has a type parameter that nothing
   fixes (a phantom parameter, such as ['a] in
   [type 'a r = Done | Next of int * (unit -> 'a r)]) produced the tester
   [is_Done] at [r(int)] applied to a variable of sort [r('a)], and Z3
   refused the first validity question asked of it ("sort mismatch").
   The unknowns' declarations take the substitution too, for the same reason:
   an unknown declared at [r('a)] whose definition the predicate eliminator
   substitutes into a clause brings its parameters at [r('a)] next to clause
   terms already at [r(int)].
   Guarantees: every sort variable the substitution replaces in the formulas
   is replaced in the clauses' environments and in the unknowns' declarations
   too, so a variable, an unknown's parameter and the symbols applied to them
   agree; an environment entry or a declaration that mentions no replaced
   sort variable is kept as it is; every datatype instance the formulas
   mention after the substitution is in the problem's datatype environment
   (an entry already there is kept).  [COAR_SVAR_INT_TRACE] prints each
   environment entry and declaration the pass changes (a firing census). *)
let instantiate_svars_to_int pcsp =
  let keep =
    Set.Poly.of_list (params_of pcsp).Params.dq_universals.forall_sorts
  in
  let sub =
    Map.of_set_exn
    @@ Set.Poly.map (Set.diff (svs_of pcsp) keep) ~f:(fun svar ->
           (svar, LogicOld.T_int.SInt))
  in
  let trace = Option.is_some (Sys.getenv "COAR_SVAR_INT_TRACE") in
  let subst_svars = Set.Poly.of_list (Map.Poly.keys sub) in
  let subst_decl ~key sort =
    let old = ExtTerm.to_old_sort sort in
    if Set.are_disjoint (LogicOld.Term.svs_of_sort old) subst_svars then sort
    else
      let old' = LogicOld.Term.subst_sorts_sort sub old in
      if trace then
        eprintf "[instantiate_svars_to_int] decl %s : %s := %s\n%!"
          (Ident.name_of_tvar key)
          (LogicOld.Term.str_of_sort old)
          (LogicOld.Term.str_of_sort old');
      ExtTerm.of_old_sort old'
  in
  let params = params_of pcsp in
  let pcsp =
    update_params pcsp
      {
        params with
        senv =
          Map.Poly.mapi params.senv ~f:(fun ~key ~data -> subst_decl ~key data);
      }
  in
  let pcsp =
    map_old pcsp ~f:(fun (uni_senv, phi) ->
        let uni_senv' =
          Map.Poly.mapi uni_senv ~f:(fun ~key ~data ->
              if Set.are_disjoint (LogicOld.Term.svs_of_sort data) subst_svars
              then data
              else
                let data' = LogicOld.Term.subst_sorts_sort sub data in
                if trace then
                  eprintf "[instantiate_svars_to_int] env %s : %s := %s\n%!"
                    (Ident.name_of_tvar key)
                    (LogicOld.Term.str_of_sort data)
                    (LogicOld.Term.str_of_sort data');
                data')
        in
        (uni_senv', LogicOld.Formula.subst_sorts sub phi))
  in
  if Map.Poly.is_empty sub then pcsp
  else
    (* the instances the substitution made ([r(int)] from [r('a)]) join the
       problem's datatype environment, which a printer declares to the solver
       before writing any clause; an instance already there is kept *)
    let params = params_of pcsp in
    let dtenv =
      Map.Poly.merge_skewed params.dtenv (dtenv_of_def pcsp)
        ~combine:(fun ~key:_ kept _ -> kept)
    in
    if trace then
      Map.Poly.iter_keys dtenv ~f:(fun name ->
          if not (Map.Poly.mem params.dtenv name) then
            eprintf "[instantiate_svars_to_int] dtenv + %s\n%!" name);
    update_params pcsp { params with dtenv }

(* [fix_svars_by_applications pcsp] gives a sort variable the sort at which a
   clause applies an unknown declared at it.

   A sort variable that a program leaves ungeneralised (an OCaml weak type
   variable, say the parameter type of a top-level value defined by an
   application) is one type, fixed by its first use.  A frontend that
   instantiates such a variable at a use -- an annotation that asks about the
   value at [int] -- gives the use's terms the concrete sort while the unknowns
   declared from the value's type keep the variable, and the problem is then
   ill-sorted: an unknown declared at ['a] is applied to an [Int] term, which
   an SMT solver refuses ("sort mismatch") when the problem is written out or
   solved.  This pass reads, for every application of an unknown whose
   declared argument sort is a bare sort variable outside [keep], the sort of
   the term supplied there, and when every such application of that variable
   supplies one and the same concrete sort, substitutes it for the variable
   everywhere: in the unknowns' declarations, in each clause's universal
   environment and in the clauses themselves.
   Guarantees: on a problem in which every application's argument sorts equal
   the unknown's declared sorts, nothing is found and the problem is returned
   unchanged (physically).  A variable supplied two different concrete sorts
   is left as it is (no single sort makes both uses well-sorted), and so is
   one of the problem's [dq_universals.forall_sorts], which stands for every
   type and must not be instantiated.
   Not handled: a sort variable nested inside a declared sort (['a list]
   applied to an [int list] term); only bare positions are read. *)
let fix_svars_by_applications pcsp =
  let keep =
    Set.Poly.of_list (params_of pcsp).Params.dq_universals.forall_sorts
  in
  let declared_svars =
    Map.Poly.fold (params_of pcsp).Params.senv ~init:Set.Poly.empty
      ~f:(fun ~key:_ ~data acc ->
        Set.union acc (LogicOld.Term.svs_of_sort (ExtTerm.to_old_sort data)))
  in
  (* the common case, an unknown declared at no sort variable, converts no
     clause *)
  if Set.is_empty (Set.diff declared_svars keep) then pcsp
  else
  let supplied =
    Set.fold (old_formulas_of pcsp) ~init:Map.Poly.empty ~f:(fun acc phi ->
        let pos, neg = LogicOld.Formula.atoms_of phi in
        Set.fold (Set.union pos neg) ~init:acc ~f:(fun acc atm ->
            match atm with
            | LogicOld.Atom.App (LogicOld.Predicate.Var (_, sorts), args, _)
              when List.length sorts = List.length args ->
                List.fold2_exn sorts args ~init:acc ~f:(fun acc sort arg ->
                    match sort with
                    | LogicOld.Sort.SVar svar when not (Set.mem keep svar) -> (
                        match LogicOld.Term.sort_of arg with
                        | LogicOld.Sort.SVar _ -> acc
                        | sort' -> Map.Poly.add_multi acc ~key:svar ~data:sort')
                    | _ -> acc)
            | _ -> acc))
  in
  let sub =
    Map.Poly.filter_map supplied ~f:(fun sorts ->
        match List.dedup_and_sort ~compare:Stdlib.compare sorts with
        | [ sort ] -> Some sort
        | _ -> None)
  in
  if Map.Poly.is_empty sub then pcsp
  else (
    (* the census of the problems this pass changes reads this line *)
    if Option.is_some (Sys.getenv "COAR_SVAR_FIX_TRACE") then
      Map.Poly.iteri sub ~f:(fun ~key ~data ->
          eprintf "[fix_svars_by_applications] %s := %s\n%!"
            (Ident.name_of_svar key) (LogicOld.Term.str_of_sort data));
    let subst_sort sort =
      let old = ExtTerm.to_old_sort sort in
      if
        Set.are_disjoint (LogicOld.Term.svs_of_sort old)
          (Set.Poly.of_list (Map.Poly.keys sub))
      then sort
      else ExtTerm.of_old_sort (LogicOld.Term.subst_sorts_sort sub old)
    in
    let pcsp =
      map_old pcsp ~f:(fun (uni_senv, phi) ->
          ( Map.Poly.map uni_senv ~f:(LogicOld.Term.subst_sorts_sort sub),
            LogicOld.Formula.subst_sorts sub phi ))
    in
    let params = params_of pcsp in
    update_params pcsp
      { params with senv = Map.Poly.map params.senv ~f:subst_sort })

let elim_ite =
  map_old ~f:(fun (uni_senv, phi) ->
      (uni_senv, phi |> LogicOld.Formula.elim_ite |> Evaluator.simplify))

(* [phi] is read as a clause here: a disjunction of literals whose atoms may
   contain [ite], which is what the code below eliminates by distributing the
   branch conditions.  A problem formula need not be one -- the pGCL/SGCL and
   QFL reductions produce top-level conjunctions, and one of them is already in
   CNF -- and the result of this pass is conjoined by [concat_map_old], so a
   conjunction may be split and each part handled on its own.  Without the
   split, [Formula.to_atom] below raised [Failure "... is not atomic formula"]
   and the run died with a backtrace instead of an answer.  A part that is
   still not clausal after the split, and carries no quantifier, is put through
   [to_cnf] -- here only, where the alternative was that crash, so nothing that
   worked before takes a different route. *)
let clausal_parts phi =
  let is_literal psi =
    LogicOld.Formula.is_atom psi
    || LogicOld.Formula.is_neg psi
       && (LogicOld.Formula.is_atom @@ fst @@ LogicOld.Formula.let_neg psi)
  in
  let is_clause =
    LogicOld.Formula.disjuncts_list_of >> List.for_all ~f:is_literal
  in
  List.concat_map (LogicOld.Formula.conjuncts_list_of phi) ~f:(fun psi ->
      if is_clause psi then [ psi ]
      else if LogicOld.Formula.is_quantifier_free psi then
        Set.to_list @@ LogicOld.Formula.to_cnf ~process_pure:true psi
      else
        failwith
        @@ sprintf
             "[elim_ite_quant] a quantified formula that is not a clause: %s"
             (LogicOld.Formula.str_of psi))

(* one clause: the alternatives of each literal are cartesian-producted, which
   turns the clause into a conjunction of [ite]-free clauses *)
let elim_ite_quant_clause uni_senv phi =
  let phiss =
    List.map (LogicOld.Formula.disjuncts_list_of phi) ~f:(function
      | LogicOld.Formula.UnaryOp (Not, atm, _) ->
          atm |> LogicOld.Formula.to_atom
          |> LogicOld.Atom.elim_ite_quant false
               (Normalizer.normalize >> Evaluator.simplify)
          |> Set.Poly.map ~f:LogicOld.Formula.mk_neg
          |> Set.to_list
      | atm ->
          atm |> LogicOld.Formula.to_atom
          |> LogicOld.Atom.elim_ite_quant true
               (Normalizer.normalize >> Evaluator.simplify)
          |> Set.to_list)
  in
  Set.Poly.of_list
  @@ List.map (List.n_cartesian_product phiss) ~f:(fun phis ->
      let left, right = List.partition_tf phis ~f:LogicOld.Formula.is_neg in
      let right = LogicOld.Formula.or_of right in
      ( uni_senv,
        if List.is_empty left then right
        else
          let fml =
            let phis, right =
              if LogicOld.Formula.is_imply right then
                let left, right, _ = LogicOld.Formula.let_imply right in
                (LogicOld.Formula.conjuncts_list_of left, right)
              else ([], right)
            in
            let left =
              LogicOld.Formula.and_of @@ phis
              @ List.map left ~f:(LogicOld.Formula.let_neg >> fst)
            in
            LogicOld.Formula.mk_imply left right
          in
          if false then
            print_endline
            @@ sprintf "[elim_ite_quant] \n  before: %s\n  after: %s\n"
                 (LogicOld.Formula.str_of phi)
                 (LogicOld.Formula.str_of fml);
          fml ))

(* the parts are conjoined, so their results are unioned -- flattening their
   literals into one list would turn the conjunction into a disjunction *)
let elim_ite_quant =
  concat_map_old ~f:(fun (uni_senv, phi) ->
      Set.Poly.union_list
      @@ List.map (clausal_parts phi) ~f:(elim_ite_quant_clause uni_senv))

let normalize pcsp =
  let unknowns = Map.key_set @@ senv_of pcsp in
  (* The passes run one at a time over all the formulas (stage by stage), and
     each pass in its own scope of the normaliser's, the simplifier's and the
     let passes' memos (one scope each per pass, over every formula, so a
     subformula the formulas share is rebuilt once and stays shared; the
     results are the ones without them, see [Normalizer.with_shared_normalize]).

     Why stage by stage: the memos keep, until their scope ends, every node they
     were asked about and its image.  Run formula by formula under one scope
     for the whole problem, they held the input and image of all six passes
     for every formula at once: on a 4.7 MB input with 479 formulas, 13 million
     entries and 2.5 GB live at the end of the scope against 0.55 GB after it.
     A pass's scope now ends when the pass has seen every formula, so only one
     pass's input, image and tables are alive at a time.  The values are the
     same: each pass is a function of the formula (and of environments no pass
     changes), a memo hit stands for a recomputation, and an image a later pass
     no longer finds in an earlier pass's table is recomputed to an equal
     value.  Fresh names are drawn in a different order only when more than one
     pass draws (formula by formula the draws of different passes interleave);
     then the result differs only in the names of bound variables. *)
  let shared f =
    Normalizer.with_shared_normalize @@ fun () ->
    Evaluator.with_shared_simplify @@ fun () ->
    LogicOld.with_shared_let_passes f
  in
  (* with COAR_SHARE_CENSUS set, every step's outputs over all the formulas
     are kept and counted afterwards (a diagnostic: the values are the same,
     only held longer) *)
  let census = Array.init 7 ~f:(fun _ -> ref []) in
  let keep i items =
    if Common.DagCensus.enabled then
      census.(i) := List.map items ~f:snd @ !(census.(i));
    items
  in
  let stage name g items =
    shared @@ fun () ->
    (* left to right, as formula by formula *)
    List.rev
    @@ List.fold items ~init:[] ~f:(fun acc (uni_senv, phi) ->
        (uni_senv, Common.PhaseTime.with_phase name (fun () -> g phi)) :: acc)
  in
  let pcsp' =
    map_old_list pcsp ~f:(fun items ->
        items |> keep 0
        (*|> LogicOld.Formula.elim_pvars unknowns*)
        |> stage "normalize-let" (Normalizer.normalize_let ~rename:true)
        |> keep 1
        (* |> LogicOld.Formula.elim_let_equivalid *)
        |> stage "elim-let" (LogicOld.Formula.elim_let_with_unknowns unknowns)
        |> keep 2
        (* |> LogicOld.Formula.elim_let *)
        |> stage "normalize1" Normalizer.normalize
        |> keep 3
        |> stage "simplify1" Evaluator.simplify
        |> keep 4
        |> stage "normalize2" Normalizer.normalize
        |> keep 5
        |> stage "simplify2" Evaluator.simplify
        |> keep 6)
  in
  if Common.DagCensus.enabled then
    List.iteri
      [
        "to-old"; "normalize-let"; "elim-let-with-unknowns"; "normalize";
        "simplify"; "normalize 2"; "simplify 2";
      ]
      ~f:(fun i lbl ->
        Common.DagCensus.report ("normalize: after " ^ lbl) !(census.(i)));
  pcsp'

let of_sygus (synth_funs, declared_vars, terms) =
  (* A [synth-fun] may carry a grammar restricting the terms its solution may be
     built from, and this conversion keeps only the sort: the grammar was parsed
     and then dropped, so the problem handed to the solver is the UNRESTRICTED
     one.  That is a weaker question, and its answer comes back as if it were the
     answer to the stated one -- a grammar admitting exactly the term [0] for a
     function that must satisfy [f 0 = 1] returned sat, where cvc5 reports the
     synthesis as failed.  Honouring the restriction is a feature of the
     synthesizer rather than of this conversion, so until it exists the problem
     is refused by name.  No file in this repository's SyGuS corpus carries a
     grammar -- 0 of 2,661 -- so nothing that used to be answered stops being
     answered. *)
  (match
     Map.Poly.to_alist
     @@ Map.Poly.filter_map synth_funs ~f:(fun (_, cfg) ->
            Option.map cfg ~f:(fun _ -> ()))
   with
  | [] -> ()
  | restricted ->
      failwith
      @@ sprintf
           "synthesis restricted by a grammar is not implemented, and %d \
            function(s) declare one: %s.  The grammar would be ignored and the \
            answer would be about the unrestricted problem."
           (List.length restricted)
           (String.concat_map_list ~sep:", " restricted
              ~f:(fst >> Ident.name_of_tvar)));
  let exi_senv = Map.Poly.map synth_funs ~f:fst in
  let kind_map =
    Map.Poly.filter_map exi_senv ~f:(fun sort ->
        if ExtTerm.is_int_sort @@ Sort.ret_of sort then Some Kind.IntFun
        else if ExtTerm.is_real_sort @@ Sort.ret_of sort then Some Kind.RealFun
        else if ExtTerm.is_regex_sort sort then Some Kind.RegEx
        else None)
  in
  List.map terms ~f:(fun t -> (declared_vars, t))
  |> Set.Poly.of_list
  |> of_formulas ~params:(Params.make ~kind_map exi_senv)
  |> normalize

(* No reduction of a labelled transition system to a pCSP exists; LTS
   problems reach the fixpoint backends through [MuCLP.Util.of_lts] instead, so
   no backend offered for an LTS calls this.  A call is refused as unsupported
   input rather than failing. *)
let of_lts _lts =
  Common.Refusal.refuse
    "an LTS cannot be reduced to a pCSP; use a fixpoint backend (MuVal, MuCyc \
     or MuStrat)"

(* The solution given to a predicate that no constraint mentions any more
   and that no elimination accounted for (Preprocessor.preprocess): [true] for
   an ordinary or total predicate, [false] (the empty relation, well-founded
   and a parity relation) for WF/DWF/NWF/Parity, [y = 0] for a functional
   predicate with an arithmetic output; other kinds get none.  Completes the
   printed model (the WF/FN companions of a predicate eliminated one-sided
   used to be missing from it) so that a checker can verify
   the kind. *)
let default_solution_of_unused params tvar sort =
  let args = Sort.args_of sort in
  let xs = List.map args ~f:(fun s -> (Ident.mk_fresh_tvar (), s)) in
  let lam body = Term.mk_lambda xs body in
  match Map.Poly.find params.Params.kind_map tvar with
  | Some Kind.Ord | Some (Kind.Tot _) | None -> Some (lam (BoolTerm.mk_bool true))
  | Some (Kind.WF | Kind.DWF | Kind.NWF _ | Kind.Parity _) ->
      Some (lam (BoolTerm.mk_bool false))
  (* [true] is not single-valued at arity >= 2; [false] is, and needs no
     totality *)
  | Some (Kind.Uniq _) -> Some (lam (BoolTerm.mk_bool false))
  | Some Kind.FN -> (
      match List.last xs with
      | Some (y, s) when Stdlib.(s = ExtTerm.SInt) ->
          Some
            (lam (BoolTerm.eq_of s (ExtTerm.mk_var y) (ExtTerm.mk_int Z.zero)))
      | Some (y, s) when Stdlib.(s = ExtTerm.SReal) ->
          Some
            (lam (BoolTerm.eq_of s (ExtTerm.mk_var y) (ExtTerm.mk_real Q.zero)))
      | _ -> None)
  | Some _ -> None

let share_unused_params_fvs = Atomic.make false

let preprocessing_policy_key : (bool * bool) option Domain.DLS.key =
  Domain.DLS.new_key ~split_from_parent:Fn.id (fun () -> None)

let with_preprocessing_policy ~share_unused_fvs ~linear_triv_fn f =
  let previous = Domain.DLS.get preprocessing_policy_key in
  Domain.DLS.set preprocessing_policy_key (Some (share_unused_fvs, linear_triv_fn));
  Exn.protect ~f ~finally:(fun () ->
      Domain.DLS.set preprocessing_policy_key previous)

let share_unused_fvs_policy () =
  match Domain.DLS.get preprocessing_policy_key with
  | Some (enabled, _) -> enabled
  | None -> Atomic.get share_unused_params_fvs

(* An instrument (census only, nothing it computes is used): with
   [COAR_UNUSED_PARAMS_CENSUS] set, one line on stderr per call of
   [remove_unused_params]: the innermost open phase (when the phase account
   is on), the number of formulas (or clauses), how many of them are
   physically the same value as one of the previous call on this domain, how
   many are only structurally equal to one, their tree sizes (the nodes the
   walk reads), the unknowns before and after, and the call's time.  The
   previous call's formulas are kept alive by the instrument, per domain. *)
let unused_params_census =
  Option.is_some (Sys.getenv "COAR_UNUSED_PARAMS_CENSUS")

module UnusedCensusPhys = Stdlib.Hashtbl.Make (struct
  type t = Stdlib.Obj.t

  let equal = phys_equal
  let hash = Common.Ext.Hashtbl.phys_hash
end)

let unused_census_prev :
    (unit UnusedCensusPhys.t * (int, term list) Stdlib.Hashtbl.t) option ref
    Stdlib.Domain.DLS.key =
  Stdlib.Domain.DLS.new_key (fun () -> ref None)

let unused_census_call = Atomic.make 0 (* global-ok: a per-process count of an instrument's lines *)

let unused_census_line pcsp pcsp' secs =
  let terms =
    match pcsp with
    | Raw (phis, _) -> List.map (Set.to_list phis) ~f:snd
    | Cnf (cls, _) ->
        List.map (Set.to_list cls) ~f:(fun (_, _, _, phi) -> phi)
  in
  let deep t = Stdlib.Hashtbl.hash_param 64 256 t in
  (* a term holding a closure ([FunLit]) cannot be compared; it counts as
     not equal *)
  let struct_eq a b = try Poly.equal a b with Invalid_argument _ -> false in
  let prev = Stdlib.Domain.DLS.get unused_census_prev in
  let same = ref 0 and equal = ref 0 and nodes = ref 0 in
  let same_nodes = ref 0 and equal_nodes = ref 0 in
  let phys = UnusedCensusPhys.create 1024 in
  let strct = Stdlib.Hashtbl.create 1024 in
  List.iter terms ~f:(fun t ->
      let size = ExtTerm.ast_size t in
      nodes := !nodes + size;
      (match !prev with
      | Some (pphys, pstrct) ->
          if UnusedCensusPhys.mem pphys (Stdlib.Obj.repr t) then (
            incr same;
            same_nodes := !same_nodes + size)
          else if
            List.exists
              (Option.value ~default:[]
                 (Stdlib.Hashtbl.find_opt pstrct (deep t)))
              ~f:(struct_eq t)
          then (
            incr equal;
            equal_nodes := !equal_nodes + size)
      | None -> ());
      UnusedCensusPhys.replace phys (Stdlib.Obj.repr t) ();
      let h = deep t in
      Stdlib.Hashtbl.replace strct h
        (t :: Option.value ~default:[] (Stdlib.Hashtbl.find_opt strct h)));
  (* the nodes read, in the set's order, until every unknown is seen (the
     stable clauses' unknowns counted as seen); -1 when some is never seen *)
  let prefix_nodes =
    let senv = (params_of pcsp).Params.senv in
    let seen =
      ref
        (Set.filter (ClauseSet.pvs_of (stable_clauses_of pcsp))
           ~f:(Map.Poly.mem senv))
    in
    let all = Map.Poly.length senv in
    let n = ref 0 in
    let rec go = function
      | [] -> if Set.length !seen >= all then !n else -1
      | t :: rest ->
          if Set.length !seen >= all then !n
          else (
            n := !n + ExtTerm.ast_size t;
            seen :=
              Set.union !seen (Term.fvs_within (Map.Poly.mem senv) t);
            go rest)
    in
    go terms
  in
  prev := Some (phys, strct);
  eprintf
    "[unused-params] call=%d domain=%d path=%s kind=%s formulas=%d same=%d \
     equal=%d nodes=%d same_nodes=%d equal_nodes=%d prefix_nodes=%d stable=%d \
     senv=%d->%d secs=%.4f\n\
     %!"
    (Atomic.fetch_and_add unused_census_call 1)
    (Stdlib.Domain.self () :> int)
    (Common.PhaseTime.current_path ())
    (match pcsp with Raw _ -> "raw" | Cnf _ -> "cnf")
    (List.length terms) !same !equal !nodes !same_nodes !equal_nodes
    prefix_nodes
    (Set.length (params_of pcsp).Params.stable_clauses)
    (Map.Poly.length (params_of pcsp).Params.senv)
    (Map.Poly.length (params_of pcsp').Params.senv)
    secs

(* The unknowns of a problem that [remove_unused_params] keeps: those of the
   stable clauses, and those with a free occurrence in a formula (a raw
   problem) or a clause (its formula and its atoms).  [unused_params_mem_plain]
   is the definition, a set of free variables per formula; with
   [share_unused_params_fvs] the set is cut down to the unknowns' names
   ([Logic.Term.fvs_within]), the same membership. *)
let unused_params_mem_plain bpvs pcsp =
  match pcsp with
  | Raw (phis, params) ->
      let fvs_of =
        if share_unused_fvs_policy () then
          Term.fvs_within (Map.Poly.mem params.Params.senv)
        else Term.fvs_of
      in
      Set.mem @@ Set.union bpvs @@ Set.concat_map phis ~f:(snd >> fvs_of)
  | Cnf (cnf, _) -> Set.mem @@ Set.union bpvs @@ ClauseSet.fvs_of cnf

(* [unused_params_mem bpvs pcsp] holds of an unknown of [pcsp] (a key of its
   [senv]) exactly when [unused_params_mem_plain bpvs pcsp] does; on other
   names it says nothing that is read ([remove_unused_params] asks it only
   of the keys).

   For each formula (in clausal form: each clause, its formula and its atoms)
   it takes the names of the unknowns with a free occurrence there that is
   neither a dummy term nor a name of the function environment (the
   conditions [Term.fvs_of] drops a variable on), in one walk that tests a
   name against a string hash table of the unknowns' names and pushes a
   binder exactly when [Term.fvs_within] pushes it (its variable is an
   unknown).  An unknown is kept when it is in [bpvs] or in some formula's
   names.

   The names of a formula are remembered, per domain, from one call to the
   next, keyed by the formula's physical identity: the passes between two
   calls return most formulas as they were (two thirds of them, by nodes, on
   the input below).  A remembered list is used only when the function
   environment and the dummy-term list are physically the ones it was read
   under and every unknown of this call was an unknown of that call; it is
   then cut down to this call's unknowns.  The names of a formula are a
   function of the formula, the set of unknowns, the function environment
   and the dummy terms, and with fewer unknowns the free occurrences of an
   unknown that remains are the same (a binder of it is pushed in both
   walks), so the cut list is the list a walk would give.  The table holds
   only the formulas of the domain's last call, and holds them weakly (an
   ephemeron table): an entry goes when nothing else holds its formula, and
   then no later call can present that formula, so every lookup answers as a
   table that kept it would.  Why weakly: the predicate elimination converts
   its input to the other term representation and works on that copy for
   minutes, while its input's formulas were kept alive by this table alone
   until the next call, at the end of the round (1.5 GB per solving domain
   on [memory-model/4SB]).

   Why: on an SV-COMP input ([memory-model/4SB]) whose PCSat preprocessing
   reads problems of billions of tree nodes after each stage, the membership
   test of the whole [senv] map (a polymorphic comparison of names, about
   eight per variable occurrence) was three quarters of this function's
   time, and this function a third of the run. *)
module UnusedParamsPhys = Stdlib.Ephemeron.K1.Make (struct
  type t = Stdlib.Obj.t

  let equal = phys_equal
  let hash = Common.Ext.Hashtbl.phys_hash
end)

type unused_params_memo = {
  keys : (string, unit) Stdlib.Hashtbl.t;
  fenv : Stdlib.Obj.t;
  dummies : Stdlib.Obj.t;
  names : string list UnusedParamsPhys.t;
}

let unused_params_memo : unused_params_memo option ref Stdlib.Domain.DLS.key =
  Stdlib.Domain.DLS.new_key (fun () -> ref None)

let unused_params_mem bpvs pcsp =
  let senv = (params_of pcsp).Params.senv in
  let keys : (string, unit) Stdlib.Hashtbl.t =
    Stdlib.Hashtbl.create (max 16 (Map.Poly.length senv))
  in
  Map.Poly.iter_keys senv ~f:(fun (Ident.Tvar name) ->
      Stdlib.Hashtbl.replace keys name ());
  let is_key (Ident.Tvar name) = Stdlib.Hashtbl.mem keys name in
  if Map.Poly.for_alli senv ~f:(fun ~key ~data:_ -> Set.mem bpvs key) then
    fun x -> Set.mem bpvs x
  else
    let fenv = Stdlib.Obj.repr (LogicOld.get_fenv ()) in
    let dummies = Stdlib.Obj.repr (Atomic.get LogicOld.dummy_term_senv) in
    let cell = Stdlib.Domain.DLS.get unused_params_memo in
    let reusable =
      match !cell with
      | Some m ->
          phys_equal m.fenv fenv && phys_equal m.dummies dummies
          && Stdlib.Hashtbl.fold (fun k () ok -> ok && Stdlib.Hashtbl.mem m.keys k)
               keys true
      | None -> false
    in
    let names_tbl = UnusedParamsPhys.create 1024 in
    let found : (string, unit) Stdlib.Hashtbl.t = Stdlib.Hashtbl.create 64 in
    let names_of_terms (terms : term list) =
      let local : (string, unit) Stdlib.Hashtbl.t = Stdlib.Hashtbl.create 16 in
      let rec go bound = function
        | Var ((Ident.Tvar name as var), _) ->
            if
              Stdlib.Hashtbl.mem keys name
              && (not (Stdlib.Hashtbl.mem local name))
              && (not (List.mem bound var ~equal:Ident.tvar_equal))
              && (not (LogicOld.is_dummy_term var None))
              && not (Map.Poly.mem (LogicOld.get_fenv ()) var)
            then Stdlib.Hashtbl.replace local name ()
        | Con _ -> ()
        | App (t1, t2, _) ->
            go bound t1;
            go bound t2
        | Bin (_, var, _, t1, _) ->
            go (if is_key var then var :: bound else bound) t1
        | Let (var, _, t1, t2, _) ->
            go bound t1;
            go (if is_key var then var :: bound else bound) t2
        | TyApp (t1, _, _) | TyLam (_, t1, _) -> go bound t1
      in
      List.iter terms ~f:(go []);
      Stdlib.Hashtbl.fold (fun k () acc -> k :: acc) local []
    in
    let visit (node : Stdlib.Obj.t) terms =
      let names =
        match
          if reusable then
            UnusedParamsPhys.find_opt
              (Option.value_exn !cell).names node
          else None
        with
        | Some names -> List.filter names ~f:(Stdlib.Hashtbl.mem keys)
        | None -> names_of_terms (Lazy.force terms)
      in
      UnusedParamsPhys.replace names_tbl node names;
      List.iter names ~f:(fun k -> Stdlib.Hashtbl.replace found k ())
    in
    (match pcsp with
    | Raw (phis, _) ->
        Set.iter phis ~f:(fun (_, t) ->
            visit (Stdlib.Obj.repr t) (lazy [ t ]))
    | Cnf (cls, _) ->
        Set.iter cls ~f:(fun ((_, ps, ns, phi) as cl) ->
            visit (Stdlib.Obj.repr cl)
              (lazy ((phi :: Set.to_list ps) @ Set.to_list ns))));
    cell := Some { keys; fenv; dummies; names = names_tbl };
    fun (Ident.Tvar name as x) ->
      Set.mem bpvs x || (Map.Poly.mem senv x && Stdlib.Hashtbl.mem found name)

let rec remove_unused_params pcsp =
  if unused_params_census then (
    let t0 = Common.PhaseTime.now () in
    let pcsp' = remove_unused_params_plain pcsp in
    let secs = Common.PhaseTime.now () -. t0 in
    unused_census_line pcsp pcsp' secs;
    pcsp')
  else remove_unused_params_plain pcsp

and remove_unused_params_plain pcsp =
  let pcsp' =
    let bpvs = ClauseSet.pvs_of @@ stable_clauses_of pcsp in
    (* a dropped predicate gets no solution here: whether it is unconstrained
       or was resolved away (its constraints living on in the resolvents,
       without a recorded definition when a head is disjunctive) is known only
       to the preprocessor, which records the defaults after all eliminations
       (Preprocessor.preprocess) — the checker caught a wrong [true] recorded
       here for a resolved predicate *)
    let with_defaults params mem =
      {
        params with
        Params.senv = Map.Poly.filter_keys ~f:mem params.Params.senv;
      }
    in
    let senv = (params_of pcsp).Params.senv in
    (* with COAR_SHARE_CHECK set, each call also computes the definition and
       prints whether the two kept the same unknowns *)
    let mem =
      LogicOld.share_checked "unused-params"
        ~plain:(fun () ->
          let mem = unused_params_mem_plain bpvs pcsp in
          List.filter (Map.Poly.keys senv) ~f:mem)
        ~shared:(fun () ->
          let mem = unused_params_mem bpvs pcsp in
          List.filter (Map.Poly.keys senv) ~f:mem)
      |> Set.Poly.of_list |> Set.mem
    in
    match pcsp with
    | Raw (phis, params) -> Raw (phis, with_defaults params mem)
    | Cnf (cnf, params) -> Cnf (cnf, with_defaults params mem)
  in
  let partial_sol_targets =
    let pvs = pvs_of pcsp' in
    Map.Poly.filter_keys (partial_sol_targets_of pcsp') ~f:(fun k ->
        Set.exists pvs ~f:(fun pv ->
            is_bool_valued_ord_pred pcsp pv && Ident.is_related_tvar pv k))
  in
  update_params pcsp' { (params_of pcsp') with partial_sol_targets }

let normalize_uni_senv = function
  | Raw (phis, params) ->
      Raw
        ( Set.Poly.map phis ~f:Clause.normalize_uni_senv_formula,
          {
            params with
            stable_clauses =
              Set.Poly.map ~f:Clause.normalize_uni_senv @@ params.stable_clauses;
          } )
  | Cnf (cls, params) ->
      Cnf
        ( Set.Poly.map cls ~f:Clause.normalize_uni_senv,
          {
            params with
            stable_clauses =
              Set.Poly.map ~f:Clause.normalize_uni_senv @@ params.stable_clauses;
          } )

let ast_size_of pcsp =
  Set.fold ~init:0
    ~f:(fun acc cl -> 1 + acc + Clause.ast_size_of cl)
    (stable_clauses_of pcsp)
  +
  match pcsp with
  | Raw (phis, _) ->
      Set.fold phis ~init:0 ~f:(fun acc (_, t) -> 1 + acc + ExtTerm.ast_size t)
  | Cnf (cls, _) ->
      Set.fold cls ~init:0 ~f:(fun acc cl -> 1 + acc + Clause.ast_size_of cl)

let nwf_tag_of pcsp tvar =
  match Map.Poly.find (kind_map_of pcsp) tvar with
  | Some (Kind.NWF (nwf, tag)) -> Some (nwf, tag)
  | Some (Kind.Parity (nwf, tag)) -> Some (nwf, tag)
  | _ -> None

let recover_elimed_params_of_sol elimed_params_logs =
  Map.Poly.mapi ~f:(fun ~key ~data:term ->
      let pvar = Ident.tvar_to_pvar key in
      if not @@ Map.Poly.mem elimed_params_logs pvar then term
      else
        let arr, args = Map.Poly.find_exn elimed_params_logs pvar in
        (* Restoring an unused argument adds a lambda binder. Its name must
           not shadow a retained argument or capture a symbol in the body.
           Inspect spelled names rather than [fvs_of], which deliberately
           omits registered background functions and bound/unused names. *)
        let rec names_of names = function
          | Var (x, _) -> Set.add names x
          | Con _ -> names
          | App (fn, arg, _) -> names_of (names_of names fn) arg
          | Bin (_, x, _, body, _) -> names_of (Set.add names x) body
          | Let (x, _, value, body, _) ->
              names_of (names_of (Set.add names x) value) body
          | TyApp (body, _, _) | TyLam (_, body, _) -> names_of names body
        in
        let taken = ref (names_of Set.Poly.empty term) in
        let rec fresh_argument () =
          let x = Ident.mk_fresh_tvar () in
          if Set.mem !taken x then fresh_argument ()
          else (taken := Set.add !taken x; x)
        in
        let senv, term = Term.let_lam term in
        let senv = ref senv in
        let senv' =
          List.mapi args ~f:(fun i arg ->
              if Array.get arr i then
                match !senv with
                | hd :: tl ->
                    senv := tl;
                    hd
                | [] -> assert false
              else (fresh_argument (), arg))
        in
        Term.mk_lambda senv' term)

let sol_of_candidate pcsp (cand : CandSol.t) =
  (* the definitions recorded for predicates removed by resolution
     ([sol_for_resolved]) are deliberately not part of a candidate: they feed
     validation and the MuVal exchange, and adding them changed CEGIS runs;
     they only complete the final answer, see [extend_sol] *)
  let defs = sol_for_eliminated_of pcsp in
  let sol =
    recover_elimed_params_of_sol (args_record_of pcsp)
    @@ Map.force_merge defs (CandSol.to_subst cand)
  in
  (* Contract: an entry of the result mentions no key of the result.  A
     recorded definition may be over an unknown that is still being solved --
     a pass that drops an unknown's constant arguments, or shares its
     determined ones, defines it by a fresh unknown of smaller arity -- and
     the consumers of a candidate (the MuVal exchange, the partial-solution
     redundancy check) read every entry as a closed formula, so such a
     definition left as it is raised "... is not bound" out of the exchange.
     Only those definitions are closed, against the candidate after its
     arguments were restored; every other entry, the candidate's own above
     all, is returned unchanged, so a run whose definitions are pure sees the
     same terms as before. *)
  let keys = Map.key_set sol in
  let open_def ~key ~data =
    Map.Poly.mem defs key && Set.exists (ExtTerm.fvs_of data) ~f:(Set.mem keys)
  in
  if not (Map.Poly.existsi sol ~f:open_def) then sol
  else
    let closed = close_subst sol in
    Map.Poly.mapi sol ~f:(fun ~key ~data ->
        if open_def ~key ~data then Map.Poly.find_exn closed key else data)

(* assume the codomain of subst is pure *)
(* A constraint no substituted unknown occurs in is kept as it is, and the
   others are substituted by [Logic.Term.subst_rename_on_capture], which
   renames a binder only where it could capture and reduces an
   application's arguments into a lambda in one traversal.  [Term.subst]
   renames every binder with a traversal of its body, so a constraint whose
   binders nest d deep costs about d traversals, and every application of a
   substituted lambda as many again inside the lambda's body.  The result
   is [Term.subst]'s up to the names of bound variables wherever the
   constraints and the substituted terms are beta-normal (the constraints a
   reader builds are), and beta-equivalent otherwise, so the same
   constraints.  Why: substituting two witness seeds of 2,500 nodes into
   the one constraint of a 469-constraint Rust-derived problem that applies
   them (91,000 nodes) ran for more than 80 s with [Term.subst]. *)
let subst_formula subst phi =
  if Set.are_disjoint (Map.key_set subst) (Logic.Term.fvs_of phi) then phi
  else Logic.Term.subst_rename_on_capture subst phi

let subst ?(bpvs = Set.Poly.empty) ?(elim = true) subst pcsp =
  let phis = formulas_of pcsp in
  let params = params_of pcsp in
  let subst = Map.Poly.filter_keys subst ~f:(Fn.non @@ Set.mem bpvs) in
  let params' =
    if elim then
      let f = Map.Poly.mem subst >> not in
      {
        params with
        Params.senv = Map.Poly.filter_keys ~f params.Params.senv;
        Params.kind_map = Map.Poly.filter_keys ~f params.Params.kind_map;
      }
    else { params with Params.sol_for_eliminated = subst }
  in

  (*let c = ref 0 in*)
  let phis =
    Set.Poly.map phis ~f:(fun (univ_senv, phi) ->
        (*print_endline @@ string_of_int !c;
          c := !c + 1;*)
        (*let fvs = ExtTerm.fvs_of phi in
          let sub = Map.Poly.filter_keys subst ~f:(Set.mem fvs) in
          if Map.Poly.is_empty sub then (univ_senv, phi)
          else*)
        (univ_senv, subst_formula subst phi))
  in
  of_formulas phis ~params:params'
  |>
  if true then Fn.id
  else
    map_old
      ~f:
        (Tuple2.map_snd
           ~f:
             (Z3Smt.Z3interface.qelim
                ~id:(id_of pcsp) (*(senv_of pcsp)*)
                ~fenv:(LogicOld.get_fenv ())))

(* Replace each [Uniq (j, _)] predicate [P] by an ordinary predicate [G] over
   the other arguments and a functional one [F] over the other arguments and
   position [j] (its result, last):

     P := fun x. G(x without j) /\ F(x without j, x_j)

   Equisatisfiable (argued): a single-valued [P] gives [G] its domain and [F] a
   total extension of it, since every sort is non-empty so a value can be chosen
   outside the domain; conversely [G /\ F] is single-valued at [j] because [F]
   is.  The point is to reuse what [FN] already has -- a template whose
   candidates are functions, and the labeling's conflict from two witnesses --
   rather than to build a partial-function template.  [F]'s totality restricts
   nothing, being satisfiable by extension, so the totality-using [FN]
   mechanisms may act on it.  [P]'s definition is recorded among the
   eliminated ones, and the final answer composes it with [G]'s and [F]'s
   solutions.

   The stable clauses are substituted in place and kept stable: [subst] reads
   them into its result's formulas but returns its input's parameters, so
   without this a stable clause applying a [Uniq] unknown would come back
   unchanged beside its substituted copy, applying an unknown the result no
   longer declares.  Today no route builds a problem with both (the
   [Uniq] kind comes only from the SMT-LIB reader, which makes no stable
   clause), so on every shipped input this changes nothing. *)
let decompose_uniq pcsp =
  let kind_map = kind_map_of pcsp in
  let uniqs =
    Map.Poly.filter_mapi (senv_of pcsp) ~f:(fun ~key ~data:sort ->
        match Map.Poly.find kind_map key with
        | Some (Kind.Uniq (j, _)) -> Some (sort, j)
        | _ -> None)
  in
  if Map.Poly.is_empty uniqs then pcsp
  else
    let defs, new_senv, new_kinds =
      Map.Poly.fold uniqs ~init:(Map.Poly.empty, Map.Poly.empty, Map.Poly.empty)
        ~f:(fun ~key:p ~data:(sort, j) (defs, senv, kinds) ->
          let sorts = Sort.args_of sort in
          let xs = List.map sorts ~f:(fun s -> (Ident.mk_fresh_tvar (), s)) in
          let rest = List.take xs j @ List.drop xs (j + 1) in
          let xj = List.nth_exn xs j in
          let g = Ident.mk_fresh_tvar ~prefix:(Some (Ident.name_of_tvar p ^ "_dom")) () in
          let f =
            Ident.mk_fresh_tvar ~prefix:(Some ("FN_" ^ Ident.name_of_tvar p ^ "_fun")) ()
          in
          let app v args = ExtTerm.mk_var_app v (List.map args ~f:(fst >> ExtTerm.mk_var)) in
          let def =
            Term.mk_lambda xs
              (BoolTerm.and_of [ app g rest; app f (rest @ [ xj ]) ])
          in
          ( Map.Poly.set defs ~key:p ~data:def,
            Map.Poly.set
              (Map.Poly.set senv ~key:g
                 ~data:(Sort.mk_fun (List.map rest ~f:snd @ [ BoolTerm.SBool ])))
              ~key:f
              ~data:(Sort.mk_fun (List.map (rest @ [ xj ]) ~f:snd @ [ BoolTerm.SBool ])),
            Map.Poly.set (Map.Poly.set kinds ~key:g ~data:Kind.Ord) ~key:f ~data:Kind.FN ))
    in
    let params0 = params_of pcsp in
    let pcsp' =
      subst ~elim:true defs
        (update_params pcsp
           { params0 with Params.stable_clauses = Set.Poly.empty })
    in
    let params = params_of pcsp' in
    let senv' = Map.force_merge params.Params.senv new_senv in
    update_params pcsp'
      {
        params with
        Params.senv = senv';
        kind_map = Map.force_merge params.Params.kind_map new_kinds;
        sol_for_eliminated = Map.force_merge params.Params.sol_for_eliminated defs;
        stable_clauses =
          (if Set.is_empty params0.Params.stable_clauses then Set.Poly.empty
           else
             ClauseSet.of_formulas senv'
             @@ Set.Poly.map
                  (ClauseSet.to_formulas params0.Params.stable_clauses)
                  ~f:(fun (uni_senv, phi) ->
                    (* to negation normal form first: a negative occurrence
                       becomes [not (G /\ F)], which the clausal-form reader
                       would otherwise take for a pure literal *)
                    (uni_senv, BoolTerm.nnf_of (subst_formula defs phi))));
      }

(* [flip_atoms ren cl]: each atom of [cl] whose unknown [p] is a key of [ren]
   moves to the other side as an atom of [ren(p)], with the same arguments;
   the pure part and every other atom are unchanged, and the clause is
   returned in canonical shape.  Under the reading [p(t)] iff [not ren(p)(t)]
   every ground instance keeps its truth value, so this is the renaming of
   unknowns to their complements on one clause, and with [ren] inverted it is
   its inverse (the flip is an involution up to the names). *)
let flip_atoms ren ((uni, ps, ns, phi) : Clause.t) : Clause.t =
  if Map.Poly.is_empty ren then (uni, ps, ns, phi)
  else
    let in_ren a = Map.Poly.mem ren (Term.pvar_of_atom a) in
    let rn a =
      let p, args = Term.let_var_app a in
      Term.mk_var_app (Map.Poly.find_exn ren p) args
    in
    let ps_r, ps_k = Set.partition_tf ps ~f:in_ren in
    let ns_r, ns_k = Set.partition_tf ns ~f:in_ren in
    Clause.canon
      ( uni,
        Set.union ps_k (Set.Poly.map ns_r ~f:rn),
        Set.union ns_k (Set.Poly.map ps_r ~f:rn),
        phi )

(* [flip_nnf_atoms senv ren t]: [t] with every application [p(u)] of an
   unknown [p] that is a key of [ren] (and not rebound by a binder or a
   [let] around it) replaced by [not ren(p)(u')], except that a negated one
   [not p(u)] becomes [ren(p)(u')]; [u'] is [u] with the same replacement.

   Assumes: [senv] gives the sort of each key of [ren]; each [ren(p)] is a
   name that occurs nowhere in [t] (a fresh one).  Raises
   [Invalid_argument] when an unknown of [ren] occurs other than fully
   applied (to the number of arguments its sort takes), where the
   replacement would not be a term of the same sort.

   Guarantees: the result is [t] with [p := fun x. not ren(p)(x)]
   substituted and the double negation [not (not ren(p)(u'))] at each
   negated atom removed, so under the reading [p(x)] iff [not ren(p)(x)]
   it has the value of [t] in every interpretation.  It preserves negation
   normal form: the only negation it creates sits on an atom of an unknown,
   and the only one it removes is one that sat on an atom of an unknown.
   It changes nothing else of [t]'s shape, so a clausal-form reader that
   takes each application of an unknown, negated or not, for a literal,
   reads on the result the clauses it reads on [t] with each literal of a
   key [p] moved to the other polarity as a literal of [ren(p)].  Subterms
   are rebuilt once per physical subterm outside any binder, so a formula
   that shares its parts keeps them shared. *)
let flip_nnf_atoms senv ren t =
  if Map.Poly.is_empty ren then t
  else
    let module PhysTbl = Stdlib.Hashtbl.Make (struct
      type t = term

      let equal = phys_equal
      let hash = Common.Ext.Hashtbl.phys_hash
    end) in
    let memo = PhysTbl.create 64 in
    let rec go bound t =
      if Set.is_empty bound then (
        match PhysTbl.find_opt memo t with
        | Some t' -> t'
        | None ->
            let t' = node bound t in
            PhysTbl.add memo t t';
            t')
      else node bound t
    (* [Some (ren(p), u')] when [t] is an application [p(u)] of a key *)
    and renamed_app bound t =
      match Term.let_apps t with
      | Var (p, _), args when Map.Poly.mem ren p && not (Set.mem bound p) ->
          if
            List.length args
            <> List.length (Sort.args_of (Map.Poly.find_exn senv p))
          then
            invalid_arg
              ("flip_nnf_atoms: an unknown not fully applied: "
             ^ Ident.name_of_tvar p)
          else
            Some (Map.Poly.find_exn ren p, List.map args ~f:(go bound))
      | _ -> None
    and node bound t =
      match t with
      | App ((Con (BoolTerm.Not, _) as n), a, _) -> (
          match renamed_app bound a with
          | Some (p', args) -> Term.mk_var_app p' args
          | None -> Term.mk_app n (go bound a))
      | App (t1, t2, _) -> (
          match renamed_app bound t with
          | Some (p', args) -> BoolTerm.neg_of (Term.mk_var_app p' args)
          | None -> Term.mk_app (go bound t1) (go bound t2))
      | Var _ -> (
          match renamed_app bound t with
          | Some (p', args) -> BoolTerm.neg_of (Term.mk_var_app p' args)
          | None -> t)
      | Con _ -> t
      | Bin (b, x, s, body, _) -> Term.mk_bind b x s (go (Set.add bound x) body)
      | Let (v, s, d, b, _) ->
          Term.mk_let v s (go bound d) (go (Set.add bound v) b)
      | TyApp (t1, s, _) -> Term.mk_tyapp (go bound t1) s
      | TyLam (sv, t1, _) -> Term.mk_tylam sv (go bound t1)
    in
    go Set.Poly.empty t

(* [uncomplement_clause comps cl]: the clause of the problem before the
   renaming recorded in [comps] ([Params.complements]) that [cl] came from:
   each atom of a copy [p'] goes back to the other side as an atom of [p].
   The identity when [comps] is empty. *)
let uncomplement_clause comps cl =
  flip_atoms (Map.Poly.of_alist_exn (List.map (Map.Poly.to_alist comps)
                ~f:(fun (p, (p', _)) -> (p', p)))) cl

(* [uncomplement_sol comps sol]: the assignment [T(sol)] that gives each
   renamed [p] whose copy [p'] has a value in [sol] the complement of that
   value (its recorded definition [fun x. not p'(x)] with [p']'s value
   substituted), drops [p'], and keeps every other entry.  Then [T(sol)]
   satisfies a clause [c] of the problem before the renaming iff [sol]
   satisfies its renamed form, literal by literal; a [p] whose copy has no
   value gets no entry, so no entry of the result mentions an unknown the
   input gave no value.  The identity when [comps] is empty. *)
let uncomplement_sol comps sol =
  if Map.Poly.is_empty comps then sol
  else
    Map.Poly.fold comps ~init:sol ~f:(fun ~key:p ~data:(p', def) acc ->
        match Map.Poly.find sol p' with
        | None -> acc
        | Some v ->
            Map.Poly.set
              (Map.Poly.remove acc p')
              ~key:p
              ~data:(Logic.Term.subst_rename_on_capture
                       (Map.Poly.singleton p' v) def))

(* Rename some ordinary unknowns to their complements so that a problem with
   a disjunctive head becomes Horn: for a set [S] of unknowns, each [p] in [S]
   is replaced by a fresh [p'] through

     p := fun x. not p'(x)

   so that a positive atom of [p] becomes a negative atom of [p'] and the
   converse.  [S] is chosen so that every clause of the result has at most
   one positive atom (Lewis, "Renaming a set of clauses as a Horn set",
   JACM 25(1), 1978): a clause holds two atoms that would both be positive
   after the renaming exactly when a 2-CNF over "p is in S" is violated, so
   [S] is a model of that 2-CNF, found here by unit propagation with each
   still open unknown tried inside [S] first (Even, Itai and Shamir, SIAM
   J. Comput. 5(4), 1976: in 2-CNF a propagation that meets no conflict
   leaves a satisfiable rest whenever the whole was satisfiable).  Inside
   first because a non-Horn problem of this shape is typically the
   complement of a Horn one (a greatest-fixpoint reading of least
   fixpoints), every unknown of which should come back to its positive
   reading: with two copies [p], [q] of one least fixpoint and a goal
   [p(a) \/ q(b) \/ phi], renaming [p] alone is also Horn, but leaves [q]
   defined backwards, from the goal, and function reconstruction refuses
   [p'] because its goal clause then has [q] in the head.  Any model of the
   2-CNF gives an exact renaming; the order only picks one.

   Assumes nothing of the input.  Returns [Error why], leaving the problem
   alone and saying which condition failed, unless some clause of the
   clausal form has two or more positive atoms and a non-empty [S] makes
   every clause Horn.  Only an unknown of kind [Ord] that is Boolean-valued,
   is not in [bpvs] and occurs in no pure part is put in [S]; the atoms of
   every other unknown, of whatever kind, keep their polarity, so a clause
   with two positive atoms of such unknowns makes the problem unrenamable.

   Guarantees, on [Ok (pcsp', s)]: [pcsp'] is given as formulas in negation
   normal form when [pcsp] was given as formulas and the renaming of their
   atoms passes the check below (see the renaming step), and in clausal form
   otherwise; every clause of its clausal form (the stable ones included)
   has at most one positive atom and no pure part of it mentions an unknown
   (both checked on the output, on the clausal form or on its exact
   clause-free images, a violation being an [Error] or, on the formulas, the
   clausal route); [s] is [S], each [p] of [S] is out of [pcsp'] and has
   the definition above among the definitions read only when the final
   answer is composed ([sol_for_resolved], with the pair in [complements]),
   so the final answer gives it the complement of its renamed copy's
   solution while no candidate carries an entry for it that could mention a
   copy with no value; and
   the map sending a solution [sigma] of [pcsp] to [sigma] with each [p']
   interpreted as the complement of [sigma(p)] is a bijection onto the
   solutions of [pcsp'], since every ground instance of a clause keeps its
   truth value, an ordinary unknown carries no condition of its kind, and an
   unknown of another kind keeps its interpretation and its condition.  So
   [sat] and [unsat] transfer both ways.  Only kind [Ord] is renamed because
   the condition of every other kind is not closed under complement: the
   complement of a well-founded relation is not well-founded, that of a
   functional or single-valued one is not functional, and the families of
   the parity and admissibility kinds constrain the relation itself.

   Why it exists: the greatest-fixpoint side of a fixpoint problem reaches
   the constraint solver as a clause with two atoms of one unknown in its
   head (the complement of a least fixpoint's step), where reconstruction of
   recursive functions, the Houdini pre-pass and the Horn-shaped templates
   do not apply; renamed, the same problem is the least fixpoint's Horn
   clauses, which they solve.  On a recurrence whose solution is the graph of
   [x(x+1)/2] the problem as given timed out and the renamed one answered in
   under a second.

   A candidate sent out by the partial-solution exchange is translated back
   to [p]'s name at the sender ([uncomplement_sol], [uncomplement_clause]),
   because the receiver relates unknowns to its own predicates by name.  The
   renamed problem's hints for [p] (declared candidate atoms, template tiers)
   and the bounds and seeds the exchange sends in under [p]'s name are not
   moved to [p']: they are hints and examples only, and a bound for an
   unknown absent from the problem is not read, so leaving them is sound and
   loses only their help.

   [~cnf_image] (default off): the refusal "a clause with two positive atoms
   of unknowns that may not be renamed" is decided on clause-free images of
   the clausal form, read by the walker that builds it
   ([BoolTerm.cnf_pure_fvs_of] for the unknowns of the pure parts,
   [BoolTerm.cnf_has_disjunctive_head ~keep] restricted to the atoms of
   unknowns that may not be renamed), and the clausal form is built only when
   that refusal does not hold.  The same answer in every case: on a formula
   with no [let] level each image is exactly what the clausal form gives
   that question; on one with a [let] level, or on a problem already in
   clausal form, the clausal form is built as before.  Why: a disjunction of
   [k] conjunctions with an unknown in each has at least [2^k] clauses, and
   building them to read this refusal took 136-251 s on a liveness dual of a
   TLA+ specification.  When the refusal does not hold, the 2-CNF is set up
   on images too, under the same switch: the unknowns of the pure parts, the
   Horn test ([BoolTerm.cnf_has_disjunctive_head]) and which labelled
   literals share a clause ([BoolTerm.cnf_member_pairs_of]), the stable
   clauses read as the clauses they are; an image that declines (a [let]
   level) or a problem already clausal takes the clausal form.  The pairs
   are a set, read in no particular order, and the 2-CNF's closure under
   unit propagation does not depend on that order, so [S] is the same as on
   the clausal form; only which literal a conflict message names may differ.
   Why: the clausal form of a dual's formulas grew to 2.9-3.7 GB without
   finishing (generated termination problems, an SSL client model), while
   the pairs are at most quadratic in the number of unknowns.

   Each step runs under a phase of its own (nnf, walk, image, pairs-image,
   cnf, pairs, rename-nnf). *)
let complement_to_horn ?(bpvs = Set.Poly.empty) ?(cnf_image = false) pcsp =
  let senv = senv_of pcsp in
  let kind_map = kind_map_of pcsp in
  (* only an ordinary Boolean-valued unknown may be renamed; an unknown of
     any other kind or sort stays as it is, its atoms fixed in polarity *)
  let renamable p =
    (match Map.Poly.find kind_map p with Some Kind.Ord -> true | _ -> false)
    && BoolTerm.is_bool_sort (Sort.ret_of (Map.Poly.find_exn senv p))
  in
  if Map.Poly.is_empty senv then Error "no unknowns"
  else if not (List.exists (Map.Poly.keys senv) ~f:renamable) then
    Error "no ordinary Boolean-valued unknown"
  else
    let nnf = Common.PhaseTime.with_phase "nnf" @@ fun () -> to_nnf pcsp in
    (* the linear walk first: most problems are Horn and stop here without
       their clausal form *)
    let disjunctive =
      Common.PhaseTime.with_phase "walk" @@ fun () ->
      (* the stable clauses are clauses of the problem too (the query
         clauses of a fixpoint problem's primal are kept there), but neither
         form below holds them *)
      Set.exists (params_of pcsp).Params.stable_clauses
        ~f:(fun (_, ps, _, _) -> Set.length ps >= 2)
      ||
      match nnf with
      | Raw (phis, _) ->
          Set.exists phis ~f:(fun (uni_senv, phi) ->
              match ExtTerm.cnf_has_disjunctive_head senv uni_senv phi with
              | Some b -> b
              | None -> true)
      | Cnf (cls, _) -> Set.exists cls ~f:(fun (_, ps, _, _) -> Set.length ps >= 2)
    in
    if not disjunctive then Error "Horn (linear walk)"
    else
      let unrenamable_message in_pure =
        sprintf
          "a clause with two positive atoms of unknowns that may not be \
           renamed (not ordinary Boolean-valued, or in a pure part: %s, or \
           given: %s)"
          (String.concat ~sep:","
             (List.map ~f:Ident.name_of_tvar (Set.to_list in_pure)))
          (String.concat ~sep:","
             (List.map ~f:Ident.name_of_tvar (Set.to_list bpvs)))
      in
      (* [Some why]: the refusal below, read on the images (see the head
         comment); [None]: not decided there *)
      let image_refusal =
        if not cnf_image then None
        else
          match nnf with
          | Cnf _ -> None
          | Raw (phis, _) -> (
              Common.PhaseTime.with_phase "image" @@ fun () ->
              let phis = Set.to_list phis in
              match
                Option.all
                  (List.map phis ~f:(fun (uni_senv, phi) ->
                       BoolTerm.cnf_pure_fvs_of senv uni_senv phi))
              with
              | None -> None
              | Some fvss ->
                  let in_pure =
                    Set.filter (Set.Poly.union_list fvss) ~f:(Map.Poly.mem senv)
                  in
                  let fixed a =
                    let p = Term.pvar_of_atom a in
                    not
                      (renamable p
                      && (not (Set.mem bpvs p))
                      && not (Set.mem in_pure p))
                  in
                  let answers =
                    List.map phis ~f:(fun (uni_senv, phi) ->
                        BoolTerm.cnf_has_disjunctive_head ~keep:fixed senv
                          uni_senv phi)
                  in
                  if List.exists answers ~f:(Option.equal Bool.equal (Some true))
                  then Some (unrenamable_message in_pure)
                  else None)
      in
      match image_refusal with
      | Some why ->
          (* counted: the refusal decided on the images, no clausal form built *)
          Common.PhaseTime.event "cnf-image/complement-to-horn-refused";
          Error why
      | None ->
      let stable = Set.to_list (params_of pcsp).Params.stable_clauses in
      let flippable_given in_pure p =
        renamable p && (not (Set.mem bpvs p)) && not (Set.mem in_pure p)
      in
      (* the label of a clause member: a literal [(p, b)] reads "p is in S"
         when [b] and "p is not in S" otherwise, and an atom of [p] with
         polarity [pos] is NOT positive after the renaming exactly when the
         literal [(p, pos)] holds; [`Fixed]: positive whatever [S] is; an
         atom that can never be positive has no label *)
      let label flippable ~pos a =
        let p = Term.pvar_of_atom a in
        if pos then Some (if flippable p then `Lit (p, true) else `Fixed)
        else if flippable p then Some (`Lit (p, false))
        else None
      in
      let ordered l1 l2 =
        if Stdlib.compare l1 l2 <= 0 then (l1, l2) else (l2, l1)
      in
      (* the label pairs of distinct members of one clause, over [cls] *)
      let clause_pairs flippable cls =
        List.fold cls ~init:Set.Poly.empty ~f:(fun acc (_, ps, ns, _) ->
            let lits =
              List.filter_map (Set.to_list ps) ~f:(label flippable ~pos:true)
              @ List.filter_map (Set.to_list ns)
                  ~f:(label flippable ~pos:false)
            in
            let rec go acc = function
              | [] -> acc
              | x :: rest ->
                  go
                    (List.fold rest ~init:acc ~f:(fun acc y ->
                         Set.add acc (ordered x y)))
                    rest
            in
            go acc lits)
      in
      (* the three things the 2-CNF below is read from: the unknowns in a
         pure part, whether every clause is Horn, and (when not) the label
         pairs; on the clausal form (the stable clauses included) *)
      let on_clauses () =
        let cls =
          Common.PhaseTime.with_phase "cnf" @@ fun () ->
          Set.to_list (clauses_of (to_cnf nnf))
        in
        Common.PhaseTime.with_phase "pairs" @@ fun () ->
        let in_pure =
          List.fold cls ~init:Set.Poly.empty ~f:(fun acc (_, _, _, phi) ->
              Set.union acc
                (Set.filter (Term.fvs_of phi) ~f:(Map.Poly.mem senv)))
        in
        let horn =
          not (List.exists cls ~f:(fun (_, ps, _, _) -> Set.length ps >= 2))
        in
        ( in_pure,
          horn,
          if horn then Set.Poly.empty
          else clause_pairs (flippable_given in_pure) cls )
      in
      (* the same three on the clause-free images of the formulas' clausal
         form (see the head comment), the stable clauses read as clauses;
         [None] when an image declines (a [let] level) *)
      let on_images () =
        match nnf with
        | Raw (phis, _) when cnf_image -> (
            Common.PhaseTime.with_phase "pairs-image" @@ fun () ->
            let phis = Set.to_list phis in
            match
              Option.all
                (List.map phis ~f:(fun (uni_senv, phi) ->
                     BoolTerm.cnf_pure_fvs_of senv uni_senv phi))
            with
            | None -> None
            | Some fvss -> (
                let in_pure =
                  Set.filter
                    (Set.Poly.union_list
                       (List.map stable ~f:(fun (_, _, _, phi) -> Term.fvs_of phi)
                       @ fvss))
                    ~f:(Map.Poly.mem senv)
                in
                let flippable = flippable_given in_pure in
                match
                  Option.all
                    (List.map phis ~f:(fun (uni_senv, phi) ->
                         BoolTerm.cnf_has_disjunctive_head senv uni_senv phi))
                with
                | None -> None
                | Some heads -> (
                    let horn =
                      (not (List.exists heads ~f:Fn.id))
                      && not
                           (List.exists stable ~f:(fun (_, ps, _, _) ->
                                Set.length ps >= 2))
                    in
                    if horn then Some (in_pure, true, Set.Poly.empty)
                    else
                      match
                        Option.all
                          (List.map phis ~f:(fun (uni_senv, phi) ->
                               BoolTerm.cnf_member_pairs_of
                                 ~classify:(label flippable) senv uni_senv phi))
                      with
                      | None -> None
                      | Some pairss ->
                          Some
                            ( in_pure,
                              false,
                              Set.Poly.union_list
                                (clause_pairs flippable stable :: pairss) ))))
        | _ -> None
      in
      let in_pure, horn, pairs =
        match on_images () with
        | None -> on_clauses ()
        | Some ((in_pure, horn, pairs) as r) ->
            (* counted: the 2-CNF read on the images, no clausal form built *)
            Common.PhaseTime.event "complement-to-horn/pairs-image";
            (* COAR_EXACT_CROSSCHECK set: the clausal form is built too and
               a difference reported on stderr *)
            if PropLogic.Formula.crosscheck then (
              PropLogic.Formula.crosscheck_tick ();
              let in_pure', horn', pairs' = on_clauses () in
              if
                Set.equal in_pure in_pure' && Bool.equal horn horn'
                && Set.equal pairs pairs'
              then
                Stdlib.Printf.eprintf
                  "exact-crosscheck: complement-to-horn pairs same (%d pairs, \
                   horn %b)\n%!"
                  (Set.length pairs) horn
              else
                Stdlib.Printf.eprintf
                  "exact-crosscheck: complement-to-horn pairs DIFFERS \
                   (in_pure %b, horn %b/%b, pairs %d/%d)\n%!"
                  (Set.equal in_pure in_pure')
                  horn horn' (Set.length pairs) (Set.length pairs'));
            r
      in
      let flippable = flippable_given in_pure in
      if horn then Error "Horn (clausal form)"
      else
        Common.PhaseTime.with_phase "pairs" @@ fun () ->
        let exception Unrenamable of string in
        let two = Hashtbl.Poly.create () and units = ref [] in
        let add_clause (l1 : Ident.tvar * bool) (l2 : Ident.tvar * bool) =
          let neg (p, b) = (p, not b) in
          Hashtbl.add_multi two ~key:(neg l1) ~data:l2;
          Hashtbl.add_multi two ~key:(neg l2) ~data:l1
        in
        (try
           (* the 2-SAT problem's models do not depend on the order the
              pairs are read in, so neither does [S] below; only which
              literal a conflict message names can *)
           Set.iter pairs ~f:(function
             | `Fixed, `Fixed ->
                 raise (Unrenamable (unrenamable_message in_pure))
             | `Fixed, `Lit l | `Lit l, `Fixed -> units := l :: !units
             | `Lit l1, `Lit l2 -> add_clause l1 l2);
           let assign = Hashtbl.Poly.create () in
           (* sets [l] and what it implies; on a conflict undoes what it set
              and returns [false] *)
           let propagate l =
             let trail = ref [] in
             let rec go = function
               | [] -> true
               | ((p, b) as l) :: rest -> (
                   match Hashtbl.Poly.find assign p with
                   | Some b' -> Bool.equal b b' && go rest
                   | None ->
                       Hashtbl.Poly.set assign ~key:p ~data:b;
                       trail := p :: !trail;
                       go (Hashtbl.Poly.find_multi two l @ rest))
             in
             if go [ l ] then true
             else (
               List.iter !trail ~f:(Hashtbl.Poly.remove assign);
               false)
           in
           List.iter (List.rev !units) ~f:(fun l ->
               if not (propagate l) then
                 raise
                   (Unrenamable
                      (sprintf "the forced literals conflict at %s"
                         (Ident.name_of_tvar (fst l)))));
           let vars =
             List.sort ~compare:Ident.tvar_compare
             @@ List.filter (Map.Poly.keys senv) ~f:flippable
           in
           List.iter vars ~f:(fun p ->
               if not (Hashtbl.Poly.mem assign p) then
                 if not (propagate (p, true)) then
                   if not (propagate (p, false)) then
                     raise
                       (Unrenamable
                          (sprintf "no renaming: %s conflicts both ways"
                             (Ident.name_of_tvar p))));
           let s =
             List.filter vars ~f:(fun p ->
                 Option.value ~default:false (Hashtbl.Poly.find assign p))
           in
           if List.is_empty s then Error "empty renaming"
           else
             let renamed =
               List.map s ~f:(fun p ->
                   ( p,
                     Ident.mk_fresh_tvar
                       ~prefix:(Some ("Compl_" ^ Ident.name_of_tvar p ^ "_"))
                       () ))
             in
             let defs =
               Map.Poly.of_alist_exn
               @@ List.map renamed ~f:(fun (p, p') ->
                   let sort = Map.Poly.find_exn senv p in
                   let xs =
                     List.map (Sort.args_of sort) ~f:(fun s ->
                         (Ident.mk_fresh_tvar (), s))
                   in
                   ( p,
                     Term.mk_lambda xs
                       (BoolTerm.neg_of
                          (ExtTerm.mk_var_app p'
                             (List.map xs ~f:(fst >> ExtTerm.mk_var)))) ))
             in
             (* The renaming is made on the negation normal forms when the
                problem is given as formulas, by [flip_nnf_atoms]: each atom
                of a member of [S] changes polarity and name, so the
                formulas stay in negation normal form and the problem keeps
                its size (the clausal form of a disjunction of [k]
                conjunctions has [2^k] clauses: 4 formulas against 8197
                clauses on the dual of an LTL product with frozen location
                facts, whose preprocessing then ran out of memory).  The
                result is accepted only when the output check below holds on
                it, read by the clause-free images of its clausal form
                ([BoolTerm.cnf_pure_fvs_of], [BoolTerm.cnf_has_disjunctive_head]);
                when an image declines (a [let] level) or the check fails,
                or the problem is already clausal, the renaming is made on
                the clausal form the 2-CNF was solved on, as before, and
                checked there.  Not by substituting [p := fun x. not p'(x)]
                into the formulas: a negative occurrence would become
                [not (not p'(t))], outside negation normal form, which a
                clausal-form reader takes for a pure literal, so the renamed
                unknown would sit in a pure part.  On a clause each atom of a
                member of [S] changes side and name and the pure part is
                untouched, so a pure part mentions an unknown afterwards only
                if it did before.  The stable clauses are renamed in place
                and stay stable. *)
             let ren = Map.Poly.of_alist_exn renamed in
             let flip = flip_atoms ren in
             let params0 = params_of pcsp in
             let stable' =
               Set.Poly.map params0.Params.stable_clauses ~f:flip
             in
             let in_s_key p = Map.Poly.mem ren p in
             let senv' =
               List.fold renamed
                 ~init:(Map.Poly.filter_keys params0.Params.senv
                          ~f:(Fn.non in_s_key))
                 ~f:(fun m (p, p') ->
                   Map.Poly.set m ~key:p' ~data:(Map.Poly.find_exn senv p))
             in
             let params' =
               {
                 params0 with
                 Params.senv = senv';
                 stable_clauses = stable';
                 kind_map =
                   List.fold renamed
                     ~init:
                       (Map.Poly.filter_keys params0.Params.kind_map
                          ~f:(Fn.non in_s_key))
                     ~f:(fun m (_, p') -> Map.Poly.set m ~key:p' ~data:Kind.Ord);
                 sol_for_resolved =
                   Map.force_merge params0.Params.sol_for_resolved
                     (Map.Poly.map defs ~f:Lazy.from_val);
                 complements =
                   Map.force_merge params0.Params.complements
                     (Map.Poly.of_alist_exn
                        (List.map renamed ~f:(fun (p, p') ->
                             (p, (p', Map.Poly.find_exn defs p)))));
               }
             in
             (* the output check of the renaming's two guarantees, so that a
                violation is a refusal and never a wrong problem: every clause
                has at most one positive atom, and no pure part mentions an
                unknown of the new signature *)
             let bad_clause cls =
               Set.find cls ~f:(fun (_, ps, _, phi) ->
                   Set.length ps >= 2
                   || Set.exists (Term.fvs_of phi) ~f:(Map.Poly.mem senv'))
             in
             let on_nnf =
               match nnf with
               | Cnf _ -> None
               | Raw (phis, _) -> (
                   Common.PhaseTime.with_phase "rename-nnf" @@ fun () ->
                   match
                     Set.Poly.map phis ~f:(fun (uni_senv, phi) ->
                         (uni_senv, flip_nnf_atoms senv ren phi))
                   with
                   | exception Invalid_argument _ -> None
                   | phis' ->
                       let horn (uni_senv, phi) =
                         match
                           ( BoolTerm.cnf_pure_fvs_of senv' uni_senv phi,
                             BoolTerm.cnf_has_disjunctive_head senv' uni_senv
                               phi )
                         with
                         | Some fvs, Some false ->
                             not (Set.exists fvs ~f:(Map.Poly.mem senv'))
                         | _ -> false
                       in
                       if
                         Set.for_all phis' ~f:horn
                         && Option.is_none (bad_clause stable')
                       then Some phis'
                       else None)
             in
             match on_nnf with
             | Some phis' ->
                 (* counted: renamed on the formulas, no clausal form kept *)
                 Common.PhaseTime.event "complement-to-horn/renamed-nnf";
                 Ok (of_formulas phis' ~params:params', s)
             | None -> (
                 Common.PhaseTime.event "complement-to-horn/renamed-clausal";
                 let cnf' =
                   Set.Poly.map
                     (clauses_of ~full_clauses:false (to_cnf nnf))
                     ~f:flip
                 in
                 match bad_clause (Set.union cnf' stable') with
                 | Some (_, ps, _, _) ->
                     Error
                       (if Set.length ps >= 2 then
                          "output check: a renamed clause has two positive \
                           atoms"
                        else
                          "output check: a renamed clause mentions an unknown \
                           in its pure part")
                 | None -> Ok (of_clauses cnf' ~params:params', s))
         with Unrenamable why -> Error why)

(* Replace each functional unknown [P(x, r)] whose result the clauses read
   only through finitely many cells by one ordinary "choice" unknown per cell:

     P(x, r)  :=  C_0(x) /\ r = v_0  \/  ...  \/  C_n(x) /\ r = v_n
     together with the totality constraint  forall x. C_0(x) \/ ... \/ C_n(x)

   where [v_k] is a representative of cell [k].  [P] qualifies when it occurs
   in no head and in no pure part, and in every clause each application
   [P(t, r)] has a variable [r] (integer) that occurs nowhere else in the
   clause except in atoms [r op k] / [k op r] of the pure part, with [op] one
   of = <> < <= > >= and [k] an integer literal.  The literals [k] of all its
   clauses cut the integers into points and open intervals; two pieces on
   which every such atom has the same truth value are one cell.

   Equisatisfiable (argued).  Within a cell every clause is constant in [r]
   (its only occurrences are atoms constant there), so a clause instance at
   [r] in cell [k] holds iff it holds at [v_k].  Given a solution [f] of the
   original ([P] total and single-valued, read as [r = f(x)]), put
   [C_k(x) := f(x) in cell k]: totality holds, and a decoded clause with
   [C_k(x)] and [r = v_k] holds since the original one holds at [r = f(x)],
   which lies in the same cell.  Conversely, given a decoded solution, the
   recorded definition [r = v_k] for the first [k] with [C_k(x)] (and [v_n]
   when none) is total and single-valued, and each original clause instance
   at [r = f(x)] is a decoded instance at [v_k], which holds.  So [sat] and
   [unsat] both transfer; the recorded definition is what the final answer
   gives [P].

   Why it exists: the choice is then made per counterexample by the
   labelling, as for any disjunctive head, instead of by guessing the whole
   function as a guarded template whose guards and branches must fit the
   other unknowns' candidates at once.  On the relational termination inputs
   whose angelic copy chooses "step or stop" by such an unknown, the template
   never settled while the invariant and the ranking had to fit it.
   [max_cells] bounds the number of cells; a [P] with more keeps its
   template. *)
let decode_finite_fn_choices ?(max_cells = 4) pcsp =
  let fns = fnpvs_of pcsp in
  if Set.is_empty fns then pcsp
  else
    let exi_senv = senv_of pcsp in
    let cls = clauses_of (to_cnf (to_nnf pcsp)) in
    (* [p] -> the atoms [r op k] its clauses read, as (psym, k, r on the left) *)
    let reads = Hashtbl.Poly.create () in
    let refused = Hash_set.Poly.create () in
    let refuse p why =
      if not (Hash_set.mem refused p) then (
        Hash_set.add refused p;
        Common.PhaseTime.event ("fn-choice-decode/refused-" ^ why))
    in
    Set.iter cls ~f:(fun cl ->
        let _, ps, ns, phi = Clause.to_old_clause exi_senv cl in
        let pvar_of a =
          match a with
          | LogicOld.Atom.App (LogicOld.Predicate.Var (pv, _), args, _) ->
              Some (Ident.pvar_to_tvar pv, args)
          | _ -> None
        in
        Set.iter ps ~f:(fun a ->
            match pvar_of a with
            | Some (p, _) when Set.mem fns p -> refuse p "head"
            | _ -> ());
        Set.iter (LogicOld.Formula.pvs_of phi) ~f:(fun pv ->
            let p = Ident.pvar_to_tvar pv in
            if Set.mem fns p then refuse p "pure");
        let apps = Set.to_list ns in
        List.iteri apps ~f:(fun i a ->
            match pvar_of a with
            | Some (p, args) when Set.mem fns p && not (Hash_set.mem refused p)
              -> (
                match List.last args with
                | Some (LogicOld.Term.Var (r, s, _))
                  when Stdlib.(s = LogicOld.T_int.SInt) ->
                    let others =
                      List.filteri apps ~f:(fun j _ -> j <> i)
                      @ Set.to_list ps
                    in
                    let elsewhere =
                      List.exists (List.drop_last_exn args) ~f:(fun t ->
                          Set.mem (LogicOld.Term.tvs_of t) r)
                      || List.exists others ~f:(fun b ->
                          Set.mem (LogicOld.Atom.tvs_of b) r)
                    in
                    if elsewhere then refuse p "result-elsewhere"
                    else
                      let pos, neg = LogicOld.Formula.atoms_of phi in
                      Set.iter (Set.union pos neg) ~f:(fun atm ->
                          if Set.mem (LogicOld.Atom.tvs_of atm) r then
                            let ok =
                              match atm with
                              | LogicOld.Atom.App
                                  (LogicOld.Predicate.Psym sym, [ t1; t2 ], _)
                                when match sym with
                                     | LogicOld.T_bool.Eq | LogicOld.T_bool.Neq
                                     | LogicOld.T_int.Lt | LogicOld.T_int.Leq
                                     | LogicOld.T_int.Gt | LogicOld.T_int.Geq ->
                                         true
                                     | _ -> false -> (
                                  let is_r = function
                                    | LogicOld.Term.Var (x, _, _) ->
                                        Ident.tvar_equal x r
                                    | _ -> false
                                  in
                                  match (t1, t2) with
                                  | _ when is_r t1 && LogicOld.T_int.is_int t2 ->
                                      Some (sym, LogicOld.T_int.let_int t2, true)
                                  | _ when is_r t2 && LogicOld.T_int.is_int t1 ->
                                      Some (sym, LogicOld.T_int.let_int t1, false)
                                  | _ -> None)
                              | _ -> None
                            in
                            match ok with
                            | None -> refuse p "read-shape"
                            | Some rd ->
                                Hashtbl.Poly.update reads p ~f:(function
                                  | None -> [ rd ]
                                  | Some l -> rd :: l))
                | _ -> refuse p "result-not-int-var")
            | _ -> ()));
    (* the truth value at [v] of a read [r op k] ([left]: [r] on the left) *)
    let holds v (sym, k, left) =
      let a, b = if left then (v, k) else (k, v) in
      match sym with
      | LogicOld.T_bool.Eq -> Z.equal a b
      | LogicOld.T_bool.Neq -> not (Z.equal a b)
      | LogicOld.T_int.Lt -> Z.lt a b
      | LogicOld.T_int.Leq -> Z.leq a b
      | LogicOld.T_int.Gt -> Z.gt a b
      | LogicOld.T_int.Geq -> Z.geq a b
      | _ -> assert false
    in
    (* the representatives of the cells: one per point [k] and one per
       non-empty open interval between and beyond them, merged by truth
       vector *)
    let cells_of rds =
      let ks =
        List.dedup_and_sort ~compare:Z.compare
          (List.map rds ~f:(fun (_, k, _) -> k))
      in
      let pieces =
        match ks with
        | [] -> [ Z.zero ]
        | k0 :: _ ->
            let rec go = function
              | [] -> []
              | [ k ] -> [ k; Z.succ k ]
              | k :: (k' :: _ as rest) ->
                  if Z.(gt (k' - k) one) then k :: Z.succ k :: go rest
                  else k :: go rest
            in
            Z.pred k0 :: go ks
      in
      List.fold pieces ~init:[] ~f:(fun acc v ->
          let vec = List.map rds ~f:(holds v) in
          if List.exists acc ~f:(fun (vec', _) -> List.equal Bool.equal vec vec')
          then acc
          else acc @ [ (vec, v) ])
      |> List.map ~f:snd
    in
    let decoded =
      Set.to_list fns
      |> List.filter_map ~f:(fun p ->
          if Hash_set.mem refused p then None
          else
            let sorts = Sort.args_of (Map.Poly.find_exn exi_senv p) in
            match List.last sorts with
            | Some s when Stdlib.(s = IntTerm.SInt) ->
                let vs =
                  cells_of (Option.value ~default:[] (Hashtbl.find reads p))
                in
                if List.length vs > max_cells then (
                  refuse p "too-many-cells";
                  None)
                else Some (p, sorts, vs)
            | _ ->
                refuse p "result-not-int";
                None)
    in
    if List.is_empty decoded then pcsp
    else
      let defs, sols, new_senv, totals =
        List.fold decoded
          ~init:(Map.Poly.empty, Map.Poly.empty, Map.Poly.empty, [])
          ~f:(fun (defs, sols, senv, totals) (p, sorts, vs) ->
            Common.PhaseTime.event "fn-choice-decode/decoded";
            let xs = List.map sorts ~f:(fun s -> (Ident.mk_fresh_tvar (), s)) in
            let args, (r, _) = List.rest_last xs in
            let base =
              let n = Ident.name_of_tvar p in
              (* not "FN_"-prefixed: a choice unknown is ordinary *)
              "Choice_"
              ^ (if String.is_prefix n ~prefix:"FN_" then String.drop_prefix n 3
                 else n)
            in
            let cs =
              List.mapi vs ~f:(fun k _ ->
                  Ident.mk_fresh_tvar_avoiding
                    ~prefix:(sprintf "%s_cell%d_" base k)
                    ~taken:(fun v ->
                      Map.Poly.mem exi_senv v || Map.Poly.mem senv v)
                    ())
            in
            let app c = ExtTerm.mk_var_app c (List.map args ~f:(fst >> ExtTerm.mk_var)) in
            let is v =
              BoolTerm.eq_of IntTerm.SInt (Term.mk_var r) (IntTerm.mk_int v)
            in
            let def =
              Term.mk_lambda xs
                (BoolTerm.or_of
                   (List.map2_exn cs vs ~f:(fun c v -> BoolTerm.and_of [ app c; is v ])))
            in
            let n = List.length vs in
            let sol =
              Term.mk_lambda xs
                (BoolTerm.or_of
                   (List.mapi (List.zip_exn cs vs) ~f:(fun k (c, v) ->
                        let earlier =
                          List.map (List.take cs k) ~f:(app >> BoolTerm.neg_of)
                        in
                        BoolTerm.and_of
                          (earlier @ (if k < n - 1 then [ app c ] else []) @ [ is v ]))))
            in
            let total =
              (Map.Poly.of_alist_exn args, BoolTerm.or_of (List.map cs ~f:app))
            in
            let senv =
              List.fold cs ~init:senv ~f:(fun senv c ->
                  Map.Poly.set senv ~key:c
                    ~data:(Sort.mk_fun (List.map args ~f:snd @ [ BoolTerm.SBool ])))
            in
            ( Map.Poly.set defs ~key:p ~data:def,
              Map.Poly.set sols ~key:p ~data:sol,
              senv,
              total :: totals ))
      in
      let pcsp' = subst ~elim:true defs pcsp in
      let pcsp' = add_formulas (Set.Poly.of_list totals) pcsp' in
      let params = params_of pcsp' in
      update_params pcsp'
        {
          params with
          Params.senv = Map.force_merge params.Params.senv new_senv;
          kind_map =
            Kind.add_kinds (Map.Poly.key_set new_senv) Kind.Ord params.Params.kind_map;
          sol_for_eliminated = Map.force_merge params.Params.sol_for_eliminated sols;
        }

(* The [Prop] position of an admissible or integrable unknown, relativised to
   the non-negative reals.

   Both kinds carry one answer value, their last argument, whose domain in the
   source semantics is the extended non-negative reals [0, oo]; the solver gives
   that position the sort [Real], or a tuple of [Real]s (a value and a score
   under conditioning).  A clause is one demand per instance of its variables,
   so read over [Real] it also demands the instances in which such an argument
   is negative -- instances the source semantics does not have.  A clause
   forcing [P(-1)] and a goal forbidding it is then refuted, although under the
   source semantics neither clause has an instance and [P = {0}] solves it.

   The relativisation conjoins [0 <= t] to the premise of the clause for every
   real component [t] of the last argument of every application of such an
   unknown in it, body or head, which removes exactly the negative instances
   and adds none:
   - the solution space is untouched; on a body application the premise is
     redundant for every template candidate, which is already false at a
     negative value (both templates assert [0 <= v], and the conditioned
     admissible one bounds the score below by a non-negative expression), and
     on a head application it is what removes the demand;
   - the clauses only get weaker, so no solution of the original is lost;
   - a refutation of the relativised problem needs no assumption that the
     clause's constraint keeps answer values non-negative, since every instance
     it uses has non-negative answer values on both sides by construction.

   Precondition: a variable met at a [Prop] position is not also used as an
   ordinary real, or that use is restricted too.  Only the kinded positions are
   known here; an answer value carried by an ordinary unknown is not guarded.

   Coverage: on a clause-form problem, every application.  On a formula-form
   problem, the applications outside every binder of the formula's matrix whose
   answer argument mentions only the formula's universal variables; one under a
   binder is left as it is, since its instance is not the formula's.

   Applied once, at the solver's entry.  A problem without such an unknown is
   returned as it is. *)
let prop_sorts_of pcsp =
  let kind_map = kind_map_of pcsp in
  Map.Poly.filter_mapi (senv_of pcsp) ~f:(fun ~key ~data:sort ->
      match Map.Poly.find kind_map key with
      | Some (Kind.Adm _ | Kind.Integ) -> (
          match List.last (Sort.args_of sort) with
          | Some s -> Some s
          | None -> None)
      | _ -> None)

(* The real components of an answer value [t] of sort [sort]: [t] itself, or
   its projections when the sort is a tuple of reals; nothing for any other
   sort, which neither template accepts. *)
let prop_components sort t =
  match sort with
  | ExtTerm.SReal -> [ t ]
  | ExtTerm.STuple sorts when List.for_all sorts ~f:ExtTerm.is_real_sort ->
      List.mapi sorts ~f:(fun i _ -> ExtTerm.tuple_sel_of sorts t i)
  | _ -> []

(* The real components of the answer argument of [atm] when it applies an
   unknown of [prop_sorts], and nothing otherwise. *)
let prop_components_of_app prop_sorts atm =
  match Term.let_apps atm with
  | Var (x, _), (_ :: _ as args) -> (
      match Map.Poly.find prop_sorts x with
      | Some sort -> prop_components sort (List.last_exn args)
      | None -> [])
  | _ -> []

(* The applications of an unknown of [prop_sorts] in [t] that lie outside
   every binder. *)
let rec kinded_apps_outside_binders prop_sorts acc t =
  match t with
  | App _ -> (
      let h, args = Term.let_apps t in
      match h with
      | Var (x, _) when Map.Poly.mem prop_sorts x -> t :: acc
      | _ ->
          List.fold args
            ~init:(kinded_apps_outside_binders prop_sorts acc h)
            ~f:(kinded_apps_outside_binders prop_sorts))
  | TyApp (t', _, _) -> kinded_apps_outside_binders prop_sorts acc t'
  | Var _ | Con _ | Bin _ | Let _ | TyLam _ -> acc

(* The admissible unknowns whose answer domain is the unit interval [[0, 1]]
   (the probability and the liberal-probability instances): their answer
   positions are relativised to [[0, 1]] rather than to the non-negative
   reals, for the same reason -- the source semantics has no instance with an
   answer value above 1 there, so a clause read over [Real] would also demand
   instances it does not have. *)
let unit_prop_pvs_of pcsp =
  Map.Poly.key_set
  @@ Map.Poly.filter (kind_map_of pcsp) ~f:(function
    | Kind.Adm (Kind.Adm_probability | Kind.Adm_liberal) -> true
    | _ -> false)

(* [t < 0] for each distinct component, and also [1 < t] for a component of
   an application of an unknown in [unit_pvs], the disjuncts that make the
   clause's premise require every component to lie in its domain. *)
let negative_prop_disjuncts ?(keep = fun _ -> true) ?(unit_pvs = Set.Poly.empty)
    prop_sorts apps =
  let is_unit atm =
    match Term.let_apps atm with
    | Var (x, _), _ -> Set.mem unit_pvs x
    | _ -> false
  in
  let comps =
    List.filter ~f:keep @@ List.concat_map apps ~f:(prop_components_of_app prop_sorts)
    |> List.dedup_and_sort ~compare:Stdlib.compare
  in
  let unit_comps =
    List.filter ~f:keep
    @@ List.concat_map (List.filter apps ~f:is_unit)
         ~f:(prop_components_of_app prop_sorts)
    |> List.dedup_and_sort ~compare:Stdlib.compare
  in
  List.map comps ~f:(fun t -> ExtTerm.mk_apps (ExtTerm.mk_rlt ()) [ t; ExtTerm.rzero () ])
  @ List.map unit_comps ~f:(fun t ->
      ExtTerm.mk_apps (ExtTerm.mk_rlt ()) [ ExtTerm.rone (); t ])

let relativise_prop_clause ?unit_pvs prop_sorts
    ((uni_senv, ps, ns, phi) as cl : Clause.t) =
  let apps = Set.to_list ps @ Set.to_list ns in
  match negative_prop_disjuncts ?unit_pvs prop_sorts apps with
  | [] -> cl
  | negs -> Clause.canon (uni_senv, ps, ns, BoolTerm.or_of (phi :: negs))

let relativise_prop_positions pcsp =
  let prop_sorts = prop_sorts_of pcsp in
  if Map.Poly.is_empty prop_sorts then pcsp
  else
    let unit_pvs = unit_prop_pvs_of pcsp in
    let clauses =
      ClauseSet.canon
      <<< Set.Poly.map ~f:(relativise_prop_clause ~unit_pvs prop_sorts)
    in
    let params = params_of pcsp in
    let params =
      { params with Params.stable_clauses = clauses params.Params.stable_clauses }
    in
    match pcsp with
    | Cnf (cls, _) -> Cnf (clauses cls, params)
    | Raw (phis, _) ->
        Raw
          ( Set.Poly.map phis ~f:(fun (uni_senv, phi) ->
                let apps = kinded_apps_outside_binders prop_sorts [] phi in
                let keep t =
                  Set.is_subset (Term.fvs_of t) ~of_:(Map.key_set uni_senv)
                in
                match negative_prop_disjuncts ~keep ~unit_pvs prop_sorts apps with
                | [] -> (uni_senv, phi)
                | negs -> (uni_senv, BoolTerm.or_of (negs @ [ phi ]))),
            params )

(* Sort separation at the kinded positions: the variables that occur, in one
   constraint, both in the answer argument of an admissible or integrable
   application and in a non-answer argument of one (an integrable unknown's
   sample, or an ordinary argument).  The relativisation above restricts a
   variable met at an answer position to the non-negative reals, which is
   the source semantics only when that variable is an answer value
   everywhere it occurs; a variable returned here is also used as an
   ordinary real, whose use the premise restricts too.  Positions of ordinary
   unknowns are not inspected, since nothing records which of them carry
   answer values. *)
let prop_position_violations pcsp =
  let prop_sorts = prop_sorts_of pcsp in
  if Map.Poly.is_empty prop_sorts then Set.Poly.empty
  else
    Set.concat_map (formulas_of pcsp) ~f:(fun (_, phi) ->
        let apps = kinded_apps_outside_binders prop_sorts [] phi in
        let answer, other =
          List.fold apps ~init:(Set.Poly.empty, Set.Poly.empty)
            ~f:(fun (answer, other) atm ->
              match List.rev (snd (Term.let_apps atm)) with
              | last :: rest ->
                  ( Set.union answer (Term.fvs_of last),
                    Set.union other (Set.Poly.union_list (List.map rest ~f:Term.fvs_of)) )
              | [] -> (answer, other))
        in
        Set.inter answer other)

(* The substitution [cochc_to_chc] applies: every [Ord] predicate [P] of the
   problem is replaced by its complement [\x. not P(x)], which turns the
   co-CHC form of a problem into a CHC over the complements.  Exposed so that a caller building the CHC formula by formula
   can apply the same substitution to each part of a formula before joining
   them. *)
let cochc_subst_of pcsp =
  Map.Poly.filter_mapi (senv_of pcsp) ~f:(fun ~key ~data ->
        if Kind.is_ord @@ kind_of pcsp key then (
          let sargs, sret = Sort.args_ret_of data in
          let params = sort_env_list_of_sorts sargs in
          let args = List.map params ~f:(fst >> ExtTerm.mk_var) in
          assert (BoolTerm.is_bool_sort sret);
          Some
            (ExtTerm.mk_lambda params @@ BoolTerm.neg_of
            @@ ExtTerm.mk_var_app key args))
        else None)

let cochc_to_chc pcsp =
  let sub = cochc_subst_of pcsp in
  subst ~elim:false (*ToDo*) sub pcsp

let mmap ~f pcsp =
  map pcsp ~f:(fun (uni_senv, phi) ->
      ( uni_senv,
        ExtTerm.nnf_of phi
        |> ExtTerm.cnf_of (senv_of pcsp) uni_senv
        |> Set.Poly.map ~f:(fun (ps, ns, phi) ->
            (uni_senv, Set.Poly.map ps ~f, Set.Poly.map ns ~f, phi))
        |> ClauseSet.to_formula ))

(* [map_atoms_in_place ~heads ~f pcsp]: every application of an unknown in
   [heads] in every formula of [pcsp] replaced by [f] of it, the rest of each
   formula kept as it is, with no clausal form built.
   Assumes: [f] returns its argument or a closed Boolean term ([false] here),
   and returns [false] only for an atom that is false under every
   interpretation of the unknowns the problem admits.
   Guarantees: each formula is the old one with some such atoms replaced by
   [false], so it has the same truth value as the old one under every
   admissible interpretation and every assignment of its variables (a
   replacement by an equal value, at any position and under any binder: the
   replacing term is closed, so nothing is captured); the problem therefore
   has the same solutions.  [mmap] reaches the same atoms through the clausal
   form of the formula and returns that clausal form; this returns the formula
   itself.  The atoms it reaches are a superset of [mmap]'s: [mmap] skips one
   under a quantifier (such a subformula is a pure part of the clausal form)
   and compares the arguments of one under a [let] after the clausal form has
   inserted the [let] into each argument, with fresh names; here the
   arguments are compared as written, which denote equal values in the same
   scope whenever they are equal.  A binder that binds a name in [heads]
   shadows that unknown and its body is left as it is (no replacement is
   needed for the meaning to be kept).
   Preserves physical sharing: a subterm met twice is rewritten once (a table
   keyed by physical identity), and a node none of whose children changed is
   returned itself.  Why: [mmap]'s clausal form of a disjunction is the
   product of its operands' clause sets; on the non-termination side of a
   path-composed transition system it took the problem from about 50 MB to
   about 540 MB of heap in under nine seconds while replacing nothing, and
   every later pass walked the product (each unused-parameter sweep about
   4.5 s, the eliminator's variable refresh 19 s and 3 GB more as it copied
   the shared clauses one by one). *)
let map_atoms_in_place ~heads ~f pcsp =
  let module Tbl = Stdlib.Hashtbl.Make (struct
    type t = term

    let equal = phys_equal
    let hash = Common.Ext.Hashtbl.phys_hash
  end) in
  let tbl = Tbl.create 1024 in
  let is_head_app t =
    match ExtTerm.let_apps t with
    | Var (x, _), _ :: _ -> Set.mem heads x
    | _ -> false
  in
  let rec go t =
    match t with
    | Var _ | Con _ -> t
    | _ -> (
        match Tbl.find_opt tbl t with
        | Some r -> r
        | None ->
            let r =
              match t with
              | App _ when is_head_app t -> f t
              | App (t1, t2, info) ->
                  let t1' = go t1 and t2' = go t2 in
                  if phys_equal t1 t1' && phys_equal t2 t2' then t
                  else App (t1', t2', info)
              | Bin (b, x, s, body, info) ->
                  if Set.mem heads x then t
                  else
                    let body' = go body in
                    if phys_equal body body' then t
                    else Bin (b, x, s, body', info)
              | Let (x, s, def, body, info) ->
                  let def' = go def in
                  let body' = if Set.mem heads x then body else go body in
                  if phys_equal def def' && phys_equal body body' then t
                  else Let (x, s, def', body', info)
              | TyApp (t1, s, info) ->
                  let t1' = go t1 in
                  if phys_equal t1 t1' then t else TyApp (t1', s, info)
              | TyLam (v, t1, info) ->
                  let t1' = go t1 in
                  if phys_equal t1 t1' then t else TyLam (v, t1', info)
              | Var _ | Con _ -> t
            in
            Tbl.add tbl t r;
            r)
  in
  map pcsp ~f:(fun (uni_senv, phi) -> (uni_senv, go phi))

(* the rewrite of the three [elim_unsat_*_predicates] below: through the
   clausal form ([mmap], the default), or in place ([map_atoms_in_place],
   with [~in_place:true]); the same atoms are replaced either way, up to the
   superset described above.  Reached only when the problem has an unknown of
   the kind, which is where the two differ (in the problem's shape at least),
   and an act census reports it then on either route *)
(* the firing event of the in-place route (an instrument): [unsat-kinds-in-place],
   once per process *)
let unsat_kinds_in_place_fired = Atomic.make false (* global-ok: a once-per-process trace flag *)

let map_kinded_atoms ~in_place ~heads ~f pcsp =
  Common.ActCensus.note "unsat_kinds_in_place";
  if in_place then (
    if not (Atomic.exchange unsat_kinds_in_place_fired true) then
      Common.PhaseTime.event "unsat-kinds-in-place";
    map_atoms_in_place ~heads ~f pcsp)
  else mmap ~f pcsp

let elim_unsat_wf_predicates ?(in_place = false) ~print pcsp =
  (* kind_map legitimately holds kinds for predicates not (yet) in senv, e.g.
     every NWF/Parity tag pair; ask senv which are actually present *)
  if Fn.non Set.is_empty (wfpvs_of pcsp) then
    let replace_wf_term term =
      let pv, args = ExtTerm.let_var_app term in
      if is_wf_pred pcsp pv then (
        let length = List.length args / 2 in
        assert (List.length args mod 2 = 0);
        let args_l, args_r = List.split_n args length in
        if Stdlib.(args_l = args_r) then (
          print @@ lazy (sprintf "eliminating %s" @@ ExtTerm.str_of term);
          ExtTerm.mk_bool false)
        else term)
      else term
    in
    map_kinded_atoms ~in_place ~heads:(wfpvs_of pcsp) ~f:replace_wf_term pcsp
  else pcsp

let elim_unsat_nwf_predicates ?(in_place = false) ~print pcsp =
  if Fn.non Set.is_empty (nwfpvs_of pcsp) then
    let replace_nwf_term term =
      let pv, args = ExtTerm.let_var_app term in
      if is_nwf_pred pcsp pv then
        match nwf_tag_of pcsp pv with
        | None -> assert false
        | Some (nwf, (idl, idr)) ->
            if Ident.tvar_equal idl idr then (
              let args = List.drop args (List.length nwf.sorts_shared) in
              let len_args = List.length args in
              assert (len_args mod 2 = 0);
              let length = len_args / 2 in
              let args_l, args_r = List.split_n args length in
              if Stdlib.(args_l = args_r) then (
                print @@ lazy (sprintf "eliminating %s" @@ ExtTerm.str_of term);
                ExtTerm.mk_bool false)
              else term)
            else term
      else term
    in
    map_kinded_atoms ~in_place ~heads:(nwfpvs_of pcsp) ~f:replace_nwf_term
      pcsp
  else pcsp

let elim_unsat_parity_predicates ?(in_place = false) ~print pcsp =
  if Fn.non Set.is_empty (paritypvs_of pcsp) then
    let replace_parity_term term =
      let pv, args = ExtTerm.let_var_app term in
      if is_parity_pred pcsp pv then
        match nwf_tag_of pcsp pv with
        | None -> assert false
        | Some (nwf, (idl, idr)) ->
            if
              Ident.tvar_equal idl idr
              && (not @@ Set.mem nwf.acc_set (Map.Poly.find_exn nwf.sigma idl))
            then (
              let args = List.drop args (List.length nwf.sorts_shared) in
              let len_args = List.length args in
              assert (len_args mod 2 = 0);
              let length = len_args / 2 in
              let args_l, args_r = List.split_n args length in
              if Stdlib.(args_l = args_r) then (
                print @@ lazy (sprintf "eliminating %s" @@ ExtTerm.str_of term);
                ExtTerm.mk_bool false)
              else term)
            else term
      else term
    in
    map_kinded_atoms ~in_place ~heads:(paritypvs_of pcsp)
      ~f:replace_parity_term pcsp
  else pcsp

let elim_triv_nwf_predicate pcsp =
  let kind_map = kind_map_of pcsp in
  if Fn.non Set.is_empty (nwfpvs_of pcsp) then
    let clauses = clauses_of @@ to_cnf @@ to_nnf pcsp in
    let non_trivial =
      Set.concat_map clauses ~f:(fun (_, ps, ns (*ToDo*), _) ->
          Set.Poly.filter_map (Set.union ps ns) ~f:(fun atm ->
              match Map.Poly.find kind_map @@ ExtTerm.pvar_of_atom atm with
              | Some (Kind.NWF (nwf, (idl, idr))) -> Some (nwf.name, idl, idr)
              | _ -> None))
      |> Set.group_by ~equiv:(fun (pv1, _, _) (pv2, _, _) ->
          Ident.tvar_equal pv1 pv2)
      |> List.map ~f:(fun l ->
          let pv = fst3 @@ Set.choose_exn l in
          let idls, idrs =
            Set.unzip @@ Set.Poly.map l ~f:(fun (_, idl, idr) -> (idl, idr))
          in
          (pv, Set.inter idls idrs))
      |> Map.Poly.of_alist_exn
    in
    let trivially_satisfied atm =
      (* ToDo: NWF predicate variables that do not appear in any cycle can be set trivially to either true or false *)
      match Map.Poly.find kind_map @@ ExtTerm.pvar_of_atom atm with
      | Some (Kind.NWF (nwf, (idl, idr))) ->
          let non_trivial_set = Map.Poly.find_exn non_trivial nwf.name in
          not (Set.mem non_trivial_set idl && Set.mem non_trivial_set idr)
      | _ -> false
    in
    let clauses' =
      Set.Poly.filter_map clauses ~f:(fun (uni_senv, ps, ns, phi) ->
          if Set.exists ps ~f:trivially_satisfied then None
          else
            let ns = (*ToDo*) Set.filter ns ~f:(Fn.non trivially_satisfied) in
            Some (uni_senv, ps, ns, phi))
    in
    (* the members set to [true] are recorded as such: the printed model must
       include them and the witness checker treats the assumption as a
       definition it can name *)
    let params =
      let params = params_of pcsp in
      let assumed =
        Set.concat_map clauses ~f:(fun (_, ps, ns, _) ->
            Set.Poly.filter_map (Set.union ps ns) ~f:(fun atm ->
                if trivially_satisfied atm then
                  let pv = ExtTerm.pvar_of_atom atm in
                  match Map.Poly.find params.Params.senv pv with
                  | Some sort ->
                      Some
                        ( pv,
                          Term.mk_lambda
                            (List.map (Sort.args_of sort) ~f:(fun s ->
                                 (Ident.mk_fresh_tvar (), s)))
                            (BoolTerm.mk_bool true) )
                  | None -> None
                else None))
      in
      {
        params with
        Params.sol_for_eliminated =
          Set.fold assumed ~init:params.Params.sol_for_eliminated
            ~f:(fun m (k, v) -> Map.Poly.set m ~key:k ~data:v);
        (* [true] here preserves satisfiability rather than being implied: the
           member lies on no cycle.  A checker needs to be told which *)
        Params.elimination_reasons =
          Set.fold assumed ~init:params.Params.elimination_reasons
            ~f:(fun m (k, _) ->
              (* before every step the eliminator records *)
              Map.Poly.set m ~key:k ~data:(Params.TrivKind, 0));
      }
    in
    match pcsp with
    | Raw (_, _) ->
        Raw
          ( Set.Poly.map clauses' ~f:(fun cl ->
                (Quadruple.fst cl, Clause.to_formula cl)),
            params )
    | Cnf (_, _) -> Cnf (clauses', params)
  else pcsp

let elim_triv_parity_predicate pcsp =
  let kind_map = kind_map_of pcsp in
  if Fn.non Set.is_empty (paritypvs_of pcsp) then
    let clauses = clauses_of @@ to_cnf @@ to_nnf pcsp in
    let non_trivial =
      Set.concat_map clauses ~f:(fun (_, ps, ns (*ToDo*), _) ->
          Set.Poly.filter_map (Set.union ps ns) ~f:(fun atm ->
              match Map.Poly.find kind_map @@ ExtTerm.pvar_of_atom atm with
              | Some (Kind.Parity (nwf, (idl, idr))) -> Some (nwf.name, idl, idr)
              | _ -> None))
      |> Set.group_by ~equiv:(fun (pv1, _, _) (pv2, _, _) ->
          Ident.tvar_equal pv1 pv2)
      |> List.map ~f:(fun l ->
          let pv = fst3 @@ Set.choose_exn l in
          let idls, idrs =
            Set.unzip @@ Set.Poly.map l ~f:(fun (_, idl, idr) -> (idl, idr))
          in
          (pv, Set.inter idls idrs))
      |> Map.Poly.of_alist_exn
    in
    let trivially_satisfied atm =
      (* ToDo: parity predicate variables that do not appear in any cycle can be set trivially to either true or false *)
      match Map.Poly.find kind_map @@ ExtTerm.pvar_of_atom atm with
      | Some (Kind.Parity (nwf, (idl, idr))) ->
          let non_trivial_set = Map.Poly.find_exn non_trivial nwf.name in
          not (Set.mem non_trivial_set idl && Set.mem non_trivial_set idr)
      | _ -> false
    in
    let clauses' =
      Set.Poly.filter_map clauses ~f:(fun (uni_senv, ps, ns, phi) ->
          if Set.exists ps ~f:trivially_satisfied then None
          else
            let ns = (*ToDo*) Set.filter ns ~f:(Fn.non trivially_satisfied) in
            Some (uni_senv, ps, ns, phi))
    in
    (* the members set to [true] are recorded as such: the printed model must
       include them and the witness checker treats the assumption as a
       definition it can name *)
    let params =
      let params = params_of pcsp in
      let assumed =
        Set.concat_map clauses ~f:(fun (_, ps, ns, _) ->
            Set.Poly.filter_map (Set.union ps ns) ~f:(fun atm ->
                if trivially_satisfied atm then
                  let pv = ExtTerm.pvar_of_atom atm in
                  match Map.Poly.find params.Params.senv pv with
                  | Some sort ->
                      Some
                        ( pv,
                          Term.mk_lambda
                            (List.map (Sort.args_of sort) ~f:(fun s ->
                                 (Ident.mk_fresh_tvar (), s)))
                            (BoolTerm.mk_bool true) )
                  | None -> None
                else None))
      in
      {
        params with
        Params.sol_for_eliminated =
          Set.fold assumed ~init:params.Params.sol_for_eliminated
            ~f:(fun m (k, v) -> Map.Poly.set m ~key:k ~data:v);
        (* [true] here preserves satisfiability rather than being implied: the
           member lies on no cycle.  A checker needs to be told which *)
        Params.elimination_reasons =
          Set.fold assumed ~init:params.Params.elimination_reasons
            ~f:(fun m (k, _) ->
              (* before every step the eliminator records *)
              Map.Poly.set m ~key:k ~data:(Params.TrivKind, 0));
      }
    in
    match pcsp with
    | Raw (_, _) ->
        Raw
          ( Set.Poly.map clauses' ~f:(fun cl ->
                (Quadruple.fst cl, Clause.to_formula cl)),
            params )
    | Cnf (_, _) -> Cnf (clauses', params)
  else pcsp

(* [underivable_pvars ~bpvs pcsp]: the ordinary and well-founded unknowns
   occurring in [pcsp]'s clauses that no clause can derive, read syntactically
   from the clauses' atoms ([ChcCone.derivable]: the least set closed under
   "a clause whose body unknowns are all in the set puts every head unknown
   in it").  The closure starts from every unknown whose value is not ours to
   choose as [false]: one of another kind (a functional, total, non-empty,
   admissible or family unknown must hold somewhere, or is constrained by a
   reading other than the least model), one in [bpvs], one of a stable clause
   and one that a clause's pure part mentions.  Empty when the problem carries
   dependency-quantified universals, whose clauses this reading does not
   cover. *)
let underivable_pvars ?(bpvs = Set.Poly.empty) pcsp =
  let params = params_of pcsp in
  if not (Params.is_empty_dq_universals params.Params.dq_universals) then
    Set.Poly.empty
  else
    let clauses =
      Set.to_list @@ clauses_of ~full_clauses:false
      @@ if is_cnf pcsp then pcsp else to_cnf @@ to_nnf pcsp
    in
    let senv = params.Params.senv in
    let occurring =
      List.fold clauses ~init:Set.Poly.empty ~f:(fun acc c ->
          Set.union acc (Set.union (ChcCone.heads c) (ChcCone.bodies c)))
    in
    let seeds =
      Set.Poly.union_list
        [
          Set.filter occurring ~f:(fun pv ->
              Set.mem bpvs pv
              ||
              match Map.Poly.find params.Params.kind_map pv with
              | Some (Kind.Ord | Kind.WF) -> false
              | _ -> true);
          ClauseSet.pvs_of params.Params.stable_clauses;
          List.fold clauses ~init:Set.Poly.empty ~f:(fun acc (_, _, _, phi) ->
              Set.union acc
                (Set.filter (ExtTerm.fvs_of phi) ~f:(Map.Poly.mem senv)));
        ]
    in
    let derivable = ChcCone.derivable ~init:seeds clauses in
    Set.diff occurring derivable

(* [elim_underivable_pvars ~bpvs pcsp] = [(pcsp', pvs)]: every unknown [pvs]
   of [underivable_pvars] set to [false], and the clauses with one of them
   among their premises dropped; [(pcsp, [])], the problem returned as it
   was, when there is none.

   Contract: [pcsp'] has a solution exactly when [pcsp] has, in every model of
   the background theory, and a solution of [pcsp'] extended by [P := false]
   for each [P] in [pvs] is one of [pcsp].
   - Every clause that mentions some [P] of [pvs] has one among its premises:
     a clause whose premise unknowns are all derivable puts each of its head
     unknowns in the derivable set (with several positive literals, all of
     them), so an underivable head never sits beside a derivable body.  Hence
     [pcsp'] is [pcsp] minus some clauses (no clause is rewritten), and a
     refutation of [pcsp'] is one of [pcsp] clause by clause.
   - Given a solution [s] of [pcsp], let [s'] be [s] with every [P] of [pvs]
     set to [false].  A clause with such a premise holds under [s'] (its body
     is false); any other clause has only derivable unknowns, on which [s']
     agrees with [s], so it holds under [s'] as under [s].  So [s'] solves
     [pcsp], hence [pcsp'], and conversely a solution of [pcsp'] extended by
     [false] satisfies the dropped clauses through their false premise.
   - [false] is admissible for both kinds kept: the empty relation is
     well-founded; the other kinds were seeds above and are never in [pvs].
   The definitions [P := false] are recorded in [sol_for_eliminated] with the
   reason [Underivable] (satisfiability-preserving, not implied by the
   clauses: the least model has [P] empty, other models need not), and [pvs]
   leave [senv]; [kind_map] keeps them, as [senv] need only be a subset of
   it.  No other unknown leaves [senv]. *)
let elim_underivable_pvars ?(bpvs = Set.Poly.empty) pcsp =
  let pvs = underivable_pvars ~bpvs pcsp in
  if Set.is_empty pvs then (pcsp, [])
  else
    let cnf = if is_cnf pcsp then pcsp else to_cnf @@ to_nnf pcsp in
    let clauses' =
      Set.filter (clauses_of ~full_clauses:false cnf) ~f:(fun c ->
          Set.is_empty (Set.inter (ChcCone.bodies c) pvs))
    in
    let params = params_of pcsp in
    let falses =
      Set.to_list pvs
      |> List.map ~f:(fun pv ->
          let sort = Map.Poly.find_exn params.Params.senv pv in
          ( pv,
            Term.mk_lambda
              (List.map (Sort.args_of sort) ~f:(fun s ->
                   (Ident.mk_fresh_tvar (), s)))
              (BoolTerm.mk_bool false) ))
    in
    let params =
      {
        params with
        Params.senv =
          Map.Poly.filter_keys params.Params.senv ~f:(Fn.non (Set.mem pvs));
        Params.sol_for_eliminated =
          List.fold falses ~init:params.Params.sol_for_eliminated
            ~f:(fun m (k, v) -> Map.Poly.set m ~key:k ~data:v);
        Params.elimination_reasons =
          List.fold falses ~init:params.Params.elimination_reasons
            ~f:(fun m (k, _) ->
              (* never a premise of another recorded definition's check *)
              Map.Poly.set m ~key:k
                ~data:(Params.Underivable, Int.max_value));
      }
    in
    let pcsp' =
      match pcsp with
      | Raw (_, _) ->
          Raw
            ( Set.Poly.map clauses' ~f:(fun cl ->
                  (Quadruple.fst cl, Clause.to_formula cl)),
              params )
      | Cnf (_, _) -> Cnf (clauses', params)
    in
    (pcsp', Set.to_list pvs)

(* With [triv_fn_linear], [elim_triv_fn_predicate] reads the free variables
   of each functional body atom of a clause once, where it read, for each of
   the clause's k such atoms, those of the k - 1 others: O(k) free-variable
   walks per clause instead of O(k^2).  The question it answers is the same
   -- is the result [y] of atom i free in the pure part, in the other atoms,
   in atom i's inputs or in another functional body atom, outside the
   unknowns' names? -- because a variable is in a union exactly when it is
   in one of the parts, and the parts are the same sets; and the pure part's
   and other atoms' variables are read only when some result is a variable,
   the only case the question is asked.  So every value the pass builds is
   the one it builds with the switch off.  Why: after resolution copies the
   clause, a clause of a Thrust input holds 21 to 33 functional body atoms
   over large argument terms, and the k^2 walks were most of a 150 s pass. *)
let triv_fn_linear = Atomic.make false

let linear_triv_fn_policy () =
  match Domain.DLS.get preprocessing_policy_key with
  | Some (_, enabled) -> enabled
  | None -> Atomic.get triv_fn_linear

let triv_fn_trace = Option.is_some (Stdlib.Sys.getenv_opt "COAR_TRIV_FN_TRACE")

let elim_triv_fn_predicate pcsp =
  if Fn.non Set.is_empty (fnpvs_of pcsp) then
    let linear = linear_triv_fn_policy () in
    let unknown_names = Map.Poly.key_set @@ senv_of pcsp in
    let ph = Common.PhaseTime.with_phase in
    (* the functional body atoms kept: [fnns] are the clause's, [phi], [ps]
       and [ns] the rest of it.  The two forms below return the same subset
       of [fnns] (see [triv_fn_linear]). *)
    let kept_quadratic phi ps ns fnns =
      let fvs_ps_ns_phi =
        Set.diff
          (Set.union (ExtTerm.fvs_of phi)
             (Set.concat_map (Set.union ps ns) ~f:ExtTerm.fvs_of))
          unknown_names
      in
      Set.filter fnns ~f:(fun fnn ->
          let ins, out = List.rest_last (snd fnn) in
          if ExtTerm.is_var out then
            let fvs_fnns =
              Set.diff
                (Set.Poly.union_list
                @@ Set.concat_map (Set.remove fnns fnn)
                     ~f:(Tuple2.uncurry ExtTerm.mk_var_app >> ExtTerm.fvs_of)
                   :: List.map ins ~f:ExtTerm.fvs_of)
                unknown_names
            in
            if
              Set.mem
                (Set.union fvs_ps_ns_phi fvs_fnns)
                (fst (ExtTerm.let_var out))
            then true
            else (* fnn is trivial *) false
          else true)
    in
    let kept_linear phi ps ns fnns =
      (* each atom's own variables, read once; [Set.remove fnns fnn] above
         ranges over the atoms other than [fnn], which are the entries at
         other positions here, the set holding each atom once *)
      let atoms =
        List.map (Set.to_list fnns) ~f:(fun fnn ->
            (fnn, ExtTerm.fvs_of (Tuple2.uncurry ExtTerm.mk_var_app fnn)))
      in
      let rest =
        lazy
          (Set.union (ExtTerm.fvs_of phi)
             (Set.concat_map (Set.union ps ns) ~f:ExtTerm.fvs_of))
      in
      let kept =
        List.filteri atoms ~f:(fun i (fnn, _) ->
            let ins, out = List.rest_last (snd fnn) in
            if ExtTerm.is_var out then
              let y = fst (ExtTerm.let_var out) in
              (not (Set.mem unknown_names y))
              && (Set.mem (Lazy.force rest) y
                 || List.exists ins ~f:(fun t -> Set.mem (ExtTerm.fvs_of t) y)
                 || List.existsi atoms ~f:(fun j (_, fv) ->
                     j <> i && Set.mem fv y))
            else true)
      in
      Set.Poly.of_list (List.map kept ~f:fst)
    in
    (* under [ExtTerm.share_term_conversion] the normal forms of all the
       formulas share one scope, so a subformula many clauses share is put
       in negation normal form, and tested for unknowns, once *)
    with_shared_normal_forms @@ fun () ->
    let trace_i = ref 0 in
    ph "map" @@ fun () ->
    map pcsp ~f:(fun (uni_senv, phi) ->
        let t0 = Common.PhaseTime.now () in
        let cls0 =
          ph "nnf" (fun () -> ExtTerm.nnf_of phi)
          |> fun t ->
          ph "cnf" (fun () -> ExtTerm.cnf_of (senv_of pcsp) uni_senv t)
        in
        let phi' =
          cls0
          |> fun cls -> ph "clauses" @@ fun () ->
          Set.Poly.map cls ~f:(fun (ps, ns, phi) ->
              let fnns, ns =
                Set.partition_map ns ~f:(fun term ->
                    let pv, args = ExtTerm.let_var_app term in
                    if is_fn_pred pcsp pv then First (pv, args) else Second term)
              in
              let ns', phiss =
                (if linear then kept_linear else kept_quadratic) phi ps ns fnns
                |> Set.to_list
                |> List.classify (fun (pv1, args1) (pv2, args2) ->
                    Ident.tvar_equal pv1 pv2
                    && Stdlib.(
                         Common.Ext.List.drop_last_exn args1
                         = Common.Ext.List.drop_last_exn args2))
                |> List.map ~f:(fun pvs ->
                    let hd, tl = List.hd_tl pvs in
                    let out = List.last_exn @@ snd hd in
                    let sort = ExtTerm.sort_of uni_senv out in
                    ( Tuple2.uncurry ExtTerm.mk_var_app hd,
                      List.map tl
                        ~f:(snd >> List.last_exn >> ExtTerm.neq_of sort out) ))
                |> List.unzip
              in
              ( uni_senv,
                ps,
                Set.union ns (Set.Poly.of_list ns'),
                ExtTerm.or_of (phi :: List.concat phiss) ))
          |> fun cls -> ph "to-formula" (fun () -> ClauseSet.to_formula cls)
        in
        (* with COAR_TRIV_FN_TRACE set, one line per formula that takes more
           than a tenth of a second: its clauses and their functional body
           atoms (a diagnostic only) *)
        (if triv_fn_trace then (
           let dt = Common.PhaseTime.now () -. t0 in
           incr trace_i;
           if Float.(dt > 0.1) then
             let fnns =
               Set.fold cls0 ~init:0 ~f:(fun n (_, ns, _) ->
                   n
                   + Set.count ns ~f:(fun t ->
                       is_fn_pred pcsp (fst (ExtTerm.let_var_app t))))
             in
             Printf.eprintf "[triv-fn] formula %d: %.2f s, %d clauses, %d fn atoms\n%!"
               !trace_i dt (Set.length cls0) fnns));
        (uni_senv, phi'))
  else pcsp

(* Dropping a functional witness whose result only feeds other witnesses.

   A functional (total, single-valued) unknown [P] is dropped -- every atom of
   it removed -- when every occurrence of [P] in the problem is a body atom
   [P(t1..tn, y)] of a clause in which the result [y] is a variable that
   occurs nowhere else -- not in the pure part, not in a head atom, not in an
   atom of an ordinary unknown, not among [P]'s own inputs -- except as a
   whole input argument of other functional body atoms [Q(..., y, ..., w)]
   (never their result), and every such user [Q] is fed UNIFORMLY: at every
   occurrence of [Q] in the problem, a body atom of [P] in the same clause
   puts its result at the same input positions [K] of [Q], and each input
   [t_i] of [P] is [Q]'s argument at one fixed position [pi(i)] outside [K].

   This is the shape skolemising nested body universals leaves once the
   unknown the outer witness was for has been eliminated: the outer witness's
   value is passed to the inner witness and to nothing else, and resolution
   copies the clause with both atoms together.  The trivial case (no user at
   all) is [elim_triv_fn_predicate]'s.

   Equisatisfiable, model by model.
   - Reduced solution to original: each reduced clause is the original one
     with body literals removed, so it implies the original under the same
     interpretation; [P] is absent from the reduced problem and may be any
     total function of its sort (the sorts are non-empty).
   - Original solution to reduced: let [f] be [P]'s function in a solution.
     Reinterpret each user [Q] as [Q'(a, w) := Q(a with the positions K
     replaced by f(a at the positions pi), w)], defined positionally, a
     function of [Q]'s own arguments, total and single-valued because [Q] is.
     At every occurrence of [Q] the clause also held [P(t, y)], i.e.
     [y = f(t)], so the original clause says the rest holds where [Q'] and
     [Q] agree; the reduced clause, for every [y], applies [Q'], which is [Q]
     at [y = f(t)].  So the reduced clause holds under [Q'].
   So [sat] and [unsat] both transfer. *)
let elim_fn_feeding_fn_predicate_once pcsp =
  let fns = fnpvs_of pcsp in
  let count = Hashtbl.Poly.create () in
  let rec occ = function
    | Logic.Var (pv, _) ->
        if Set.mem fns pv then
          Hashtbl.Poly.update count pv ~f:(function None -> 1 | Some n -> n + 1)
    | Logic.App _ as t ->
        let h, ts = ExtTerm.let_apps t in
        occ h;
        List.iter ts ~f:occ
    | Logic.Bin (_, _, _, t, _) | Logic.TyApp (t, _, _) | Logic.TyLam (_, t, _)
      ->
        occ t
    | Logic.Let (_, _, t1, t2, _) ->
        occ t1;
        occ t2
    | Logic.Con _ -> ()
  in
  let count_of pv = Option.value ~default:0 (Hashtbl.Poly.find count pv) in
  let fvs = ExtTerm.fvs_of in
  let is_var_named y t =
    ExtTerm.is_var t && Ident.tvar_equal (fst (ExtTerm.let_var t)) y
  in
  let fn_atom t =
    match t with
    | Logic.Var _ | Logic.App _ -> (
        match ExtTerm.let_apps t with
        | Logic.Var (pv, _), args when Set.mem fns pv -> (
            match List.rest_last_opt args with
            | Some (ins, out) -> Some (pv, ins, out)
            | None -> None)
        | _ -> None)
    | _ -> None
  in
  let clauses =
    Set.to_list (formulas_of pcsp)
    |> List.concat_map ~f:(fun (uni_senv, phi) ->
        occ phi;
        Set.to_list
          (ExtTerm.nnf_of phi |> ExtTerm.cnf_of (senv_of pcsp) uni_senv))
  in
  (* per clause, the feeding edges: (P, its atom, y, [(Q's atom, K, pi)]) for
     every functional body atom whose result is a variable used only as whole
     inputs of other functional body atoms; [None] users when it is used
     anywhere else *)
  let edges_of (ps, ns, phi) =
    let fnns =
      List.filter_map (Set.to_list ns) ~f:(fun t ->
          Option.map (fn_atom t) ~f:(fun a -> (t, a)))
    in
    let others = Set.filter ns ~f:(fun t -> Option.is_none (fn_atom t)) in
    let outside =
      Set.Poly.union_list
        [ fvs phi; Set.concat_map ps ~f:fvs; Set.concat_map others ~f:fvs ]
    in
    List.map fnns ~f:(fun (atm, (pv, ins, out)) ->
        let users =
          if not (ExtTerm.is_var out) then None
          else
            let y = fst (ExtTerm.let_var out) in
            if
              Set.mem outside y
              || List.exists ins ~f:(fun t -> Set.mem (fvs t) y)
            then None
            else
              List.fold fnns ~init:(Some []) ~f:(fun acc (a, (qv, qins, qout)) ->
                  match acc with
                  | None -> None
                  | Some l ->
                      if Stdlib.(a == atm) || not (Set.mem (fvs a) y) then acc
                      else if
                        Ident.tvar_equal qv pv
                        || Set.mem (fvs qout) y
                        || List.exists qins ~f:(fun t ->
                            Set.mem (fvs t) y && not (is_var_named y t))
                      then None
                      else
                        let qa = Array.of_list qins in
                        let k =
                          List.filter (List.range 0 (Array.length qa))
                            ~f:(fun j -> is_var_named y qa.(j))
                        in
                        let pi =
                          List.map ins ~f:(fun t ->
                              List.find (List.range 0 (Array.length qa))
                                ~f:(fun j ->
                                  (not (List.mem k j ~equal:Int.equal))
                                  && Stdlib.(qa.(j) = t)))
                        in
                        if List.exists pi ~f:Option.is_none then None
                        else
                          Some ((a, qv, k, List.filter_opt pi) :: l))
        in
        (pv, atm, users))
  in
  let all_edges = List.map clauses ~f:(fun cl -> (cl, edges_of cl)) in
  (* [P] is locally droppable when all its occurrences are such atoms *)
  let local = Hashtbl.Poly.create () in
  List.iter all_edges ~f:(fun (_, es) ->
      List.iter es ~f:(fun (pv, _, users) ->
          Hashtbl.Poly.update local pv ~f:(fun prev ->
              let ok, n = Option.value prev ~default:(true, 0) in
              (ok && Option.is_some users, n + 1))));
  let candidates =
    Hashtbl.Poly.fold local ~init:Set.Poly.empty ~f:(fun ~key ~data acc ->
        match data with
        | true, n when n = count_of key -> Set.add acc key
        | _ -> acc)
  in
  (* uniformity: every occurrence of a user Q is fed by P with the same K and
     pi; the number of fed occurrences must be all of Q's occurrences *)
  let feeds = Hashtbl.Poly.create () in
  List.iteri all_edges ~f:(fun idx (_, es) ->
      List.iter es ~f:(fun (pv, _, users) ->
          if Set.mem candidates pv then
            List.iter (Option.value users ~default:[])
              ~f:(fun (qatm, qv, k, pi) ->
                Hashtbl.Poly.add_multi feeds ~key:(pv, qv)
                  ~data:((idx, qatm), (k, pi)))));
  let uniform pv =
    Hashtbl.Poly.for_alli feeds ~f:(fun ~key:(pv', qv) ~data ->
        (not (Ident.tvar_equal pv pv'))
        ||
        let sigs = List.map data ~f:snd in
        let occs =
          List.dedup_and_sort (List.map data ~f:fst) ~compare:Stdlib.compare
        in
        (* every occurrence of Q fed, each by exactly one atom of P *)
        List.length data = count_of qv
        && List.length occs = List.length data
        &&
        let s0 = List.hd_exn sigs in
        List.for_all sigs ~f:(fun s -> Stdlib.(s = s0)))
  in
  (* one unknown per pass, so that each pass is the single step argued above *)
  let droppable =
    Option.value_map ~default:Set.Poly.empty ~f:Set.Poly.singleton
    @@ Set.find candidates ~f:uniform
  in
  if Set.is_empty droppable then (pcsp, false)
  else
    let pcsp' =
      map pcsp ~f:(fun (uni_senv, phi) ->
          let cls =
            ExtTerm.nnf_of phi |> ExtTerm.cnf_of (senv_of pcsp) uni_senv
          in
          let hit = ref false in
          let cls' =
            Set.Poly.map cls ~f:(fun (ps, ns, phi) ->
                ( uni_senv,
                  ps,
                  Set.filter ns ~f:(fun t ->
                      match fn_atom t with
                      | Some (pv, _, _) when Set.mem droppable pv ->
                          hit := true;
                          false
                      | _ -> true),
                  phi ))
          in
          if !hit then (uni_senv, ClauseSet.to_formula cls') else (uni_senv, phi))
    in
    (pcsp', true)

let elim_fn_feeding_fn_predicate pcsp =
  (* one atom per clause per pass: a dropped witness's users may become
     droppable themselves, and the occurrence counts are recomputed; the
     number of functional body atoms bounds the passes *)
  let rec go pcsp n =
    if n <= 0 || Set.is_empty (fnpvs_of pcsp) then pcsp
    else
      match elim_fn_feeding_fn_predicate_once pcsp with
      | pcsp', true -> go pcsp' (n - 1)
      | _, false -> pcsp
  in
  go pcsp 64

(* Restoring a witness's quantifier once the body it guards mentions no
   unknown.

   The reader skolemises a body universal [forall y. psi(y)] over an unknown
   into a functional (total, single-valued) witness [w]; if preprocessing then
   eliminates that unknown, every clause of [w] reads
   [not w(t, y) \/ phi_k(y) \/ R], with [y] only in the pure parts [phi_k],
   and the witness is a function the loop must still learn although the
   question it stands for is now a quantified formula with no unknown in it.

   The step.  A functional unknown [w] whose every application in the problem
   is the SAME body atom [w(t, y)] (one spelling: same arguments, same result
   variable [y]) in clauses that agree on everything but their pure parts
   (the same head atoms and the same other body atoms, together [R]) is
   removed, and those clauses are replaced by ONE clause [R \/ exists y.
   forall E. /\_k phi_k], where [D] is the set of variables that are whole
   arguments of [t], [E] the variables of the [phi_k] other than [y] outside
   [D], and the step is taken only when [y] occurs nowhere but the [phi_k],
   no variable of [E] occurs in [t] or in [R], and the clauses' sorts agree.

   Equivalence, model by model.  The clauses share their variable names and
   are each universally closed, so they are one clause [not w(t, y) \/ R \/
   /\_k phi_k].  Write [psi = /\_k phi_k]; it depends on [y], on variables
   of [D] and on [E].
   - Original to restored: with [w]'s function [f], fix the variables
     outside [E].  If [R] is false there, the original clause at [y = f(t)]
     gives [psi] for every [E], so [exists y. forall E. psi] holds.
   - Restored to original: [D]'s values are a function of [t]'s, since each
     is an argument.  For a value of [t] choose [f(t)] as a [y] with [forall
     E. psi] where there is one, and anything otherwise; where there is none
     the restored clause gives [R] for every value of the variables outside
     [D] and [E] -- [R] mentions no variable of [E] -- so the original clause
     holds at every [y].  [w] occurs nowhere else, so this [f] is
     unconstrained otherwise.
   So [sat] and [unsat] both transfer. *)
(* A definition of a witness removed by [restore_witness_universal_once]: a
   functional (total, single-valued) relation [w(xs, y)] that chooses, for
   each argument tuple, a [y] with [forall E. psi] where one exists.

   [psi]'s free variables are [y], the variables [D] that are whole arguments
   of the witness atom [w(ins, y)], the bound [E] and constants of the
   problem; [P(xs, y)] is [forall E. psi] with each variable of [D] read at
   the first parameter position it occupies in [ins] (on the atom's own
   arguments, that is the variable itself, so [P] holds there exactly when
   [forall E. psi] does).  With a well-founded strict order [<<] on the result
   sort,

     w(xs, y) := (P(xs, y) /\ forall z. P(xs, z) => not (z << y))
                 \/ (not (exists z. P(xs, z)) /\ y = c)

   is single-valued (the [<<]-least element of a non-empty set is unique, and
   the second disjunct holds only where the set is empty) and total (a
   non-empty set has a [<<]-least element by well-foundedness).  It satisfies
   every replaced clause [not w(ins, y) \/ R \/ psi]: where [P] has an
   element [w] gives one, so [psi] holds; where it has none the restored
   clause [R \/ exists y. forall E. psi] -- implied by the replaced ones in
   every model, see below -- gives [R].  The witness occurs nowhere else, so
   any model of the remaining problem is one of the original with [w]
   interpreted this way.

   The orders: on [Int], every non-negative value precedes every negative
   one, the non-negatives ascending and the negatives descending (so [0, 1,
   2, ..., -1, -2, ...]: a set's least element is its least non-negative
   member, else its greatest negative one); on [Bool], [false << true].  No
   other result sort has one here ([Real] has no well-founded order a
   formula expresses), and [None] is returned. *)
let witness_choice_def ~sort ~ins ~y ~e_bound ~psi =
  let xs = List.map (Sort.args_of sort) ~f:(fun s -> (Ident.mk_fresh_tvar (), s)) in
  match (List.drop_last xs, List.last xs) with
  | None, _ | _, None -> None
  | Some xins, Some (yv, ys) -> (
      if List.length xins <> List.length ins then None
      else
        let better =
          match ys with
          | IntTerm.SInt ->
            Some
              ( (fun z w ->
                let zero = ExtTerm.mk_int Z.zero in
                BoolTerm.or_of
                  [
                    BoolTerm.and_of
                      [
                        ExtTerm.geq_of z zero;
                        BoolTerm.or_of [ ExtTerm.lt_of w zero; ExtTerm.lt_of z w ];
                      ];
                    BoolTerm.and_of
                      [ ExtTerm.lt_of z zero; ExtTerm.lt_of w zero; ExtTerm.gt_of z w ];
                  ]),
                ExtTerm.mk_int Z.zero )
          | BoolTerm.SBool ->
            Some
              ( (fun z w -> BoolTerm.and_of [ BoolTerm.neg_of z; w ]),
                BoolTerm.mk_bool false )
          | _ -> None
        in
        match better with
        | None -> None
        | Some (better, c) ->
            let sub_d =
              List.fold2_exn ins xins ~init:Map.Poly.empty
                ~f:(fun m a (x, _) ->
                  if ExtTerm.is_var a then
                    let v = fst (ExtTerm.let_var a) in
                    if Map.Poly.mem m v then m
                    else Map.Poly.set m ~key:v ~data:(ExtTerm.mk_var x)
                  else m)
            in
            let p t =
              BoolTerm.forall e_bound
                (ExtTerm.subst (Map.Poly.set sub_d ~key:y ~data:t) psi)
            in
            let z = Ident.mk_fresh_tvar () in
            let zt = ExtTerm.mk_var z and yt = ExtTerm.mk_var yv in
            Some
              (Term.mk_lambda xs
                 (BoolTerm.or_of
                    [
                      BoolTerm.and_of
                        [
                          p yt;
                          BoolTerm.forall [ (z, ys) ]
                            (BoolTerm.imply_of (p zt)
                               (BoolTerm.neg_of (better zt yt)));
                        ];
                      BoolTerm.and_of
                        [
                          BoolTerm.neg_of (BoolTerm.exists [ (z, ys) ] (p zt));
                          BoolTerm.eq_of ys yt c;
                        ];
                    ])))

let restore_witness_universal_once pcsp =
  let fns = fnpvs_of pcsp in
  let exi_senv = senv_of pcsp in
  let fn_atom t =
    match t with
    | Logic.Var _ | Logic.App _ -> (
        match ExtTerm.let_apps t with
        | Logic.Var (pv, _), args when Set.mem fns pv -> (
            match List.rest_last_opt args with
            | Some (ins, out) -> Some (pv, ins, out)
            | None -> None)
        | _ -> None)
    | _ -> None
  in
  (* every clause of the problem, tagged with the formula it came from *)
  let formulas = Set.to_list (formulas_of ~full_clauses:false pcsp) in
  let clauses =
    Common.PhaseTime.with_phase "rw-cnf" @@ fun () ->
    List.concat_mapi formulas ~f:(fun fi (uni_senv, phi) ->
        List.map
          (Set.to_list
             (ExtTerm.nnf_of phi |> ExtTerm.cnf_of exi_senv uni_senv))
          ~f:(fun cl -> (fi, uni_senv, cl)))
  in
  (* occurrences of each functional unknown: (clause index, atom, ins, out);
     an occurrence anywhere but a body atom (a head, a pure part, inside a
     term) disqualifies it *)
  let occs = Hashtbl.Poly.create () in
  let bad = Hash_set.Poly.create () in
  Common.PhaseTime.with_phase "rw-occs" (fun () ->
  List.iteri clauses ~f:(fun ci (_, _, (ps, ns, phi)) ->
      Set.iter (ExtTerm.fvs_of phi) ~f:(fun v ->
          if Set.mem fns v then Hash_set.add bad v);
      Set.iter ps ~f:(fun t ->
          Set.iter (ExtTerm.fvs_of t) ~f:(fun v ->
              if Set.mem fns v then Hash_set.add bad v));
      Set.iter ns ~f:(fun t ->
          match fn_atom t with
          | Some (pv, ins, out) ->
              List.iter ins ~f:(fun a ->
                  Set.iter (ExtTerm.fvs_of a) ~f:(fun v ->
                      if Set.mem fns v then Hash_set.add bad v));
              Hashtbl.Poly.add_multi occs ~key:pv ~data:(ci, t, ins, out)
          | None ->
              Set.iter (ExtTerm.fvs_of t) ~f:(fun v ->
                  if Set.mem fns v then Hash_set.add bad v))));
  (* an unknown mentioned by a stable clause is left alone: those clauses are
     not rewritten here *)
  Set.iter (ClauseSet.to_formulas (stable_clauses_of pcsp)) ~f:(fun (_, phi) ->
      Set.iter (ExtTerm.fvs_of phi) ~f:(fun v ->
          if Set.mem fns v then Hash_set.add bad v));
  let arr = Array.of_list clauses in
  (* the clauses are renamed apart, so a member is read through a renaming of
     its variables onto the first member's, found by matching its witness
     atom and then its other atoms against the first member's *)
  let rec mtch m a b =
    match (a, b) with
    | Logic.Var (x, _), Logic.Var (y, _) -> (
        match Map.Poly.find m x with
        | Some y' -> if Ident.tvar_equal y y' then Some m else None
        | None -> Some (Map.Poly.set m ~key:x ~data:y))
    | Logic.App (f1, a1, _), Logic.App (f2, a2, _) ->
        Option.bind (mtch m f1 f2) ~f:(fun m -> mtch m a1 a2)
    | Logic.Con _, Logic.Con _ ->
        if String.equal (ExtTerm.str_of a) (ExtTerm.str_of b) then Some m
        else None
    | _ -> None
  in
  (* a bijection between two atom lists extending [m], greedily *)
  let rec match_atoms m xs ys =
    match xs with
    | [] -> if List.is_empty ys then Some m else None
    | x :: xs' ->
        List.find_mapi ys ~f:(fun i yv ->
            Option.bind (mtch m x yv) ~f:(fun m' ->
                match_atoms m'
                  xs'
                  (List.filteri ys ~f:(fun j _ -> j <> i))))
  in
  (* A necessary condition for [match_atoms m xs ys] to succeed, checked
     before its search.  [mtch] succeeds only on two terms of the same shape
     once every variable is erased (a variable against a variable, an
     application against an application, a constant against a constant that
     prints alike), and fails on any other node; a bijection pairs every [x]
     with a [y] of its shape, so the two lists have the same multiset of
     shapes, and no node [mtch] refuses.  So when this test fails the search
     fails too, and when it passes the search runs as before: the answer is
     the same.  Why: the search backtracks over every pairing, and on clauses
     with many atoms of one predicate (a clausal product's copies) it spent
     minutes failing on lists that differ in length or in a predicate. *)
  let shapes_agree xs ys =
    let exception Unmatchable in
    let rec shape = function
      | Logic.Var _ -> `V
      | Logic.App (f, a, _) -> `A (shape f, shape a)
      | Logic.Con _ as c -> `C (ExtTerm.str_of c)
      | _ -> raise Unmatchable
    in
    List.length xs = List.length ys
    && (List.is_empty xs
       ||
       try
         let sorted l = List.sort ~compare:Stdlib.compare (List.map l ~f:shape) in
         Stdlib.( = ) (sorted xs) (sorted ys)
       with Unmatchable -> false)
  in
  let match_atoms m xs ys =
    if shapes_agree xs ys then match_atoms m xs ys else None
  in
  let candidate pv =
    if Hash_set.mem bad pv then None
    else
      match Hashtbl.Poly.find occs pv with
      | None | Some [] -> None
      | Some ((ci0, atm0, ins, out) :: _ as os) -> (
          let cis = List.map os ~f:(fun (ci, _, _, _) -> ci) in
          if
            List.length (List.dedup_and_sort ~compare:Int.compare cis)
            <> List.length os
            || not (ExtTerm.is_var out)
          then None
          else
            let y = fst (ExtTerm.let_var out) in
            let rest ci atm =
              let _, _, (ps, ns, _) = arr.(ci) in
              (Set.to_list ps, Set.to_list (Set.remove ns atm))
            in
            let ps0, ns0 = rest ci0 atm0 in
            (* each member's renaming onto the first member *)
            let renamings =
              (* stops at the first member that does not match, whose [None]
                 makes the whole [None]; the matching is pure, so the members
                 after it need not be tried *)
              List.fold_until os ~init:[]
                ~f:(fun acc (ci, atm, _, _) ->
                  let ps, ns = rest ci atm in
                  match
                    Option.bind (mtch Map.Poly.empty atm atm0) ~f:(fun m ->
                        Option.bind (match_atoms m ps ps0) ~f:(fun m ->
                            match_atoms m ns ns0))
                  with
                  | None -> Stop None
                  | Some m -> Continue ((ci, m) :: acc))
                ~finish:(fun acc -> Some (List.rev acc))
            in
            match renamings with
            | None -> None
            | Some renamings -> (
                let members =
                  List.map renamings ~f:(fun (ci, m) ->
                      let _, uni, (_, _, phi) = arr.(ci) in
                      let uni' =
                        Map.Poly.fold uni ~init:Map.Poly.empty
                          ~f:(fun ~key ~data acc ->
                            Map.Poly.set acc
                              ~key:(Option.value ~default:key (Map.Poly.find m key))
                              ~data)
                      in
                      (uni', ExtTerm.rename m phi))
                in
                let r_fvs =
                  Set.Poly.union_list
                    (List.map (ps0 @ ns0) ~f:ExtTerm.fvs_of)
                in
                let t_fvs =
                  Set.Poly.union_list (List.map ins ~f:ExtTerm.fvs_of)
                in
                let d =
                  Set.Poly.of_list
                  @@ List.filter_map ins ~f:(fun a ->
                      if ExtTerm.is_var a then Some (fst (ExtTerm.let_var a))
                      else None)
                in
                let phis = List.map members ~f:snd in
                let phi_fvs =
                  Set.Poly.union_list (List.map phis ~f:ExtTerm.fvs_of)
                in
                let e =
                  Set.diff (Set.remove phi_fvs y)
                    (Set.union d (Map.key_set exi_senv))
                in
                let senv =
                  List.fold members ~init:(Some Map.Poly.empty)
                    ~f:(fun acc (uni, _) ->
                      Option.bind acc ~f:(fun m ->
                          Map.Poly.fold uni ~init:(Some m)
                            ~f:(fun ~key ~data acc ->
                              Option.bind acc ~f:(fun m ->
                                  match Map.Poly.find m key with
                                  | Some s when not (Stdlib.( = ) s data) -> None
                                  | _ -> Some (Map.Poly.set m ~key ~data)))))
                in
                match senv with
                | None -> None
                | Some senv ->
                    if
                      (not (Set.mem r_fvs y))
                      && (not (Set.mem t_fvs y))
                      && Set.is_empty (Set.inter e t_fvs)
                      && Set.is_empty (Set.inter e r_fvs)
                      && Map.Poly.mem senv y
                    then
                      let bound vs =
                        List.map (Set.to_list vs) ~f:(fun v ->
                            (v, Map.Poly.find_exn senv v))
                      in
                      let restored =
                        Logic.BoolTerm.exists (bound (Set.Poly.singleton y))
                        @@ Logic.BoolTerm.forall (bound e)
                        @@ Logic.BoolTerm.and_of phis
                      in
                      let def =
                        Option.bind (Map.Poly.find exi_senv pv) ~f:(fun sort ->
                            witness_choice_def ~sort ~ins ~y
                              ~e_bound:(bound e) ~psi:(Logic.BoolTerm.and_of phis))
                      in
                      Some
                        ( cis,
                          senv,
                          (Set.Poly.of_list ps0, Set.Poly.of_list ns0, restored),
                          def )
                    else None))
  in
  match
    Common.PhaseTime.with_phase "rw-cand" (fun () ->
        Set.find_map fns ~f:(fun pv ->
            Option.map (candidate pv) ~f:(fun c -> (pv, c))))
  with
  | None -> (pcsp, None)
  | Some (pv, (cis, senv, (ps0, ns0, restored), def)) ->
      (* rebuild every formula from its clauses, with the members of the group
         replaced by the restored clause, kept with the first member's
         formula *)
      let first = List.hd_exn cis in
      let replaced = Set.Poly.of_list cis in
      let by_formula =
        List.filter_mapi clauses ~f:(fun ci (fi, uni, (ps, ns, phi)) ->
            if ci = first then Some (fi, (senv, ps0, ns0, restored))
            else if Set.mem replaced ci then None
            else Some (fi, (uni, ps, ns, phi)))
      in
      let phis =
        List.mapi formulas ~f:(fun fi (uni_senv, _) ->
            let cls =
              List.filter_map by_formula ~f:(fun (fi', c) ->
                  if fi = fi' then Some c else None)
            in
            let uni =
              List.fold cls ~init:uni_senv ~f:(fun acc (u, _, _, _) ->
                  Map.Poly.merge_skewed acc u ~combine:(fun ~key:_ a _ -> a))
            in
            (uni, ClauseSet.to_formula (Set.Poly.of_list cls)))
      in
      let params = params_of pcsp in
      let pcsp' =
        match pcsp with
        | Raw _ -> Raw (Set.Poly.of_list phis, params)
        | Cnf _ ->
            Cnf
              ( Set.Poly.of_list
                @@ List.map by_formula ~f:(fun (_, c) -> Clause.canon c),
                params )
      in
      (* the witness leaves the problem here, so its definition is recorded
         now: the printed model must define it, and a definition filled in
         later for an unconstrained predicate ([y = 0]) knows nothing of the
         clauses it came from and violated them *)
      let pcsp' =
        match def with
        | None -> pcsp'
        | Some d ->
            let params = params_of pcsp' in
            update_params pcsp'
              {
                params with
                Params.sol_for_eliminated =
                  Map.Poly.set params.Params.sol_for_eliminated ~key:pv ~data:d;
              }
      in
      (pcsp', Some (pv, Option.is_some def))

(* Returns the problem and the witnesses removed, in order, each with
   whether a definition was recorded for it; one without (its result sort has
   no order [witness_choice_def] can express) can only be answered by saying
   that a witness exists. *)
let restore_witness_universals pcsp =
  let rec go pcsp removed n =
    if n <= 0 then (pcsp, List.rev removed)
    else
      match restore_witness_universal_once pcsp with
      | pcsp', Some r -> go pcsp' (r :: removed) (n - 1)
      | _, None -> (pcsp, List.rev removed)
  in
  go pcsp [] 64

(** assume pcsp is cnf *)
let merge_clauses pcsp =
  let mk_flag =
    Set.to_list
    >> List.map ~f:ExtTerm.pvar_of_atom
    >> List.sort ~compare:Stdlib.compare
  in
  let sorted_atms =
    Set.to_list
    >> List.sort ~compare:(fun atm1 atm2 ->
        let p1 = ExtTerm.pvar_of_atom atm1 in
        let p2 = ExtTerm.pvar_of_atom atm2 in
        Stdlib.compare p1 p2)
  in
  let unify_atm atm1 atm2 =
    let p1, args1 = ExtTerm.let_var_app atm1 in
    let p2, args2 = ExtTerm.let_var_app atm2 in
    if Stdlib.(p1 = p2) then
      let tvars1 = List.map args1 ~f:(ExtTerm.let_var >> fst) in
      let tvars2 = List.map args2 ~f:(ExtTerm.let_var >> fst) in
      Map.Poly.of_alist_exn @@ List.zip_exn tvars1 tvars2
    else Map.Poly.empty
  in
  let senv = senv_of pcsp in
  clauses_of pcsp
  |> Set.Poly.map ~f:(Clause.refresh_tvar >> Clause.refresh_pvar_args senv)
  |> Set.to_list
  |> List.map ~f:(fun (uni_senv, ps, ns, phi) ->
      ((mk_flag ps, mk_flag ns), (uni_senv, sorted_atms ps, sorted_atms ns, phi)))
  |> List.classify (fun (flag1, _) (flag2, _) -> Stdlib.(flag1 = flag2))
  |> List.concat_map ~f:(fun cls ->
      let flag_head, flag_body = fst @@ List.hd_exn cls in
      let cls = List.map ~f:snd cls in
      if
        List.length cls <= 1
        || List.length flag_head <> Set.length (Set.Poly.of_list flag_head)
        || List.length flag_body <> Set.length (Set.Poly.of_list flag_body)
      then cls
      else
        let uni_senvs, ps, ns, phiss =
          List.fold cls ~init:([], [], [], [])
            ~f:(fun (uni_senvs, ps, ns, phis) (uni_senv0, ps0, ns0, phi0) ->
              if List.is_empty uni_senvs then ([ uni_senv0 ], ps0, ns0, [ phi0 ])
              else
                let subst =
                  Map.force_merge_list
                  @@ List.map2_exn (ps0 @ ns0) (ps @ ns) ~f:unify_atm
                in
                ( uni_senv0 :: uni_senvs,
                  ps,
                  ns,
                  ExtTerm.rename subst phi0 :: phis ))
        in
        [ (Map.force_merge_list uni_senvs, ps, ns, ExtTerm.and_of phiss) ])
  |> List.map ~f:(fun (uni_senv, ps, ns, phi) ->
      (uni_senv, Set.Poly.of_list ps, Set.Poly.of_list ns, phi))
  |> Set.Poly.of_list
  |> of_clauses ~params:(params_of pcsp)

let is_qualified_partial_solution ~print pvars_the_target_pvar_depends_on
    target_pvars violated_non_query_clauses =
  not
  @@ Set.exists violated_non_query_clauses
       ~f:
         (Clause.must_be_satisfied ~print target_pvars
            pvars_the_target_pvar_depends_on)

let check_valid is_valid pcsp sol =
  Set.for_all (formulas_of pcsp) ~f:(fun (uni_senv, phi) ->
      let phi' = Term.subst sol phi in
      let res = is_valid uni_senv phi' in
      (*if not res then
        print_endline @@ sprintf "before: %s\nafter: %s"
          (LogicOld.Formula.str_of @@
           ExtTerm.to_old_fml (senv_of pcsp) uni_senv phi)
          (LogicOld.Formula.str_of @@
           ExtTerm.to_old_fml (senv_of pcsp) uni_senv phi');*)
      res)

(* [find_invalid check pcsp sol]: [check_valid] that keeps the first failure.
   [check uni_senv phi'] is [None] when [phi'] (a constraint of [pcsp] with
   [sol] substituted, its universals typed by [uni_senv]) holds and [Some e]
   otherwise; the result is [Some (uni_senv, phi', e)] for the first
   constraint whose check fails, [None] when every check holds.
   Guarantee: [check] is called on exactly the constraints, and in exactly the
   order, on which [check_valid (fun u p -> Option.is_none (check u p)) pcsp
   sol] calls its [is_valid] (the same [Set.for_all], stopping at the same
   failure), so [Option.is_none (find_invalid check pcsp sol)] is that
   [check_valid]'s answer with the same calls made. *)
let find_invalid check pcsp sol =
  let failure = ref None in
  ignore
    (Set.for_all (formulas_of pcsp) ~f:(fun (uni_senv, phi) ->
         let phi' = Term.subst sol phi in
         match check uni_senv phi' with
         | None -> true
         | Some e ->
             failure := Some (uni_senv, phi', e);
             false)
      : bool);
  !failure

(* On unless a caller switches it off for the process (PCSat's
   [onepoint_constructor_binders] = false): before [make] skolemises an existential
   (in negation normal form) that has an unknown under it, remove each of its
   bound variables that a conjunct of its body determines through constructor
   applications, by [elim_constructor_points]. *)
let onepoint_constructor_binders = ref true

(* Off unless a caller switches it on for the process (PCSat, when its
   preprocessor's [clauses.merge_pointwise_universals] is on): before [make]
   skolemises, the clause in negation normal form is given the exact
   sequence rewrites the preprocessor applies to the existentials it still
   sees -- singleton element reads ([Evaluator.read_singleton_elements]), the
   elimination of pointwise-defined sequence existentials with merged
   universals and split concatenation reads
   ([Evaluator.eliminate_pointwise_defined_sequences ~merge_universals]), and
   the elimination of sequence existentials read only through their length
   ([Evaluator.elim_seq_existentials]) -- each equivalent to its input in
   every model, so the clause keeps its meaning and an existential they
   remove gets no witness predicate.  Why here: an existential with an
   unknown under it is skolemised by [make], before any preprocessing, and a
   sequence-valued witness predicate is one no template family covers; an
   iterator's preservation obligation reads its produced prefix [s] only
   through [s ++ [e1] ++ [e2]] beside the loop's unknowns, and reached the
   solver as such a witness. *)
let pointwise_before_skolem = ref false (* global-ok: a per-process reader switch *)

(* [pointwise_pre_skolem phi]: [phi] (negation normal form) with the rewrites
   [pointwise_before_skolem] names applied, in negation normal form again;
   physically [phi] when none acts.  Side conditions are validity questions
   under a resource limit and no wall clock, read only when proved, with the
   unknowns' applications abstracted. *)
let pointwise_pre_skolem phi =
  (* An unknown's application in a side condition is replaced by a fresh
     Boolean variable per occurrence before the question is asked: valid so
     abstracted, the condition holds under every interpretation of the
     unknowns, which is what the rewrites' proofs (per model, with the
     unknowns' interpretations fixed) ask of it.  Why: an adapter's
     per-position condition applies the closure's unknown to the element read,
     and outside the range its guard alone makes it hold. *)
  let abstract_unknowns psi =
    LogicOld.Formula.map_atom psi ~f:(function
      | LogicOld.Atom.App
          ((LogicOld.Predicate.Var _ | LogicOld.Predicate.Fixpoint _), _, _) ->
          LogicOld.Formula.of_bool_var
            (Ident.mk_fresh_tvar ~prefix:(Some "#pvabs") ())
      | atom -> LogicOld.Formula.mk_atom atom)
  in
  let valid psi =
    let psi = abstract_unknowns psi in
    match
      Z3Smt.Z3interface.with_rlimit (Some 2_000_000) (fun () ->
          Z3Smt.Z3interface.check_valid ~timeout:None ~id:None
            (LogicOld.get_fenv ()) psi)
    with
    | `Valid -> true
    | _ -> false
    | exception exn_ when not (Common.Timer.is_async exn_) -> false
  in
  let phi1, singles = Evaluator.read_singleton_elements phi in
  let splits = ref 0 in
  let phi2, eliminated =
    Evaluator.eliminate_pointwise_defined_sequences ~merge_universals:true
      ~on_concat_split:(fun () -> incr splits)
      ~valid phi1
  in
  let phi3 =
    if singles = 0 && eliminated = 0 then phi
    else (
      if singles > 0 then
        Common.PhaseTime.event "pre-skolem/singleton-element-reads";
      for _ = 1 to eliminated do
        Common.PhaseTime.event "pre-skolem/pointwise-seq-eliminated"
      done;
      for _ = 1 to !splits do
        Common.PhaseTime.event "pre-skolem/pointwise-concat-read-split"
      done;
      LogicOld.Formula.nnf_of (Evaluator.elim_seq_existentials phi2))
  in
  (* the one-point rule over every binder, without the single-constructor
     binder split ([Evaluator.elim_onepoint_and_split_binders] with
     [keep_single_cons_binders] set; equivalent to its input in every model),
     kept only when it leaves fewer existentially quantified variables than
     it found: an existential [x] with a conjunct [x = t], [t] free of [x], is
     replaced by [t] before it can become a witness predicate.  Either form is
     the same formula in every model, so choosing by the count is exact.
     Why: an iterator's preservation obligation binds the next items, the
     next state and the closure's states, most of them fixed by such an
     equation once the produced prefix is gone, and each left standing is
     one more witness atom in every resolvent of the clause.  The split is
     not applied unconditionally: it turns one tuple witness into one per
     field, and taken everywhere it raised the witness count (111 to 126 over
     a map client's 168 clauses); it is taken below only where it ends with
     fewer existentials. *)
  let rec existentials pol phi =
    let open LogicOld.Formula in
    match phi with
    | Atom _ | LetRec _ -> 0
    | UnaryOp (Not, p, _) -> existentials (not pol) p
    | BinaryOp (Imply, p, q, _) -> existentials (not pol) p + existentials pol q
    | BinaryOp (_, p, q, _) -> existentials pol p + existentials pol q
    | Bind (Exists, senv, p, _) ->
        (if pol then List.length senv else 0) + existentials pol p
    | Bind (Forall, senv, p, _) ->
        (if pol then 0 else List.length senv) + existentials pol p
    | Bind (_, _, p, _) -> existentials pol p
    | LetFormula (_, _, _, p, _) -> existentials pol p
  in
  if Option.is_some (Sys.getenv "COAR_PRESKOLEM_NO_ONEPOINT") then
    (* a diagnostic, for comparing the witnesses made without this step *)
    phi3
  else
    let onepoint ~split =
      Evaluator.with_keep_single_cons_binders (not split) (fun () ->
          LogicOld.Formula.nnf_of
            (Evaluator.elim_onepoint_and_split_binders phi3))
    in
    let n3 = existentials true phi3 in
    let phi4 = onepoint ~split:false in
    let n4 = existentials true phi4 in
    (* with the single-constructor binder split as well, kept only when it
       leaves fewer existentials than without it: a tuple witness whose
       fields are each fixed by an equation (an iterator's next state) goes
       entirely, while a split whose fields stay is not taken *)
    let phi5, n5 =
      if Option.is_some (Sys.getenv "COAR_PRESKOLEM_NO_SPLIT") then
        (* a diagnostic, for comparing the witnesses made without it *)
        (phi4, n4)
      else
        let phi5 = onepoint ~split:true in
        (phi5, existentials true phi5)
    in
    if n5 < n4 && n5 < n3 then (
      Common.PhaseTime.event "pre-skolem/onepoint-split";
      phi5)
    else if n4 < n3 then (
      Common.PhaseTime.event "pre-skolem/onepoint";
      phi4)
    else phi3

(* [solve_constructor_point x lhs rhs]: when [rhs] contains [x] only along one
   path of constructor applications of inductive datatypes, ending at [x]
   itself, and [lhs] does not contain [x]: [Some (s, guards)] such that
   [lhs = rhs] is equivalent, in every model of the background theory, to
   [x = s /\ guards], where [s] reads [x]'s position off [lhs] by selectors and
   [guards] are the testers of the constructors on the path (left out for a
   datatype with one constructor) and the equations of the other fields.
   Neither [s] nor a guard contains [x] (each application on the path has
   exactly one field containing [x]).  The shared recogniser
   [OnePointRule.solve_constructor_point] with [~one_field:true]; its
   comment states why the equivalence holds. *)
let solve_constructor_point x lhs rhs =
  OnePointRule.solve_constructor_point ~one_field:true x lhs rhs

(* The one-point rule through constructors, applied to every existential of a
   formula in negation normal form that has an unknown under it.

   Contract: the result is equivalent to the input in every model of the
   background theory, has the same free variables and the same unknowns, and
   is in negation normal form.  For a block [exists xs. c1 /\ .. /\ cm], a
   conjunct [ci] that is an equation [u = t] (either way round) with [u] free
   of [x] and [t] containing [x] along one constructor path is rewritten by
   [solve_constructor_point] into [x = s /\ guards]; then [exists x. x = s /\
   phi] is [phi[s/x]] since [s] does not contain [x].  Variables of the block
   other than [x] may occur in [u], [s] and the guards: they stay bound.

   Why it exists: an existential in effect over an unknown is skolemised into a
   functional predicate, and one functional predicate in a problem keeps every
   pass that requires ordinary unknowns from running at all (the Houdini
   pre-pass among them).  A front end writes a match on an enum as
   [forall q. v = C(q) => phi(q)] in a clause body, an existential in effect
   whose witness the theory already fixes as the field of [v]; no witness has
   to be synthesised for it. *)
let elim_constructor_points phi =
  let open LogicOld in
  let point_of xs conjunct =
    match conjunct with
    | Formula.Atom (Atom.App (Predicate.Psym T_bool.Eq, [ t1; t2 ], _), _) ->
        List.find_map xs ~f:(fun (x, _) ->
            let occurs t = Set.mem (Evaluator.scalar_occurrences_of_term t) x in
            let try_ lhs rhs =
              if occurs lhs then None
              else
                Option.map (solve_constructor_point x lhs rhs)
                  ~f:(fun (s, guards) -> (x, s, guards))
            in
            match try_ t1 t2 with Some r -> Some r | None -> try_ t2 t1)
    | _ -> None
  in
  let rec reduce xs conjuncts =
    let rec pick seen = function
      | [] -> None
      | c :: rest -> (
          match point_of xs c with
          | Some (x, s, guards) -> Some (x, s, guards, List.rev_append seen rest)
          | None -> pick (c :: seen) rest)
    in
    match pick [] conjuncts with
    | None -> (xs, conjuncts)
    | Some (x, s, guards, rest) ->
        let sub = Map.Poly.singleton x s in
        reduce
          (List.filter xs ~f:(fst >> Fn.non (Ident.tvar_equal x)))
          (guards @ List.map rest ~f:(Formula.subst sub))
  in
  let rec aux = function
    | Formula.UnaryOp (op, p, info) -> Formula.mk_unop ~info op (aux p)
    | Formula.BinaryOp (op, p1, p2, info) ->
        Formula.mk_binop ~info op (aux p1) (aux p2)
    | Formula.Bind (Formula.Exists, xs, body, info)
      when not (Set.is_empty (Formula.pvs_of body)) -> (
        let xs', conjuncts = reduce xs (Formula.conjuncts_list_of body) in
        let body' =
          if List.length xs' = List.length xs then body
          else Formula.and_of conjuncts
        in
        let body' = aux body' in
        match xs' with
        | [] -> body'
        | _ -> Formula.mk_bind ~info Formula.Exists xs' body')
    | Formula.Bind (b, xs, body, info) -> Formula.mk_bind ~info b xs (aux body)
    | Formula.LetFormula (v, s, d, body, info) ->
        Formula.mk_let_formula ~info v s d (aux body)
    | phi -> phi
  in
  aux phi

(* Off unless a caller switches it on for the process (PCSat's
   [reader.skolem_body_variables_only]): a head existential's witness takes only
   the universals its body mentions, beside the universal functions a dependency
   set can name ([LogicOld.Formula.skolemize]'s [body_variables_only]). *)
let skolem_body_variables_only = ref false

let make ?(skolem_pred = false) ?(prefix = None) phis (envs : SMT.Problem.envs)
    =
  let _uni_senv = of_old_sort_env_map envs.uni_senv in
  let exi_senv = of_old_sort_env_map envs.exi_senv in
  let fenv =
    let size_fenv =
      Z3Smt.Z3interface.generated_size_function_map
      @@ List.map ~f:LogicOld.Datatype.size_fun_of
      @@ LogicOld.Datatype.with_reached_instances
      @@ List.filter (Map.Poly.data envs.dtenv) ~f:(fun dt ->
          (* an abbreviation ([type 'a q = 'a list ref]) has no constructors
             to measure: its uses are the sort it abbreviates *)
          (not (LogicOld.Datatype.is_alias dt))
          && not (LogicOld.Datatype.is_poly dt)
          (*ToDo: generate size functions for polymorphic datatypes*))
    in
    Map.force_merge size_fenv
    @@ Map.Poly.filter envs.fenv ~f:Quintuple.fth (*ToDo*)
  in
  Map.Poly.iteri envs.dtenv ~f:(fun ~key ~data ->
      if LogicOld.Datatype.is_undef data then
        let sort = LogicOld.T_dt.SUS (key, LogicOld.Datatype.params_of data) in
        (* registers the sort's dummy under the one name every producer of
           it uses (ToDo: unnecessary?) *)
        ignore (LogicOld.T_dt.mk_dummy sort : LogicOld.Term.t));
  LogicOld.update_dtenv envs.dtenv;
  LogicOld.update_fenv fenv;
  (* Which universals a head existential's witness may see.  The clause's
     universals are in scope at the existential and a witness may in general
     depend on all of them -- without that, an input whose witness must depend
     on one is refuted although it is satisfiable.  But an unknown declared with
     a *dependency set* may see only the universal functions in it, and the
     witness is an element of that unknown's extension, which depends on nothing
     else; so a witness chosen as a function of the dependency set always
     exists.  Letting it see more is exact too: skolemising at the full arity
     of the clause is equisatisfiable, and the unknown's own arguments do not
     change, since an elimination step closes over a universal as a variable
     bound in the clause -- so the filter narrows the space the witness is
     searched in, not the answer.  (An earlier reading, that seeing more
     solved the problem with the dependency enlarged and lost [sat]'s
     transfer, was wrong: no verdict moved when the filter was added.)  The
     filter decides only for the
     universals the existential's body does not mention ([Formula.skolemize]
     keeps every one it does): a body that reads a universal outside the
     dependency set -- [exists y. P(y) /\ X(y)], or a written body
     [forall a. X(a) => K(a)], which is [exists a. X(a) /\ not K(a)] here --
     needs a witness that follows it, and filtering it out was a stronger
     problem whose [unsat] does not transfer back.

     Only the universals a dependency set can name are filtered -- the
     Bool-valued universal functions, which is the same set the parser draws a
     default dependency from -- so an ordinary declared variable and a non-Bool
     universal stay available to every witness.  An unknown with no recorded
     dependency set sees everything, which is what it means to have none, so a
     system that declares none is untouched. *)
  let candidates =
    Set.Poly.of_list @@ List.map ~f:fst
    @@ List.filter (Map.Poly.to_alist envs.uni_senv)
         ~f:(fst >> Map.Poly.mem envs.kind_map)
  in
  (* the universal functions a dependency set can name stay visible to a witness
     whether or not its body mentions them: which of them a witness may read is
     [dep_filter]'s decision, made from the unknowns under the existential *)
  let always_visible = Set.mem candidates in
  let dep_filter =
    if Map.Poly.is_empty envs.dep_map || Set.is_empty candidates then
      fun _ args -> args
    else fun pvs args ->
      if Set.is_empty pvs then args
      else
        let allowed =
          Set.Poly.union_list @@ Set.to_list
          @@ Set.Poly.map pvs ~f:(fun pv ->
              match
                Map.Poly.find envs.dep_map (Ident.pvar_to_tvar pv)
              with
              | Some deps -> Set.Poly.of_list @@ List.map deps ~f:fst
              | None -> candidates)
        in
        List.filter args ~f:(fun (x, _) ->
            (not (Set.mem candidates x)) || Set.mem allowed x)
  in
  let fsenvs, phis =
    Common.PhaseTime.with_phase "skolemize" @@ fun () ->
    List.unzip
    @@ List.rev_map phis ~f:(fun phi ->
        let phi =
          Common.PhaseTime.with_phase "aconv" @@ fun () ->
          LogicOld.Formula.aconv_tvar ~prefix @@ LogicOld.Formula.nnf_of phi
        in
        let phi =
          Common.PhaseTime.with_phase "onepoint" @@ fun () ->
          if
            Common.ReaderPolicy.value ~legacy:!onepoint_constructor_binders
              (fun p -> p.onepoint_constructor_binders)
          then elim_constructor_points phi
          else phi
        in
        let phi =
          if
            Common.ReaderPolicy.value ~legacy:!pointwise_before_skolem
              (fun p -> p.pointwise_before_skolem)
          then
            Common.PhaseTime.with_phase "pointwise" @@ fun () ->
            pointwise_pre_skolem phi
          else phi
        in
        let _, fsenv, phi =
          (* the clause's universals -- the free term variables of the assertion,
             among them the array-sorted variable a universally quantified
             function is encoded as and any universal constant -- are in scope at
             every existential in it, so a witness may depend on them and they go
             (or, with [skolem_body_variables_only], those its body mentions go)
             into the Skolem function's arguments.  Without
             them the witness is forced uniform in the universals: an input whose
             witness must depend on one (pick an element of the universal
             predicate's extension) is then refuted although it is satisfiable. *)
          let uni_senv =
            Common.PhaseTime.with_phase "senv" @@ fun () ->
            Map.of_set_exn
            @@ Set.filter ~f:(fst >> Map.Poly.mem exi_senv >> not)
            @@ LogicOld.Formula.term_sort_env_of phi
          in
          (* [only_impure] is the line between the two things an existential
             here can be, and it is not a placeholder.  The formula is in
             negation normal form, so an existential at this point is any
             quantifier that is existential IN EFFECT -- a written [exists] in
             a positive position, and equally a written [forall] in a clause
             BODY, since [(forall y. phi) => H] is [(exists y. not phi) or H].
             When an unknown occurs under it the solver must supply a witness,
             so it is skolemised and the witness becomes a functional predicate
             (an equisatisfiable translation into predicate constraints with
             kinds).  When no unknown occurs under it -- only universal symbols
             and theory atoms -- it is an ordinary quantified CONSTRAINT: the
             constraint language admits it and it is passed to the SMT solver
             as it stands, so skolemising it would invent a witness predicate
             for something no one has to witness.  The two cases are identical
             in the syntax and differ only in what [pvs_of] finds. *)
          Common.PhaseTime.with_phase "skolem" @@ fun () ->
          LogicOld.Formula.skolemize ~dep_filter
            ~body_variables_only:
              (Common.ReaderPolicy.value ~legacy:!skolem_body_variables_only
                 (fun p -> p.skolem_body_variables_only))
            ~always_visible
            ~uni_senv
            ~use_fn_pred:skolem_pred ~only_impure:true phi
        in
        (* counted under the phase account: the witness predicates made
           for this clause *)
        if !Common.PhaseTime.on then (
          let n = Map.Poly.length fsenv in
          Common.PhaseTime.add "skolem-witnesses-per-clause" (Float.of_int n);
          if n > 0 then
            Common.PhaseTime.event
              (if n < 5 then "skolem-witnesses/01-04"
               else if n < 10 then "skolem-witnesses/05-09"
               else if n < 20 then "skolem-witnesses/10-19"
               else "skolem-witnesses/20+"));
        let fsenv = of_old_sort_env_map fsenv in
        let uni_senv =
          Common.PhaseTime.with_phase "senv2" @@ fun () ->
          let senv =
            Set.filter ~f:(fst >> Map.Poly.mem fsenv >> not)
            @@ Set.filter ~f:(fst >> Map.Poly.mem exi_senv >> not)
            @@ LogicOld.Formula.sort_env_of phi
          in
          try Map.of_set_exn senv
          with e ->
            eprintf "%s\n%!"
              (LogicOld.str_of_sort_env_list LogicOld.Term.str_of_sort
              @@ Set.to_list senv);
            raise e
        in
        (fsenv, (uni_senv, phi)))
  in
  if false then
    List.iter phis ~f:(fun (_, phi) ->
        print_endline ("phi: " ^ LogicOld.Formula.str_of phi));
  let kind_map =
    List.fold fsenvs ~init:envs.kind_map ~f:(fun kinds fsenv ->
        Map.Poly.fold fsenv ~init:kinds ~f:(fun ~key ~data kinds ->
            let kind =
              if skolem_pred then Kind.FN
              else if ExtTerm.is_real_sort @@ Sort.ret_of data then Kind.RealFun
              else Kind.IntFun
            in
            Kind.add_kind key kind kinds))
  in
  let params =
    Common.PhaseTime.with_phase "params" @@ fun () ->
    Params.make ~kind_map ~fenv
      ~declared_measures:(LogicOld.get_declared_measures ()) ~dtenv:envs.dtenv
      ~candidate_atoms:envs.candidates
    @@ Map.force_merge_list (exi_senv :: fsenvs)
  in
  (* The datatypes the formulas mention, collected from the formulas as they
     are here rather than from their conversion: [update_params_dtenv] converts
     every formula back to this representation only to collect them, and on a
     generated input of thousands of clauses that conversion and the walk over
     its fresh copies of every datatype took longer than the rest of this
     function.  The conversion keeps every term's sort and every datatype
     symbol, so both collect the same datatypes. *)
  let dtenv =
    Common.PhaseTime.with_phase "dtenv" @@ fun () ->
    LogicOld.DTEnv.force_merge envs.dtenv
    @@ LogicOld.DTEnv.of_formulas (List.map phis ~f:snd)
  in
  (* one datatype-conversion scope for all the formulas: each datatype is then
     converted once instead of once per occurrence, and the converted formulas
     share the images *)
  let pcsp =
    Common.PhaseTime.with_phase "convert" @@ fun () ->
    ExtTerm.with_shared_datatype_conversion @@ fun () ->
    Set.Poly.of_list phis |> of_old_formulas ~params
  in
  update_params pcsp { (params_of pcsp) with dtenv }
(*|> normalize*)

module V = struct
  type t = Ident.tvar option

  let compare v1 v2 =
    match (v1, v2) with
    | None, None -> 0
    | None, Some _ -> 1
    | Some _, None -> -1
    | Some v1, Some v2 -> Ident.tvar_compare v1 v2

  let equal v1 v2 =
    match (v1, v2) with
    | None, None -> true
    | None, Some _ -> false
    | Some _, None -> false
    | Some v1, Some v2 -> Ident.tvar_equal v1 v2

  let hash = Hashtbl.hash
end

module G = Persistent.Digraph.ConcreteBidirectional (V)

module Dot = Graph.Graphviz.Dot (struct
  include G

  let graph_attributes _ = []
  let default_vertex_attributes _ = []
  let name_of_false = "__false__"

  let vertex_name = function
    | None -> name_of_false
    | Some v ->
        let name = Ident.name_of_tvar v in
        assert (Stdlib.(name <> name_of_false));
        name

  let vertex_attributes _ = []
  let get_subgraph _ = None
  let default_edge_attributes _ = []
  let edge_attributes _ = []
end)

let dep_graph_of_chc =
  clauses_of
  >> Set.fold ~init:G.empty ~f:(fun g (_, ps, ns, _) ->
      match Set.to_list ps with
      | [] ->
          Set.fold ~init:g ns ~f:(fun g t ->
              let src = Option.return @@ Term.pvar_of_atom t in
              G.add_edge g src None)
      | [ t ] ->
          let des = Option.return @@ Term.pvar_of_atom t in
          Set.fold ~init:g ns ~f:(fun g t ->
              let src = Option.return @@ Term.pvar_of_atom t in
              G.add_edge g src des)
      | _ ->
          (*ToDo*)
          Set.fold ~init:g ps ~f:(fun g t ->
              let des = Option.return @@ Term.pvar_of_atom t in
              Set.fold ~init:g ns ~f:(fun g t ->
                  let src = Option.return @@ Term.pvar_of_atom t in
                  G.add_edge g src des)))

let output_graph = Dot.output_graph

let str_of_graph g =
  let buffer = Format.stdbuf in
  Buffer.clear buffer;
  Dot.fprint_graph Format.str_formatter g;
  Buffer.contents buffer
