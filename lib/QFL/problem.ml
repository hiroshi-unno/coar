open Core
open Common
open Common.Ext
open Ast
open Ast.LogicOld

(* ToDo *)
module Debug = Debug.Make ((val Debug.Config.disable))

type kind = LB | UB

(* [Finite { params; left; name; args }]: [forall params. left => name args <
   oo], written so in [.qhes].  Its meaning: the least solution of the system
   is finite at every state the query names.  It is defined before [check] so
   that a record expression or field of [check] and [dist_check] is read as
   before (the type checker takes the last type declaring a label). *)
type finite = {
  params : sort_env_list;
  left : Formula.t option;
  name : Ident.tvar;
  args : Term.t list;
}

(* A bound query [check] states
     [exists eparams. econstr /\ forall params. left => name args R bound]
   with [R] one of [<=], [<], [>=], [>] ([kind], [strict]).  The existential
   parameters [eparams] are chosen by the solver (parameter synthesis: some
   values satisfying [econstr] make the bound hold at every instance of the
   universal ones); the universal parameters [params] range over every value
   satisfying the precondition [left].  The two quantifiers are different
   questions and neither is read as the other.  The existential ones are
   outermost: one choice serves every instance.  With [eparams = []] and
   [econstr = true] the query is the universal bound query.  The almost-sure
   satisfaction of an omega-regular property, once a separate query, is the
   lower bound [F e >= 1]. *)
type check = {
  eparams : sort_env_list;
  econstr : Formula.t;
  params : sort_env_list;
  left : Formula.t option;
  kind : kind;
  name : Ident.tvar;
  args : Term.t list;
  bound : Term.t;
  strict : bool;
}

type dist_check = {
  name : Ident.tvar;
  args : Term.t list;
  params : sort_env_list;
  bound : Formula.t;
}

type query =
  | Check (* bounds checking *) of check
  | DistCheck (* distribution bounds checking *) of dist_check
  | Finite (* finiteness of the least solution at the query's states *) of finite

type t = { preds : Pred.t list; query : query }
type solution = Valid | Invalid | Unknown | Timeout

let make preds query = { preds; query }

(* [check_of_finite f]: the upper-bound check whose obligations, with the
   query's own obligation dropped, are what a finiteness query asks: a
   pre-fixpoint with real (so finite) values at every state the obligations
   range over bounds the least solution there (Park).  [bound] is a
   placeholder ([0]) that no obligation reads; only a caller that drops the
   query's obligation may use this record. *)
let check_of_finite (f : finite) : check =
  {
    eparams = [];
    econstr = Formula.mk_true ();
    params = f.params;
    left = f.left;
    kind = UB;
    name = f.name;
    args = f.args;
    bound = T_real.rzero ();
    strict = false;
  }

let finite_of_check (c : check) : finite =
  { params = c.params; left = c.left; name = c.name; args = c.args }

let flip_solution = function Valid -> Invalid | Invalid -> Valid | x -> x

(* [has_eparams q]: the query has existential parameters or a constraint on
   them *)
let has_eparams (q : check) =
  (not (List.is_empty q.eparams)) || not (Formula.is_true q.econstr)

let formula_of_query = function
  | Check query ->
      let right =
        (if query.strict then
           match query.kind with LB -> Formula.lt | UB -> Formula.gt
         else match query.kind with LB -> Formula.leq | UB -> Formula.geq)
          query.bound
          (Term.mk_fvar_app query.name
             (List.map query.args ~f:(Fn.const T_real.SReal))
             T_real.SReal query.args)
      in
      let body =
        match query.left with
        | None -> right
        | Some left -> Formula.mk_imply left right
      in
      let univ =
        if List.is_empty query.params then body
        else Formula.forall query.params body
      in
      if not (has_eparams query) then univ
      else
        Formula.exists query.eparams
          (if Formula.is_true query.econstr then univ
           else Formula.mk_and query.econstr univ)
  | DistCheck _ -> failwith "DistCheck not implemented"
  | Finite _ ->
      Common.Refusal.refuse
        "a finiteness query (< oo) is not a first-order formula"

let simplify_formula phi = Evaluator.simplify @@ Normalizer.normalize phi

let imply_antecedents antecedents concl =
  match antecedents with
  | [] -> [ concl ]
  | _ ->
      let antecedent = simplify_formula @@ Formula.and_of @@ List.rev antecedents in
      if Formula.is_false antecedent then []
      else if Formula.is_true antecedent then [ concl ]
      else [ Formula.mk_imply antecedent concl ]

let rec nonnegative_formulas_of_term ?(antecedents = []) term =
  match term with
  | Term.FunApp (T_bool.IfThenElse, [ cond; then_; else_ ], _) ->
      let cond = Formula.of_bool_term cond in
      nonnegative_formulas_of_term ~antecedents:(cond :: antecedents) then_
      @ nonnegative_formulas_of_term
          ~antecedents:(Formula.mk_neg cond :: antecedents)
          else_
  | term -> imply_antecedents antecedents (Formula.geq term (T_real.rzero ()))

let nonnegative_formulas_of_fsub fsub pred_sub =
  Map.Poly.to_alist fsub
  |> List.concat_map ~f:(fun (_, (_, body)) ->
         nonnegative_formulas_of_term @@ Term.subst_funcs pred_sub body)

(* [min]/[max] in a body are applications of a *function variable* of sort
   real -> real -> real, which SMT-LIB cannot declare, so every constraint
   builder eliminates them from the raw body before substituting templates
   into it -- [Term.elim_min_max_list] returns one body per branch and the
   caller conjoins them, which is what [min b1 b2 >= 0] means.  Omitting that
   here let a [min] reach the generated entailment as a universally quantified
   arrow-sorted variable, and the run died in the SMT-LIB printer with
   "[str_of_sort] unsupported sort: real -> real -> real" instead of answering
   (two of the benchmarks a paper's artifact script runs). *)
let nonnegative_formulas_of_fsub_with_preds preds fsub pred_sub =
  Map.Poly.to_alist fsub
  |> List.concat_map ~f:(fun (name, (_, body)) ->
         let arg_constrs =
           match List.find preds ~f:(fun pred -> Ident.tvar_equal pred.Pred.name name) with
           | Some pred -> pred.arg_constrs
           | None -> []
         in
         Term.elim_min_max_list body
         |> List.concat_map ~f:(fun body ->
                nonnegative_formulas_of_term ~antecedents:arg_constrs
                @@ Term.subst_funcs pred_sub body))

let str_of_solution = function
  | Valid -> "valid"
  | Invalid -> "invalid"
  | Unknown -> "unknown"
  | Timeout -> "timeout"

let str_of_query ?(fsub = None) = function
  | Check query -> (
      let q = formula_of_query (Check query) in
      Formula.str_of
      @@ match fsub with None -> q | Some fsub -> Formula.subst_funcs fsub q)
  | Finite (f : finite) ->
      let head =
        sprintf "%s < oo"
          (Term.str_of
             (Term.mk_fvar_app f.name
                (List.map f.args ~f:(Fn.const T_real.SReal))
                T_real.SReal f.args))
      in
      let body =
        match f.left with
        | None -> head
        | Some left -> sprintf "%s => %s" (Formula.str_of left) head
      in
      if List.is_empty f.params then body
      else
        sprintf "forall %s. %s"
          (str_of_sort_env_list Term.str_of_sort f.params)
          body
  | DistCheck query ->
      let dist =
        Term.mk_fvar_app query.name
          (List.map query.args ~f:(fun t -> Term.sort_of t))
          T_real.SReal query.args
      in
      sprintf "dist (%s) ensures %s -> (%s)" (Term.str_of dist)
        (str_of_sort_env_list Term.str_of_sort query.params)
        (Formula.str_of query.bound)

let str_of ?(fsub = None) qfl =
  sprintf "%s\ns.t.\n%s"
    (str_of_query ~fsub qfl.query)
    (Pred.str_of_list qfl.preds)

let has_only_mu qfl =
  List.for_all ~f:(fun pred -> Stdlib.( = ) pred.kind Predicate.Mu) qfl.preds

let has_only_nu qfl =
  List.for_all ~f:(fun pred -> Stdlib.( = ) pred.kind Predicate.Nu) qfl.preds

let size_of qfl = List.length qfl.preds

let depth_of qfl =
  List.fold ~init:1 qfl.preds ~f:(fun lv pred ->
      match pred.kind with
      | Predicate.Mu -> if lv % 2 = 1 then lv else lv + 1
      | Predicate.Nu -> if lv % 2 = 0 then lv else lv + 1
      | Predicate.MuOrNu -> failwith "depth_of")

let level_of qfl tvar =
  let lv, found =
    List.fold ~init:(1, false) qfl.preds ~f:(fun (lv, found) pred ->
        if found then (lv, found)
        else
          let lv' =
            match pred.kind with
            | Predicate.Mu -> if lv % 2 = 1 then lv else lv + 1
            | Predicate.Nu -> if lv % 2 = 0 then lv else lv + 1
            | Predicate.MuOrNu -> failwith "level_of"
          in
          if Ident.tvar_equal tvar pred.name then (lv', true) else (lv', false))
  in
  if found then lv else failwith "level_of: not found"

let simplify_query = function
  | Check query ->
      Check
        {
          query with
          bound = Evaluator.simplify_term query.bound;
          econstr = Evaluator.simplify query.econstr;
        }
  | DistCheck query ->
      DistCheck
        {
          name = query.name;
          args = List.map query.args ~f:Evaluator.simplify_term;
          params = query.params;
          bound = Evaluator.simplify query.bound;
        }
  | Finite f -> Finite f

let simplify qfl =
  {
    preds = List.map ~f:Pred.simplify qfl.preds;
    query = simplify_query qfl.query;
  }

let fvars_of pred =
  Set.Poly.filter_map (Term.fvar_apps_of pred.Pred.body) ~f:(function
    | Term.FunApp (LogicOld.FVar (f, _, _), _, _) -> Some f
    | _ -> None)

(* [keep pred]: [pred] is never inlined (default: none is kept).  A caller
   whose bodies carry a free variable that stands for a universally quantified
   choice keeps those bodies as equations: inlining one under another body's
   integral would move the quantifier outside the integral. *)
let unfold ?(keep = fun _ -> false) qfl =
  let fvars = Set.Poly.of_list @@ Pred.pvars_of_list qfl.preds in
  let fs =
    Set.inter fvars @@ Set.Poly.union_list
    @@ List.map qfl.preds ~f:(fun pred -> Pred.fvs_of pred)
  in
  let preds, funs =
    List.partition_map qfl.preds ~f:(fun pred ->
        if
          (not (keep pred))
          && ((not (Set.mem fs pred.name))
             || (Set.is_empty @@ Set.inter fvars @@ Pred.fvs_of pred))
        then Second (pred.name, (pred.args, pred.body))
        else First pred)
  in
  (* [fsub] is closed under itself: no definition in it applies another
     function of [fsub].  Callers substitute it in one pass (into the query, the
     remaining bodies and the nonnegativity constraints), so a definition that
     called another inlined function -- an entry expression over the
     post-expectation's function, both non-recursive -- left that application
     behind as an unknown function symbol, and the bound could not be proved.
     Each function in [fsub] is either applied by no equation or applies
     none, so a chain of them is at most two long and one round of
     substitution closes it. *)
  let fsub =
    let fsub = Map.Poly.of_alist_exn funs in
    Map.Poly.mapi fsub ~f:(fun ~key ~data:(args, body) ->
        let pred = Pred.subst_funcs fsub (Pred.make Predicate.Mu key args body) in
        (pred.args, pred.body))
  in
  ( fsub,
    {
      preds = List.map preds ~f:(Pred.subst_funcs fsub);
      query = qfl.query (* fsub is not applied to the query *);
    } )

let nth i qfl =
  try
    let found = ref false in
    let f t =
      if T_tuple.is_tuple_cons t then (
        let _, elems, _ = T_tuple.let_tuple_cons t in
        found := true;
        List.nth_exn elems i)
      else t
    in
    let res =
      {
        preds =
          List.map qfl.preds ~f:(fun pred ->
              { pred with body = Term.map_term true ~f pred.body });
        query =
          (match qfl.query with
          | Check query ->
              Check { query with bound = Term.map_term true ~f query.bound }
          | DistCheck query -> DistCheck query (*ToDo*)
          | Finite f -> Finite f);
      }
    in
    if !found then Some res else None
  with exn_ when not (Common.Timer.is_async exn_) -> None

let unroll qfl n =
  let get_unroll_func_and_base qfl =
    match qfl.query with
    | Check query -> (
        match
          Map.Poly.find
            (Map.Poly.of_alist_exn
            @@ List.map qfl.preds ~f:(fun pred -> (pred.name, pred)))
            query.name
        with
        | None -> failwith "lower_bounds_by_unroll: predicate not found"
        | Some _ ->
            let query_fun_app =
              Term.mk_fvar_app query.name
                (List.map ~f:snd query.params)
                T_real.SReal (* May be changed? *) query.args
            in
            let subst_pred =
              Map.Poly.of_alist_exn
                (List.map ~f:(fun p -> (p.name, (p.args, p.body))) qfl.preds)
            in
            ( (fun x ->
                Evaluator.simplify_term @@ Normalizer.normalize_term
                @@ Term.subst_funcs subst_pred x),
              query_fun_app ))
    | _ -> failwith "lower_bounds_by_unroll: not supported"
  in
  let subst_zero =
    Map.Poly.of_alist_exn
      (List.map ~f:(fun p -> (p.name, (p.args, T_real.rzero ()))) qfl.preds)
  in
  let fsub, query_fun_app = get_unroll_func_and_base qfl in
  let k = ref query_fun_app in
  for _ = 1 to n do
    k := fsub !k
  done;
  Evaluator.simplify_term @@ Normalizer.normalize_term
  @@ Term.subst_funcs subst_zero !k

let replace_bound_with qfl bound' =
  {
    qfl with
    query =
      (match qfl.query with
      | Check query -> Check { query with bound = bound' }
      | _ -> failwith "not implemented");
  }
