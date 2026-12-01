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

(* [formula_of_check ~side_conditions query]: the query as a closed formula,
   [exists eparams. econstr /\ forall params. left => name args ~ bound], with
   each formula of [side_conditions] conjoined to the comparison, so that it is
   asked of the same instances, under the same antecedent and the same
   choice of the existential parameters as the query itself.  Its free
   variables other than [params] and [eparams] are left free. *)
let formula_of_check ?(side_conditions = []) (query : check) =
  let right =
    (if query.strict then
       match query.kind with LB -> Formula.lt | UB -> Formula.gt
     else match query.kind with LB -> Formula.leq | UB -> Formula.geq)
      query.bound
      (Term.mk_fvar_app query.name
         (List.map query.args ~f:(Fn.const T_real.SReal))
         T_real.SReal query.args)
  in
  let right =
    if List.is_empty side_conditions then right
    else Formula.and_of (right :: side_conditions)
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

let formula_of_query = function
  | Check query -> formula_of_check query
  | DistCheck _ ->
      (* the query quantifies over schedulers a constraint on the vector of
         cell probabilities, which no first-order formula over the
         equations' functions states; [str_of_query] prints it *)
      Common.Refusal.refuse
        "a distribution query (dist ... ensures) is not a first-order formula"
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

(* [call_site_nonnegative_formulas ~defs ~fsub ~call_site term]: the
   non-negativity of every application in [term] of a function of
   [call_site], at the arguments it is applied to, [Some obligations], or
   [None] when [term] applies one where its arguments cannot be read off
   (inside a binder such as an integral's array lambda, or inside a formula
   carried by a symbol, such as a condition built from a comparison).

   Assumes: every function of [call_site] has its closed definition in
   [fsub] (no definition there applies a function of [fsub], [unfold]'s
   contract) and its unclosed definition in [defs], whose body may apply
   other functions of [call_site]; [term] is unclosed too.  Guarantees, for
   an application [f a] met on a path of conditionals [c1, ..., cn] of
   [term] (the path read with [fsub] inlined): the obligation [c1 /\ ... /\
   cn /\ arg_constrs_f(a) => body_f(a) >= 0] (split per branch of
   [body_f]'s own conditionals, as [nonnegative_formulas_of_term] does), with
   [body_f] the closed body and [a] inlined, followed by the obligations of
   [a] itself and of [f]'s unclosed body at [a] (under [arg_constrs_f(a)]
   too), recursively.  The recursion ends: [defs]' non-recursive functions
   form no cycle.

   Why: the equations' values are in [0, inf], so a function's value at [a]
   is its body truncated at 0; inlining the body in place of the
   application reads the untruncated body, and the two agree exactly where
   the obligation holds.  An application whose arguments do not satisfy
   [arg_constrs_f] is left unconstrained, as the obligation stated at every
   state ([nonnegative_formulas_of_fsub_with_preds]) leaves it; and each
   obligation here is an instance of that one, so it is never stronger. *)
let call_site_nonnegative_formulas ~(defs : Pred.t list) ~fsub ~call_site term
    =
  let exception Unreadable in
  let inline = Term.subst_funcs fsub in
  let mentions t = not (Set.are_disjoint (Term.fvs_of t) call_site) in
  let rec walk antecedents t =
    if not (mentions t) then []
    else
      match t with
      | Term.FunApp (T_bool.IfThenElse, [ cond; then_; else_ ], _) ->
          let cond_f = Formula.of_bool_term (inline cond) in
          walk antecedents cond
          @ walk (cond_f :: antecedents) then_
          @ walk (Formula.mk_neg cond_f :: antecedents) else_
      | Term.FunApp (FVar (name, _, _), args, _) when Set.mem call_site name
        -> (
          match
            ( List.find defs ~f:(fun (pred : Pred.t) ->
                  Ident.tvar_equal pred.name name),
              Map.Poly.find fsub name )
          with
          | Some pred, Some (params, body) ->
              let inst params args =
                Map.Poly.of_alist_exn
                @@ List.zip_exn (List.map params ~f:fst) args
              in
              let inlined = inst params (List.map args ~f:inline) in
              let antecedents_here =
                List.rev_map pred.arg_constrs ~f:(Formula.subst inlined)
                @ antecedents
              in
              (Term.elim_min_max_list body
              |> List.concat_map ~f:(fun body ->
                     nonnegative_formulas_of_term ~antecedents:antecedents_here
                     @@ Term.subst inlined body))
              @ List.concat_map args ~f:(walk antecedents)
              @ walk antecedents_here
                  (Term.subst (inst pred.args args) pred.body)
          | _ -> raise Unreadable)
      | Term.FunApp (T_array.ALambda _, _, _) -> raise Unreadable
      | Term.FunApp (sym, args, info) ->
          if mentions (Term.mk_fsym_app ~info sym []) then raise Unreadable
          else List.concat_map args ~f:(walk antecedents)
      | _ -> raise Unreadable
  in
  try Some (walk [] term) with Unreadable -> None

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

(* [unfold ~keep qfl]: [(fsub, qfl')], every equation of [qfl] that is on no
   cycle of the equations' applications and not kept by [keep] moved into
   [fsub] as its closed definition, and the remaining equations with those
   applications inlined.

   [keep pred]: [pred] is never inlined (default: none is kept).  A caller
   whose bodies carry a free variable that stands for a universally quantified
   choice keeps those bodies as equations: inlining one under another body's
   integral would move the quantifier outside the integral.

   Guarantees: [fsub] is closed under itself (no definition in it applies a
   function of [fsub]); no remaining equation applies a function of [fsub];
   [fsub] is not applied to the query.  Meaning: an inlined definition reads
   the equation's body without its truncation at 0, so it is the equation's
   value wherever the bodies on its call tree are non-negative; the callers
   ask that ([nonnegative_formulas_of_fsub_with_preds] at every state, or
   [call_site_nonnegative_formulas] at the query's instances).

   Why every non-recursive equation and not only the roots and the leaves of
   a chain: the middle [G] of a chain [F -> G -> H] of non-recursive
   equations under a recursive [F] (what the pGCL printer emits for a
   post-expectation reached through a loop exit) stayed an equation of its
   own, so the lower-bound path gave it its own under-approximation,
   pre-fixed-point, ranking and post-fixed-point templates: a one-variable
   geometric loop's certificate went from 10 unknown coefficients to 32 and
   the back end no longer settled it, while the same system written with the
   chain one link shorter was proved at once.  Inlining [G] asks nothing new:
   its closed body is non-negative wherever [H]'s is and [G]'s own body is,
   the obligations [G] had as an equation. *)
let unfold ?(keep = fun _ -> false) qfl =
  let fvars = Set.Poly.of_list @@ Pred.pvars_of_list qfl.preds in
  let succs =
    Map.Poly.of_alist_exn
    @@ List.map qfl.preds ~f:(fun (pred : Pred.t) ->
           (pred.name, Set.inter fvars @@ Pred.fvs_of pred))
  in
  (* [n] is on a cycle iff it is reachable from its own successors *)
  let on_cycle n =
    let rec reach seen = function
      | [] -> seen
      | m :: rest when Set.mem seen m -> reach seen rest
      | m :: rest ->
          reach (Set.add seen m)
            (Set.to_list (Map.Poly.find_exn succs m) @ rest)
    in
    Set.mem (reach Set.Poly.empty (Set.to_list (Map.Poly.find_exn succs n))) n
  in
  let preds, funs =
    List.partition_map qfl.preds ~f:(fun pred ->
        if (not (keep pred)) && not (on_cycle pred.name) then
          Second (pred.name, (pred.args, pred.body))
        else First pred)
  in
  (* counted: an inlined equation that both applies and is applied by another
     one (the middle of a chain), the case the roots-and-leaves rule kept *)
  (let applied = Set.Poly.union_list @@ Map.Poly.data succs in
   if
     List.exists funs ~f:(fun (name, _) ->
         Set.mem applied name
         && not (Set.is_empty (Map.Poly.find_exn succs name)))
   then Common.PhaseTime.event "qfl-unfold-chain-middle");
  (* [fsub] is closed under itself: callers substitute it in one pass (into
     the query, the remaining bodies and the nonnegativity constraints), so a
     definition that still applied another inlined function left that
     application behind as an unknown function symbol, and the bound could
     not be proved.  The inlined functions form no cycle, so a chain of them
     is at most [|fsub|] long and that many rounds of substitution close it
     (each round removes the last link of every chain). *)
  let fsub =
    let rec close n fsub =
      if n <= 1 then fsub
      else
        close (n - 1)
          (Map.Poly.map fsub ~f:(fun (args, body) ->
               (args, Term.subst_funcs fsub body)))
    in
    let fsub = Map.Poly.of_alist_exn funs in
    close (Map.Poly.length fsub + 1) fsub
  in
  ( fsub,
    {
      preds = List.map preds ~f:(Pred.subst_funcs fsub);
      query = qfl.query (* fsub is not applied to the query *);
    } )

(* [inline_query_reached ~keep ~other (fsub, qfl)]: [(fsub, qfl)] as [unfold]
   returns it, with every remaining equation also inlined that is reached
   only from the query: not on a cycle of the equations' applications, not
   kept by [keep], not applied by a name of [other] (the caller passes the
   functions the query applies outside its head), and applied only by
   equations inlined here.  [unfold] keeps a non-recursive function that
   both applies and is applied by another (the middle of a chain [F -> G ->
   H]); for an upper bound such a [G] then got a pre-fixed-point template
   whose obligations range over every state, although the query evaluates it
   only at the instances its head reaches.

   Guarantees: the result satisfies [unfold]'s contract (no definition of
   the returned [fsub] applies a function of it; no remaining equation
   applies a function inlined here, by the "applied only by" condition), and
   every remaining equation is the one given.  Meaning: the inlined
   definitions are equal to the equations' least solutions read without
   truncation at 0, i.e. wherever the bodies are non-negative; the caller
   asks that at the query's instances
   ([call_site_nonnegative_formulas]). *)
let inline_query_reached ?(keep = fun _ -> false) ~other (fsub, qfl) =
  let names = Set.Poly.of_list @@ Pred.pvars_of_list qfl.preds in
  let applies (pred : Pred.t) = Set.inter (Pred.fvs_of pred) names in
  let succs =
    Map.Poly.of_alist_exn
    @@ List.map qfl.preds ~f:(fun (pred : Pred.t) -> (pred.name, applies pred))
  in
  (* [n] is on a cycle iff it is reachable from its own successors *)
  let on_cycle n =
    let rec reach seen = function
      | [] -> seen
      | m :: rest when Set.mem seen m -> reach seen rest
      | m :: rest ->
          reach (Set.add seen m)
            (Set.to_list (Map.Poly.find_exn succs m) @ rest)
    in
    Set.mem
      (reach Set.Poly.empty (Set.to_list (Map.Poly.find_exn succs n)))
      n
  in
  let rec shrink q =
    let q' =
      Set.filter q ~f:(fun n ->
          List.for_all qfl.preds ~f:(fun (pred : Pred.t) ->
              Set.mem q pred.name || not (Set.mem (applies pred) n)))
    in
    if Set.length q' = Set.length q then q else shrink q'
  in
  let q =
    shrink @@ Set.Poly.of_list
    @@ List.filter_map qfl.preds ~f:(fun (pred : Pred.t) ->
           if keep pred || Set.mem other pred.name || on_cycle pred.name then
             None
           else Some pred.name)
  in
  if Set.is_empty q then (fsub, qfl)
  else
    let inlined, preds =
      List.partition_tf qfl.preds ~f:(fun (pred : Pred.t) -> Set.mem q pred.name)
    in
    let sub =
      Map.Poly.of_alist_exn
      @@ List.map inlined ~f:(fun (pred : Pred.t) -> (pred.name, (pred.args, pred.body)))
    in
    (* [q] applies no cycle, so [|q|] rounds of substitution remove every
       application of [q] from its own definitions *)
    let rec close n sub =
      if n <= 0 then sub
      else
        close (n - 1)
          (Map.Poly.map sub ~f:(fun (args, body) ->
               (args, Term.subst_funcs sub body)))
    in
    let sub = close (Set.length q) sub in
    let fsub =
      Map.Poly.fold sub
        ~init:
          (Map.Poly.map fsub ~f:(fun (args, body) ->
               (args, Term.subst_funcs sub body)))
        ~f:(fun ~key ~data acc -> Map.Poly.set acc ~key ~data)
    in
    (fsub, { qfl with preds })

(* [truncate_closed_bodies ~is_nonnegative qfl]: [(qfl', names)], [qfl] with
   the body of every closed-evaluable equation whose closed body [c]
   [is_nonnegative] does not prove non-negative replaced by
   [if c >= 0 then c else 0], and [names] those equations, in [qfl]'s order.

   Closed-evaluable: the equation carries no certificate, its body mentions
   no free variable other than its parameters and equations (no [min]/[max],
   which are function variables, and no choice variable opened from a
   supremum or an infimum), it is on no cycle of the equations' applications
   and every equation it applies is closed-evaluable -- so its call tree is
   finite and applies no recursive equation.  Its closed body [c] is its
   body with every application of an equation replaced by that equation's
   value term (the replaced body when it was replaced, otherwise its own
   closed body), so [c] applies no equation.

   [is_nonnegative pred c]: [true] only if [c >= 0] was proved valid under
   [pred]'s [arg_constrs] ([false] when refuted or undecided); asked once per
   closed-evaluable equation.

   Guarantees: the least (and greatest) solution is unchanged.  A
   non-recursive equation's value is its body truncated at 0 (values are in
   [0, inf]), so at every state its value is [max(0, c)] with the callees'
   values read in; the replacement is that term exactly.  A kept equation is
   one whose closed body was proved non-negative, or one that is not
   closed-evaluable; a replaced body is non-negative at every state, so its
   non-negativity obligations are valid and an inlined reading of it is its
   value rather than an under-reading.  A replaced body applies no unknown,
   and [max(0, .)] is monotone, so monotonicity in the unknowns is kept. *)
let truncate_closed_bodies ~is_nonnegative qfl =
  let names = Set.Poly.of_list @@ Pred.pvars_of_list qfl.preds in
  let by_name =
    Map.Poly.of_alist_exn
    @@ List.map qfl.preds ~f:(fun (pred : Pred.t) -> (pred.name, pred))
  in
  (* [value visiting name]: the value term of a closed-evaluable equation,
     [None] for any other.  A name met again while it is in [visiting] is on
     a cycle, and so is every equation on the path back to it: each of them
     answers [None] from its own visit, which is final and memoised *)
  let memo = Hashtbl.Poly.create () in
  let replaced = ref Set.Poly.empty in
  let rec value visiting name =
    match Hashtbl.find memo name with
    | Some v -> v
    | None when Set.mem visiting name -> None
    | None ->
        let pred = Map.Poly.find_exn by_name name in
        let v =
          if
            Option.is_some pred.cert
            || not (Set.is_subset (Pred.fvs_of pred) ~of_:names)
          then None
          else
            let visiting = Set.add visiting name in
            let subs =
              List.map (Set.to_list (Pred.fvs_of pred)) ~f:(fun callee ->
                  (callee, value visiting callee))
            in
            if List.exists subs ~f:(fun (_, v) -> Option.is_none v) then None
            else
              let sub =
                Map.Poly.of_alist_exn
                @@ List.map subs ~f:(fun (callee, v) ->
                       ( callee,
                         ( (Map.Poly.find_exn by_name callee).Pred.args,
                           Option.value_exn v ) ))
              in
              let c = Term.subst_funcs sub pred.body in
              if is_nonnegative pred c then Some c
              else (
                replaced := Set.add !replaced name;
                Some
                  (T_bool.ifte
                     (Formula.geq c (T_real.rzero ()))
                     c (T_real.rzero ())))
        in
        Hashtbl.set memo ~key:name ~data:v;
        v
  in
  List.iter qfl.preds ~f:(fun (pred : Pred.t) ->
      ignore (value Set.Poly.empty pred.name : Term.t option));
  let replaced = !replaced in
  let body_of name =
    match Hashtbl.find memo name with Some (Some v) -> Some v | _ -> None
  in
  ( {
      qfl with
      preds =
        List.map qfl.preds ~f:(fun (pred : Pred.t) ->
            match body_of pred.name with
            | Some v when Set.mem replaced pred.name -> { pred with body = v }
            | _ -> pred);
    },
    List.filter_map qfl.preds ~f:(fun (pred : Pred.t) ->
        if Set.mem replaced pred.name then Some pred.name else None) )

(* [components qfl]:the problems a problem with vectors denotes, one per
   index of its shape ([Vectors]), in order; [[qfl]] when it has none.  The
   query's bound is the only place of the query a vector may stand in. *)
let components qfl =
  let open Vectors in
  let shape =
    List.fold qfl.preds
      ~init:
        (match qfl.query with
        | Check query -> shape_of_term query.bound
        | DistCheck _ | Finite _ -> Leaf)
      ~f:(fun acc pred -> merge_shape acc (shape_of_term pred.Pred.body))
  in
  match shape with
  | Leaf -> [ qfl ]
  | Node _ ->
      List.map (index_paths shape) ~f:(fun path ->
          {
            preds =
              List.map qfl.preds ~f:(fun pred ->
                  { pred with body = select path pred.body });
            query =
              (match qfl.query with
              | Check query -> Check { query with bound = select path query.bound }
              | (DistCheck _ | Finite _) as q -> q);
          })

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
