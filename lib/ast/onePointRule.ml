(* The one-point rule of first-order logic with equality, shared by the
   passes that eliminate a quantified variable a formula fixes.

   The rule.  Let [q] in {forall, exists} bind [X] over a body whose spine
   (its disjuncts under [forall], its conjuncts under [exists]) is
   [P1 .. Pn], and say that [Pi] FIXES [x] (in [X]) AT [t] when [x] is not
   free in [t] and [Pi] is, at that polarity, equivalent in every model to
   [x = t] (under [exists]) or [x <> t] (under [forall]).  Then

     q X. (P1 op .. op Pn)  <=>  q (X - x). (P1 op .. op Pn without Pi)[t/x]

   in every structure whose sorts are non-empty (substitution
   capture-avoiding).  This module is the RECOGNISER -- which literals are
   taken to fix a variable, chosen per sort by a [policy] -- and the
   fixpoint of the rule on one block's spine ([eliminate]).  Each reading
   below is exact, so a policy decides only what is found, never whether a
   rewrite is right:
   - [Literal]: the equation is literally [x = t] or [t = x];
   - [Isolated]: [x] occurs once in the equation, under [+], [-] and unary
     [-] only (integer or real), so its coefficient is 1 or -1 and it is
     solved without division ([Evaluator.isolate_target]);
   - [Isolated_atomic]: [Isolated], admitted only when the solution, read as
     a linear sum, is a single variable with coefficient 1 and no constant,
     or has no variable (a constant); the term substituted is the one
     [Isolated] gives (the linear reading decides admission only).  This
     keeps a move [y - x = 0] (fixing [y] at [x]) and leaves a sum
     constraint [x1 + .. + xn = 1] as it is: removing [x1] by it puts the
     compound [1 - x2 - .. - xn] into every predicate argument [x1] stood
     in, and a strategy-based solver's checks over such arguments were seen
     to be undecided where the equation, kept, was not;
   - [Isolated_translation]: [Isolated], admitted when the solution, read as
     a linear sum, is a single variable with coefficient 1 plus a constant
     (a translation [y + c], [c] possibly zero), or a constant; again the
     term substituted is the one [Isolated] gives.  It reads everything
     [Isolated_atomic] reads and also a move [v' = v + 1], while a sum
     constraint ([x1 = 1 - x2 - ..], coefficient -1) and a scaled solution
     ([z = 2 * x]) are still kept.  A translation puts one variable, not a
     sum of several, into each argument it is substituted in, so the
     compound arguments [Isolated_atomic] avoids do not arise; a game
     generator writes a coordinate's move as such a translation beside its
     unchanged coordinates, and reading only the latter left the moving
     coordinates a quantified choice of a disjunction of equations;
   - [Collected]: at the integers, the coefficients of [x] collected over
     sums, differences and products by a constant add up to 1 or -1
     ([ArrayPointwise.solve_for]), so again no division is made; a
     coefficient other than +-1 adds a divisibility constraint at the
     integers and is not a one-point step;
   - [pairs]: two disjuncts [a < b] and [b < a] of a universal's spine read
     together as [a <> b] (trichotomy of a strict total order: the integers
     and the reals);
   - [solve_constructor_point]: an equation [u = C(.., x, ..)] over an
     inductive datatype fixes [x] at a selector of [u], leaving the tester
     of [C] and the equations of the other fields (injectivity and
     disjointness of constructors).

   Readers.  [MuCLP.OnePoint] (the muCLP optimizer's step and [ToChc])
   and [PCSP.Problem.elim_constructor_points] (with the pCSP reader) use
   it, each with the policy it had before the module existed. *)
open Core
open Common.Ext
open LogicOld

(* how a literal is read as an equation for a variable of a given sort *)
type rule =
  | Off
  | Literal
  | Isolated
  | Isolated_atomic
  | Isolated_translation
  | Collected

type policy = {
  int_rule : rule;  (** for a variable of sort [Int] *)
  real_rule : rule;  (** for a variable of sort [Real] *)
  other_rule : rule;
      (** for a variable of any other sort; only [Off] or [Literal] mean
          anything there *)
  pairs : bool;  (** read [a < b \/ b < a] as [a <> b] under [forall] *)
}

type polarity = [ `Forall | `Exists ]

(* the two sides of the equation a literal states, read under [polarity]:
   an equality under [`Exists]; a disequality, or a negated equality,
   under [`Forall] *)
let equation_of (polarity : polarity) = function
  | Formula.Atom (Atom.App (Predicate.Psym T_bool.Neq, [ l; r ], _), _)
    when Stdlib.( = ) polarity `Forall ->
      Some (l, r)
  | Formula.UnaryOp
      ( Formula.Not,
        Formula.Atom (Atom.App (Predicate.Psym T_bool.Eq, [ l; r ], _), _),
        _ )
    when Stdlib.( = ) polarity `Forall ->
      Some (l, r)
  | Formula.Atom (Atom.App (Predicate.Psym T_bool.Eq, [ l; r ], _), _)
    when Stdlib.( = ) polarity `Exists ->
      Some (l, r)
  | _ -> None

(* [Some e] when [l = r] is literally [x = e] or [e = x], [e] free of [x] *)
let solve_literal x l r =
  match (l, r) with
  | Term.Var (y, _, _), e
    when Ident.tvar_equal x y && not (Set.mem (Term.tvs_of e) x) ->
      Some e
  | e, Term.Var (y, _, _)
    when Ident.tvar_equal x y && not (Set.mem (Term.tvs_of e) x) ->
      Some e
  | _ -> None

(* [Some e] when [l = r] solves as [x = e] with [x] occurring once, under
   [+], [-] and unary [-] only *)
let solve_isolated x l r =
  let occurs t = Set.mem (Term.tvs_of t) x in
  let is_target = function
    | Term.Var (y, _, _) -> Ident.tvar_equal x y
    | _ -> false
  in
  match Evaluator.isolate_target ~is_target ~occurs l r with
  | Some e when not (occurs e) -> Some e
  | _ -> None

(* [Some e] when [solve_isolated x l r] is [Some e] and [e], read as a
   linear sum, is one variable with coefficient 1 and no constant, or has
   no variable (a constant); with [~translation:true], one variable with
   coefficient 1 and any constant ([y + c]), or a constant.  The term
   substituted is [e] itself, as [Isolated] gives it, so the equivalence
   rests on [solve_isolated] alone; the linear reading only decides
   admission, and a reading that fails (a term that is not a linear sum at
   its sort) admits [e] only when it is a variable or has no free
   variable. *)
let solve_isolated_admitted ~translation x l r =
  match solve_isolated x l r with
  | None -> None
  | Some (Term.Var _) as res -> res
  | Some e as res -> (
      let sort = Term.sort_of e in
      let monos =
        try
          if Term.is_real_sort sort then
            Some (Normalizer.linear_real_monomials_of (Value.Real Q.one) e)
          else if Term.is_int_sort sort then
            Some (Normalizer.linear_int_monomials_of (Value.Int Z.one) e)
          else None
        with exn_ when not (Common.Timer.is_async exn_) -> None
      in
      let is_zero = function
        | Value.Real q -> Q.(q = zero)
        | Value.Int z -> Z.(equal z zero)
        | _ -> false
      in
      let is_one = function
        | Value.Real q -> Q.(q = one)
        | Value.Int z -> Z.(equal z one)
        | _ -> false
      in
      match monos with
      | None -> if Set.is_empty (Term.tvs_of e) then res else None
      | Some monos -> (
          match
            Map.Poly.to_alist
              (Map.Poly.filter monos ~f:(fun v -> not (is_zero v)))
          with
          | [] | [ (None, _) ] -> res
          | [ (Some (Term.Var _), c) ] when is_one c -> res
          | [ (Some (Term.Var _), c); (None, _) ]
          | [ (None, _); (Some (Term.Var _), c) ]
            when translation && is_one c ->
              res
          | _ -> None))

let solve_isolated_atomic = solve_isolated_admitted ~translation:false
let solve_isolated_translation = solve_isolated_admitted ~translation:true

(* [Some e] when the integer equation [l = r] solves as [x = e] with the
   collected coefficient of [x] equal to 1 or -1 *)
let solve_collected x l r =
  if Set.mem (Term.tvs_of l) x || Set.mem (Term.tvs_of r) x then
    ArrayPointwise.solve_for x l r
  else None

let solver_of policy sort =
  let rule =
    if Term.is_int_sort sort then policy.int_rule
    else if Term.is_real_sort sort then policy.real_rule
    else policy.other_rule
  in
  match rule with
  | Off -> None
  | Literal -> Some solve_literal
  | Isolated -> Some solve_isolated
  | Isolated_atomic -> Some solve_isolated_atomic
  | Isolated_translation -> Some solve_isolated_translation
  | Collected -> Some solve_collected

(* [recognise policy polarity (x, sort) lit]: [Some t] when [lit], read
   under [polarity], fixes [x] at [t] by the policy's rule for [sort].
   CONTRACT: [x] is not free in [t], and [lit] is equivalent in every model
   to [x = t] (under [`Exists]) or [x <> t] (under [`Forall]). *)
let recognise policy polarity (x, sort) lit =
  match solver_of policy sort with
  | None -> None
  | Some solve -> (
      match equation_of polarity lit with
      | None -> None
      | Some (l, r) -> (
          match solve x l r with
          | Some e when not (Set.mem (Term.tvs_of e) x) -> Some e
          | _ -> None))

(* [Some (a, b)] when a literal is the strict order [a < b], written
   [a < b] or [b > a] at any numeric sort *)
let strict_lt = function
  | Formula.Atom
      ( Atom.App
          (Predicate.Psym (T_int.Lt | T_real.RLt | T_num.NLt _), [ a; b ], _),
        _ ) ->
      Some (a, b)
  | Formula.Atom
      ( Atom.App
          (Predicate.Psym (T_int.Gt | T_real.RGt | T_num.NGt _), [ a; b ], _),
        _ ) ->
      Some (b, a)
  | _ -> None

(* the disequations [pairs] reads in [parts]: [(i, j, a, b)] for parts
   [i < j] that are [a < b] and [b < a] (in either spelling); terms are
   compared structurally, so a pair written with different but equal terms
   is missed, which only costs a rewrite *)
let neq_pairs parts =
  let lts =
    List.filter_mapi parts ~f:(fun i p ->
        Option.map (strict_lt p) ~f:(fun ab -> (i, ab)))
  in
  List.concat_map lts ~f:(fun (i, (a, b)) ->
      List.filter_map lts ~f:(fun (j, (b', a')) ->
          if i < j && Stdlib.( = ) a a' && Stdlib.( = ) b b' then
            Some (i, j, a, b)
          else None))

(* [find_fixed policy polarity bounds parts]: a variable of [bounds] some
   part fixes, the indices of the parts that do (one part, or a pair read
   by [pairs]) and the term, or [None].  The first variable of [bounds]
   (in order) a single part fixes, at its first such part; only when no
   single part fixes any, under [`Forall] with [policy.pairs], the first
   variable a pair fixes.  CONTRACT: the parts at the returned indices,
   taken as a disjunction ([`Forall]; a pair) or the single part, are
   equivalent to [x <> t] ([`Forall]) or [x = t] ([`Exists]), and [x] is
   not free in [t]. *)
let find_fixed policy polarity bounds parts =
  let single =
    List.find_map bounds ~f:(fun (x, s) ->
        match solver_of policy s with
        | None -> None
        | Some _ ->
            List.find_mapi parts ~f:(fun i part ->
                Option.map
                  (recognise policy polarity (x, s) part)
                  ~f:(fun e -> (x, [ i ], e))))
  in
  match single with
  | Some _ -> single
  | None when policy.pairs && Stdlib.( = ) polarity `Forall ->
      let ps = neq_pairs parts in
      List.find_map bounds ~f:(fun (x, s) ->
          match solver_of policy s with
          | None -> None
          | Some solve ->
              List.find_map ps ~f:(fun (i, j, a, b) ->
                  match solve x a b with
                  | Some e when not (Set.mem (Term.tvs_of e) x) ->
                      Some (x, [ i; j ], e)
                  | _ -> None))
  | None -> None

(* [eliminate ?on_step policy polarity bounds parts]: the one-point rule to
   a fixpoint on the block [polarity bounds. parts] (a disjunction of
   [parts] under [`Forall], a conjunction under [`Exists]): the remaining
   bounds and parts.  CONTRACT: the block is equivalent to the result's
   block in every model; [bounds] only shrinks (one variable per step,
   [on_step] called once per step), no variable becomes free that was not;
   substitution is [Formula.subst], capture-avoiding.  Terminates since
   each step removes a bound variable. *)
let rec eliminate ?(on_step = fun () -> ()) policy polarity bounds parts =
  match find_fixed policy polarity bounds parts with
  | None -> (bounds, parts)
  | Some (x, is, e) ->
      on_step ();
      let sub = Map.Poly.singleton x e in
      let parts =
        List.filteri parts ~f:(fun j _ -> not (List.mem is j ~equal:Int.equal))
        |> List.map ~f:(Formula.subst sub)
      in
      let bounds =
        List.filter bounds ~f:(fun (y, _) -> not (Stdlib.( = ) x y))
      in
      eliminate ~on_step policy polarity bounds parts

(* [solve_constructor_point ?one_field ?arith x lhs rhs]: when [rhs]
   contains [x] along a path of constructor applications of inductive
   datatypes ending at [x] itself, and [lhs] does not contain [x]:
   [Some (s, guards)] such that [lhs = rhs] is equivalent, in every model,
   to [x = s /\ guards], where [s] reads [x]'s position off [lhs] by
   selectors and [guards] are the testers of the constructors on the path
   (left out for a datatype with one constructor) and the equations of the
   other fields.  [s] does not contain [x]; a guard may, when another field
   does too.  The equivalence is the injectivity and disjointness of
   constructors: [lhs = C(t1 .. tn)] holds exactly when [lhs] is built by
   [C] and its fields are [t1 .. tn]; a selector applied off its
   constructor is never read, because the tester guards it.  A codatatype
   is not decomposed (its equality is bisimilarity, not field-wise on
   finite terms).  Occurrences are [Evaluator.scalar_occurrences_of_term].
   - [~one_field:true]: only when exactly one field of each application on
     the path contains [x] (then no guard contains [x]); otherwise the path
     goes through the first field that contains [x] and solves.
   - [~arith:true]: the path may end in an arithmetic side in which [x]
     occurs once along sums and differences ([Evaluator.isolate_target]). *)
let rec solve_constructor_point ?(one_field = false) ?(arith = false) x lhs rhs
    =
  let occurs t = Set.mem (Evaluator.scalar_occurrences_of_term t) x in
  if occurs lhs then None
  else
    match rhs with
    | Term.Var (y, _, _) when Ident.tvar_equal x y -> Some (lhs, [])
    | Term.FunApp (T_dt.DTCons (name, _, dt), ts, _) when Datatype.is_dt dt ->
        let field j = T_dt.mk_sel_by_cons dt name j lhs in
        let tester =
          match Datatype.conses_of dt with
          | [ _ ] -> []
          | _ -> [ Formula.mk_atom (T_dt.mk_is_cons dt name lhs) ]
        in
        let at i t =
          Option.map
            (solve_constructor_point ~one_field ~arith x (field i) t)
            ~f:(fun (s, guards) ->
              let others =
                List.filter_mapi ts ~f:(fun j t' ->
                    if j = i then None else Some (Formula.eq (field j) t'))
              in
              (s, tester @ others @ guards))
        in
        if one_field then
          match
            List.filter_mapi ts ~f:(fun i t ->
                if occurs t then Some i else None)
          with
          | [ i ] -> at i (List.nth_exn ts i)
          | _ -> None
        else List.find_mapi ts ~f:(fun i t -> if occurs t then at i t else None)
    | _ when arith ->
        let is_target = function
          | Term.Var (y, _, _) -> Ident.tvar_equal x y
          | _ -> false
        in
        Option.map (Evaluator.isolate_target ~is_target ~occurs lhs rhs)
          ~f:(fun s -> (s, []))
    | _ -> None
