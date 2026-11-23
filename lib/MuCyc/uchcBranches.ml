(* The bounded decomposition of a quantifier-free guard over universal
   variables: the guard as a finite disjunction of graphs of partial functions
   [z = f_i /\ dom_i], recognised by a syntactic sufficient condition (each
   universal solved by an equation of the disjunct, a Boolean one split).
   Used by the unfolding of the bounded fragment into plain Horn clauses and by
   the refinement's own instantiation of a bounded universal premise (the
   corollary of Faella and Parlato, "Reachability Games Modulo Theories with a
   Bounded Safety Player", AAAI 2023, that a bounded universal premise is the
   finite conjunction of its instances). *)

open Core
open Common.Ext
open Ast
open Ast.LogicOld

let max_disjuncts = 256

let refuse fmt =
  Printf.ksprintf
    (fun msg ->
      Common.Refusal.refuse
        "outside the bounded fragment the unfolding to plain Horn clauses \
         decides: %s"
        msg)
    fmt

(* [linear v t]: [t] as [c * v + r] with [v] not in [r], [c] a rational
   (an integer for an integer term), when [v] occurs linearly; [None] when
   [v] occurs under another operation. *)
let rec linear v (t : Term.t) : (Q.t * Term.t) option =
  let no_v t = not (Set.mem (Term.tvs_of t) v) in
  match t with
  | Term.Var (x, s, _) when Ident.tvar_equal x v -> (
      match s with
      | T_int.SInt -> Some (Q.one, T_int.zero ())
      | T_real.SReal -> Some (Q.one, T_real.rzero ())
      | _ -> None)
  | _ when no_v t -> Some (Q.zero, t)
  | Term.FunApp (T_int.Add, [ a; b ], _) ->
      Option.map2 (linear v a) (linear v b) ~f:(fun (ca, ra) (cb, rb) ->
          (Q.(ca + cb), T_int.mk_add ra rb))
  | Term.FunApp (T_int.Sub, [ a; b ], _) ->
      Option.map2 (linear v a) (linear v b) ~f:(fun (ca, ra) (cb, rb) ->
          (Q.(ca - cb), T_int.mk_sub ra rb))
  | Term.FunApp (T_int.Neg, [ a ], _) ->
      Option.map (linear v a) ~f:(fun (c, r) -> (Q.neg c, T_int.mk_neg r))
  | Term.FunApp (T_int.Mul, [ Term.FunApp (T_int.Int n, [], _); a ], _)
  | Term.FunApp (T_int.Mul, [ a; Term.FunApp (T_int.Int n, [], _) ], _) ->
      Option.map (linear v a) ~f:(fun (c, r) ->
          (Q.(of_bigint n * c), T_int.mk_mul (T_int.mk_int n) r))
  | Term.FunApp (T_real.RAdd, [ a; b ], _) ->
      Option.map2 (linear v a) (linear v b) ~f:(fun (ca, ra) (cb, rb) ->
          (Q.(ca + cb), T_real.mk_radd ra rb))
  | Term.FunApp (T_real.RSub, [ a; b ], _) ->
      Option.map2 (linear v a) (linear v b) ~f:(fun (ca, ra) (cb, rb) ->
          (Q.(ca - cb), T_real.mk_rsub ra rb))
  | Term.FunApp (T_real.RNeg, [ a ], _) ->
      Option.map (linear v a) ~f:(fun (c, r) -> (Q.neg c, T_real.mk_rneg r))
  | Term.FunApp (T_real.RMul, [ Term.FunApp (T_real.Real q, [], _); a ], _)
  | Term.FunApp (T_real.RMul, [ a; Term.FunApp (T_real.Real q, [], _) ], _) ->
      Option.map (linear v a) ~f:(fun (c, r) ->
          (Q.(q * c), T_real.mk_rmul (T_real.mk_real q) r))
  | _ -> None

(* [solve_eq v l r]: a term [e] without [v] with [l = r] equivalent to
   [v = e], when [v] occurs linearly with a coefficient that can be divided
   out in [v]'s sort: +-1 over the integers (dividing by another coefficient
   adds a divisibility condition), any nonzero rational over the reals. *)
let solve_eq v sort l r =
  match (linear v l, linear v r) with
  | Some (cl, rl), Some (cr, rr) -> (
      let c = Q.(cl - cr) in
      (* c * v + (rl - rr) = 0 *)
      match sort with
      | T_int.SInt ->
          if Q.equal c Q.one then Some (T_int.mk_sub rr rl)
          else if Q.equal c Q.minus_one then Some (T_int.mk_sub rl rr)
          else None
      | T_real.SReal ->
          if Q.equal c Q.zero then None
          else
            Some
              (T_real.mk_rmul (T_real.mk_real Q.(inv c)) (T_real.mk_rsub rr rl))
      | _ -> None)
  | _ -> None

(* [define v sort lit]: [Some e] when the literal [lit] is equivalent to
   [v = e] with [v] not in [e] *)
let define v sort lit =
  match lit with
  | Formula.Atom (Atom.App (Predicate.Psym T_bool.Eq, [ a; b ], _), _) -> (
      let free t = not (Set.mem (Term.tvs_of t) v) in
      match (a, b) with
      | Term.Var (x, _, _), _ when Ident.tvar_equal x v && free b -> Some b
      | _, Term.Var (x, _, _) when Ident.tvar_equal x v && free a -> Some a
      | _ -> solve_eq v sort a b)
  | _ -> None

(* [dnf phi]: [phi] (negation normal form, quantifier-free) as a list of
   conjunctions of literals whose disjunction is [phi]; refused beyond
   [max_disjuncts] *)
let dnf ~what phi =
  let check ds =
    if List.length ds > max_disjuncts then
      refuse "the disjunctive form of %s has more than %d disjuncts" what
        max_disjuncts
    else ds
  in
  let rec go phi =
    match phi with
    | Formula.BinaryOp (Or, a, b, _) -> check (go a @ go b)
    | Formula.BinaryOp (And, a, b, _) ->
        let da = go a and db = go b in
        check (List.concat_map da ~f:(fun x -> List.map db ~f:(fun y -> x @ y)))
    | _ when Formula.is_true phi -> [ [] ]
    | _ when Formula.is_false phi -> []
    | _ -> [ [ phi ] ]
  in
  go phi

(* [branches ~what pending lits]: the conjunction [lits] as a finite
   disjunction of [z = f_i /\ dom_i] over the variables [pending] (sort
   environment), returned as the list of pairs [(f_i, dom_i)]: [f_i] a
   substitution for every variable of [pending], [dom_i] the literals left,
   none of which mentions a variable of [pending].
   Post: [/\ lits] is equivalent to [\/_i (/\ (z = f_i z)) /\ dom_i].
   Raises a refusal when a variable is neither defined by an equation nor
   Boolean. *)
let branches ~what pending lits =
  let rec loop pending sub lits =
    match pending with
    | [] -> [ (sub, lits) ]
    | _ -> (
        let names = List.map pending ~f:fst in
        let found =
          List.find_map pending ~f:(fun (v, s) ->
              List.find_map lits ~f:(fun lit ->
                  match define v s lit with
                  | Some e
                    when not
                           (List.exists names ~f:(fun n ->
                                Set.mem (Term.tvs_of e) n)) ->
                      Some (v, e, lit)
                  | _ -> None))
        in
        let extend v e =
          let s1 = Map.Poly.singleton v e in
          ( List.filter pending ~f:(fun (v', _) -> not (Ident.tvar_equal v v')),
            Map.Poly.set (Map.Poly.map sub ~f:(Term.subst s1)) ~key:v ~data:e,
            s1 )
        in
        match found with
        | Some (v, e, lit) ->
            let pending, sub, s1 = extend v e in
            loop pending sub
              (List.filter_map lits ~f:(fun l ->
                   if phys_equal l lit then None
                   else Some (Evaluator.simplify (Formula.subst s1 l))))
        | None -> (
            match
              List.find pending ~f:(fun (_, s) ->
                  match s with T_bool.SBool -> true | _ -> false)
            with
            | Some (v, _) ->
                List.concat_map
                  [ T_bool.mk_true (); T_bool.mk_false () ]
                  ~f:(fun e ->
                    let pending, sub, s1 = extend v e in
                    let lits =
                      List.map lits ~f:(fun l ->
                          Evaluator.simplify (Formula.subst s1 l))
                    in
                    if List.exists lits ~f:Formula.is_false then []
                    else loop pending sub lits)
            | None ->
                let v, s = List.hd_exn pending in
                refuse
                  "the universally quantified %s:%s of %s ranges over \
                   infinitely many values (no equation of the disjunct %s \
                   defines it)"
                  (Ident.name_of_tvar v) (Term.str_of_sort s) what
                  (Formula.str_of (Formula.and_of lits))))
  in
  loop pending Map.Poly.empty lits
