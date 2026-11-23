(* A clause's instances at sequence witnesses: an existential over a
   sequence in a clause's head replaced by a term the clause names.  Shared by
   the Houdini pre-pass's final check and the solution checker, which prove a
   clause through these instances, so it lives here. *)

open Core
open Common.Combinator
open Ast
open Ast.LogicOld

(* Instances of [phi], each
   with ONE existential over a sequence replaced by one candidate witness,
   in the order to be asked, at most [limit].  The universals at [phi]'s
   top-level disjunction are made free first (a premise's existential,
   negated), so a premise's bound sequence [t] is a term of the clause.
   The candidates of an existential over [Seq se]: [t ++ [e]] for the
   clause's free sequences [t] and free terms [e] of sort [se] first (a
   loop's history extended by the step's element), then [[e]], then [t].
   An [Int]-to-[Int] array bound beside the sequence -- an index map into
   it, as a filter's contract states which positions it kept -- is offered
   the constant map at the position the candidate's new element takes;
   those instances come before every one that leaves it bound.  The
   sequences [t] are ranked by how many free variables of the
   existential's body the premise binding [t] shares.  An existential whose body
   mentions no free variable outside arrays (an instance of a law over
   relations, closed but for the relations) is not instantiated: its
   witnesses are not the clause's values.  Contract: each instance implies
   [phi] -- an instance implies its existential, and a universal lifted out
   of a disjunction it does not reach is read universally by a validity
   question all the same -- so a proof of any one is a proof of [phi];
   nothing is read from a refutation of an instance.  [[]] when no
   existential has a candidate.  [rank_by_context] (default off) orders the
   candidates by what reads them (below); it changes which instances come
   within [limit], never what an instance is. *)
(* The names under whose application the variable [x] occurs in [phi]: the
   base variable of each array read chain [select (... (select y k1) ...) kn]
   with [x] free in it, each function variable applied to an argument that
   mentions [x], and each predicate variable so applied.  Read by
   [of_clause ~rank_by_context]. *)
let contexts x phi =
  let acc = ref Set.Poly.empty in
  let rec base = function
    | Term.FunApp (T_array.ASelect _, [ a; _ ], _) -> base a
    | Term.Var (y, _, _) -> Some (Ident.name_of_tvar y)
    | _ -> None
  in
  let mentions t = Set.mem (Term.tvs_of t) x in
  let rec term t =
    (match t with
    | Term.FunApp (T_array.ASelect _, _, _) when mentions t -> (
        match base t with Some y -> acc := Set.add !acc y | None -> ())
    | Term.FunApp (FVar (y, _, _), args, _) when List.exists args ~f:mentions
      ->
        acc := Set.add !acc (Ident.name_of_tvar y)
    | _ -> ());
    match t with
    | Term.FunApp (T_bool.Formula f, _, _) -> formula f
    | Term.FunApp (_, args, _) -> List.iter args ~f:term
    | Term.LetTerm (_, _, d, b, _) ->
        term d;
        term b
    | Term.Var _ -> ()
  and formula f =
    match f with
    | Formula.Atom (Atom.App (Predicate.Var (pv, _), args, _), _) ->
        if List.exists args ~f:mentions then
          acc := Set.add !acc (Ident.name_of_pvar pv);
        List.iter args ~f:term
    | Formula.Atom (Atom.App (_, args, _), _) -> List.iter args ~f:term
    | Formula.UnaryOp (_, p, _) -> formula p
    | Formula.BinaryOp (_, p, q, _) ->
        formula p;
        formula q
    | Formula.Bind (_, _, p, _) -> formula p
    | Formula.LetFormula (_, _, d, p, _) ->
        term d;
        formula p
    | _ -> ()
  in
  formula phi;
  !acc

let of_clause ?(limit = 16) ?(rank_by_context = false) phi =
  let phi = Formula.nnf_of (Formula.aconv_tvar phi) in
  let rec lift phi =
    match phi with
    | Formula.Bind (Formula.Forall, _, body, _) -> lift body
    | Formula.BinaryOp (Formula.Or, a, b, _) -> Formula.mk_or (lift a) (lift b)
    | _ -> phi
  in
  let phi = lift phi in
  let free = Set.to_list (Formula.term_sort_env_of phi) in
  let same s s' = String.equal (Term.str_of_sort s) (Term.str_of_sort s') in
  let of_sort s =
    List.filter_map free ~f:(fun (x, s') ->
        if same s s' then Some (Term.mk_var x s') else None)
  in
  (* each candidate with the length of the sequence it extends: the
     position its new element takes *)
  let disjuncts = Formula.disjuncts_list_of phi in
  (* the clause's sequences [t] nearest the existential first: ranked by
     how many free variables of its body the top-level disjuncts that
     mention [t] (the premise that binds it) share, ties in their order *)
  let cands x body se =
    let goal = Formula.tvs_of body in
    let score t =
      let x = match t with Term.Var (x, _, _) -> Some x | _ -> None in
      List.fold disjuncts ~init:Set.Poly.empty ~f:(fun acc d ->
          let fv = Formula.tvs_of d in
          match x with
          | Some x when Set.mem fv x -> Set.union acc (Set.remove fv x)
          | _ -> acc)
      |> Set.inter goal |> Set.length
    in
    let ts =
      List.stable_sort (of_sort (T_seq.SSeq se)) ~compare:(fun a b ->
          Int.compare (score b) (score a))
    and es = of_sort se in
    (* with [rank_by_context]: first the sequences [t] read under the most
       of the names [x] is read under in the existential's body
       ([contexts]; a loop's history is read by the same relations its
       extension must satisfy), then the score above; and first the elements
       the body mentions *)
    let ts, es =
      if not rank_by_context then (ts, es)
      else
        let want = contexts x body in
        let ctx t =
          match t with
          | Term.Var (y, _, _) -> Set.length (Set.inter want (contexts y phi))
          | _ -> 0
        in
        let ranked = List.map ts ~f:(fun t -> (ctx t, t)) in
        ( List.map ~f:snd
          @@ List.stable_sort ranked ~compare:(fun (a, _) (b, _) ->
                 Int.compare b a),
          let inb, outb =
            List.partition_tf es ~f:(function
              | Term.Var (y, _, _) -> Set.mem goal y
              | _ -> false)
          in
          inb @ outb )
    in
    let len t = T_seq.mk_len se t in
    List.concat_map ts ~f:(fun t ->
        List.map es ~f:(fun e ->
            (T_seq.mk_concat se t (T_seq.mk_unit se e), len t)))
    @ List.map es ~f:(fun e -> (T_seq.mk_unit se e, T_int.zero ()))
    @ List.map ts ~f:(fun t -> (t, len t))
  in
  let int_map = function
    | T_array.SArray (si, se) -> Term.is_int_sort si && Term.is_int_sort se
    | _ -> false
  in
  let is_array = function T_array.SArray _ -> true | _ -> false in
  (* the existential's instances: the body at each candidate, those with
     the bound index maps at the constant map first *)
  let instances bounds body =
    match
      List.find bounds ~f:(fun (_, s) ->
          match s with T_seq.SSeq _ -> true | _ -> false)
    with
    | Some (x, T_seq.SSeq se) ->
        let rest =
          List.filter bounds ~f:(fun (y, _) -> not (Ident.tvar_equal x y))
        in
        let maps, others = List.partition_tf rest ~f:(snd >> int_map) in
        let insts =
          List.map (cands x body se) ~f:(fun (w, pos) ->
              (Formula.subst (Map.Poly.singleton x w) body, pos))
        in
        (if List.is_empty maps then []
         else
           List.map insts ~f:(fun (inst, pos) ->
               Formula.exists others
                 (Formula.subst
                    (Map.Poly.of_alist_exn
                       (List.map maps ~f:(fun (y, _) ->
                            ( y,
                              T_array.mk_const_array T_int.SInt T_int.SInt pos ))))
                    inst)))
        @ List.map insts ~f:(fun (inst, _) -> Formula.exists rest inst)
    | _ -> []
  in
  let mentions_values bounds body =
    let bound = Set.Poly.of_list (List.map bounds ~f:fst) in
    Set.exists (Formula.term_sort_env_of body) ~f:(fun (y, s) ->
        (not (Set.mem bound y)) && not (is_array s))
  in
  (* [rewrite k w phi]: [phi] with its [k]-th instantiable existential
     (in the order [go] meets them) replaced by [w]; [count] the number
     met *)
  let count = ref 0 in
  let rec go f phi =
    match phi with
    | Formula.BinaryOp (Formula.And, a, b, _) ->
        let a = go f a in
        Formula.mk_and a (go f b)
    | Formula.BinaryOp (Formula.Or, a, b, _) ->
        let a = go f a in
        Formula.mk_or a (go f b)
    | Formula.Bind (Formula.Forall, bounds, body, _) ->
        Formula.forall bounds (go f body)
    | Formula.Bind (Formula.Exists, bounds, body, _)
      when List.exists bounds ~f:(fun (_, s) ->
               match s with T_seq.SSeq _ -> true | _ -> false)
           && mentions_values bounds body ->
        let k = !count in
        incr count;
        f k bounds body
    | Formula.Bind (Formula.Exists, bounds, body, _) ->
        Formula.exists bounds (go f body)
    | _ -> phi
  in
  (* the instances of every existential, collected without rewriting *)
  let collected = ref [] in
  ignore
    (go
       (fun k bounds body ->
         collected := (k, instances bounds body) :: !collected;
         Formula.exists bounds body)
       phi
      : Formula.t);
  List.concat_map (List.rev !collected) ~f:(fun (k, ws) ->
      List.map ws ~f:(fun w -> (k, w)))
  |> Fn.flip List.take limit
  |> List.map ~f:(fun (k, w) ->
         count := 0;
         go
           (fun k' bounds body ->
             if k = k' then w else Formula.exists bounds body)
           phi)