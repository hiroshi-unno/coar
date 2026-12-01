(* Elimination of an integer binder that occurs only in equations.

   The rule.  Let [x] be an integer variable bound by [forall] (resp.
   [exists]) over a body [B] in which every atom mentioning [x] is an equation
   [l = r] or a disequation [l <> r] that isolates [x] -- [x] occurs once, in
   one side, under [+], [-] and unary [-] only
   ([Evaluator.isolate_target]), so the atom states [x = t] (resp. its
   negation) for a term [t] free of [x] -- and let [t1 .. tk] be those terms.
   Then, in every model of linear integer arithmetic (with whatever the other
   symbols of [B] mean),
     forall x. B  <=>  B[t1/x] /\ .. /\ B[tk/x] /\ B_apart
     exists x. B  <=>  B[t1/x] \/ .. \/ B[tk/x] \/ B_apart
   where [B_apart] is [B] with every equation of [x] replaced by [false] and
   every disequation of [x] by [true].  Why: fix the other variables; a value
   of [x] either equals some [ti], and then [B] at it is [B[ti/x]], or differs
   from every [ti], and then every atom of [x] has the value [B_apart] gives
   it; and both kinds of value exist, [ti] itself and, the integers being
   infinite, a value outside the finitely many [ti].  So each conjunct
   (disjunct) is [B] at some value of [x] and every value of [x] makes [B]
   one of them.  In [B[ti/x]] an atom of [x] that states [x = tj] becomes
   [ti = tj], which is replaced by its truth value when [ti - tj], read as a
   linear sum over the integers, is a constant; otherwise it stays as the
   substituted atom.  Constants are then folded through the connectives
   (a quantifier over a constant body is that constant, the sorts being
   non-empty).

   Miniscoping.  The case split is applied to the smallest subformulas
   that need it, through the equivalences valid over a non-empty domain
     forall x. (A /\ B)  <=>  (forall x. A) /\ (forall x. B)
     forall x. (A \/ B)  <=>  A \/ (forall x. B)        when x is not in A
     forall x. (A => B)  <=>  A => (forall x. B)        when x is not in A
     forall x. (A => B)  <=>  (exists x. A) => B        when x is not in B
     forall x. ~A        <=>  ~ (exists x. A)
   and their duals for [exists] (which distributes over [\/] and [A => B]
   with no side condition: [exists x. (A => B) <=> (forall x. A) => (exists
   x. B)]).  Each subformula a case split reaches is still in the rule's
   shape for [x] when the whole body is, so the rule's condition is checked
   once on the body.  Why it matters: the case split writes [k + 1] copies of
   whatever it is applied to, and applied to a whole body it copies every
   conjunct, even one without [x]; over a block of binders the copies
   multiply, about doubling the tree per binder on a 34-binder block, while
   with miniscoping each split copies only the conjuncts that mention [x],
   whose copies mostly fold to constants, and the same block's tree shrinks
   at every binder.

   Where it helps.  A universal over a nest of single-constructor tuples,
   split into one integer per leaf, whose leaves are each fixed by a
   disequation guard in only SOME of the body's clauses: the one-point rule
   needs the guard at the top of the body's spine and finds none, and a
   solver instantiates the 34-variable quantifier by E-matching without end,
   while the case split leaves each leaf's guard decided in every copy.

   What it refuses (the binder then stays as it is): a binder of a sort other
   than [Int]; an occurrence of [x] in any other atom (an inequation, a
   predicate application, an equation that does not isolate it); a body with
   a [let] or [letrec]; a nested binder that rebinds [x]; a term [ti] that
   mentions a variable bound inside [B] (the substitution would move it out
   of its binder); and an elimination whose result would be larger than
   [max_growth] times the formula given to [rewrite], both sizes being
   [ast_size], the size of the formula as a tree: that is the size every
   later pass traverses and the solver encoding is built from, since nothing
   downstream shares a repeated subformula.  Every refusal leaves an exact
   formula. *)

open Core
open Common.Ext
open LogicOld

(* the largest tree size ([ast_size]), as a multiple of the input
   formula's, that a block's body may reach by an elimination *)
let max_growth = 16

(* [linear_reading t]: [t] as a constant plus a sum of coefficients times
   the subterms that are not [+], [-], unary [-], integer literals or a
   multiplication by an integer literal, each subterm keyed by its printed
   form (so two subterms printed alike are one summand) *)
let linear_reading t =
  let add m k c =
    Map.Poly.update m k ~f:(function None -> c | Some c' -> Z.(c + c'))
  in
  let rec go coef (const, m) = function
    | Term.FunApp (T_int.Int n, [], _) -> (Z.(const + (coef * n)), m)
    | Term.FunApp (T_int.Add, [ a; b ], _) -> go coef (go coef (const, m) a) b
    | Term.FunApp (T_int.Sub, [ a; b ], _) ->
        go (Z.neg coef) (go coef (const, m) a) b
    | Term.FunApp (T_int.Neg, [ a ], _) -> go (Z.neg coef) (const, m) a
    | Term.FunApp (T_int.Mul, [ Term.FunApp (T_int.Int n, [], _); a ], _)
    | Term.FunApp (T_int.Mul, [ a; Term.FunApp (T_int.Int n, [], _) ], _) ->
        go Z.(coef * n) (const, m) a
    | t -> (const, add m (Term.str_of t) coef)
  in
  go Z.one (Z.zero, Map.Poly.empty) t

(* [Some b] when [t1 = t2] has the truth value [b] whatever its variables
   are, read as linear sums; [None] when that reading does not decide it *)
let decide_equal t1 t2 =
  let c1, m1 = linear_reading t1 and c2, m2 = linear_reading t2 in
  let diff =
    Map.Poly.merge m1 m2 ~f:(fun ~key:_ -> function
      | `Left c -> Some c
      | `Right c -> Some (Z.neg c)
      | `Both (a, b) -> Some Z.(a - b))
  in
  if Map.Poly.for_all diff ~f:(fun c -> Z.equal c Z.zero) then
    Some (Z.equal c1 c2)
  else None

let is_target x = function
  | Term.Var (y, _, _) -> Ident.tvar_equal x y
  | _ -> false

(* the term [t] with [x = t] stated by the equation [t1 = t2], when it
   isolates [x] *)
let isolate x t1 t2 =
  Evaluator.isolate_target ~is_target:(is_target x)
    ~occurs:(fun t -> Set.mem (Term.tvs_of t) x)
    t1 t2

exception Refused

(* the terms [t1 .. tk] (without repeats) that the atoms of [x] in [body]
   equate [x] with, or [None] when [body] is outside the rule's shape for
   [x] (see the header) *)
let points_of x body =
  let inner = ref Set.Poly.empty in
  let points = ref [] in
  let rec walk = function
    | Formula.Atom (atom, _) -> (
        if Set.mem (Atom.tvs_of atom) x then
          match atom with
          | Atom.App (Predicate.Psym (T_bool.Eq | T_bool.Neq), [ t1; t2 ], _)
            -> (
              match isolate x t1 t2 with
              | Some t -> points := t :: !points
              | None -> raise Refused)
          | _ -> raise Refused)
    | Formula.UnaryOp (_, p, _) -> walk p
    | Formula.BinaryOp (_, p, q, _) ->
        walk p;
        walk q
    | Formula.Bind (_, senv, p, _) ->
        if List.exists senv ~f:(fun (y, _) -> Ident.tvar_equal x y) then
          raise Refused;
        inner := Set.union !inner (Set.Poly.of_list (List.map senv ~f:fst));
        walk p
    | Formula.LetRec _ | Formula.LetFormula _ -> raise Refused
  in
  match walk body with
  | exception Refused -> None
  | () ->
      if
        List.exists !points ~f:(fun t ->
            not (Set.is_empty (Set.inter (Term.tvs_of t) !inner)))
      then None
      else
        Some
          (List.dedup_and_sort !points ~compare:(fun a b ->
               String.compare (Term.str_of a) (Term.str_of b)))

let is_true = function Formula.Atom (Atom.True _, _) -> true | _ -> false
let is_false = function Formula.Atom (Atom.False _, _) -> true | _ -> false

(* [phi] with [true] and [false] folded through its connectives and
   quantifiers; equivalent to [phi] (sorts non-empty) *)
let rec fold_consts phi =
  match phi with
  | Formula.Atom _ | Formula.LetRec _ | Formula.LetFormula _ -> phi
  | Formula.UnaryOp (Formula.Not, p, info) ->
      let p = fold_consts p in
      if is_true p then Formula.mk_false ()
      else if is_false p then Formula.mk_true ()
      else Formula.mk_unop ~info Formula.Not p
  | Formula.BinaryOp (op, p, q, info) -> (
      let p = fold_consts p and q = fold_consts q in
      match op with
      | Formula.And ->
          if is_false p || is_false q then Formula.mk_false ()
          else if is_true p then q
          else if is_true q then p
          else Formula.mk_binop ~info op p q
      | Formula.Or ->
          if is_true p || is_true q then Formula.mk_true ()
          else if is_false p then q
          else if is_false q then p
          else Formula.mk_binop ~info op p q
      | Formula.Imply ->
          if is_false p || is_true q then Formula.mk_true ()
          else if is_true p then q
          else if is_false q then fold_consts (Formula.mk_neg p)
          else Formula.mk_binop ~info op p q
      | Formula.Iff ->
          if is_true p then q
          else if is_true q then p
          else if is_false p then fold_consts (Formula.mk_neg q)
          else if is_false q then fold_consts (Formula.mk_neg p)
          else Formula.mk_binop ~info op p q
      | Formula.Xor ->
          if is_false p then q
          else if is_false q then p
          else if is_true p then fold_consts (Formula.mk_neg q)
          else if is_true q then fold_consts (Formula.mk_neg p)
          else Formula.mk_binop ~info op p q)
  | Formula.Bind (binder, senv, p, info) ->
      let p = fold_consts p in
      if is_true p || is_false p then p else Formula.mk_bind ~info binder senv p

(* [body] at a value of [x]: [Some t], the value [t]; [None], a value
   different from every point of [x].  Assumes [points_of x body] holds. *)
let rec instance x value phi =
  match phi with
  | Formula.Atom (atom, info) -> (
      if not (Set.mem (Atom.tvs_of atom) x) then phi
      else
        match atom with
        | Atom.App (Predicate.Psym ((T_bool.Eq | T_bool.Neq) as p), [ t1; t2 ], _)
          -> (
            let holds =
              match value with
              | None -> Some false
              | Some t ->
                  Option.bind (isolate x t1 t2) ~f:(fun point ->
                      decide_equal t point)
            in
            let positive = match p with T_bool.Eq -> true | _ -> false in
            match (holds, value) with
            | Some b, _ -> Formula.mk_bool (Bool.equal b positive)
            | None, Some t ->
                Formula.mk_atom ~info
                  (Atom.subst (Map.Poly.singleton x t) atom)
            | None, None -> assert false)
        | _ -> assert false)
  | Formula.UnaryOp (op, p, info) ->
      Formula.mk_unop ~info op (instance x value p)
  | Formula.BinaryOp (op, p, q, info) ->
      Formula.mk_binop ~info op (instance x value p) (instance x value q)
  | Formula.Bind (binder, senv, p, info) ->
      Formula.mk_bind ~info binder senv (instance x value p)
  | Formula.LetRec _ | Formula.LetFormula _ -> phi


(* [case_split binder (x, sort) body]: [binder x. body] by the case split
   of the header applied to [body] as a whole; [body] itself under [binder]
   when [body] is outside the rule's shape for [x], which [eliminate] never
   asks for (the shape holds of every subformula it reaches) *)
let case_split binder (x, sort) body =
  match points_of x body with
  | None -> Formula.mk_bind binder [ (x, sort) ] body
  | Some points ->
      let parts =
        List.map
          (List.map points ~f:Option.some @ [ None ])
          ~f:(fun v -> fold_consts (instance x v body))
      in
      fold_consts
      @@
      match binder with
      | Formula.Exists -> Formula.or_of parts
      | _ -> Formula.and_of parts

(* [eliminate binder (x, sort) phi]: a formula free of [x] equivalent to
   [binder x. phi] ([binder] being [Forall] or [Exists]), by the
   miniscoping equivalences of the header down to the subformulas where a
   case split is needed.  Assumes [points_of x phi] is [Some _] and [phi] is
   let-free. *)
let rec eliminate binder ((x, _) as xs) phi =
  let free_of p = not (Set.mem (Formula.tvs_of p) x) in
  if free_of phi then phi
  else
    let elim = eliminate binder xs
    and elim_dual = eliminate (Formula.flip_quantifier binder) xs in
    match (binder, phi) with
    | _, Formula.UnaryOp (Formula.Not, p, info) ->
        fold_consts (Formula.mk_neg ~info (elim_dual p))
    | Formula.Forall, Formula.BinaryOp (Formula.And, _, _, _) ->
        fold_consts
        @@ Formula.and_of (List.map (Formula.conjuncts_list_of phi) ~f:elim)
    | Formula.Exists, Formula.BinaryOp (Formula.Or, _, _, _) ->
        fold_consts
        @@ Formula.or_of (List.map (Formula.disjuncts_list_of phi) ~f:elim)
    | Formula.Forall, Formula.BinaryOp (Formula.Or, _, _, _) ->
        let out, inn =
          List.partition_tf (Formula.disjuncts_list_of phi) ~f:free_of
        in
        if List.is_empty out then case_split binder xs phi
        else fold_consts @@ Formula.or_of (out @ [ elim (Formula.or_of inn) ])
    | Formula.Exists, Formula.BinaryOp (Formula.And, _, _, _) ->
        let out, inn =
          List.partition_tf (Formula.conjuncts_list_of phi) ~f:free_of
        in
        if List.is_empty out then case_split binder xs phi
        else
          fold_consts @@ Formula.and_of (out @ [ elim (Formula.and_of inn) ])
    | Formula.Exists, Formula.BinaryOp (Formula.Imply, p, q, info) ->
        fold_consts (Formula.mk_imply ~info (elim_dual p) (elim q))
    | Formula.Forall, Formula.BinaryOp (Formula.Imply, p, q, info)
      when free_of p ->
        fold_consts (Formula.mk_imply ~info p (elim q))
    | Formula.Forall, Formula.BinaryOp (Formula.Imply, p, q, info)
      when free_of q ->
        fold_consts (Formula.mk_imply ~info (elim_dual p) q)
    | _ -> case_split binder xs phi

(* [rewrite phi]: every [forall] and [exists] block of [phi], innermost first,
   with each of its integer binders that the rule applies to (header)
   eliminated ([eliminate]), in the order of the block, while the body stays
   within [max_growth] times [phi]'s tree size.  Each binder eliminated is the
   phase-time event [sweep/equation-binder-eliminated], and each kept because
   its elimination would pass [max_growth] the event
   [sweep/equation-binder-refused-growth], so a run's phase report counts
   where the rule acted.  Equivalent to [phi] in every model
   of the theory; no free variable is added. *)
let rewrite phi =
  let cap = max_growth * Formula.ast_size phi in
  let rec go phi =
    match phi with
    | Formula.Atom _ | Formula.LetRec _ | Formula.LetFormula _ -> phi
    | Formula.UnaryOp (op, p, info) -> Formula.mk_unop ~info op (go p)
    | Formula.BinaryOp (op, p, q, info) -> Formula.mk_binop ~info op (go p) (go q)
    | Formula.Bind (((Formula.Forall | Formula.Exists) as binder), senv, body, info)
      ->
        let body = go body in
        if not (Formula.is_let_free body) then Formula.mk_bind ~info binder senv body
        else
          let kept, body =
            List.fold senv ~init:([], body) ~f:(fun (kept, body) (x, sort) ->
                if
                  (not (Term.is_int_sort sort))
                  || not (Set.mem (Formula.tvs_of body) x)
                then ((x, sort) :: kept, body)
                else
                  match points_of x body with
                  | None -> ((x, sort) :: kept, body)
                  | Some _ ->
                      let body' = eliminate binder (x, sort) body in
                      if Formula.ast_size body' > cap then (
                        Common.PhaseTime.event
                          "sweep/equation-binder-refused-growth";
                        ((x, sort) :: kept, body))
                      else (
                        Common.PhaseTime.event
                          "sweep/equation-binder-eliminated";
                        (kept, body')))
          in
          Formula.mk_bind_if_bounded ~info binder (List.rev kept) body
    | Formula.Bind _ -> phi
  in
  go phi
