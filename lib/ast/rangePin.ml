(* Pin the width of a bounded integer existential and expand it into its
   instances.

   WHAT.  [pin ~width phi] looks, in the positive positions of [phi] (under
   [not], [and], [or] and [=>], polarity tracked; nothing inside a binder,
   [<=>], [xor], [let] or a recursive definition), for a block [exists x. B]
   binding one integer [x] whose body's top-level conjunction holds a lower
   bound [x >= lo] and an upper bound [x < hi] -- comparisons of [x] with
   coefficient one or minus one, read by [IntBinderSplit.atom_threshold], so
   [lo] and [hi] are free of [x].  Each such block is replaced by
   [B[x := lo] \/ .. \/ B[x := lo + width - 1]] and the equation
   [hi = lo + width] is collected.  The result is [Some (pins, phi')] when at
   least one block was replaced, [None] otherwise.  Requires [width >= 1].

   CLAIM.  In every model in which every pin holds, [phi'] is equivalent to
   [phi]: the range [lo <= x < hi] then has exactly the elements
   [lo .. lo + width - 1], and [B] implies the range, so [exists x. B] is the
   disjunction of [B] at those elements.  Positive positions only are
   rewritten, so the equivalence propagates to the whole formula.  Hence a
   model of [pins /\ not phi'] is a model of [not phi] -- a countermodel to the
   validity of [phi].  Nothing is claimed in the other direction: that
   [pins => phi'] is valid says nothing about [phi], so only a countermodel of
   the pinned question may be read.  Substitution is capture-avoiding, so a
   binder inside [B] does not capture a variable of [lo].

   WHY.  A validity question with such an existential has, in its negation, a
   universal [forall x. lo <= x < hi => not B]; over a body that reads bits of
   sequence elements through [int_to_bv], [div] and [mod], Z3 (5.1.0) left the
   negation undecided at 30 s while the width [hi - lo] was free, and answered
   [sat] in 0.1 s once [hi = lo + k] was asserted (any [k] from 1 to 64),
   whereas an inequality [hi - lo <= 4] was still undecided.  A validation
   question left undecided learns nothing, so a CEGIS loop that meets one with
   every candidate proposes the same candidate again. *)
open Core
open Common.Ext
open LogicOld

let rec conjuncts phi =
  match phi with
  | Formula.BinaryOp (Formula.And, p, q, _) -> conjuncts p @ conjuncts q
  | _ -> [ phi ]

(* [Some (lo, hi)] when a conjunct of [body] is [x >= lo] and another is
   [x < hi], the first of each kind *)
let bounds_of x body =
  let cs = conjuncts body in
  let find upper =
    List.find_map cs ~f:(fun c ->
        match IntBinderSplit.atom_threshold x c with
        | Some (t, is_upper) when Bool.(is_upper = upper) -> Some t
        | _ -> None)
  in
  match (find false, find true) with
  | Some lo, Some hi -> Some (lo, hi)
  | _ -> None

let pin ~width phi =
  if width < 1 then None
  else
    let pins = ref [] in
    let rec tr pos phi =
      match phi with
      | Formula.UnaryOp (Formula.Not, p, info) ->
          Formula.mk_neg ~info (tr (not pos) p)
      | Formula.BinaryOp (((Formula.And | Formula.Or) as op), p, q, info) ->
          Formula.mk_binop ~info op (tr pos p) (tr pos q)
      | Formula.BinaryOp (Formula.Imply, p, q, info) ->
          Formula.mk_imply ~info (tr (not pos) p) (tr pos q)
      | Formula.Bind (Formula.Exists, [ (x, s) ], body, _)
        when pos && Term.is_int_sort s -> (
          match bounds_of x body with
          | None -> phi
          | Some (lo, hi) ->
              pins :=
                Formula.eq hi (T_int.mk_add lo (T_int.mk_int (Z.of_int width)))
                :: !pins;
              Formula.or_of
              @@ List.init width ~f:(fun i ->
                  Formula.subst
                    (Map.Poly.singleton x
                       (T_int.mk_add lo (T_int.mk_int (Z.of_int i))))
                    body))
      | _ -> phi
    in
    let phi' = tr true phi in
    match !pins with [] -> None | ps -> Some (List.rev ps, phi')

(* [Some q] where [q] is [pins => phi'] for [pin ~width phi]; a countermodel
   of [q] is one of [phi] (see the claim above) *)
let pinned_question ~width phi =
  Option.map (pin ~width phi) ~f:(fun (pins, phi') ->
      Formula.mk_imply (Formula.and_of pins) phi')

(* GROUND RANGES.  [expand_ground ~max_width phi] replaces, everywhere in
   [phi] (bottom-up, inside binders too), a block [exists x. B] binding one
   integer [x] whose body's top-level conjunction holds [x >= lo] and
   [x < hi], and a block [forall x. B] whose body's top-level disjunction
   holds [x < lo] and [x >= hi], with [lo] and [hi] simplifying to integer
   numerals and [hi - lo <= max_width], by the disjunction (the conjunction)
   of [B] at [lo .. hi - 1] ([false] / [true] for an empty range).  Each
   replacement is an equivalence in every model, since the integers are the
   same in all of them, so the result means what [phi] means and an answer
   about it is one about [phi].  Why: a truth-table cell asking whether an
   example's two sequences disagree on a bit of the range [1, 2) was left
   undecided by Z3 at budgets of 2 s and more as a quantified question, and
   decided in 0.3 s as its one instance. *)
let rec disjuncts phi =
  match phi with
  | Formula.BinaryOp (Formula.Or, p, q, _) -> disjuncts p @ disjuncts q
  | _ -> [ phi ]

let numeral t =
  let t = Evaluator.simplify_term t in
  if T_int.is_int t then Some (T_int.let_int t) else None

(* [Some (lo, hi)] when parts of [ps] bound [x] as below: [lower] reads the
   part giving [lo], [upper] the part giving [hi] *)
let ground_range ~max_width x ps ~lo_is_upper =
  let find want =
    List.find_map ps ~f:(fun c ->
        match IntBinderSplit.atom_threshold x c with
        | Some (t, is_upper) when Bool.(is_upper = want) -> numeral t
        | _ -> None)
  in
  match (find lo_is_upper, find (not lo_is_upper)) with
  | Some lo, Some hi when Z.(leq (hi - lo) (of_int max_width)) -> Some (lo, hi)
  | _ -> None

let expand_ground ~max_width phi =
  let instances x body lo hi =
    let n = max 0 (Z.to_int (Z.sub hi lo)) in
    List.init n ~f:(fun i ->
        Formula.subst
          (Map.Poly.singleton x (T_int.mk_int (Z.add lo (Z.of_int i))))
          body)
  in
  let rec tr phi =
    match phi with
    | Formula.UnaryOp (Formula.Not, p, info) -> Formula.mk_neg ~info (tr p)
    | Formula.BinaryOp (op, p, q, info) ->
        Formula.mk_binop ~info op (tr p) (tr q)
    | Formula.Bind (b, senv, body, info) -> (
        let body = tr body in
        match (b, senv) with
        | Formula.Exists, [ (x, s) ] when Term.is_int_sort s -> (
            (* [x >= lo] reads as not-upper, [x < hi] as upper *)
            match
              ground_range ~max_width x (conjuncts body) ~lo_is_upper:false
            with
            | Some (lo, hi) -> Formula.or_of (instances x body lo hi)
            | None -> Formula.mk_bind ~info b senv body)
        | Formula.Forall, [ (x, s) ] when Term.is_int_sort s -> (
            (* the disjunct [x < lo] reads as upper, [x >= hi] as not-upper *)
            match
              ground_range ~max_width x (disjuncts body) ~lo_is_upper:true
            with
            | Some (lo, hi) -> Formula.and_of (instances x body lo hi)
            | None -> Formula.mk_bind ~info b senv body)
        | _ -> Formula.mk_bind ~info b senv body)
    | _ -> phi
  in
  tr phi

(* The width [expand_ground] uses in truth-table cells and validation
   questions.  The complete optional value belongs to one solver operation,
   is inherited by its child domains, and is restored across nested calls. *)
let ground_expansion_width =
  Domain.DLS.new_key ~split_from_parent:Fn.id (fun () -> None)

let with_ground_expansion_width width f =
  let previous = Domain.DLS.get ground_expansion_width in
  Domain.DLS.set ground_expansion_width width;
  Exn.protect ~f ~finally:(fun () ->
      Domain.DLS.set ground_expansion_width previous)

let set_ground_expansion_width width =
  Domain.DLS.set ground_expansion_width width

(* [expand_ground] at the configured width, the identity when none is *)
let expand_ground_configured phi =
  match Domain.DLS.get ground_expansion_width with
  | Some max_width when not (Formula.is_quantifier_free phi) ->
      expand_ground ~max_width phi
  | _ -> phi

(* CLOSED INTEGER QUANTIFIERS OVER STORE CHAINS.
   [decide_ground_store_ranges phi] replaces, bottom-up, each block
   [forall x. B] or [exists x. B] binding one integer [x] by [true] or [false]
   when it can be decided by evaluation alone, and leaves every other block as
   it is.  It returns the result with the number of blocks replaced and the
   number of closed blocks it left (a body outside the shape below, or one
   that failed to evaluate).

   ASSUMES nothing of [phi].  A block is decided only when
   - it is closed: no free term variable, no predicate variable and no
     application of a function variable, so that every symbol in it is
     interpreted and its value is the same in every model;
   - every occurrence of [x] in [B] is either in an atom that
     [IntBinderSplit.atom_threshold] reads as [x < c] or [x >= c], or in an
     integer equation or disequation equivalent to [x = c], with [c]
     simplifying to an integer numeral, or the index of an array read
     [select a x] with [x] not in [a]; [B] binds nothing and has no [let]
     (a formula held in a term is looked into under the same rule);
   - every array [a] read at [x] evaluates to an array value: a default and
     finitely many stored entries (a chain of [store]s over a constant array);
     before this is checked, an array [lambda y. v] whose body does not
     mention [y] is written as the constant array of [v], a read of a lambda
     array as its body at the index, and a read of a store over a lambda
     array as a conditional on the stored index (each the same value);
   - [B] evaluates at every point below.
   A closed block whose body does not mention [x] is replaced by its body
   (the integers are not empty).

   GUARANTEES: the result is equivalent to [phi] in every model.  Let [C] be
   the thresholds [c] above (with [c] and [c + 1] for an equation), [S] the
   union of the stored indices of the arrays read at [x], and [p1 < .. < pn]
   the elements of [C], [S] and [{s + 1 | s in S}].  On each of the intervals
   [(-inf, p1)], [[pi, pi+1)] and [[pn, +inf)] every threshold atom has one
   value (no threshold lies strictly inside; an interval holding [c] of an
   equation is [{c}]), and every read [select a x] has one value: an interval
   holding a stored index [s] is [{s}], since [s] and [s + 1] are both cut
   points, and on any other interval every read is its array's default.  So
   [B] is constant on each interval, and the block is the conjunction (the
   disjunction) of [B]'s values at [p1 - 1], [p1], .., [pn] (at [0] when
   there is no cut point).  At most [|C| + 2 |S| + 1] evaluations, whatever
   the numerals.

   Why: a truth-table cell of a bounded-universal qualifier at a ground
   example is asked, after simplification, as such a closed question
   ([forall j. 0 <= -1 - j \/ 0 = -(store (const 0) 0 1)[j] \/ j >= 0]),
   each in a fresh Z3 context released by a forced full collection; on one
   liveness problem with a few hundred such qualifiers the collections took
   most of a 300 s run. *)
let decide_ground_store_ranges phi =
  let decided = ref 0 and kept = ref 0 in
  (* Arrays rewritten into forms [Evaluator] reads, each the same value in
     every model: a constant lambda array as the constant array; a read of a
     lambda array as its body at the index (beta reduction, substitution being
     capture-avoiding); and a read of a store over a lambda array as
     [ite (i = k) e (select a i)] (read over write) *)
  let rec over_lambda = function
    | Term.FunApp (T_array.ALambda _, _, _) -> true
    | Term.FunApp (T_array.AStore _, [ a; _; _ ], _) -> over_lambda a
    | _ -> false
  in
  let rec const_term t =
    match t with
    | Term.FunApp (T_array.ASelect (si, se), [ a; i ], info) -> (
        let a = const_term a and i = const_term i in
        match read a i with
        | Some r -> r
        | None -> Term.mk_fsym_app ~info (T_array.ASelect (si, se)) [ a; i ])
    | Term.FunApp (T_array.ALambda ((y, si), se), [ b ], info) ->
        let b = const_term b in
        if Set.mem (Term.tvs_of b) y then
          Term.mk_fsym_app ~info (T_array.ALambda ((y, si), se)) [ b ]
        else T_array.mk_const_array si se b
    | Term.FunApp (T_bool.Formula f, [], info) ->
        Term.mk_fsym_app ~info (T_bool.Formula (const_formula f)) []
    | Term.FunApp (sym, args, info) ->
        Term.mk_fsym_app ~info sym (List.map args ~f:const_term)
    | Term.Var _ | Term.LetTerm _ -> t
  (* [a] and [i] already rewritten *)
  and read a i =
    match a with
    | Term.FunApp (T_array.ALambda ((y, _), _), [ b ], _) ->
        Some (const_term (Term.subst (Map.Poly.singleton y i) b))
    | Term.FunApp (T_array.AStore (si, se), [ a0; k; e ], _) when over_lambda a0
      ->
        let rest =
          match read a0 i with
          | Some r -> r
          | None -> T_array.mk_select si se a0 i
        in
        Some (T_bool.ifte (Formula.eq i k) e rest)
    | _ -> None
  and const_formula f =
    match f with
    | Formula.Atom (Atom.App (Predicate.Psym p, ts, i), info) ->
        Formula.mk_atom ~info
          (Atom.mk_app ~info:i (Predicate.Psym p) (List.map ts ~f:const_term))
    | Formula.UnaryOp (op, p, info) -> Formula.mk_unop ~info op (const_formula p)
    | Formula.BinaryOp (op, p, q, info) ->
        Formula.mk_binop ~info op (const_formula p) (const_formula q)
    | _ -> f
  in
  (* [Some (cuts, arrays)] accumulated when [x] occurs only as allowed above *)
  let rec scan_term x ((cuts, arrays) as acc) t =
    if not (Set.mem (Term.tvs_of t) x) then Some acc
    else
      match t with
      | Term.FunApp (T_array.ASelect _, [ a; Term.Var (y, _, _) ], _)
        when Ident.tvar_equal x y && not (Set.mem (Term.tvs_of a) x) ->
          Some (cuts, a :: arrays)
      | Term.FunApp (T_bool.Formula f, [], _) -> scan_formula x acc f
      | Term.FunApp (T_array.ALambda _, _, _) -> None
      | Term.FunApp (_, args, _) ->
          List.fold args ~init:(Some acc) ~f:(fun acc t ->
              Option.bind acc ~f:(fun acc -> scan_term x acc t))
      | Term.Var _ | Term.LetTerm _ -> None
  and scan_formula x ((cuts, arrays) as acc) f =
    match f with
    | Formula.Atom (Atom.App (Predicate.Psym psym, ts, _), _) -> (
        let by_terms () =
          List.fold ts ~init:(Some acc) ~f:(fun acc t ->
              Option.bind acc ~f:(fun acc -> scan_term x acc t))
        in
        match IntBinderSplit.atom_threshold x f with
        | Some (c, _) -> (
            match numeral c with
            | Some n -> Some (n :: cuts, arrays)
            | None -> None)
        | None -> (
            (* [x = c] or [x != c] with [c] a numeral: constant off [c] *)
            match (psym, ts) with
            | (T_bool.Eq | T_bool.Neq), [ t1; t2 ]
              when Term.is_int_sort (Term.sort_of t1) -> (
                match
                  (Evaluator.affine_part_in x t1, Evaluator.affine_part_in x t2)
                with
                | Some (a1, r1), Some (a2, r2) -> (
                    let a = Z.sub a1 a2 and r = T_int.mk_sub r1 r2 in
                    let c =
                      if Z.equal a Z.one then Some (T_int.mk_neg r)
                      else if Z.equal a Z.minus_one then Some r
                      else None
                    in
                    match Option.bind c ~f:numeral with
                    | Some n when not (Set.mem (Term.tvs_of r) x) ->
                        Some (n :: Z.succ n :: cuts, arrays)
                    | _ -> by_terms ())
                | _ -> by_terms ())
            | _ -> by_terms ()))
    | Formula.Atom ((Atom.True _ | Atom.False _), _) -> Some acc
    | Formula.UnaryOp (_, p, _) -> scan_formula x acc p
    | Formula.BinaryOp (_, p, q, _) ->
        Option.bind (scan_formula x acc p) ~f:(fun acc -> scan_formula x acc q)
    | _ -> None
  in
  let closed block =
    Set.is_empty (Formula.tvs_of block)
    && Set.is_empty (Formula.pvs_of block)
    && Set.is_empty (Formula.fvar_apps_of block)
  in
  (* [Some v]: the block's value; [conj] for the universal *)
  let decide ~conj x body =
    let body = const_formula body in
    match scan_formula x ([], []) body with
    | None -> None
    | Some (cuts, arrays) -> (
        try
          let stored =
            List.concat_map arrays ~f:(fun a ->
                match Evaluator.eval_term a with
                | Value.Arr (_, _, m) ->
                    List.concat_map (Map.Poly.keys m) ~f:(function
                      | Value.Int k -> [ k; Z.succ k ]
                      | _ -> failwith "a non-integer stored index")
                | _ -> failwith "not an array value")
          in
          let points =
            match List.dedup_and_sort ~compare:Z.compare (cuts @ stored) with
            | [] -> [ Z.zero ]
            | p1 :: _ as ps -> Z.pred p1 :: ps
          in
          let at k =
            Evaluator.eval ~env:(Map.Poly.singleton x (Value.Int k)) body
          in
          Some
            (if conj then List.for_all points ~f:at
             else List.exists points ~f:at)
        with exn_ when not (Common.Timer.is_async exn_) -> None)
  in
  let rec tr phi =
    match phi with
    | Formula.UnaryOp (Formula.Not, p, info) -> Formula.mk_neg ~info (tr p)
    | Formula.BinaryOp (op, p, q, info) ->
        Formula.mk_binop ~info op (tr p) (tr q)
    | Formula.Bind (b, senv, body, info) -> (
        let body = tr body in
        let block = Formula.mk_bind ~info b senv body in
        match (b, senv) with
        | (Formula.Forall | Formula.Exists), [ (x, s) ]
          when Term.is_int_sort s && closed block ->
            if not (Set.mem (Formula.tvs_of body) x) then (
              (* a vacuous binder over the (non-empty) integers *)
              incr decided;
              body)
            else (
              match
                decide ~conj:(match b with Formula.Forall -> true | _ -> false)
                  x body
              with
              | Some v ->
                  incr decided;
                  if v then Formula.mk_true () else Formula.mk_false ()
              | None ->
                  incr kept;
                  block)
        | _ -> block)
    | _ -> phi
  in
  let phi' = if Formula.is_quantifier_free phi then phi else tr phi in
  (phi', !decided, !kept)

(* FREE ARRAYS READ AT AN EXISTENTIAL INDEX.
   [free_array_index_sets phi] is [Some psi] with [psi] quantifier-free and
   VALID EXACTLY WHEN [phi] IS, or [None] when [phi] is outside the shape
   below; nothing else may be read of [psi] (it is not equivalent to [phi] in
   a model, and a countermodel of it is not one of [phi]).

   ASSUMES nothing of [phi]; free variables are read universally, as a
   validity question reads them.  Steps, on the negation normal form:
   (1) each universal reached from the root through conjunctions,
       disjunctions and universals is removed, its variables renamed to fresh
       free variables (a formula is valid exactly when its matrix at fresh
       constants is; each occurrence gets its own);
   (2) every read of a [store] chain over a free array variable [f] is
       written by read-over-write as [ite (i = k) e (select f' i)] (the same
       value in every model), so a free array variable then occurs as the
       array of a read;
   (3) each remaining existential [exists x. B] reached from the root through
       conjunctions and disjunctions, binding one integer [x] over a
       quantifier-free [B], is replaced by a finite disjunction (below);
   any other binder, a [let], a predicate variable, a function variable or a
   block outside the shape gives [None].

   A block [exists x. B] is replaced only when every occurrence of [x] in [B]
   is (a) in an atom [IntBinderSplit.atom_threshold] reads as [x < c] or
   [x >= c], or an integer (dis)equation equivalent to [x = c], [c] a term
   that mentions no bound variable (a numeral, or a term over free
   variables); (b) the index of a read [select a x] of a closed array [a]
   that evaluates to an array value (a default and finitely many stored
   entries); or (c) the index of a read [select f x] of a free array
   variable [f] that occurs nowhere in [phi] except as the array of reads
   whose index is this block's [x] or mentions no bound variable.  Let [P]
   be the terms [c] of (a), the stored indices of (b) and the other read
   indices of each [f] of (c), anywhere in [phi]; in a model they denote a
   finite set of integers, and the gaps are the maximal intervals of the
   integers outside it.  The representatives [R]: when every point is a
   numeral, one integer of each gap (when [P] is empty, [0]); otherwise
   [p - 1] and [p + 1] for every [p] of [P], which in every model include an
   integer of each gap.  The block becomes
     [\/_{p in P} B[x := p]  \/  \/_{r in R} B[select f x := w_f^r][x := r]]
   with [w_f^r] a fresh free variable of [f]'s element sort for each [r] and
   each [f] of (c).

   GUARANTEES (exactness, for validity): with the block at a positive
   position, the formula is valid iff it is with the block replaced.  A
   countermodel of the original yields one of the replacement by setting each
   [w_f^r] to [f]'s value at [r] (every disjunct then implies the block); a
   countermodel of the replacement yields one of the original by changing
   each [f] of (c) on every gap to [w_f^r] of a representative [r] in that
   gap, which no other read of [f] sees (they are at points of [P]), and on a
   gap every threshold atom and every read of a closed array is constant.  Blocks are replaced one at a time, each a free
   array of (c) being read at the variable of one block only.

   [max_points] bounds the size of [P] (a size bound only: past it the block
   is not replaced and the result is [None]).

   Why: a truth-table cell of a parametric example, whose free array is
   unconstrained, is asked as a closed-over-the-array quantified question
   ([forall b. 0 <= -1 - b \/ 0 <= b - 1 \/ true = c0[b]] and its negation's
   [exists b. 0 > -1 - b /\ 0 > b - 1 /\ true != c0[b]]), each in a Z3 context
   of its own released by a forced full collection; on one liveness problem
   the synthesizer asked 2,910 of them in a run, its Z3 work took 5 s and the
   collections 178 s.  The quantifier-free form is asked in a pooled context. *)
let free_array_index_sets ?(max_points = 256) phi =
  let exception Outside in
  let rec skolem phi =
    match phi with
    | Formula.BinaryOp (((Formula.And | Formula.Or) as op), p, q, info) ->
        Formula.mk_binop ~info op (skolem p) (skolem q)
    | Formula.Bind (Formula.Forall, senv, body, _) ->
        let sub =
          List.map senv ~f:(fun (x, s) ->
              (x, Term.mk_var (Ident.mk_fresh_tvar ()) s))
        in
        skolem (Formula.subst (Map.Poly.of_alist_exn sub) body)
    | _ -> phi
  in
  let rec free_based = function
    | Term.Var _ -> true
    | Term.FunApp (T_array.AStore _, [ a; _; _ ], _) -> free_based a
    | _ -> false
  in
  (* (2): read-over-write over store chains on a variable *)
  let rec row_term t =
    match t with
    | Term.FunApp (T_array.ASelect (si, se), [ a; i ], info) ->
        let a = row_term a and i = row_term i in
        read ~info si se a i
    | Term.FunApp (T_bool.Formula f, [], info) ->
        Term.mk_fsym_app ~info (T_bool.Formula (row_formula f)) []
    | Term.FunApp (sym, args, info) ->
        Term.mk_fsym_app ~info sym (List.map args ~f:row_term)
    | Term.Var _ -> t
    | Term.LetTerm _ -> raise Outside
  and read ~info si se a i =
    match a with
    | Term.FunApp (T_array.AStore _, [ a0; k; e ], _) when free_based a0 ->
        T_bool.ifte (Formula.eq i k) e (read ~info si se a0 i)
    | _ -> Term.mk_fsym_app ~info (T_array.ASelect (si, se)) [ a; i ]
  and row_formula f =
    match f with
    | Formula.Atom (Atom.App (Predicate.Psym p, ts, i), info) ->
        Formula.mk_atom ~info
          (Atom.mk_app ~info:i (Predicate.Psym p) (List.map ts ~f:row_term))
    | Formula.Atom ((Atom.True _ | Atom.False _), _) -> f
    | Formula.Atom _ -> raise Outside
    | Formula.UnaryOp (op, p, info) -> Formula.mk_unop ~info op (row_formula p)
    | Formula.BinaryOp (op, p, q, info) ->
        Formula.mk_binop ~info op (row_formula p) (row_formula q)
    | Formula.Bind (b, senv, body, info) ->
        Formula.mk_bind ~info b senv (row_formula body)
    | Formula.LetRec _ | Formula.LetFormula _ -> raise Outside
  in
  try
    let psi = row_formula (skolem (Formula.nnf_of phi)) in
    if
      (not (Set.is_empty (Formula.pvs_of psi)))
      || not (Set.is_empty (Formula.fvar_apps_of psi))
    then raise Outside;
    let free_arrays =
      Set.filter (Formula.term_sort_env_of psi) ~f:(function
        | _, T_array.SArray (T_int.SInt, _) -> true
        | _ -> false)
      |> Set.to_list |> List.map ~f:fst
      |> Set.Poly.of_list
    in
    (* census of the free arrays' occurrences: [bad] when one occurs other
       than as the array of a read at a numeral or at the variable of the
       innermost enclosing existential block (by number); [nums] their
       numeral read indices; [at] the blocks reading them at the variable *)
    (* every variable a binder of [psi] binds: a point of [P] must mention
       none of them, so that it denotes one integer in a model *)
    let bound =
      let rec of_formula = function
        | Formula.Atom (Atom.App (_, ts, _), _) -> Set.Poly.union_list (List.map ts ~f:of_term)
        | Formula.Atom _ -> Set.Poly.empty
        | Formula.UnaryOp (_, p, _) -> of_formula p
        | Formula.BinaryOp (_, p, q, _) -> Set.union (of_formula p) (of_formula q)
        | Formula.Bind (_, senv, body, _) ->
            Set.union (Set.Poly.of_list (List.map senv ~f:fst)) (of_formula body)
        | Formula.LetRec _ | Formula.LetFormula _ -> raise Outside
      and of_term = function
        | Term.FunApp (T_bool.Formula p, [], _) -> of_formula p
        | Term.FunApp (_, args, _) -> Set.Poly.union_list (List.map args ~f:of_term)
        | Term.Var _ -> Set.Poly.empty
        | Term.LetTerm _ -> raise Outside
      in
      of_formula psi
    in
    let unbound t = Set.are_disjoint (Term.tvs_of t) bound in
    let bad = Hash_set.Poly.create () in
    let nums = Hashtbl.Poly.create () in
    let at = Hashtbl.Poly.create () in
    let counter = ref 0 in
    let rec census_term env t =
      match t with
      | Term.FunApp (T_array.ASelect _, [ Term.Var (f, _, _); i ], _)
        when Set.mem free_arrays f -> (
          census_term env i;
          match i with
          | Term.Var (y, _, _) when List.Assoc.mem env ~equal:Ident.tvar_equal y
            ->
              let b = List.Assoc.find_exn env ~equal:Ident.tvar_equal y in
              Hashtbl.update at f ~f:(function
                | None -> Set.Poly.singleton b
                | Some s -> Set.add s b)
          | _ ->
              if unbound i then Hashtbl.add_multi nums ~key:f ~data:i
              else Hash_set.add bad f)
      | Term.Var (f, _, _) -> if Set.mem free_arrays f then Hash_set.add bad f
      | Term.FunApp (T_bool.Formula p, [], _) ->
          census_formula ~top:false env p
      | Term.FunApp (_, args, _) -> List.iter args ~f:(census_term env)
      | Term.LetTerm _ -> raise Outside
    (* [top]: reached from the root through conjunctions and disjunctions,
       where (3) numbers and replaces the blocks, in this walk's order *)
    and census_formula ~top env = function
      | Formula.Atom (Atom.App (_, ts, _), _) -> List.iter ts ~f:(census_term env)
      | Formula.Atom _ -> ()
      | Formula.UnaryOp (_, p, _) -> census_formula ~top:false env p
      | Formula.BinaryOp ((Formula.And | Formula.Or), p, q, _) ->
          census_formula ~top env p;
          census_formula ~top env q
      | Formula.BinaryOp (_, p, q, _) ->
          census_formula ~top:false env p;
          census_formula ~top:false env q
      | Formula.Bind (Formula.Exists, [ (x, T_int.SInt) ], body, _)
        when top && Formula.is_quantifier_free body ->
          incr counter;
          census_formula ~top:false ((x, !counter) :: env) body
      | Formula.Bind (_, senv, body, _) ->
          (* not a block: its variables are not indices of a block *)
          census_formula ~top:false
            (List.filter env ~f:(fun (y, _) ->
                 not (List.Assoc.mem senv ~equal:Ident.tvar_equal y)))
            body
      | Formula.LetRec _ | Formula.LetFormula _ -> raise Outside
    in
    census_formula ~top:true [] psi;
    (* (3): the scan of a block's body as in [decide_ground_store_ranges],
       with reads of free arrays at [x] collected apart *)
    let rec scan_term x ((cuts, ground, free) as acc) t =
      if not (Set.mem (Term.tvs_of t) x) then Some acc
      else
        match t with
        | Term.FunApp (T_array.ASelect _, [ a; Term.Var (y, _, _) ], _)
          when Ident.tvar_equal x y && not (Set.mem (Term.tvs_of a) x) -> (
            match a with
            | Term.Var (f, _, _) when Set.mem free_arrays f ->
                Some (cuts, ground, f :: free)
            | _ when Set.is_empty (Term.tvs_of a) -> Some (cuts, a :: ground, free)
            | _ -> None)
        | Term.FunApp (T_bool.Formula f, [], _) -> scan_formula x acc f
        | Term.FunApp (T_array.ALambda _, _, _) -> None
        | Term.FunApp (_, args, _) ->
            List.fold args ~init:(Some acc) ~f:(fun acc t ->
                Option.bind acc ~f:(fun acc -> scan_term x acc t))
        | Term.Var _ | Term.LetTerm _ -> None
    and scan_formula x ((cuts, ground, free) as acc) f =
      match f with
      | Formula.Atom (Atom.App (Predicate.Psym psym, ts, _), _) -> (
          let by_terms () =
            List.fold ts ~init:(Some acc) ~f:(fun acc t ->
                Option.bind acc ~f:(fun acc -> scan_term x acc t))
          in
          match IntBinderSplit.atom_threshold x f with
          | Some (c, _) ->
              if unbound c && not (Set.mem (Term.tvs_of c) x) then
                Some (c :: cuts, ground, free)
              else None
          | None -> (
              match (psym, ts) with
              | (T_bool.Eq | T_bool.Neq), [ t1; t2 ]
                when Term.is_int_sort (Term.sort_of t1) -> (
                  match
                    (Evaluator.affine_part_in x t1, Evaluator.affine_part_in x t2)
                  with
                  | Some (a1, r1), Some (a2, r2) -> (
                      let a = Z.sub a1 a2 and r = T_int.mk_sub r1 r2 in
                      let c =
                        if Z.equal a Z.one then Some (T_int.mk_neg r)
                        else if Z.equal a Z.minus_one then Some r
                        else None
                      in
                      match c with
                      | Some c when (not (Set.mem (Term.tvs_of r) x)) && unbound c
                        ->
                          Some (c :: cuts, ground, free)
                      | _ -> by_terms ())
                  | _ -> by_terms ())
              | _ -> by_terms ()))
      | Formula.Atom ((Atom.True _ | Atom.False _), _) -> Some acc
      | Formula.UnaryOp (_, p, _) -> scan_formula x acc p
      | Formula.BinaryOp (_, p, q, _) ->
          Option.bind (scan_formula x acc p) ~f:(fun acc ->
              scan_formula x acc q)
      | _ -> None
    in
    let rec replace_reads x ws t =
      match t with
      | Term.FunApp (T_array.ASelect _, [ Term.Var (f, _, _); Term.Var (y, _, _) ], _)
        when Ident.tvar_equal x y && List.Assoc.mem ws ~equal:Ident.tvar_equal f
        ->
          List.Assoc.find_exn ws ~equal:Ident.tvar_equal f
      | Term.FunApp (T_bool.Formula p, [], info) ->
          Term.mk_fsym_app ~info (T_bool.Formula (replace_reads_formula x ws p)) []
      | Term.FunApp (sym, args, info) ->
          Term.mk_fsym_app ~info sym (List.map args ~f:(replace_reads x ws))
      | Term.Var _ | Term.LetTerm _ -> t
    and replace_reads_formula x ws f =
      match f with
      | Formula.Atom (Atom.App (p, ts, i), info) ->
          Formula.mk_atom ~info
            (Atom.mk_app ~info:i p (List.map ts ~f:(replace_reads x ws)))
      | Formula.UnaryOp (op, p, info) ->
          Formula.mk_unop ~info op (replace_reads_formula x ws p)
      | Formula.BinaryOp (op, p, q, info) ->
          Formula.mk_binop ~info op (replace_reads_formula x ws p)
            (replace_reads_formula x ws q)
      | _ -> f
    in
    let element_sort f =
      match Set.find (Formula.term_sort_env_of psi) ~f:(fun (g, _) ->
                Ident.tvar_equal f g) with
      | Some (_, T_array.SArray (_, se)) -> se
      | _ -> raise Outside
    in
    let counter = ref 0 in
    let reduce x body =
      incr counter;
      let b = !counter in
      match scan_formula x ([], [], []) body with
      | None -> raise Outside
      | Some (cuts, ground, free) ->
          let free = List.dedup_and_sort ~compare:Ident.tvar_compare free in
          List.iter free ~f:(fun f ->
              if
                Hash_set.mem bad f
                || not
                     (Set.equal
                        (Option.value (Hashtbl.find at f) ~default:Set.Poly.empty)
                        (Set.Poly.singleton b))
              then raise Outside);
          let stored =
            List.concat_map ground ~f:(fun a ->
                match Evaluator.eval_term a with
                | Value.Arr (_, _, m) ->
                    List.map (Map.Poly.keys m) ~f:(function
                      | Value.Int k -> T_int.mk_int k
                      | _ -> raise Outside)
                | _ -> raise Outside)
          in
          let read_nums =
            List.concat_map free ~f:(fun f ->
                Option.value (Hashtbl.find nums f) ~default:[])
          in
          let points = cuts @ stored @ read_nums in
          (* the representatives: with every point a numeral, one per gap
             (the integer below the least point, and the successor of each
             point not followed by the next); otherwise, the points' values
             being unknown, each point's predecessor and successor, which in
             every model include one integer of each gap (the successor of
             the greatest point below it, or the predecessor of the least
             point); a representative that falls on a point only adds a
             disjunct that implies the block *)
          let points, reps =
            match Option.all (List.map points ~f:numeral) with
            | Some ns ->
                let ns = List.dedup_and_sort ~compare:Z.compare ns in
                let reps =
                  match ns with
                  | [] -> [ Z.zero ]
                  | p1 :: _ ->
                      let rec gaps = function
                        | p :: (q :: _ as rest) ->
                            if Z.geq (Z.sub q p) (Z.of_int 2) then
                              Z.succ p :: gaps rest
                            else gaps rest
                        | [ pn ] -> [ Z.succ pn ]
                        | [] -> []
                      in
                      Z.pred p1 :: gaps ns
                in
                (List.map ns ~f:T_int.mk_int, List.map reps ~f:T_int.mk_int)
            | None ->
                ( points,
                  List.concat_map points ~f:(fun p ->
                      [ T_int.mk_sub p (T_int.one ()); T_int.mk_add p (T_int.one ()) ])
                )
          in
          if List.length points > max_points then raise Outside;
          let at_point k body = Formula.subst (Map.Poly.singleton x k) body in
          let at_gap r =
            let ws =
              List.map free ~f:(fun f ->
                  (f, Term.mk_var (Ident.mk_fresh_tvar ()) (element_sort f)))
            in
            at_point r (replace_reads_formula x ws body)
          in
          Formula.or_of
            (List.map points ~f:(fun p -> at_point p body)
            @ List.map reps ~f:at_gap)
    in
    let rec tr = function
      | Formula.BinaryOp (((Formula.And | Formula.Or) as op), p, q, info) ->
          let p = tr p in
          Formula.mk_binop ~info op p (tr q)
      | Formula.Bind (Formula.Exists, [ (x, T_int.SInt) ], body, _)
        when Formula.is_quantifier_free body ->
          reduce x body
      | Formula.Bind _ -> raise Outside
      | phi -> phi
    in
    let psi = tr psi in
    if Formula.is_quantifier_free psi then Some psi else None
  with
  | Outside -> None
  | exn_ when not (Common.Timer.is_async exn_) -> None
