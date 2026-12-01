(** Judging candidate atoms by a countermodel, for the Houdini-style pre-pass of
    the PCSat validator ([houdini.questions.drop_by_model]): classic Houdini's
    conjunction question in front of the per-atom questions. Independent of the
    validator's functor, so that it can be tested on its own. *)

open Core
open Common.Ext
open Ast
open Ast.LogicOld

(* Literals: integer numerals, the Boolean constants, and datatype
   constructors applied to literals -- the values a solver's model writes. *)
let rec is_literal = function
  | Term.FunApp (T_int.Int _, [], _) -> true
  | Term.FunApp
      (T_bool.Formula (Formula.Atom ((Atom.True _ | Atom.False _), _)), [], _)
    ->
      true
  | Term.FunApp (T_dt.DTCons _, args, _) -> List.for_all args ~f:is_literal
  | _ -> false

(* [literal_eq t1 t2], for two literals of one sort, is whether they denote
   the same value.  Exact: numerals are equal iff their integers are, and
   constructor terms are equal iff they have the same constructor and equal
   arguments (constructors are injective and pairwise distinct, and a finite
   constructor term of a codatatype is bisimilar to another finite one only
   when the two are the same term). *)
let rec literal_eq t1 t2 =
  match (t1, t2) with
  | Term.FunApp (T_int.Int n1, [], _), Term.FunApp (T_int.Int n2, [], _) ->
      Z.equal n1 n2
  | ( Term.FunApp (T_bool.Formula (Formula.Atom (a1, _)), [], _),
      Term.FunApp (T_bool.Formula (Formula.Atom (a2, _)), [], _) ) -> (
      match (a1, a2) with
      | Atom.True _, Atom.True _ | Atom.False _, Atom.False _ -> true
      | _ -> false)
  | ( Term.FunApp (T_dt.DTCons (n1, _, _), args1, _),
      Term.FunApp (T_dt.DTCons (n2, _, _), args2, _) ) ->
      String.equal n1 n2
      && List.length args1 = List.length args2
      && List.for_all2_exn args1 args2 ~f:literal_eq
  | _ -> false

(* The indices of a store chain over a constant array, outermost first, when
   every index is a literal: the shape a solver's model gives an array value
   (an [as-array] graph is decoded into exactly this). *)
let rec chain_indices = function
  | Term.FunApp (T_array.AConst _, [ _ ], _) -> Some []
  | Term.FunApp (T_array.AStore _, [ a; k; _ ], _) when is_literal k ->
      Option.map (chain_indices a) ~f:(fun ks -> k :: ks)
  | _ -> None

(* Read over write at a literal index of a chain whose indices are literals:
   the value of the outermost write at an equal index, else the constant's
   default.  [None] off that shape. *)
let rec read_chain a i =
  match a with
  | Term.FunApp (T_array.AConst _, [ d ], _) -> Some d
  | Term.FunApp (T_array.AStore _, [ a'; k; v ], _) when is_literal k ->
      if literal_eq i k then Some v else read_chain a' i
  | _ -> None

(* [resolve_reads phi] replaces every read of a literal-indexed chain at a
   literal index by its value.  An equivalence (the theory of arrays' read
   over write, with the index comparisons decided exactly by [literal_eq]);
   needed because the simplifier decides a comparison of two datatype
   indices only when their constructors differ.  [Formula.map_term] rebuilds
   bottom-up, so a read nested in an index is resolved first.  [fired], when
   given, is set when at least one read was replaced. *)
let resolve_reads ?fired phi =
  Formula.map_term phi ~f:(function
    | Term.FunApp (T_array.ASelect _, [ a; i ], _) as t when is_literal i -> (
        match read_chain a i with
        | Some v ->
            Option.iter fired ~f:(fun r -> r := true);
            v
        | None -> t)
    | t -> t)

exception Off_shape

(* The largest number of instances [expand_block] builds for one quantifier
   block: a bound on the size of the formula it returns, so that a model with
   many writes is judged by the per-atom question as before.  A block over
   one index of a model's arrays has as many instances as the arrays have
   writes plus one. *)
let max_instances = 4096

(* [expand_block binder senv body], for a quantifier-free [body], is
   [Some phi] with [phi] equivalent to [Bind (binder, senv, body)] and
   quantifier-free, or [None] off the shape below.

   Each bound variable is of a FINITE sort -- [Bool], or a datatype whose
   constructors all have no argument -- and then ranges over all its values,
   or of sort [Int], and then every occurrence of it is in one of three
   CONTEXTS whose other parts mention no bound variable: (a) the index of a
   read [select a x] of an array [a] that is a store chain over a constant
   with literal indices; (b) an argument of a constructor index
   [select a (K .. x ..)], the other arguments mentioning no bound variable
   and [a] such a chain; (c) a side of an equation or a disequation whose
   other side is an integer numeral; (d) a comparison [t1 op t2], [op] one of
   [=], [<>], [<=], [<], [>=], [>], whose [t1 - t2] is [k * x + c] with [k]
   and [c] integer numerals: built from [x] and numerals by [+], [-], unary
   minus and multiplication by a numeral (the shape of a range guard such as
   [0 <= x /\ x <= N - 1] once the model has given [N] its value).  The
   CRITICAL values of [x] are the chains' integer indices of (a), the integer
   arguments at [x]'s position of the chains' indices built with [K] in (b)
   (an index with another constructor cannot equal [K ..]; one whose argument
   there is not a numeral is off the shape), the numerals of (c), and for
   (d) with [k <> 0] its THRESHOLD: the solution [-c / k] of an equation or
   disequation when [k] divides [c] (none otherwise), and for an inequality,
   read as [k' * x + c' >= 0] over the integers, the least [x] that makes it
   true when [k' > 0] and the least [x] above the ones that make it true when
   [k' < 0] -- the one place where its value changes from [x - 1] to [x].

   Without a context (d) inequality, [x] ranges over its critical values and
   one more integer above them all.  Exact: for an [x] outside the critical
   values every context has one value independent of [x] -- the chain's
   default in (a) and (b), since no written index equals the read one, and
   false (true) for the equation (disequation) in (c) and (d) -- so, the
   other variables fixed, [body] has one truth value at every non-critical
   [x], and the added integer is one of them.  With one, [x] ranges over its
   critical values, one integer below them all, one above, and the integer
   just above each critical value that is not itself critical, one for each
   gap between consecutive critical values.  Exact: inside a maximal run of
   non-critical integers the contexts of (a)-(c) have the value above, and an
   inequality of (d) cannot change value, since its threshold would then lie
   in the run; so [body] is constant on each run, and each run holds one of
   the added integers.  Variables do not interact: a context of one integer
   variable mentions no other bound variable, so the argument holds for each
   one with the others fixed, and the instances are the product of the
   ranges.
   [binder] [Forall] takes their conjunction, [Exists] their disjunction.
   Free variables of [body] are kept: the equivalence holds at every value
   of them.  [None] too when the product has more than [max_instances]
   instances. *)
let expand_block binder senv body =
  let finite_values s =
    if Term.is_bool_sort s then Some [ T_bool.mk_true (); T_bool.mk_false () ]
    else
      match s with
      | T_dt.SDT dt
        when List.for_all (Datatype.conses_of dt) ~f:(fun c ->
                 List.is_empty (Datatype.sorts_of_cons dt c)) ->
          Some
            (List.map (Datatype.conses_of dt) ~f:(fun c ->
                 T_dt.mk_cons dt (Datatype.name_of_cons c) []))
      | _ -> None
  in
  let all_bound = Set.Poly.of_list (List.map senv ~f:fst) in
  let ints = Hashtbl.Poly.create () in
  (* the integer variables met in an inequality of context (d) *)
  let ordered = Hash_set.Poly.create () in
  let finite = ref [] in
  let classified =
    List.for_all senv ~f:(fun (x, s) ->
        match finite_values s with
        | Some vs ->
            finite := (x, vs) :: !finite;
            true
        | None when Term.is_int_sort s ->
            Hashtbl.set ints ~key:x ~data:[];
            true
        | None -> false)
  in
  if (not classified) || not (Formula.is_quantifier_free body) then None
  else
    let is_int_var = function
      | Term.Var (x, _, _) -> Hashtbl.mem ints x
      | _ -> false
    in
    let closed t = Set.are_disjoint (Term.tvs_of t) all_bound in
    let add x = function
      | Term.FunApp (T_int.Int n, [], _) ->
          Hashtbl.update ints x ~f:(function
            | Some ns -> n :: ns
            | None -> [ n ])
      | _ -> raise Off_shape
    in
    (* [lin t] is [Some (x, k, c)] when [t] is [k * x + c] over one bound
       integer variable [x] ([None] for [x] when [k] is zero or [t] has no
       variable) and integer numerals, built by [+], [-], unary minus and
       multiplication by a numeral; [None] otherwise *)
    let rec lin t =
      let combine f (x1, k1, c1) (x2, k2, c2) =
        match (x1, x2) with
        | Some a, Some b when not (Stdlib.( = ) a b) -> None
        | _ ->
            let k = f k1 k2 in
            Some
              ( (if Z.equal k Z.zero then None else Option.first_some x1 x2),
                k,
                f c1 c2 )
      in
      match t with
      | Term.Var (x, _, _) when Hashtbl.mem ints x ->
          Some (Some x, Z.one, Z.zero)
      | Term.FunApp (T_int.Int n, [], _) -> Some (None, Z.zero, n)
      | Term.FunApp (T_int.Neg, [ t ], _) ->
          Option.map (lin t) ~f:(fun (x, k, c) -> (x, Z.neg k, Z.neg c))
      | Term.FunApp (T_int.Nop, [ t ], _) -> lin t
      | Term.FunApp (T_int.Add, [ t1; t2 ], _) ->
          Option.bind (lin t1) ~f:(fun l1 ->
              Option.bind (lin t2) ~f:(fun l2 -> combine Z.add l1 l2))
      | Term.FunApp (T_int.Sub, [ t1; t2 ], _) ->
          Option.bind (lin t1) ~f:(fun l1 ->
              Option.bind (lin t2) ~f:(fun l2 -> combine Z.sub l1 l2))
      | Term.FunApp (T_int.Mul, [ t1; t2 ], _) -> (
          match (lin t1, lin t2) with
          | Some (None, _, n), Some (x, k, c) | Some (x, k, c), Some (None, _, n)
            ->
              let k = Z.mul n k in
              Some ((if Z.equal k Z.zero then None else x), k, Z.mul n c)
          | _ -> None)
      | _ -> None
    in
    (* context (d): [Some ()] when the comparison [t1 op t2] has the shape,
       after recording its threshold; [None] leaves it to the other cases *)
    let comparison psym t1 t2 =
      let mentions t = not (closed t) in
      if not (mentions t1 || mentions t2) then None
      else
        match (lin t1, lin t2) with
        | Some l1, Some l2 -> (
            let x, k, c =
              match (l1, l2) with
              | (Some x, k1, c1), (_, k2, c2) | (None, k1, c1), (Some x, k2, c2)
                ->
                  (Some x, Z.sub k1 k2, Z.sub c1 c2)
              | (None, _, c1), (None, _, c2) -> (None, Z.zero, Z.sub c1 c2)
            in
            let both_vars =
              match (l1, l2) with
              | (Some a, _, _), (Some b, _, _) -> not (Stdlib.( = ) a b)
              | _ -> false
            in
            if both_vars then None
            else
              match x with
              | None -> Some () (* [k] is zero: one value at every [x] *)
              | Some _ when Z.equal k Z.zero -> Some ()
              | Some x -> (
                  let add_z n =
                    Hashtbl.update ints x ~f:(function
                      | Some ns -> n :: ns
                      | None -> [ n ])
                  in
                  (* [k' * x + c' >= 0] *)
                  let ge k' c' =
                    Hash_set.add ordered x;
                    add_z
                      (if Z.gt k' Z.zero then Z.cdiv (Z.neg c') k'
                       else Z.succ (Z.fdiv c' (Z.neg k')))
                  in
                  match psym with
                  | T_bool.Eq | T_bool.Neq ->
                      if Z.equal (Z.rem c k) Z.zero then
                        add_z (Z.neg (Z.div c k));
                      Some ()
                  | T_int.Geq ->
                      ge k c;
                      Some ()
                  | T_int.Gt ->
                      ge k (Z.pred c);
                      Some ()
                  | T_int.Leq ->
                      ge (Z.neg k) (Z.neg c);
                      Some ()
                  | T_int.Lt ->
                      ge (Z.neg k) (Z.pred (Z.neg c));
                      Some ()
                  | _ -> None))
        | _ -> None
    in
    let chain a =
      if not (closed a) then raise Off_shape;
      match chain_indices a with Some ks -> ks | None -> raise Off_shape
    in
    let rec term t =
      match t with
      | Term.Var (x, _, _) -> if Hashtbl.mem ints x then raise Off_shape
      | Term.FunApp (T_array.ASelect _, [ a; (Term.Var (x, _, _) as i) ], _)
        when is_int_var i ->
          List.iter (chain a) ~f:(add x)
      | Term.FunApp
          ( T_array.ASelect _,
            [ a; Term.FunApp (T_dt.DTCons (k, _, _), args, _) ],
            _ )
        when List.exists args ~f:is_int_var ->
          List.iter args ~f:(fun arg ->
              if not (is_int_var arg || closed arg) then raise Off_shape);
          List.iter (chain a) ~f:(function
            | Term.FunApp (T_dt.DTCons (k', _, _), args', _)
              when String.equal k k' ->
                List.iter2_exn args args' ~f:(fun arg v ->
                    match arg with
                    | Term.Var (x, _, _) when is_int_var arg -> add x v
                    | _ -> ())
            | Term.FunApp (T_dt.DTCons _, _, _) -> ()
            | _ -> raise Off_shape)
      | Term.FunApp (T_bool.Formula phi, args, _) ->
          formula phi;
          List.iter args ~f:term
      | Term.FunApp (T_array.ALambda _, _, _) | Term.LetTerm _ ->
          if not (closed t) then raise Off_shape
      | Term.FunApp (_, args, _) -> List.iter args ~f:term
    and formula phi =
      match phi with
      | Formula.Atom
          (Atom.App (Predicate.Psym (T_bool.Eq | T_bool.Neq), [ t1; t2 ], _), _)
        when is_int_var t1 || is_int_var t2 -> (
          match (t1, t2) with
          | Term.Var (x, _, _), n when is_int_var t1 -> add x n
          | n, Term.Var (x, _, _) -> add x n
          | _ -> raise Off_shape)
      | Formula.Atom
          ( Atom.App
              ( Predicate.Psym
                  ((T_bool.Eq | T_bool.Neq | T_int.(Geq | Gt | Leq | Lt)) as
                   psym),
                [ t1; t2 ],
                _ ),
            _ )
        when Option.is_some (comparison psym t1 t2) ->
          ()
      | Formula.Atom (Atom.App (_, args, _), _) -> List.iter args ~f:term
      | Formula.Atom _ -> ()
      | Formula.UnaryOp (_, p, _) -> formula p
      | Formula.BinaryOp (_, p, q, _) ->
          formula p;
          formula q
      | Formula.Bind _ | Formula.LetRec _ | Formula.LetFormula _ ->
          raise Off_shape
    in
    match formula body with
    | exception Off_shape -> None
    | () ->
        let ranges =
          !finite
          @ List.map (Hashtbl.to_alist ints) ~f:(fun (x, ns) ->
              let ns = List.dedup_and_sort ns ~compare:Z.compare in
              let above =
                match List.last ns with Some m -> Z.succ m | None -> Z.zero
              in
              if not (Hash_set.mem ordered x) then
                (x, List.map (ns @ [ above ]) ~f:T_int.mk_int)
              else
                (* below them all, each critical value and the integer just
                   above it when that one is not critical, so one per gap
                   and one above them all *)
                let below = match ns with m :: _ -> [ Z.pred m ] | [] -> [] in
                let rec with_gaps = function
                  | m :: (m' :: _ as rest) ->
                      if Z.lt (Z.succ m) m' then m :: Z.succ m :: with_gaps rest
                      else m :: with_gaps rest
                  | [ m ] -> [ m; Z.succ m ]
                  | [] -> [ Z.zero ]
                in
                (x, List.map (below @ with_gaps ns) ~f:T_int.mk_int))
        in
        let size =
          List.fold ranges ~init:1 ~f:(fun acc (_, vs) ->
              if acc > max_instances then acc else acc * List.length vs)
        in
        if size > max_instances then None
        else
          let assignments =
            List.fold ranges ~init:[ [] ] ~f:(fun acc (x, vs) ->
                List.concat_map acc ~f:(fun sub ->
                    List.map vs ~f:(fun v -> (x, v) :: sub)))
          in
          let instances =
            List.map assignments ~f:(fun sub ->
                Evaluator.simplify @@ resolve_reads
                @@ Formula.subst (Map.Poly.of_alist_exn sub) body)
          in
          if not (Hash_set.is_empty ordered) then
            Common.PhaseTime.event_here "model-quantifier-expanded-ordered";
          Some
            (match binder with
            | Formula.Forall -> Formula.and_of instances
            | _ -> Formula.or_of instances)

(* [expand_quantifiers phi] expands, innermost first, every [forall] and
   [exists] of [phi] outside a term that [expand_block] expands; an
   equivalence, and the identity on the rest. *)
let rec expand_quantifiers phi =
  match phi with
  | Formula.Bind (((Formula.Forall | Formula.Exists) as b), senv, body, _) -> (
      let body = expand_quantifiers body in
      match expand_block b senv body with
      | Some phi' ->
          Common.PhaseTime.event_here "model-quantifier-expanded";
          phi'
      | None ->
          Common.PhaseTime.event_here "model-quantifier-declined";
          Formula.mk_bind b senv body)
  | Formula.UnaryOp (Formula.Not, p, _) -> Formula.mk_neg (expand_quantifiers p)
  | Formula.BinaryOp (op, p, q, _) ->
      Formula.mk_binop op (expand_quantifiers p) (expand_quantifiers q)
  | _ -> phi

(* What [model] makes of the ground instance [phi] of a candidate atom:
   [`False] or [`True] when substituting the model's values and simplifying
   decides it, [`Undecided] otherwise (a variable the model leaves out, an
   application of a function the simplifier does not evaluate, a quantifier
   off [expand_block]'s shape).  Sound in the one direction the caller relies
   on: [`False] only when [phi] is false in the model, since substitution,
   read over write at literal indices, the exact expansion of a quantifier
   over the model's arrays ([expand_block]) and simplification preserve the
   value in it.  A model of an
   uninterpreted sort names its elements [<sort>!val!<n>], distinct names
   being distinct elements; the simplifier treats them as variables, so an
   equation between two of them is decided here by name. *)
let instantiate (model : model) phi =
  (* read by name and sort over [phi]: an entry a pooled context holds at
     another sort says nothing about [phi]'s variable *)
  let sub = model_assigned_subst ~target:(Formula.term_sort_env_of phi) model in
  let universe_element = function
    | Term.Var (Ident.Tvar n, _, _)
      when String.is_substring n ~substring:"!val!" ->
        Some n
    | _ -> None
  in
  let decide_elements phi =
    Evaluator.simplify
    @@ Formula.map_atom phi ~f:(fun atm ->
        match atm with
        | Atom.App
            (Predicate.Psym ((T_bool.Eq | T_bool.Neq) as op), [ t1; t2 ], _)
          -> (
            match (universe_element t1, universe_element t2) with
            | Some n1, Some n2 ->
                Formula.mk_bool
                  (Bool.equal (String.equal n1 n2)
                     (match op with T_bool.Eq -> true | _ -> false))
            | _ -> Formula.mk_atom atm)
        | _ -> Formula.mk_atom atm)
  in
  let fired = ref false in
  let phi =
    Evaluator.simplify @@ resolve_reads ~fired @@ Formula.subst sub phi
  in
  if !fired then Common.PhaseTime.event_here "model-read-resolved";
  decide_elements
  @@
  if Formula.is_quantifier_free phi then phi
  else Evaluator.simplify @@ expand_quantifiers phi

let judge (model : model) phi =
  try
    let phi = instantiate model phi in
    if Formula.is_false phi then `False
    else if Formula.is_true phi then `True
    else `Undecided
  with exn_ when not (Common.Timer.is_async exn_) -> `Undecided

(* [judge] and, where it is undecided, a solver: [sat] asked of the instance
   with the model's values substituted ([`Unsat] makes it [`False]) and then
   of its negation ([`Unsat] makes it [`True]).  What the substitution leaves
   open -- a model element's name, a variable the model leaves out, a term
   the theory leaves open -- is left to the solver, so an [`Unsat] holds for
   every value of it, the model's included: sound in both directions as far
   as [sat]'s [`Unsat] is.  For an atom the simplifier does not decide: an
   application of a recursive function, or a quantifier over the model's
   arrays off [expand_block]'s shape. *)
let judge_by_solver ~sat (model : model) phi =
  match judge model phi with
  | (`True | `False) as r -> r
  | `Undecided -> (
      try
        let phi = instantiate model phi in
        match sat phi with
        | `Unsat -> `False
        | _ -> (
            match sat (Formula.mk_neg phi) with
            | `Unsat -> `True
            | _ -> `Undecided)
      with exn_ when not (Common.Timer.is_async exn_) -> `Undecided)

(* [run ~stop ~ask ~judge ?aside ?bisect atoms] is [(proved, dropped)]:
   [proved] the atoms of [atoms] whose conjunction (or, with [bisect], the
   conjunction of a part of them) one question [ask] proved, [dropped] the
   atoms of [atoms] and [aside] a countermodel [judge]d [`False].  Every
   other atom is left to the caller's per-atom question.

   Contract, for a clause question [body => head] whose [body] is fixed:
   [ask held] proves [body => /\ held] ([`Proved]) or gives a model of
   [body /\ ~(/\ held)] ([`Refuted m]).  Then every atom of [proved] has a
   valid per-atom question (its head is implied by a proved conjunction that
   contains it), and every atom of [dropped] has a per-atom question refuted
   by the very model that dropped it: the model satisfies [body], whichever
   conjunction it was found for, and the atom is false in it.  So when every
   per-atom question decides, keeping [proved], dropping [dropped] and
   asking the rest one by one keeps exactly the atoms the per-atom questions
   alone would keep.

   The loop: ask the held atoms; on a refutation judge the held atoms and
   the ones set aside, drop the ones judged [`False], and ask the rest of
   the held ones again; when a countermodel drops nothing but judges some
   held atom [`True] and some [`Undecided], set the undecided ones aside
   (their own questions decide them) and ask the [`True] ones again; stop
   on a proof, an undecided question, a countermodel that drops nothing
   otherwise, one held atom or fewer, or [stop ()].  [prejudge m atoms]
   is called once per countermodel, with every atom about to be judged
   against it, before [judge]: a place to judge them all at once.  [aside] (default
   none) are atoms never put in a conjunction, only judged against each
   countermodel: atoms whose questions are expensive in a conjunction, such
   as existentials over sequences.

   [bisect] (default [false]): an undecided question of two or more held
   atoms is not the end; its held atoms are split into a first and a second
   half, in order, and the loop runs on the first half and then on what is
   left of the second, each half going on as above (so a half may itself be
   split).  While the first half runs, the second half's atoms are judged
   against each countermodel too and dropped when [`False], as an atom set
   aside is.  The contract above covers it: a proof of a half proves each of
   its atoms' own questions, and a countermodel of any conjunction drops only
   atoms false in a model of [body].  A conjunction of [n] atoms that no
   countermodel splits is asked as at most [n - 1] conjunction questions
   before its single atoms reach the caller, whose [n] per-atom questions
   make [2n - 1] at most, against the [n + 1] of stopping at once; what it
   buys is that one undecided conjunction no longer sends every held atom to
   its own question when a smaller conjunction decides.  With [bisect] off
   the questions, their order and the result are those of the loop without
   it. *)
let run ?(aside = []) ?(prejudge = fun _ _ -> ()) ?(bisect = false) ~stop ~ask
    ~judge atoms =
  (* the held atoms and the halves waiting their turn carry their position
     in [atoms]; [gone] holds the positions of the waiting atoms a
     countermodel has judged [`False] *)
  let gone = Hash_set.create (module Int) in
  let atoms_of = List.map ~f:snd in
  let rec loop held later aside dropped =
    if List.length held <= 1 || stop () then ([], aside, dropped)
    else
      match ask (atoms_of held) with
      | `Proved -> (atoms_of held, aside, dropped)
      | `Undecided when bisect ->
          let h1, h2 = List.split_n held (List.length held / 2) in
          let p1, aside, dropped = loop h1 (h2 :: later) aside dropped in
          let h2 =
            List.filter h2 ~f:(fun (i, _) -> not (Hash_set.mem gone i))
          in
          let p2, aside, dropped = loop h2 later aside dropped in
          (p1 @ p2, aside, dropped)
      | `Undecided -> ([], aside, dropped)
      | `Refuted model ->
          let waiting =
            List.concat_map later
              ~f:(List.filter ~f:(fun (i, _) -> not (Hash_set.mem gone i)))
          in
          prejudge model (atoms_of held @ aside @ atoms_of waiting);
          let split xs ~atom =
            let judged = List.map xs ~f:(fun x -> (x, judge model (atom x))) in
            let with_ v =
              List.filter_map judged ~f:(fun (x, r) ->
                  if Stdlib.(r = v) then Some x else None)
            in
            (with_ `False, with_ `True, with_ `Undecided)
          in
          let f, t, u = split held ~atom:snd in
          let af, at, au = split aside ~atom:Fn.id in
          let lf, _, _ = split waiting ~atom:snd in
          List.iter lf ~f:(fun (i, _) -> Hash_set.add gone i);
          let aside = at @ au
          and dropped = atoms_of f @ af @ atoms_of lf @ dropped in
          if not (List.is_empty f) then loop (t @ u) later aside dropped
          else if (not (List.is_empty t)) && not (List.is_empty u) then
            loop t later (atoms_of u @ aside) dropped
          else ([], aside, dropped)
  in
  let proved, _, dropped =
    loop (List.mapi atoms ~f:(fun i a -> (i, a))) [] aside []
  in
  (proved, dropped)

(* [merge_universals atoms]: the conjunction of [atoms] with the universals
   over one list of bound sorts merged into one universal, for the head of the
   conjunction question of [run] ([houdini.questions.merge_universal_heads]).

   Contract: the result is a list whose conjunction is equivalent to the
   conjunction of [atoms] (in every interpretation, any domains, empty ones
   included); every atom that is not a universal, or is not merged, is
   returned physically unchanged, and the order is that of [atoms], a merged
   group standing where its first member stood.  A group is the universals
   [forall xs. A] of [atoms] whose bound sort lists equal the first member's;
   a later member [forall ys. B] joins it only when its bound names are
   pairwise distinct and no name of [xs] is free in it, and then contributes
   [B[xs/ys]] (capture-avoiding, simultaneous substitution).  A group of one
   member is that member.

   Why exact: [forall ys. B] is [forall xs. B[xs/ys]] by renaming its bound
   variables (no name of [xs] is free in it, the substitution avoids the
   binders inside [B], and pairwise distinct [ys] make the renaming a
   bijection), and [forall xs. A /\ forall xs. C] is [forall xs. (A /\ C)],
   the distribution of a universal over a conjunction, valid over any domain.
   The first member's bound names are required pairwise distinct too, since a
   repeated name shadows and the renaming above would not be a bijection.

   Why it exists: the conjunction question refutes the negated conjunction,
   a disjunction of one existential per quantified atom, and a solver
   introduces one witness per existential and instantiates every universal of
   the body with each; with several hundred universal atoms that is a
   quadratic number of instances, and the question ran out of its budget,
   while a merged head has one existential per bound sort list.  The atoms
   judged against a countermodel are still the original ones. *)
let merge_universals atoms =
  let distinct xs =
    List.length xs = Set.length (Set.Poly.of_list (List.map xs ~f:fst))
  in
  let sorts xs = List.map xs ~f:snd in
  (* one group per first member: its bound list and its renamed bodies,
     newest first *)
  let groups : (sort_env_list * Formula.t list ref) list ref = ref [] in
  let out =
    List.filter_map atoms ~f:(fun phi ->
        match phi with
        | Formula.Bind (Formula.Forall, (_ :: _ as ys), body, _)
          when distinct ys -> (
            match
              List.find !groups ~f:(fun (xs, _) ->
                  Stdlib.( = ) (sorts xs) (sorts ys))
            with
            | Some (xs, bodies) ->
                let fvs = Formula.fvs_of phi in
                if List.exists xs ~f:(fun (x, _) -> Set.mem fvs x) then
                  Some (`Atom phi)
                else
                  let ren =
                    Map.Poly.of_alist_exn
                    @@ List.map2_exn ys xs ~f:(fun (y, _) (x, s) ->
                        (y, Term.mk_var x s))
                  in
                  bodies := Formula.subst ren body :: !bodies;
                  None
            | None ->
                let bodies = ref [] in
                groups := (ys, bodies) :: !groups;
                Some (`Group (phi, ys, body, bodies)))
        | _ -> Some (`Atom phi))
  in
  List.map out ~f:(function
    | `Atom phi -> phi
    | `Group (phi, xs, body, bodies) ->
        if List.is_empty !bodies then phi
        else Formula.mk_forall xs (Formula.and_of (body :: List.rev !bodies)))
