(* Meaning-preserving simplification of a muCLP problem before it is solved.
   [f] runs, in order: optionally, the one-point rule on quantified integer
   variables ([OnePoint]; with [one_point_split], on by default, also real
   ones, after reading strict-order pairs as disequations and distributing a
   quantifier over the moves of a game); removal of redundant quantifiers and of lets; inlining of
   a predicate called exactly once, from a predicate defined before it;
   optionally, removal of argument positions whose parameters are only passed
   on to such positions; optionally, elimination of quantifiers over variables that are adjustable
   (each occurs once, so the term ranges over its whole sort and the quantifier
   can move onto the argument position); removal of predicates unreachable from
   the query; removal of predicate arguments that are the same constant at every
   call; optionally, removal of predicate arguments that every call fills with
   the same term of the other arguments; replacement of each quantified subformula free of predicate variables
   by [true] when Z3 shows it valid, or by [false] when Z3 shows it
   unsatisfiable (an undecided query leaves it alone); and a final
   simplification and inlining.  With [enable] off only the first step runs.
   Every step must preserve validity of the query; a syntactic test used to
   license one (the adjustable variables) may miss a variable but must never
   claim one that is not. *)
open Core
open Common
open Common.Ext
open Common.Util
open Common.Combinator
open Ast
open Ast.LogicOld

module Config = struct
  (* What the erasure does with a quantified call from a predicate's body to a predicate in the
     same call-graph strongly connected component as that predicate (the origin of a predicate
     the erasure created standing for it).  Erasing such a call adds the fresh predicate to the
     recursion, and the fixpoint-to-pfwCSP reduction then threads copies of the members'
     arguments through each indirectly recursive member and adds a well-foundedness unknown per
     member. *)
  type same_scc_calls =
    | Erase_same_scc  (** erase such calls like any other *)
    | Keep_same_scc  (** leave every such call quantified *)
    | Keep_same_scc_if_grows
        (** leave such calls quantified only in the strongly connected components the erasure
            would grow.  The erasure is first run erasing them; a component of the original
            call graph grows when, in the problem that run produces, two predicates standing
            for one original predicate (the original itself, or a predicate the erasure made
            from it) lie in one strongly connected component of the call graph restricted to
            what the query reaches.  Then the original is still called beside its fresh copy,
            and the reduction pays for the extra member.  Where every original predicate has at
            most one representative in each component (a fresh predicate that replaces its
            original in the recursion, the original left unreachable or outside the cycle),
            the first run's result is kept.  Otherwise the erasure runs again, declining only
            the same-component calls of a grown component. *)
    | Keep_same_scc_if_grows_or_splits
        (** as [Keep_same_scc_if_grows], and also leave such calls quantified in an original
            component the erasure splits: one whose predicates have representatives in two
            or more distinct recursive strongly connected components of the erased problem
            (restricted to what the query reaches).  Then the original cycle survives beside
            a recursive fresh copy of it, so the reduction gets two recursions, each with its
            own well-foundedness unknown, where the original had one.  A fresh predicate that
            replaces its original in the recursion (the original left non-recursive or
            unreachable) splits nothing and keeps its erasure. *)
  [@@deriving yojson]

  (* What body a predicate made by the erasure gets.  A made predicate [P'] stands for the
     projection [Q w. P(w, s)] of its source [P] onto the source's unflagged positions.
     Both choices denote that projection in the problem's solution; they differ in how the
     body is built, and only the second is the construction whose correctness is argued
     from the factorisation of a fixpoint block (a block whose made members' bodies are
     projections of their sources' bodies, so that the block's operator factors through the
     projection map, and the rolling rule carries the extremal fixpoint over, whatever the
     fixpoint sign and binder). *)
  type made_bodies =
    | Copy_and_erase
        (** copy the source's body as it is when the predicate is made (the original body
            when the source has not been erased yet), bind the flagged parameters, and erase
            the copy again like any other body, which can fold occurrences of the copy into
            further made predicates *)
    | Project_final
        (** after every original body and the query have been erased, give each made
            predicate the source's final (erased) body under the binder of the flagged
            parameters, and do not erase it again.  No erasure then fires inside a made
            body, so the sources are original predicates and every made body is exactly
            the one-level projection of its source's final body. *)
    | Hybrid
        (** [Copy_and_erase], except on the blocks (an original with the predicates made
            from it) that a structural coverage test does not accept, which are built as
            under [Project_final] instead; the run is repeated with those blocks projected
            until every block is accepted or projected.  A block is accepted when every
            predicate that an erasure of one of its made bodies (or of the unerased source
            body such a body copied) folded an occurrence into lies in an outer block or in
            a robustly consistent inner one; or when it is a least fixpoint whose made
            predicates all bind existentially, or a greatest one whose made predicates all
            bind universally.  On such a block the copied-and-erased bodies have the
            projections of the original solution as their solution; a projected block has
            them by construction.  The test reads only the erasure's own record of its
            folds, the binders, the signs and the order, and asks no solver. *)
    | Hybrid_miniscoped
        (** [Hybrid], with each projected body miniscoped: the binder block of the flagged
            parameters is pushed inwards, as a block, over the connectives it distributes
            over (a universal over a conjunction and past the disjuncts that mention none of
            its variables, an existential dually, and past a binder of the same kind), and a
            bound variable that does not occur is dropped.  Each step is a first-order
            equivalence valid in every structure with nonempty sorts, so a projected body
            stays equivalent to the one-level projection for every interpretation of the
            predicates, and the block keeps the projection map's factorisation.  It gives
            back the shape the default's re-erasure reaches where that re-erasure only moved
            the binder inwards; a projected body with its binder on top hands a strategy
            check a quantifier over the whole body. *)
  [@@deriving yojson]

  (* Whether quantifiers over adjustable variables are erased (each occurs once, so the term
     ranges over its whole sort and the quantifier can move onto the argument position), and
     which erasures the optional rules decline.  A declined erasure leaves the quantifier in
     place, which preserves the query's validity whatever the rules decide. *)
  type quantifier_erasure =
    | No_erasure
    | Erase of {
        keep_query_binder : bool; [@default true]
            (** leave a quantifier block the query reaches from its root through
                conjunctions only.  Such a universal is already a clause variable of the
                primal problem (and an existential one is skolemised alike either way), so
                erasing it only adds a nullary predicate whose body is the callee unfolded
                once, which pins the callee's solution less. *)
        same_scc_calls : same_scc_calls; [@default Erase_same_scc]
        made_bodies : made_bodies; [@default Copy_and_erase]
      }
  [@@deriving yojson]

  (* Which cycle pass-through predicates the inlining also removes.  A predicate is a cycle
     pass-through when it lies on a cycle of the call graph, does not call itself, is not
     mentioned by the query, and is called only from the bodies of predicates listed before
     it (however many times); each occurrence is replaced by its body and its equation is
     dropped.  Exact for any signs and any nesting: a later equation holds as an identity of
     functions of the earlier variables, so substituting its right-hand side for its
     occurrences in an earlier equation's body leaves that equation's operator, and hence
     every fixpoint, unchanged.  It turns a cycle through such a predicate into a self-call of
     the predicate before it, so a loop whose guard sits on one call edge and whose update on
     the next becomes one edge carrying both.  The parity progress measure checks a ranking on
     every call edge of a component separately; on the split form a strict decrease made
     where the update is has no guard bounding it, so the ranking needs an invariant or a
     piecewise form, and the fused edge needs neither.  Each occurrence receives a copy of the
     body, so along a chain of such predicates the size grows as the product of their
     occurrence counts. *)
  type cycle_passthrough =
    | No_passthrough  (** only the predicates called exactly once are inlined *)
    | Fix_passthrough
        (** also the cycle pass-through predicates whose sign is [fix], the sign a producer
            gives a predicate it knows every cycle through which passes a least or greatest
            one (the transition-system translation gives it to a location that is not a cut
            point) *)
    | Fix_passthrough_unquantified
        (** [Fix_passthrough], except a predicate the quantifier erasure makes a
            quantified copy of (in an erasure of the problem without this inlining
            that takes every same-component erasure) is not inlined as a
            pass-through.  Such a copy is how a nondeterministic assignment at that
            location reaches the solver; inlining the predicate moves the quantifier
            into its caller's body, inside the loop.  A quantifier the erasure
            removes (an assignment written as a quantified equation, a havoc
            nothing reads) withholds nothing.  Still exact: it only inlines fewer
            predicates than [Fix_passthrough]. *)
    | Fix_passthrough_once_per_body
        (** [Fix_passthrough], except a predicate that occurs more than once in
            one body (or in the query) is not inlined as a pass-through.  Such a
            predicate is a location its caller reaches along several
            transitions; inlining it puts one copy of its body, with its own
            guard, under each of them, so every one of the caller's edges
            becomes a two-step edge, which a strategy-based solver must then
            read a choice through.  A predicate occurring once in each of
            several bodies (a loop head and a quantified copy of it) is still
            inlined: each body receives one copy.  Exact: it only inlines fewer
            predicates than [Fix_passthrough]. *)
    | Any_passthrough  (** also every cycle pass-through predicate, whatever its sign *)
  [@@deriving yojson]

  type t = {
    enable : bool; [@default true]
    quantifier_erasure : quantifier_erasure;
        [@default
          Erase
            {
              keep_query_binder = true;
              same_scc_calls = Keep_same_scc_if_grows;
              made_bodies = Hybrid;
            }]
        (** the erasure every MuVal and MuValPPM entry configuration runs; a
            configuration that runs without it states [No_erasure] *)
    elim_irrelevant_args : bool; [@default true]
        (** before the quantifier erasure, remove every argument position of a predicate
            whose parameter is read only to be passed on to such positions (a variable a
            loop havocs and nothing reads, a value only carried along), and the
            quantifiers left vacuous by it.  Exact for least and greatest fixpoints: the
            interpretations that ignore those positions form a complete sublattice the
            body operator preserves.  On by default because it is exact; without it the
            erasure removes a quantifier over such a havocked variable by unfolding the
            recursion that carries it, which copies an enclosing loop into a second
            component beside the original. *)
    erase_determined_args : bool; [@default true]
        (** after the constant-argument removal, remove every argument position
            of a predicate that each of its applications fills with one term of
            the other arguments ([EraseDeterminedArgs]: a value read before an
            inner loop and carried through it beside what it was read from),
            replacing the parameter by that term in the body.  Exact for least
            and greatest fixpoints: the predicate is only ever applied to tuples
            satisfying the dependence, so the reduced problem has the same truth
            value and the removed predicate's solution is the reduced one
            conjoined with [parameter = term].  Runs only where [elim_pvar_args]
            does.  On by default because it is exact and the solver then no
            longer has to rediscover the dependence: on a termination problem
            whose inner loop carries such a copy, the answer came in about 9 s
            against about 165 s without it. *)
    inline_cycle_passthrough : cycle_passthrough;
        [@default Fix_passthrough_unquantified]
        (** [Fix_passthrough_unquantified] by default: exact, and it reaches only the
            predicates a frontend marks [fix], so a hand-written system is left as
            written; a head carrying a nondeterministic choice stays a predicate of its
            own, since moving the choice's quantifier into the loop it closes cost
            answers that the split form gives *)
    passthrough_size_cap : float option; [@default None]
        (** [Some c]: in each inlining step, the size the problem would have with the
            pass-through inlining ([inline_cycle_passthrough]) is estimated without
            building it, against its size with only the predicates called once inlined;
            above [c] times that, no pass-through predicate is inlined in that step.
            The pass-through inlining copies a join predicate into each predecessor, so
            a chain of [k] branches it reaches grows as [2^k]: on the 828 TPDB C tasks
            (direct route with [passes.inline]) the ratios run up to 443 and then jump
            to 4.4e4 and beyond, and [Some 1000.] keeps the ones below the gap.  Exact:
            withholding an inlining never changes a fixpoint.  It is decided before
            [passthrough_growth_bound], which has nothing left to bound in a step the cap
            withheld.  [None] (default): no cap *)
    passthrough_growth_bound : float option; [@default None]
        (** [Some b]: in each inlining step that has a pass-through candidate,
            a predicate (a pass-through one, inlined by [inline_cycle_passthrough]
            although it is called more than once, or one called once) is inlined
            only while the problem, measured by [Formula.ast_size], stays within
            [b] times its size at the start of the step; the predicates are
            decided from the last to the first, each by its body with its own
            inlinings done and with the argument terms of its occurrences
            substituted, and one that would go over the bound stays a predicate,
            its occurrences calls to one shared body.  Why: the pass-through
            inlining copies a join predicate into each predecessor, so along a
            chain of [k] branches the problem grows as [2^k] (a SystemC state
            machine of SV-COMP spent its 60 s in the optimizer), and substituting
            a large argument term for a parameter used many times grows it
            again; under the bound one step grows the problem by at most the
            factor [b], whatever the chain.  Exact: withholding an inlining never
            changes a fixpoint.
            [None] (default): no bound *)
    one_point_quantifiers : bool; [@default false]
        (** first of all steps, remove each quantified integer variable a body fixes by
            the one-point rule: [forall x. x <> e \/ phi] becomes [phi[e/x]] and
            [exists x. x = e /\ phi] becomes [phi[e/x]], for a disjunct (conjunct) that
            is an integer (dis)equation in which [x] has coefficient 1 or -1 and [e] is
            free of [x].  An equivalence of the body at every interpretation of the
            predicate variables, so exact for every fixpoint.  The transition-system
            translation writes each deterministic update of a variable as such a
            quantifier, which a strategy-based solver otherwise reads as an opponent's
            decision it must Skolemise and refine.  Off by default since it changes the
            questions every later step and solver is asked *)
    one_point_split : bool; [@default true]
        (** with [one_point_quantifiers], the rule also over the reals (for a literal
            equation [x = e]), and more exact rewrites before it: a pair of
            disjuncts [a < b] and [b < a] of a universal's body is read as the
            disequation [a <> b]; a universal is distributed over a conjunct (an
            existential over a disjunct) of its body whose every operand fixes one of
            its variables, the parts free of them kept outside; and in a predicate's
            body the part each copy would repeat, when it applies a predicate, becomes
            one fresh predicate of the same fixpoint kind placed right after it
            (Bekic).  Each is an equivalence wherever [<] is a strict total order,
            so exact for every fixpoint.  A game generator writes an opponent's choice
            among k moves as [forall y. (y <> m1 /\ .. /\ y <> mk) \/ psi y] with each
            [<>] spelled by two strict orders, and a player's move as
            [exists z. (D1 \/ .. \/ Dk) /\ A z], also one disjunction deeper beside a
            "stay" alternative, [exists z. ((D1 \/ .. \/ Dk) /\ A z) \/ (E /\ B z)]
            (the distribution's guard is read through nested operands, [OnePoint]'s
            (S3')); without this the one-point rule reads none of it and a
            strategy-based solver Skolemises every coordinate.  On by default because
            it is exact; it acts only where [one_point_quantifiers] is on *)
    one_point_split_factor : bool; [@default true]
        (** with [one_point_split], before a quantifier is distributed over a
            conjunct (disjunct) of its body, the parts every operand of that
            conjunct shares are taken out of it when one of them fixes a
            bound variable, and the block is rewritten again without the
            distribution ([OnePoint]'s (S5)); and when it does distribute, the
            operands that share the parts fixing a variable are grouped into
            one operand first, so it copies once per group ((S6)).  Exact
            (distributivity).  A transition system's guards reach the step in
            conjunctive normal form, one clause per combination of guard
            literals, with the same next-state update repeated in many
            clauses; each met the distribution's guard, and the continuation
            was copied once per clause.  Both run only where some copy the
            distribution would make keeps a bound variable ((S7)): copies
            left closed are clauses of a conjunctive normal form, which a
            strategy reads clause by clause and factoring would collapse.  On
            by default because it is exact and, on the inputs where the split
            acts, it only gained answers *)
    one_point_linear_real : bool; [@default true]
        (** with [one_point_quantifiers] and [one_point_split], a real variable is also
            removed by an equation in which it has coefficient 1 or -1 (it occurs
            once, under [+], [-] and unary [-]), not only by a literal [x = e]:
            [0 = y - x] fixes [y] at [x].  Exact (solved without division, so the
            result is [y = x] in every model).  The SMT-LIB reader writes every
            equation between two variables in that form, so a game read as
            universally quantified Horn clauses ([MuCLP.OfUchc]) keeps each move
            [y_j = x_j] out of the literal rule's reach and every coordinate of a
            move stays a choice a strategy-based solver Skolemises.  On by
            default, together with [one_point_linear_real_atomic]: alone it also
            removes a variable a sum constraint fixes on inputs the literal rule
            already serves, which changes the questions asked there *)
    one_point_linear_real_atomic : bool; [@default true]
        (** with [one_point_linear_real], such an equation is read only when its
            solution is one variable (coefficient 1, no constant) or a constant:
            the moves [0 = y - x] are still read, and a sum constraint
            [x1 + .. + xn = 1] is kept instead of putting [1 - x2 - .. - xn]
            into every predicate argument [x1] stood in.  With
            [one_point_split], the split's blocks also read a translation
            [y + c] ([v' = v + 1], one variable per argument), so a move that
            translates one coordinate is removed with its unchanged ones.  A strategy-based solver's
            check over a predicate applied to such a compound argument was seen
            undecided at every retry where the same check with the constraint
            kept was decided in seconds.  Exact (a restriction of an exact
            rule); no effect without [one_point_linear_real].  On by default:
            with it the reading decides the universally quantified Horn form of
            reachability games the literal rule leaves undecided, and keeps the
            answers the unrestricted reading lost *)
    topbot_exact_qe : bool; [@default false]
        (** the top-bot step first eliminates a quantified subformula's
            quantifiers exactly when its shape allows ([Ast.LinearQe]: the
            one-point rule, Cooper's procedure at the integers,
            Ferrante-Rackoff's at the reals, Boolean expansion) and asks its
            two questions of the quantifier-free result, which is equivalent
            in every structure.  The quantified questions alternate
            quantifiers ([forall free. exists bound. F]), and Z3 was seen to
            answer unknown on such questions it decides at once without the
            alternation; a question the quantifier-free form leaves undecided
            is asked of the quantified form as before.  Exact: a subformula
            is replaced only when a question about it is decided, and the
            two forms' questions have the same answer *)
    verbose : bool; [@default false]
  }
  [@@deriving yojson]

  module type ConfigType = sig
    val config : t
  end

  include MakeExtFile (struct
    type nonrec t = t

    let of_yojson = of_yojson
    let to_yojson = to_yojson
    let name = "Optimizer"

    (* a leaf: no nested config to load *)
    let instantiate = Or_error.return
  end)
end

module type OptimizerType = sig
  val f :
    ?id:int option ->
    ?elim_forall:bool ->
    ?elim_exists:bool ->
    ?elim_pvar_args:bool ->
    ?erased_constants:(Ident.pvar * Ident.tvar * Term.t) list ref ->
    Problem.t ->
    Problem.t
  (** [f muclp] is the optimized problem, whose query is valid iff [muclp]'s is.
      With [erased_constants], every argument position the constant-argument
      step removes is added to it as [(predicate, parameter, constant)] (see
      [EraseConstVariables]), and every position the determined-argument step
      removes as [(predicate, parameter, term)], the term over the predicate's
      kept parameters ([EraseDeterminedArgs]); nothing else about the run
      changes. *)
end

(* the configuration's types, under a name the functor's parameter does not shadow *)
module Opt = Config

module Make (Config : Config.ConfigType) = struct
  let config = Config.config

  module Debug =
    Debug.Make ((val Debug.Config.(if config.verbose then enable else disable)))

  module EraseUnreachedPredicates : sig
    val optimize : Problem.t -> Problem.t
  end = struct
    (* 0: query, n: n-th pvar from toplevel *)
    let pvargraph_of_muclp muclp =
      let pvar_to_id = Hashtbl.Poly.create ~size:1234 () in
      (* initialize pvar_to_id *)
      List.iteri muclp.Problem.preds ~f:(fun i pred ->
          if false then
            Debug.print @@ lazy ("adding: " ^ Ident.name_of_pvar @@ pred.name);
          Hashtbl.Poly.set pvar_to_id ~key:pred.name ~data:(i + 1));
      muclp.Problem.query
      :: List.map ~f:(fun pred -> pred.body) muclp.Problem.preds
      |> List.map
           ~f:
             (Formula.pvs_of
             >> Set.Poly.map ~f:(fun pvar ->
                 try Hashtbl.Poly.find_exn pvar_to_id pvar
                 with exn_ when not (Common.Timer.is_async exn_) ->
                   failwith @@ "not found: " ^ Ident.name_of_pvar pvar)
             >> Set.to_list)
      |> Array.of_list

    let reachable_from starting_node_id graph =
      let res = Array.init (Array.length graph) ~f:(fun _ -> false) in
      let queue = Queue.create () in
      res.(starting_node_id) <- true;
      Queue.enqueue queue starting_node_id;
      while Fn.non Queue.is_empty queue do
        let node_id = Queue.dequeue_exn queue in
        List.iter graph.(node_id) ~f:(fun nxt_node_id ->
            if not res.(nxt_node_id) then (
              res.(nxt_node_id) <- true;
              Queue.enqueue queue nxt_node_id))
      done;
      res

    let optimize muclp =
      let reachable =
        Array.to_list @@ reachable_from 0 @@ pvargraph_of_muclp muclp
      in
      let preds =
        List.zip_exn muclp.Problem.preds (List.tl_exn reachable)
        |> List.filter_map ~f:(fun (p, r) -> if r then Some p else None)
      in
      Problem.make preds muclp.Problem.query
  end

  (* inline extension

     if a predicate P1 is called from only one predicate P2
     and depth(P1) > depth(P2)
     then P1 is eliminated by inline extension.

     With [~cycle_passthrough] other than [No_passthrough], P1 is also eliminated
     when it lies on a cycle of the call graph, does not occur in its own body, does
     not occur in the query, every occurrence of it is in the body of a predicate
     listed before it, and (under [Fix_passthrough]) its sign is [fix]: each
     occurrence is replaced by P1's body.  Exact because the bodies of later
     equations are substituted into earlier ones only (a later equation holds as an
     identity of functions of the earlier variables, whatever the signs).  The
     predicates are processed from the last to the first, so a body substituted
     has already had its own inlinable callees substituted (an inlinable callee
     [k] of [P1] has every caller before it, [P1] included, so it is processed
     first).  The body grows by one copy per occurrence, so the size of the
     result is the product of the occurrence counts along a chain of such
     predicates, unless [~growth_bound] withholds the pass-through
     predicates that would take the problem past that factor of its size. *)
  (* [Formula.map_atom ~f] with each node mapped once by physical identity, a
     table per call ([Formula.map_atom_shared], whose contract it has) *)
  let map_atom_shared ~f phi = Formula.map_atom_shared ~f phi

  module InlineExtension : sig
    (* [~quantified]: under [Fix_passthrough_unquantified], the predicates whose
       inlining is withheld because a quantifier sits over an occurrence of them
       (default: [quantified_occurrences], read off the input syntactically).
       Any set is exact: withholding an inlining never changes a fixpoint. *)
    (* [~growth_bound]: see [Config.passthrough_growth_bound];
       [~passthrough_cap]: see [Config.passthrough_size_cap] (applied first:
       when it withholds the pass-through predicates, [~growth_bound] has no
       candidate left to bound) *)
    val optimize :
      ?cycle_passthrough:Opt.cycle_passthrough ->
      ?quantified:(Problem.t -> Ident.pvar Set.Poly.t) ->
      ?growth_bound:float ->
      ?passthrough_cap:float ->
      Problem.t ->
      Problem.t

    val quantified_occurrences : Problem.t -> Ident.pvar Set.Poly.t

    (* false only under COAR_INLINE_SHARE=off (measurement): no maximal
       sharing of the inlining's input nor of the erasure's output *)
    val share_inline : bool
  end = struct
    (* let update_called_counts_in_fml called_counts fml =
       if Formula.is_atom fml then
       let atom, _ = Formula.let_atom fml in
       update_called_counts_in_atom called_counts atom
       else if Formula.is_unop fml then
       let _, fml, _ = Formula.let_unop fml in
       update_called_counts_in_fml called_counts fml
       else if Formula.is_binop fml then
       let _, fml1, fml2, _ = Formula.let_binop fml in
       update_called_counts_in_fml called_counts fml1;
       update_called_counts_in_fml called_counts fml2
       else if Formula.is_bind fml then
       let _, fml, _ = Formula.let_bind fml in
       update_called_counts_in_fml called_counts fml
       else
       failwith @@ sprintf "InlineExtension.update_called_counts_in_fml: not implemented for: %s" (Convert.PrinterHum.str_of_formula fml) *)
    let get_pvar_called_counts pvar_to_id preds query =
      let res = Array.init (List.length preds) ~f:(fun _ -> 0) in
      List.iter
        (query :: List.map preds ~f:(fun pred -> pred.Pred.body))
        ~f:
          (Formula.iter_atom ~f:(function
            | Atom.App (Predicate.Var (pvar, _), _, _) ->
                let pvar_id = pvar_to_id pvar in
                res.(pvar_id) <- res.(pvar_id) + 1
            | _ -> ()));
      res

    (* [passthrough_of pvar_to_id preds query]: for each predicate (by position), whether
       it lies on a cycle of the call graph, does not occur in its own body or in the
       query, and occurs only in bodies of predicates before it. *)
    let passthrough_of ~fix_only pvar_to_id preds query =
      let preds = Array.of_list preds in
      let n = Array.length preds in
      let callees =
        Array.map preds ~f:(fun p ->
            Set.to_list @@ Set.Poly.map ~f:pvar_to_id @@ Formula.pvs_of p.Pred.body)
      in
      let in_query = Set.Poly.map ~f:pvar_to_id @@ Formula.pvs_of query in
      let callers_ok = Array.init n ~f:(fun _ -> true) in
      Array.iteri callees ~f:(fun i cs ->
          List.iter cs ~f:(fun j -> if i >= j then callers_ok.(j) <- false));
      (* [on_cycle j]: [j] reaches itself by one or more calls *)
      let on_cycle j =
        let seen = Array.init n ~f:(fun _ -> false) in
        let rec go = function
          | [] -> false
          | k :: rest ->
              if k = j then true
              else if seen.(k) then go rest
              else (
                seen.(k) <- true;
                go (callees.(k) @ rest))
        in
        go callees.(j)
      in
      Array.init n ~f:(fun j ->
          ((not fix_only)
          || Stdlib.( = ) preds.(j).Pred.kind Predicate.MuOrNu)
          && callers_ok.(j)
          && (not (Set.mem in_query j))
          && on_cycle j)

    (* [quantified_pvs phi]: the predicate variables with an occurrence whose
       arguments mention a variable bound by an enclosing quantifier of [phi] --
       the occurrences a quantifier erasure would turn into a made predicate.  An
       occurrence under a quantifier whose variables its arguments do not mention
       does not count: the transition-system translation puts whole loop bodies
       under such binders, and counting them withholds inlinings that carry no
       quantifier into the caller.  Over-approximates elsewhere: a predicate
       variable under a let or a recursive let, or inside an atom's term
       arguments, counts as quantified, so the set never misses an occurrence
       whose arguments mention a bound variable. *)
    let quantified_pvs phi =
      let rec go bound = function
        | Formula.Atom (atm, _) -> (
            match atm with
            | Atom.App (Predicate.Var (pvar, _), args, _) ->
                let inner = Set.remove (Atom.pvs_of atm) pvar in
                if
                  List.exists args ~f:(fun t ->
                      not (Set.is_empty (Set.inter (Term.tvs_of t) bound)))
                then Set.add inner pvar
                else inner
            | _ -> Atom.pvs_of atm)
        | Formula.UnaryOp (_, phi, _) -> go bound phi
        | Formula.BinaryOp (_, phi1, phi2, _) ->
            Set.union (go bound phi1) (go bound phi2)
        | Formula.Bind (_, senv, phi, _) ->
            go (Set.union bound (Set.Poly.of_list (List.map ~f:fst senv))) phi
        | (Formula.LetRec _ | Formula.LetFormula _) as phi -> Formula.pvs_of phi
      in
      go Set.Poly.empty phi

    (* the predicates with an occurrence, in a body or in the query, whose
       arguments mention a variable of an enclosing quantifier *)
    let quantified_occurrences muclp =
      Set.Poly.union_list
      @@ List.map
           (muclp.Problem.query
           :: List.map muclp.Problem.preds ~f:(fun p -> p.Pred.body))
           ~f:quantified_pvs

    (* the switch of the shared inlining below, for measurement only: the
       results are the same either way, only their sharing differs *)
    let share_inline =
      not (Option.equal String.equal (Sys.getenv "COAR_INLINE_SHARE") (Some "off"))

    let share_trace = Option.is_some (Sys.getenv "COAR_INLINE_SHARE_TRACE")

    (* With COAR_ACONV_CHECK set (a check, for measurement only), each renaming
       of the shared inlining is also computed by [Formula.aconv_tvar] from the
       same state of the fresh-name counters, and the two results and the
       counters after them are compared; [aconv_differ] on the trace line
       counts the occurrences where they differ (0 is the claim).  Skipped
       while fresh names are replayed. *)
    let aconv_check = Option.is_some (Sys.getenv "COAR_ACONV_CHECK")

    let n_checked = ref 0
    let n_differ = ref 0

    let aconv_checked phi =
      if (not aconv_check) || Ident.replaying_fresh_names () then
        Formula.aconv_tvar_shared phi
      else
        let counters =
          Ident.
            [ tvar_count; dontcare_count; dummy_tvar_count; svar_count;
              evar_count; rvar_count; pvar_count; parameter_cout;
              head_arg_count ]
        in
        let before = List.map counters ~f:Atomic.get in
        let r_old = Formula.aconv_tvar phi in
        let after_old = List.map counters ~f:Atomic.get in
        List.iter2_exn counters before ~f:Atomic.set;
        let r_new = Formula.aconv_tvar_shared phi in
        let after_new = List.map counters ~f:Atomic.get in
        incr n_checked;
        let same =
          List.equal Int.equal after_old after_new
          && (try Stdlib.compare r_old r_new = 0 with Invalid_argument _ -> false)
        in
        if not same then incr n_differ;
        r_new

    let optimize ?(cycle_passthrough = Opt.No_passthrough)
        ?(quantified = quantified_occurrences) ?growth_bound ?passthrough_cap
        muclp =
      (* shared: every two equal subformulas of the input one block
         ([Common.DagShare.share], which returns an equal value), so that two
         occurrences of a callee with equal arguments have the same argument
         blocks and are inlined once below *)
      let muclp = if share_inline then Common.DagShare.share muclp else muclp in
      let n = List.length muclp.Problem.preds in
      (* pvar -> depth *)
      let pvar_to_id = Hashtbl.Poly.find_exn @@ Problem.get_depth_ht muclp in
      let called_counts =
        get_pvar_called_counts pvar_to_id muclp.Problem.preds
          muclp.Problem.query
      in
      let passthrough =
        match cycle_passthrough with
        | Opt.No_passthrough -> Array.init n ~f:(fun _ -> false)
        | Fix_passthrough | Any_passthrough ->
            passthrough_of
              ~fix_only:(Stdlib.( = ) cycle_passthrough Opt.Fix_passthrough)
              pvar_to_id muclp.Problem.preds muclp.Problem.query
        | Fix_passthrough_once_per_body ->
            let fix =
              passthrough_of ~fix_only:true pvar_to_id muclp.Problem.preds
                muclp.Problem.query
            in
            (* withheld: a candidate with two or more occurrences in one body or
               in the query *)
            List.iter
              (muclp.Problem.query
              :: List.map muclp.Problem.preds ~f:(fun p -> p.Pred.body))
              ~f:(fun phi ->
                let counts = Array.init n ~f:(fun _ -> 0) in
                Formula.iter_atom phi ~f:(function
                  | Atom.App (Predicate.Var (pvar, _), _, _) ->
                      let i = pvar_to_id pvar in
                      counts.(i) <- counts.(i) + 1;
                      if counts.(i) > 1 then fix.(i) <- false
                  | _ -> ()));
            fix
        | Fix_passthrough_unquantified ->
            let fix =
              passthrough_of ~fix_only:true pvar_to_id muclp.Problem.preds
                muclp.Problem.query
            in
            (* asked only when there is a candidate to withhold, so a problem
               without one is left exactly as [Fix_passthrough] leaves it *)
            let quantified =
              if Array.exists fix ~f:Fn.id then quantified muclp
              else Set.Poly.empty
            in
            List.iteri muclp.Problem.preds ~f:(fun i p ->
                if Set.mem quantified p.Pred.name then fix.(i) <- false);
            fix
      in
      (* [passthrough_cap]: the sizes, estimated by inlining the sizes of the
         predicates bottom-up (a later predicate is inlined into an earlier
         one), with and without the pass-through predicates *)
      (match passthrough_cap with
      | Some cap when Array.exists passthrough ~f:Fn.id ->
          let parr = Array.of_list muclp.Problem.preds in
          let own = Array.map parr ~f:(fun p -> Float.of_int (Formula.ast_size p.Pred.body)) in
          let occ =
            Array.map parr ~f:(fun p ->
                let tbl = Hashtbl.Poly.create () in
                Formula.iter_atom p.Pred.body ~f:(function
                  | Atom.App (Predicate.Var (pvar, _), _, _) ->
                      Hashtbl.update tbl (pvar_to_id pvar) ~f:(function None -> 1 | Some c -> c + 1)
                  | _ -> ());
                tbl)
          in
          let estimate inl =
            let size = Array.copy own and gone = Array.init n ~f:(fun _ -> false) in
            for i = n - 1 downto 0 do
              Hashtbl.iteri occ.(i) ~f:(fun ~key:j ~data:c ->
                  if inl j && j > i then (
                    gone.(j) <- true;
                    size.(i) <- size.(i) +. (Float.of_int c *. (size.(j) -. 1.))))
            done;
            let total = ref (Float.of_int (Formula.ast_size muclp.Problem.query)) in
            Array.iteri size ~f:(fun i z -> if not gone.(i) then total := !total +. z);
            !total
          in
          let once = estimate (fun j -> called_counts.(j) = 1) in
          let pt = estimate (fun j -> called_counts.(j) = 1 || passthrough.(j)) in
          if Float.(pt > cap * once) then (
            Debug.print
            @@ lazy
                 (sprintf "pass-through inlining withheld: estimated size %.3g > %g x %.3g" pt
                    cap once);
            Array.fill passthrough ~pos:0 ~len:n false)
      | _ -> ());
      let expanded = Array.init n ~f:(fun _ -> false) in
      let preds = Array.of_list muclp.Problem.preds in
      (* With [growth_bound = Some b]: [budget] is [b] times the problem's size;
         [total] estimates the size of the problem being built.  Inlining
         predicate [j] replaces each occurrence [j(args)] in a body listed
         before it by [body_j[args/params]], whose size is
         [|body_j| + sum_x n_x * (|arg_x| - 1)] with [n_x] the occurrences of
         parameter [x] in [body_j] (bound occurrences included, so this is an
         upper bound); and drops [j]'s own equation.  So the step adds at most
         the sum over the occurrences of that size, minus [|body_j|].  Counting
         the copies alone ([(k - 1) * |body_j|] for [k] occurrences) misses the
         argument terms: a frontend that passes a large term to a parameter used
         many times grows the problem through the substitution, by a factor 5 on
         an SV-COMP input where the copies alone stayed within 1.2.  Under the
         bound a predicate whose inlining would take [total] past [budget] is
         not inlined (it is [kept]), a pass-through or a called-once predicate
         alike; withholding an inlining is exact.  Decided at the predicate's
         own turn, after its body is final and before any caller of it (every
         caller lies before it) reads [kept]. *)
      let budget, total =
        match growth_bound with
        | Some b when Array.exists passthrough ~f:Fn.id ->
            let size =
              List.fold muclp.Problem.preds
                ~init:(Formula.ast_size muclp.Problem.query) ~f:(fun acc p ->
                  acc + Formula.ast_size p.Pred.body)
            in
            (Some (b *. Float.of_int size), ref (Float.of_int size))
        | _ -> (None, ref 0.)
      in
      let kept = Array.init n ~f:(fun _ -> false) in
      (* with a bound: for each predicate, the argument lists of its occurrences
         in the bodies listed before it, the only occurrences inlining replaces *)
      let occ_args =
        let res = Array.init n ~f:(fun _ -> []) in
        if Option.is_some budget then
          List.iteri muclp.Problem.preds ~f:(fun i p ->
              Formula.iter_atom p.Pred.body ~f:(function
                | Atom.App (Predicate.Var (pvar, _), args, _) ->
                    let j = pvar_to_id pvar in
                    if j > i then res.(j) <- args :: res.(j)
                | _ -> ()));
        res
      in
      (* the size of [body] with [args] substituted for [params], from above *)
      let subst_size params body body_size =
        let counts =
          List.map params ~f:(fun (x, _) ->
              try Formula.occur_times x body
              with Failure _ -> Formula.ast_size body)
        in
        fun args ->
          List.fold2_exn counts args ~init:body_size ~f:(fun acc c arg ->
              acc + (c * (Term.ast_size arg - 1)))
      in
      let n_occ = ref 0 and n_args = ref 0 and n_id_args = ref 0 in
      (* the images of the occurrences inlined so far, by callee and argument
         blocks (compared by identity) *)
      let images : (int, (Term.t list * Formula.t) list) Stdlib.Hashtbl.t =
        Stdlib.Hashtbl.create 1024
      in
      List.iteri (List.rev muclp.Problem.preds) ~f:(fun i pred ->
          let pred_id = n - i - 1 in
          let body =
            (* each node of the body once (a body the earlier steps left
               shared was walked as its tree); [f]'s image of an atom is the
               same each time within the body: the callee's body and the
               counts it reads are fixed until the body is done, and an image
               that drew names is not remembered, by the images table nor by
               the memo, so it is drawn again as before *)
            (if share_inline then map_atom_shared else Formula.map_atom)
              pred.Pred.body ~f:(function
              | Atom.App (Predicate.Var (pvar, _), args, _) as atm ->
                  let pred_id' = pvar_to_id pvar in
                  if
                    (called_counts.(pred_id') = 1 || passthrough.(pred_id'))
                    && (not kept.(pred_id'))
                    && pred_id' > pred_id
                  then (
                    expanded.(pred_id') <- true;
                    assert (Stdlib.(pvar = preds.(pred_id').name));
                    let tsub =
                      Map.Poly.of_alist_exn
                      @@ List.zip_exn
                           (List.map ~f:fst preds.(pred_id').args)
                           args
                    in
                    let callee = preds.(pred_id').body in
                    incr n_occ;
                    if share_trace then
                      List.iter2_exn preds.(pred_id').args args
                        ~f:(fun (x, _) arg ->
                          incr n_args;
                          match arg with
                          | Term.Var (y, _, _) when Ident.tvar_equal x y ->
                              incr n_id_args
                          | _ -> ());
                    if not share_inline then
                      Formula.subst tsub
                      @@
                      (* avoid variable capture *)
                      Formula.aconv_tvar callee
                    else
                      (* the same value with the same draws as the branch
                         above, shared: the renaming keeps the binder-free
                         parts of the body ([Formula.aconv_tvar_shared]),
                         and the substitution
                         rebuilds each node of it once ([with_shared_subst])
                         instead of once per path, so the parts of the
                         callee's body its parameters do not reach stay one
                         copy, and an argument placed at every occurrence of a
                         parameter is substituted into once *)
                      let key =
                        List.fold args ~init:pred_id' ~f:(fun h a ->
                            ((h * 1_000_003) lxor Common.Ext.Hashtbl.phys_hash a)
                            land Int.max_value)
                      in
                      let same (args', _) =
                        List.length args' = List.length args
                        && List.for_all2_exn args' args ~f:phys_equal
                      in
                      let entries =
                        Option.value ~default:[]
                          (Stdlib.Hashtbl.find_opt images key)
                      in
                      match List.find entries ~f:same with
                      | Some (_, image) -> image
                      | None ->
                          let stamp = Ident.fresh_stamp () in
                          let image =
                            with_shared_subst (fun () ->
                                Formula.subst tsub (aconv_checked callee))
                          in
                          (* an image is reused only when computing it drew
                             no fresh name: it is then a function of the
                             callee's body, final since its own turn, and of
                             the argument blocks *)
                          if Ident.fresh_stamp () = stamp then
                            Stdlib.Hashtbl.replace images key
                              ((args, image) :: entries);
                          image)
                  else Formula.mk_atom atm
              | atm -> Formula.mk_atom atm)
          in
          (match budget with
          | Some budget
            when (passthrough.(pred_id) || called_counts.(pred_id) = 1)
                 && not (List.is_empty occ_args.(pred_id)) ->
              let body_size = Formula.ast_size body in
              let size_at = subst_size pred.Pred.args body body_size in
              let growth =
                Float.of_int
                  (List.sum (module Int) occ_args.(pred_id) ~f:size_at
                  - body_size)
              in
              if Float.(!total +. growth > budget) then (
                kept.(pred_id) <- true;
                Debug.print
                @@ lazy
                     (sprintf "inline: %s withheld (size %.0f + %.0f > %.0f)"
                        (Ident.name_of_pvar pred.Pred.name)
                        !total growth budget))
              else total := !total +. growth
          | _ -> ());
          preds.(pred_id) <- { pred with body });
      if share_trace then
        Out_channel.eprintf
          "[inline-share] share=%b occurrences=%d args=%d identity_args=%d aconv_checked=%d aconv_differ=%d\n%!"
          share_inline !n_occ !n_args !n_id_args !n_checked !n_differ;
      let preds =
        List.filter (Array.to_list preds) ~f:(fun pred ->
            not expanded.(pvar_to_id pred.Pred.name))
      in
      let res = Problem.make preds muclp.Problem.query in
      if share_trace && share_inline then (
        let census label m =
          let phys, distinct = Common.DagCensus.count m in
          Out_channel.eprintf "[inline-share] %s phys=%d distinct=%d\n%!" label phys distinct
        in
        census "input" muclp;
        census "output" res);
      res
  end

  module EraseQuantifiers : sig
    (* One predicate made by an erasure run.  [delta] is its difference set: the made
       predicates that the erasure of its body folded an occurrence into, and, when its body
       was copied from the source before the source's own body was erased, those that the
       source's erasure folded an occurrence into.  When every predicate of [delta] denotes
       the projection of what its source denotes, the made body is equivalent to the
       projection of its source's final body.  [projected] holds when the body was set to
       that projection and not erased; [delta] is then empty. *)
    type made_record = {
      name : Ident.pvar;
      binder : Formula.binder;
      bounds : sort_env_list;
      source : Ident.pvar;
      origin : Ident.pvar;
      projected : bool;
      delta : Ident.pvar list;
    }

    (* How a block (an original with the predicates made from it) is accepted; see
       [classify]. *)
    type block_class = Exact | Robust | Fusion | Uncovered

    type report = {
      order : (Ident.pvar * Predicate.fixpoint) list;
          (** the original predicates, outermost first, with their signs *)
      made : made_record list;  (** oldest first *)
      classes : (Ident.pvar * block_class) list;
          (** one per original with at least one made predicate, in [order] *)
      fallback : Ident.pvar list;
          (** the originals whose blocks were projected because their copies were not
              accepted ([Hybrid] only) *)
      rounds : int;  (** erasure runs taken by the last run of the rule *)
    }

    val classify :
      order:(Ident.pvar * Predicate.fixpoint) list ->
      made_record list ->
      (Ident.pvar * block_class) list

    val optimize :
      ?keep_query_binder:bool ->
      ?same_scc_calls:Opt.same_scc_calls ->
      ?made_bodies:Opt.made_bodies ->
      ?elim_forall:bool ->
      ?elim_exists:bool ->
      Problem.t ->
      Problem.t

    (* [optimize], with the report of its last erasure run *)
    val optimize_report :
      ?keep_query_binder:bool ->
      ?same_scc_calls:Opt.same_scc_calls ->
      ?made_bodies:Opt.made_bodies ->
      ?elim_forall:bool ->
      ?elim_exists:bool ->
      Problem.t ->
      Problem.t * report
  end = struct
    let seed = 1007

    (* a table keyed by a node's physical identity *)
    module PhysKey = Stdlib.Hashtbl.Make (struct
      type t = Stdlib.Obj.t

      let equal = phys_equal
      let hash = Common.Ext.Hashtbl.phys_hash
    end)

    type made_record = {
      name : Ident.pvar;
      binder : Formula.binder;
      bounds : sort_env_list;
      source : Ident.pvar;
      origin : Ident.pvar;
      projected : bool;
      delta : Ident.pvar list;
    }

    type block_class = Exact | Robust | Fusion | Uncovered

    type report = {
      order : (Ident.pvar * Predicate.fixpoint) list;
      made : made_record list;
      classes : (Ident.pvar * block_class) list;
      fallback : Ident.pvar list;
      rounds : int;
    }

    (* The structural coverage test of the blocks of one erasure run.
       Assumes: [order] lists the run's original predicates, outermost first (a lower
       position is an outer block); every [origin] is an original of [order]; every [delta]
       element is a [name] of [made].
       Guarantees, for each original with a made predicate, in [order]:
       - [Exact] when every member's [delta] is empty;
       - else [Robust] when no member's [delta] has an element of the block itself, and every
         element lies in an outer block or in a robustly consistent inner block.  A block is
         robustly consistent when every element of every member's [delta] lies in a robustly
         consistent block strictly inner to it; an exact block is so vacuously, and the
         recursion descends strictly inwards, so it terminates;
       - else [Fusion] when the block is a least fixpoint and every member binds [Exists], or
         a greatest fixpoint or [MuOrNu] (read as greatest, as the reducer reads it) and every
         member binds [Forall];
       - else [Uncovered].
       Why a block that is not [Uncovered] keeps the original solution's projections as the
       solutions of its made predicates.  [Exact], [Robust]: every made body is equivalent to
       the projection of its source's final body whenever its difference targets denote the
       projections of their sources, which an outer block (at the original solution) and a
       robustly consistent inner block (at every value of the outer predicates) guarantee;
       so the block's operator factors through the projection map, and the rolling rule
       ([f (g x)] and [g (f x)] have their extremal fixpoints related by [f]) carries the
       fixpoint over.  [Fusion]: an existential distributes over arbitrary unions and a
       universal over arbitrary intersections, so the projection map preserves all joins
       (or all meets), and the fixpoint fusion law needs only that the two operators agree on
       consistent points, which every erasure step gives.  A block mixing a universal under a
       least fixpoint (or an existential under a greatest) with a difference target in itself
       or in an inner block that is not robustly consistent has no such argument: a fold
       that agrees on consistent points can change a least fixpoint there.  Pure. *)
    let classify ~order made =
      let index =
        Map.Poly.of_alist_exn (List.mapi order ~f:(fun i (p, _) -> (p, i)))
      in
      let block_of =
        let m =
          Map.Poly.of_alist_exn (List.map made ~f:(fun r -> (r.name, r.origin)))
        in
        Map.Poly.find_exn m
      in
      let blocks =
        List.fold (List.rev made) ~init:Map.Poly.empty ~f:(fun m r ->
            Map.Poly.add_multi m ~key:r.origin ~data:r)
      in
      let members o = Option.value ~default:[] (Map.Poly.find blocks o) in
      let pos = Map.Poly.find_exn index in
      let targets o =
        List.concat_map (members o) ~f:(fun r -> List.map r.delta ~f:block_of)
      in
      let rc_memo = Hashtbl.Poly.create () in
      let rec rc o =
        match Hashtbl.Poly.find rc_memo o with
        | Some b -> b
        | None ->
            let b =
              List.for_all (targets o) ~f:(fun t -> pos t > pos o && rc t)
            in
            Hashtbl.Poly.set rc_memo ~key:o ~data:b;
            b
      in
      List.filter_map order ~f:(fun (o, kind) ->
          match members o with
          | [] -> None
          | rs ->
              let all_bind b =
                List.for_all rs ~f:(fun r -> Stdlib.(r.binder = b))
              in
              let cls =
                if List.for_all rs ~f:(fun r -> List.is_empty r.delta) then Exact
                else if
                  List.for_all (targets o) ~f:(fun t ->
                      Stdlib.(t <> o) && (pos t < pos o || rc t))
                then Robust
                else
                  match kind with
                  | Predicate.Mu when all_bind Formula.Exists -> Fusion
                  | (Predicate.Nu | Predicate.MuOrNu) when all_bind Formula.Forall ->
                      Fusion
                  | _ -> Uncovered
              in
              Some (o, cls))

    (* The adjustable variables AV(t) of a term: the bound variables [a] such that, with the other
       variables fixed, [fun a -> t] is onto the sort, so that [exists a. P t] can become
       [exists y. P y] (and [forall] likewise).  The rules below are only a sufficient syntactic
       test and must never claim a variable that is not adjustable: over the integers [a + a + a]
       and [a + 2 * a] are [3a], which is not onto, and [|a|] is never onto (neither over the
       integers nor the reals), yet these were once claimed, which turned an invalid
       [exists a. P (a + a + a)] into a valid one.  So [|a|] contributes nothing, and a variable is
       kept only when it occurs exactly once in the whole term, along additions, subtractions and
       negations; a single occurrence under [+], [-] and unary [-] is a translate of [a] or [-a],
       which is onto in every sort these arms cover.
       AV(a+1) = {a}
       AV(a*2) = {}
       AV(a + a + b) = {b}
       AV(a + b + c) = {a, b, c}
       AV(1) = {} *)
    let rec occurrences_of v = function
      | Term.Var (x, _, _) -> if Stdlib.( = ) x v then 1 else 0
      | FunApp (T_bool.Formula phi, [], _) ->
          if Set.mem (Formula.tvs_of phi) v then 2 else 0
      | FunApp (_, args, _) ->
          List.fold args ~init:0 ~f:(fun n t -> n + occurrences_of v t)
      | LetTerm _ as t -> if Set.mem (Term.tvs_of t) v then 2 else 0

    let rec adj_vars_of_term_raw = function
      | Term.Var (tvar, _, _) ->
          (* AV(a) = {a} *)
          Set.Poly.singleton tvar
      | FunApp
          ( ( T_int.Int _ | T_real.Real _ | T_bv.BVNum _
            | T_bool.Formula (Formula.Atom (Atom.(True _ | False _), _)) ),
            [],
            _ ) ->
          Set.Poly.empty
      | FunApp ((T_int.Neg | T_real.RNeg | T_bv.BVNeg _), [ a ], _) ->
          (* AV(-a) = AV(a) *) adj_vars_of_term_raw a
      | FunApp ((T_int.Abs | T_real.RAbs), [ _ ], _) ->
          (* |a| is not onto: AV(|a|) = {} *) Set.Poly.empty
      | FunApp
          ( (T_int.(Add | Sub) | T_real.(RAdd | RSub) | T_bv.(BVAdd _ | BVSub _)),
            [ a; b ],
            _ ) ->
          (* AV(a + b) = AV(a - b) = AV(a) + AV(b) - (AV(a) and AV(b)) *)
          let av1 = adj_vars_of_term_raw a in
          let av2 = adj_vars_of_term_raw b in
          Set.diff (Set.union av1 av2) (Set.inter av1 av2)
      | FunApp
          ( ( T_int.(Mul | Div _ | Rem _ | Power)
            | T_real.(RMul | RDiv | RPower)
            | T_bv.(BVMul _ | BVDiv _ (*| BVPower _*)) ),
            [ _; _ ],
            _ ) ->
          (* AV(a * b) = AV(a / b) = AV(a % b) = AV(a ^ b) = {} *)
          Set.Poly.empty
      | term ->
          if true then (*ToDo*) Set.Poly.empty
          else failwith @@ sprintf "unknown operation: %s" (Term.str_of term)

    let adj_vars_of_term t =
      Set.filter (adj_vars_of_term_raw t) ~f:(fun v -> occurrences_of v t = 1)

    let check_separatable avfvs =
      let avfvs = Array.of_list avfvs in
      (* multiset of fv1 U fv2 U ... U fvN *)
      let fv_count : (Ident.tvar, int) Hashtbl.t =
        Hashtbl.Poly.create ~size:seed ()
      in
      (* x in fv1 iff 1 in indexes_of_ftv[x] *)
      let indexes_of_ftv : (Ident.tvar, int list) Hashtbl.t =
        Hashtbl.Poly.create ~size:seed ()
      in
      Array.iteri avfvs ~f:(fun idx ->
          snd >> Set.to_list
          >> List.iter ~f:(fun tvar ->
              let current_count =
                match Hashtbl.Poly.find fv_count tvar with
                | None -> 0
                | Some x -> x
              in
              Hashtbl.Poly.set fv_count ~key:tvar ~data:(current_count + 1);
              Hashtbl.Poly.add_multi indexes_of_ftv ~key:tvar ~data:idx));
      let tvars = Hashtbl.Poly.keys fv_count in
      let is_assigned = Array.init (Array.length avfvs) ~f:(fun _ -> false) in
      let queue = Queue.create () in
      List.iter tvars ~f:(fun tvar ->
          if Hashtbl.Poly.find_exn fv_count tvar = 1 then
            Queue.enqueue queue tvar);
      while Fn.non Queue.is_empty queue do
        let tvar = Queue.dequeue_exn queue in
        if Hashtbl.Poly.find_exn fv_count tvar = 1 then
          Hashtbl.find_multi indexes_of_ftv tvar
          |> List.iter ~f:(fun idx ->
              if (not is_assigned.(idx)) && Set.mem (fst avfvs.(idx)) tvar then (
                is_assigned.(idx) <- true;
                Set.iter
                  (snd avfvs.(idx))
                  ~f:(fun tvar' ->
                    let nxt_count = Hashtbl.Poly.find_exn fv_count tvar' - 1 in
                    Hashtbl.Poly.set fv_count ~key:tvar' ~data:nxt_count;
                    if nxt_count = 1 then Queue.enqueue queue tvar')))
      done;
      Array.for_all ~f:Fn.id is_assigned

    let str_of_tvarset s =
      sprintf "{%s}" @@ String.concat_map_set s ~sep:", " ~f:Ident.name_of_tvar

    let bound_flags_of_app_opt bounds args =
      (* let args = List.map Term.simplify args in *)
      let bounds = Set.Poly.of_list @@ List.map ~f:fst bounds in
      let avs = List.map args ~f:(adj_vars_of_term >> Set.inter bounds) in
      (* Match SimpleFormula.get_ftv: a scalar Bool bound name can occur
         as a nullary predicate alias inside a term. Omitting it here would
         treat an argument depending on that binder as independent, even
         after get_ftv correctly retained the binder. Positive-arity relation
         heads are not scalar dependencies. *)
      let scalar_dependencies term =
        Set.union (Term.tvs_of term)
          (Set.Poly.of_list
             (Set.to_list (Formula.predicate_signatures_of_term term)
              |> List.filter_map ~f:(fun (pvar, args) ->
                     if List.is_empty args then
                       Some (Ident.pvar_to_tvar pvar)
                     else None)))
      in
      let fvs = List.map args ~f:(scalar_dependencies >> Set.inter bounds) in
      let avfvs = List.zip_exn avs fvs in
      if false then
        printf "[%s]: %s\n"
          (String.concat_map_list ~sep:"; " ~f:Term.str_of args)
          (String.concat_map_list ~sep:" "
             ~f:(fun (av, fv) ->
               String.paren
               @@ sprintf "%s, %s" (str_of_tvarset av) (str_of_tvarset fv))
             avfvs);
      if
        List.exists avfvs ~f:(fun (av, fv) ->
            Fn.non Set.is_empty fv && Set.is_empty av)
      then
        (* if FV(t) and bounds != {} /\ AV(t) and bounds = {} for some arg t *)
        None
      else if
        check_separatable (List.filter avfvs ~f:(snd >> Fn.non Set.is_empty))
      then
        (* exists x, y. F x (x + y) -> exists x, y. F x y
           exists x, y. F (x + y) (x + y) -> exists x, y. F (x + y) (x + y) *)
        Some (List.map avs ~f:(Fn.non Set.is_empty))
      else None

    let create_initial_pvar_to_xpvar bounds pvar =
      let res = Hashtbl.Poly.create ~size:seed () in
      Hashtbl.Poly.set res ~key:(List.map ~f:(fun _ -> false) bounds) ~data:pvar;
      res

    let let_if_opt fml =
      if Fn.non SimpleFormula.is_branch fml then None
      else
        let outer_op, fmls = SimpleFormula.let_branch fml in
        match fmls with
        | [ fml1; fml2 ] ->
            let inner_op = Formula.flip_binop outer_op in
            let get_formulas op fml =
              (* for fmls: atom *)
              if SimpleFormula.is_branch fml then
                let op', fmls = SimpleFormula.let_branch fml in
                if Stdlib.(op' = op) then fmls else [ fml ]
              else [ fml ]
            in
            let ht_of_formulas fmls =
              let ht = Hashtbl.Poly.create ~size:1234 () in
              List.iteri fmls ~f:(fun i fml ->
                  Hashtbl.Poly.set ht ~key:fml ~data:i);
              ht
            in
            let search_for_dual_formulas fmls ht =
              List.fold_left ~init:None (List.zip_index fmls)
                ~f:(fun res (fml, i) ->
                  if Option.is_none res then
                    if Set.is_empty @@ SimpleFormula.get_fpv fml then
                      (* TODO: to be more efficient *)
                      let fmls =
                        get_formulas inner_op @@ SimpleFormula.neg fml
                      in
                      if List.for_all ~f:(Hashtbl.Poly.mem ht) fmls then
                        Some ([ i ], List.map ~f:(Hashtbl.Poly.find_exn ht) fmls)
                      else None
                    else None
                  else res)
            in
            let fmls1 = get_formulas inner_op fml1 in
            let fmls2 = get_formulas inner_op fml2 in
            let ht1 = ht_of_formulas fmls1 in
            let ht2 = ht_of_formulas fmls2 in
            let result =
              match search_for_dual_formulas fmls1 ht2 with
              | Some result -> Some result
              | None -> (
                  match search_for_dual_formulas fmls2 ht1 with
                  | Some (pos2, pos1) -> Some (pos1, pos2)
                  | None -> None)
            in
            if Option.is_none result then None
            else
              let pos1, pos2 = Option.value_exn result in
              let set_pos1 = Set.Poly.of_list pos1 in
              let set_pos2 = Set.Poly.of_list pos2 in
              let cond_fml =
                List.zip_index fmls1
                |> List.filter ~f:(snd >> Set.mem set_pos1)
                |> List.map ~f:fst
                |> SimpleFormula.mk_branch_with_simplification_one inner_op
              in
              (* TODO: O(nlogn) -> O(n) *)
              let fml1 =
                List.zip_index fmls1
                |> List.filter ~f:(snd >> Set.mem set_pos1 >> not)
                |> List.map ~f:fst
                |> SimpleFormula.mk_branch_with_simplification_one inner_op
              in
              let fml2 =
                List.zip_index fmls2
                |> List.filter ~f:(snd >> Set.mem set_pos2 >> not)
                |> List.map ~f:fst
                |> SimpleFormula.mk_branch_with_simplification_one inner_op
              in
              Some (outer_op, cond_fml, fml1, fml2)
        | _ -> None

    let let_if fml =
      match let_if_opt fml with Some res -> res | None -> assert false

    let is_from_if fml =
      match let_if_opt fml with Some _ -> true | None -> false

    (* the call graph of [preds]: an edge P -> Q when Q occurs in P's body; a name defined
       twice has the union of its bodies' callees *)
    let callees_of_preds (preds : Pred.t list) =
      Map.Poly.of_alist_reduce ~f:Set.union
      @@ List.map preds ~f:(fun (p : Pred.t) -> (p.name, Formula.pvs_of p.body))

    (* [scc_ids_of_callees callees] numbers the strongly connected components of the graph
       whose edges are [p -> q] for [q] in [callees p] (Tarjan's algorithm: R. E. Tarjan,
       "Depth-first search and linear graph algorithms", SIAM J. Comput. 1(2), 1972).  The
       result maps every vertex -- every key of [callees] and every name in one of its values
       -- to its component's number, so two vertices have one number iff they are equal or
       each reaches the other by one or more edges.  One depth-first walk, linear in the
       vertices and edges up to the table and map lookups.  It replaced a transitive closure
       per predicate, whose set unions grew with the square of the number of predicates: about
       80 % of the CPU of a run on a 4,533-predicate translation, where this pass never
       finished. *)
    let scc_ids_of_callees (callees : (Ident.pvar, Ident.pvar Set.Poly.t) Map.Poly.t) =
      let index = Hashtbl.Poly.create () and low = Hashtbl.Poly.create () in
      let on_stack = Hashtbl.Poly.create () and comp = Hashtbl.Poly.create () in
      let stack = ref [] and next_index = ref 0 and next_comp = ref 0 in
      let succs v =
        Set.to_list (Option.value ~default:Set.Poly.empty (Map.Poly.find callees v))
      in
      (* the recursive walk of Tarjan's algorithm; its depth is at most the number of
         vertices, which OCaml 5's growable stack holds *)
      let rec strongconnect v =
        let i = !next_index in
        incr next_index;
        Hashtbl.set index ~key:v ~data:i;
        Hashtbl.set low ~key:v ~data:i;
        stack := v :: !stack;
        Hashtbl.set on_stack ~key:v ~data:();
        List.iter (succs v) ~f:(fun w ->
            match Hashtbl.find index w with
            | None ->
                strongconnect w;
                Hashtbl.set low ~key:v
                  ~data:(Int.min (Hashtbl.find_exn low v) (Hashtbl.find_exn low w))
            | Some iw ->
                if Hashtbl.mem on_stack w then
                  Hashtbl.set low ~key:v ~data:(Int.min (Hashtbl.find_exn low v) iw));
        if Hashtbl.find_exn low v = i then (
          let c = !next_comp in
          incr next_comp;
          let rec pop () =
            match !stack with
            | [] -> assert false (* [v] itself is on the stack *)
            | w :: rest ->
                stack := rest;
                Hashtbl.remove on_stack w;
                Hashtbl.set comp ~key:w ~data:c;
                if not (Stdlib.( = ) w v) then pop ()
          in
          pop ())
      in
      Map.Poly.iter_keys callees ~f:(fun v ->
          if not (Hashtbl.mem index v) then strongconnect v);
      comp

    (* [scc_of_preds preds a b]: whether [a] and [b] are in one strongly connected component of
       the call graph of [preds] (an edge P -> Q when Q occurs in P's body), that is [a = b] or
       each reaches the other by one or more calls.  A name that is not in [preds] reaches
       nothing.  [a = b] is only asked of an application of [a] inside [a]'s own body, which is
       a cycle, so counting every predicate as in its own component costs nothing. *)
    let scc_of_preds (preds : Pred.t list) =
      let comp = scc_ids_of_callees (callees_of_preds preds) in
      (* two distinct names share a number iff each reaches the other by one or more calls;
         a name not in [preds] has no callee, so it shares its number with no other name,
         and a name in neither [preds] nor a body has none *)
      fun a b ->
        Stdlib.(a = b)
        ||
        match (Hashtbl.find comp a, Hashtbl.find comp b) with
        | Some ca, Some cb -> ca = cb
        | _ -> false

    (* Optional rules that decline an erasure ([keep_query_binder] and the [same_scc_calls]
       choice of [Config.Erase]).  A declined application keeps its quantifier, exactly as this
       pass leaves one whose bound arguments are not adjustable, so no later step can rely on an
       erasure having fired: every rule preserves the query's validity whatever it decides (also
       when [Keep_same_scc_if_grows] decides from a first run's output), and changes only the
       shape of the problem handed on.

       One run of the erasure.  [decline_scc q] holds for the original predicates [q] whose
       same-component calls are left quantified (the rule of [Keep_same_scc], restricted to the
       components it names).  Returns the erased problem and, for each of its predicates, the
       original predicate it stands for. *)
    (* [miniscope b xs phi] is [b xs. phi] with the binder block pushed inwards as a block:
       a variable that does not occur is dropped; a universal block distributes over a
       conjunction (each conjunct keeping the variables it mentions) and moves past the
       disjuncts that mention none of its variables (an existential block dually, over a
       disjunction and past the conjuncts); a block commutes with a nested binder of the
       same kind that rebinds none of its variables.  The block is never split by variable,
       so a body whose disjuncts each mention some of the variables keeps the block on top.
       Every step is an equivalence of first-order logic over nonempty sorts, valid whatever
       the predicates denote, so the result is equivalent to [b xs. phi] for every
       interpretation.  Other shapes keep the block where it stands.  A random binder is
       left alone. *)
    let miniscope binder bounds phi =
      let rec flatten op = function
        | Formula.BinaryOp (op', a, b, _) when Stdlib.(op = op') ->
            flatten op a @ flatten op b
        | f -> [ f ]
      in
      let rebuild op = function
        | [] -> if Stdlib.(op = Formula.And) then Formula.mk_true () else Formula.mk_false ()
        | f :: fs -> List.fold fs ~init:f ~f:(fun acc g -> Formula.mk_binop op acc g)
      in
      let mentions xs f =
        let fvs = Formula.tvs_of f in
        List.exists xs ~f:(fun (x, _) -> Set.mem fvs x)
      in
      let rec block b xs phi =
        let fvs = Formula.tvs_of phi in
        let xs = List.filter xs ~f:(fun (x, _) -> Set.mem fvs x) in
        if List.is_empty xs then phi
        else
          (* the connective [b] distributes over, and the one it moves past *)
          let dist, past =
            match b with
            | Formula.Forall -> (Formula.And, Formula.Or)
            | _ -> (Formula.Or, Formula.And)
          in
          match phi with
          | Formula.BinaryOp (op, _, _, _) when Stdlib.(op = dist) ->
              rebuild dist (List.map (flatten dist phi) ~f:(block b xs))
          | Formula.BinaryOp (op, _, _, _) when Stdlib.(op = past) -> (
              let yes, no = List.partition_tf (flatten past phi) ~f:(mentions xs) in
              match (yes, no) with
              | _, [] -> Formula.mk_bind b xs phi
              | [ f ], _ -> rebuild past (no @ [ block b xs f ])
              | _ -> rebuild past (no @ [ Formula.mk_bind b xs (rebuild past yes) ]))
          | Formula.Bind (b', ys, psi, info)
            when Stdlib.(b = b')
                 && not
                      (List.exists ys ~f:(fun (y, _) ->
                           List.exists xs ~f:(fun (x, _) -> Ident.tvar_equal x y)))
            ->
              Formula.mk_bind ~info b' ys (block b xs psi)
          | _ -> Formula.mk_bind b xs phi
      in
      match binder with
      | Formula.Forall | Formula.Exists -> block binder bounds phi
      | _ -> Formula.mk_bind_if_bounded binder bounds phi

    let run ~keep_query_binder ~decline_scc ~made_bodies ~project_origin
        ~elim_forall ~elim_exists muclp =
      (* whether the predicates made from the original [o] get their bodies as under
         [Project_final]: everywhere under it, and on the blocks [project_origin] names
         otherwise (the fallback of [Hybrid]) *)
      let project_block o =
        Stdlib.(made_bodies = Opt.Project_final) || project_origin o
      in
      let miniscope_projected =
        Stdlib.(made_bodies = Opt.Hybrid_miniscoped)
      in
      let preds = Array.of_list muclp.Problem.preds in
      let same_scc = scc_of_preds muclp.Problem.preds in
      (* The list sentinel and generated predicates share the input's symbol
         namespace. A counter alone is not freshness for API-built problems:
         a colliding sentinel truncates the list and a colliding copy replaces
         an existing definition. Reserve all input names and every allocation. *)
      let occupied = ref
        (List.fold muclp.Problem.preds
           ~init:(Formula.names_spelled_in muclp.Problem.query)
           ~f:(fun names (pred : Pred.t) ->
             Set.union
               (Set.add names (Ident.pvar_to_tvar pred.name))
               (Set.union (Formula.names_spelled_in pred.body)
                  (Set.Poly.of_list (List.map pred.args ~f:fst)))))
      in
      let rec fresh_pvar () =
        let p = Ident.mk_fresh_pvar () in
        let name = Ident.pvar_to_tvar p in
        if Set.mem !occupied name then fresh_pvar ()
        else (
          occupied := Set.add !occupied name;
          p)
      in
      (* the original predicate a predicate made by [add_pred] stands for (itself otherwise) *)
      let origin_of : (Ident.pvar, Ident.pvar) Hashtbl.t =
        Hashtbl.Poly.create ~size:seed ()
      in
      let origin p = Option.value ~default:p (Hashtbl.Poly.find origin_of p) in
      (* the predicate whose body is being erased; [None] while the query is *)
      let owner : Ident.pvar option ref = ref None in
      (* the predicates whose bodies have been erased (read by the census only) *)
      let erased_bodies : Ident.pvar Hash_set.t = Hash_set.Poly.create () in
      let pvar_to_pred : (Ident.pvar, Pred.t) Hashtbl.t =
        Hashtbl.Poly.create ~size:seed ()
      in
      let pvar_to_nxtpvar : (Ident.pvar, Ident.pvar) Hashtbl.t =
        Hashtbl.Poly.create ~size:seed ()
      in
      let pvar_to_epvar :
          (Ident.pvar, (bool list, Ident.pvar) Hashtbl.t) Hashtbl.t =
        Hashtbl.Poly.create ~size:seed ()
      in
      let pvar_to_fpvar :
          (Ident.pvar, (bool list, Ident.pvar) Hashtbl.t) Hashtbl.t =
        Hashtbl.Poly.create ~size:seed ()
      in
      let endpvar = fresh_pvar () in
      let startpvar =
        if Array.is_empty preds then endpvar else preds.(0).name
      in
      let ht_of_binder = function
        | Formula.Forall -> pvar_to_fpvar
        | Exists -> pvar_to_epvar
        | _ -> assert false
      in
      (* init pvar_to_pred, pvar_to_nxtpvar, pvar_to_epvar, pvar_to_fpvar *)
      Array.iteri preds ~f:(fun i pred ->
          let nxtpvar =
            if i = Array.length preds - 1 then endpvar else preds.(i + 1).name
          in
          Hashtbl.Poly.set pvar_to_nxtpvar ~key:pred.name ~data:nxtpvar;
          Hashtbl.Poly.set pvar_to_pred ~key:pred.name ~data:pred;
          Hashtbl.Poly.set pvar_to_epvar ~key:pred.name
            ~data:(create_initial_pvar_to_xpvar pred.args pred.name);
          Hashtbl.Poly.set pvar_to_fpvar ~key:pred.name
            ~data:(create_initial_pvar_to_xpvar pred.args pred.name));
      (* queue for erase_quantifiers_rep *)
      let queue = Queue.create () in
      (* Under [Project_final], the predicates made so far, newest first, each with its
         binder, the parameters it binds and its source; their bodies are set after the
         queue is empty. *)
      let made_later = ref [] in
      (* every predicate made, newest first, with the same data and its origin, whether its
         body is projected, and whether it was copied from a source whose body had not been
         erased yet *)
      let made_info = ref [] in
      (* for each predicate whose body has been erased, the made predicates its erasure
         folded an occurrence into (repeats kept; a failed erasure's folds are kept too, which
         only enlarges the difference sets read from them) *)
      let folds_of : (Ident.pvar, Ident.pvar list) Hashtbl.t =
        Hashtbl.Poly.create ~size:seed ()
      in
      (* add exists/forall pred of [pvar] pred and return the pvar of it *)
      let add_pred binder bound_flags pvar =
        (* construct new function *)
        let pvar, pred, qbounds =
          let pred' = Hashtbl.find_exn pvar_to_pred pvar in
          let pvar' = fresh_pvar () in
          (* TODO *)
          Debug.print
          @@ lazy
               (sprintf "add_pred (pvar): %s. %s"
                  (Formula.str_of_binder binder)
                  (Ident.name_of_pvar pvar'));
          let qbounds, args =
            List.partition_map (List.zip_exn pred'.args bound_flags)
              ~f:(fun (b, f) -> if f then First b else Second b)
          in
          ( pred'.name,
            {
              pred' with
              name = pvar';
              args;
              body = Formula.mk_bind_if_bounded binder qbounds pred'.body;
            },
            qbounds )
        in
        (* update pvar_to_nxtpvar: insert the pred just after [pvar] *)
        let nxtpvar = Hashtbl.Poly.find_exn pvar_to_nxtpvar pvar in
        Hashtbl.Poly.set pvar_to_nxtpvar ~key:pvar ~data:pred.name;
        Hashtbl.Poly.set pvar_to_nxtpvar ~key:pred.name ~data:nxtpvar;
        (* update pvar_to_pred *)
        Hashtbl.Poly.set pvar_to_pred ~key:pred.name ~data:pred;
        Hashtbl.Poly.set origin_of ~key:pred.name ~data:(origin pvar);
        (* update pvar_to_fpvar, pvar_to_epvar *)
        Hashtbl.Poly.set
          (Hashtbl.find_exn (ht_of_binder binder) pvar)
          ~key:bound_flags ~data:pred.name;
        Hashtbl.Poly.set (ht_of_binder binder) ~key:pred.name
          ~data:(Hashtbl.Poly.create ~size:seed ());
        let project_final = project_block (origin pvar) in
        let unerased = not (Hash_set.mem erased_bodies pvar) in
        if Option.is_some (Sys.getenv "COAR_ERASURE_CENSUS") then
          eprintf "erasure-census-made: %s src=%s copied=%s\n%!"
            (Ident.name_of_pvar pred.name) (Ident.name_of_pvar pvar)
            (if project_final then "final"
             else if unerased then "unerased"
             else "erased");
        (* push to the queue for erase_quantifiers_rep, or, when its block is projected,
           record it so that its body is built from the source's final body *)
        made_info :=
          ( (pred.name, binder, qbounds, pvar),
            (origin pvar, project_final, unerased) )
          :: !made_info;
        if project_final then
          made_later :=
            (pred.name, binder, qbounds, pvar)
            :: !made_later
        else Queue.enqueue queue pred.name;
        (* return new pvar *)
        pred.name
      in
      let get_or_add_pred binder bound_flags pvar =
        Debug.print
        @@ lazy
             (sprintf "get_or_add_pred: %s. %s"
                (Formula.str_of_binder binder)
                (Ident.name_of_pvar pvar));
        let ht' =
          let ht = ht_of_binder binder in
          Hashtbl.Poly.find_or_add
            ~default:(fun _ -> Hashtbl.Poly.create ())
            ht pvar
        in
        if not (Hashtbl.Poly.mem ht' bound_flags) then
          ignore (add_pred binder bound_flags pvar : Ident.pvar);
        Hashtbl.find_exn ht' bound_flags
      in
      (* With [COAR_ERASURE_CENSUS] set, one stderr line per erased
         occurrence: the fixpoint of the predicate applied there (which the
         new predicate inherits), the erased binder, and whether the
         occurrence is in the query, in an original predicate's body or in
         the body of a predicate this pass made, with that predicate's name;
         one line per predicate made, with its source and whether the
         source's body had already been erased when it was copied ([final] under
         [Project_final], where the body is set from the source's final body); and one
         line per run with the number of predicates it was given, followed by one line
         listing them in order, outermost first, each with its fixpoint.  A census of
         where each combination of fixpoint and binder occurs; it changes
         nothing, and prints nothing without the variable. *)
      let erasure_census binder pvar =
        if Option.is_some (Sys.getenv "COAR_ERASURE_CENSUS") then
          let kind =
            match Hashtbl.Poly.find pvar_to_pred pvar with
            | Some (p : Pred.t) -> Predicate.str_of_fop p.kind
            | None -> "?"
          in
          eprintf "erasure-census: %s %s %s\n%!" kind
            (match binder with
            | Formula.Forall -> "forall"
            | Formula.Exists -> "exists"
            | _ -> "other")
            (match !owner with
            | None -> "query"
            | Some p ->
                sprintf "%s owner=%s"
                  (if Stdlib.( = ) (origin p) p then "body" else "made-body")
                  (Ident.name_of_pvar p))
      in
      (* With [COAR_ERASURE_CENSUS] set, one more stderr line per erased occurrence, after the
         predicate standing for it is found or made: the body it is in (as above), the predicate
         applied at the occurrence and the made predicate that replaces it. *)
      let erasure_census_fold pvar made =
        Option.iter !owner ~f:(fun p ->
            Hashtbl.Poly.add_multi folds_of ~key:p ~data:made);
        if Option.is_some (Sys.getenv "COAR_ERASURE_CENSUS") then
          eprintf "erasure-census-fold: owner=%s target=%s pred=%s\n%!"
            (match !owner with None -> "query" | Some p -> Ident.name_of_pvar p)
            (Ident.name_of_pvar pvar) (Ident.name_of_pvar made)
      in
      let binder_of_op = function
        | Formula.Forall -> Formula.And
        | Formula.Exists -> Formula.Or
        | _ -> assert false
      in
      (* erase quantifiers in [binder] [bounds]. [fml] *)
      (* [keep] holds while [binder] [bounds] is the query's outermost quantifier block under
         [keep_query_binder]: an application under it keeps its quantifier. *)
      (* The erasure of one body remembers, for every node it erases again
         (physically the same, in the same context: [top], or [keep], the
         binder and the bounds, compared structurally), the result of the
         first time, stored only when computing it drew no fresh name (it
         made no predicate).  Exact: within one body the owner is fixed, a
         result depends on the node, the context and the predicates made so
         far, and a computation that made none only looked up predicates that
         a recomputation finds again; what a hit skips is the fold record of
         the repeated occurrence, which the made predicates' difference sets
         read as a set (deduplicated), and the census lines (an instrument).
         Why: a body whose parts the inlining shared was erased once per path
         to each part (49 million nodes from 30 thousand on an SV-COMP
         pthread input).  The table is per body ([erase_quantifiers]). *)
      let erase_memo : (int * sort_env_list * SimpleFormula.t) list PhysKey.t ref =
        ref (PhysKey.create 16)
      in
      let erase_memoised node ctx bounds compute =
        let key = Stdlib.Obj.repr node in
        let entries = Option.value ~default:[] (PhysKey.find_opt !erase_memo key) in
        match
          List.find entries ~f:(fun (c, b, _) ->
              c = ctx && (phys_equal b bounds || Stdlib.(compare b bounds = 0)))
        with
        | Some (_, _, r) -> r
        | None ->
            let stamp = Ident.fresh_stamp () in
            let r = compute () in
            if Ident.fresh_stamp () = stamp then
              PhysKey.replace !erase_memo key ((ctx, bounds, r) :: entries);
            r
      in
      let rec erase_quantifiers_rep_bind ?(keep = false) binder bounds fml =
        let ctx =
          (if keep then 4 else 0)
          + match binder with Formula.Forall -> 1 | Exists -> 2 | _ -> 3
        in
        erase_memoised fml ctx bounds (fun () ->
            erase_quantifiers_rep_bind_node ~keep binder bounds fml)
      and erase_quantifiers_rep_bind_node ~keep binder bounds fml =
        let erase_quantifiers_rep_bind' = erase_quantifiers_rep_bind ~keep in
        let ftv = SimpleFormula.get_ftv fml in
        let bounds = List.filter ~f:(fst >> Set.mem ftv) bounds in
        if List.is_empty bounds then erase_quantifiers_rep fml
        else if SimpleFormula.is_branch fml then (
          (* exists a. P(a) \/ P(b) -> (exists a. P(a)) \/ (exists a. P(b))
             exists a. P(a) /\ Q -> (exists a. P(a)) /\ Q *)
          let op, fmls = SimpleFormula.let_branch fml in
          if Stdlib.(binder_of_op binder = op) then
            (* exists a. P(a) \/ P(b) -> (exists a. P(a)) \/ (exists a. P(b)) *)
            SimpleFormula.mk_branch op
            @@ List.map ~f:(erase_quantifiers_rep_bind' binder bounds) fmls
          else if is_from_if fml then (
            (* forall x. (P /\ Q) \/ (not P /\ R)
               -> forall x. (P => Q) /\ (not P => R)
               -> (forall x. not P \/ Q) /\ (forall x. P \/ R)

               exists x. (P \/ Q) /\ (not P \/ R)
               -> exists x. (not P => Q) /\ (P => R)
               -> exists x. (not P /\ Q) \/ (P /\ R)
               -> (exists x. not P /\ Q) \/ (exists x. P /\ R) *)
            let op', cond_fml, fml1, fml2 = let_if fml in
            assert (Stdlib.(op' = op));
            let fml1 =
              SimpleFormula.mk_branch_with_simplification_one op
                [ SimpleFormula.neg cond_fml; fml1 ]
              |> erase_quantifiers_rep_bind' binder bounds
            in
            let fml2 =
              SimpleFormula.mk_branch_with_simplification_one op
                [ cond_fml; fml2 ]
              |> erase_quantifiers_rep_bind' binder bounds
            in
            SimpleFormula.mk_branch_with_simplification_one
              (Formula.flip_binop op) [ fml1; fml2 ])
          else
            (* exists a. P(a) /\ Q
                 -> (exists a. P(a)) /\ Q

               [exists a, b, c. P1(a, b) /\ P2(a) /\ P3(c)]
                 -> [exists a, b, c. P1(a, b) /\ P2(a)] /\ [exists a, b, c. P3(c)]
                 with UnionFind *)
            let bounds_tvar_set = Set.Poly.of_list @@ List.map ~f:fst bounds in
            let ht = Hashtbl.Poly.create ~size:seed () in
            List.iteri fmls ~f:(fun i fml ->
                Set.iter (SimpleFormula.get_ftv fml) ~f:(fun tvar ->
                    if Set.mem bounds_tvar_set tvar then
                      let ids =
                        match Hashtbl.Poly.find ht tvar with
                        | Some ids -> ids
                        | None -> []
                      in
                      Hashtbl.Poly.set ht ~key:tvar ~data:(i :: ids)));
            let n = List.length fmls in
            if false then
              printf "%s\n\n"
                (String.concat_map_list ~sep:"\n" ~f:SimpleFormula.string_of
                   fmls);
            assert (n >= 2);
            (* because of simplification *)
            (* construct uf *)
            let uf = UnionFind.mk_size_uf ~size:n in
            Hashtbl.Poly.iter ht ~f:(fun ids ->
                let ids = Array.of_list ids in
                Array.iteri ids ~f:(fun i _ ->
                    if i + 1 < Array.length ids then
                      UnionFind.unite ids.(i) ids.(i + 1) uf));
            (* reconstruct the branch *)
            let fmls = Array.of_list fmls in
            UnionFind.get_groups uf
            |> List.map ~f:(fun ids ->
                let fmls' = List.map ~f:(fun id -> fmls.(id)) ids in
                match fmls' with
                | [ fml' ] -> erase_quantifiers_rep_bind' binder bounds fml'
                (* try let_if *)
                | [ _; _ ] ->
                    (* TODO *)
                    let fml' =
                      SimpleFormula.mk_branch_with_simplification_one op fmls'
                    in
                    if is_from_if fml' then
                      erase_quantifiers_rep_bind' binder bounds fml'
                    else
                      List.map ~f:erase_quantifiers_rep fmls'
                      |> SimpleFormula.mk_branch_with_simplification_one op
                      |> SimpleFormula.mk_bind_with_filter binder bounds
                | _ ->
                    (* List.length fmls >= 2 *)
                    List.map ~f:erase_quantifiers_rep fmls'
                    |> SimpleFormula.mk_branch_with_simplification_one op
                    |> SimpleFormula.mk_bind_with_filter binder bounds)
            |> SimpleFormula.mk_branch_with_simplification_one op)
        else if SimpleFormula.is_bind fml then
          let binder', bounds', fml' = SimpleFormula.let_bind fml in
          (* forall x. forall y. P -> forall x, y. P *)
          if Stdlib.(binder = binder') then
            (* bounds, bounds' must be distinct *)
            (*let new_bounds = bounds @ bounds' in
              assert (Stdlib.(SimpleFormula.update_bounds bounds bounds' = new_bounds));*)
            let new_bounds = SimpleFormula.update_bounds bounds bounds' in
            erase_quantifiers_rep_bind' binder new_bounds fml'
          else
            (* forall x. exists y. P
               1. process [exists y. P]
               2. if it's still of the form [forall x. exists y. P] then give up erasing (to avoid an infinite-loop)
               3. otherwise, continue to process erase_quantifiers_rep_bind *)
            let fml = erase_quantifiers_rep_bind binder' bounds' fml' in
            if SimpleFormula.is_bind fml then
              let binder', _, _ = SimpleFormula.let_bind fml in
              if Stdlib.(binder <> binder') then
                SimpleFormula.mk_bind_with_filter binder bounds fml
              else erase_quantifiers_rep_bind' binder bounds fml
            else erase_quantifiers_rep_bind' binder bounds fml
        else if SimpleFormula.is_app fml then (
          let pvar, args = SimpleFormula.let_app fml in
          Debug.print
          @@ lazy
               (sprintf "erase_quantifiers_rep_bind(is_app): "
               ^ SimpleFormula.string_of fml);
          let declined =
            keep
            || decline_scc (origin pvar)
               &&
               match !owner with
               | Some p -> same_scc (origin p) (origin pvar)
               | None -> false
          in
          match
            if declined then None else bound_flags_of_app_opt bounds args
          with
          | Some bound_flags ->
              erasure_census binder pvar;
              let made = get_or_add_pred binder bound_flags pvar in
              erasure_census_fold pvar made;
              SimpleFormula.mk_app made
              @@ List.map ~f:fst
              @@ List.filter ~f:(snd >> not)
              @@ List.zip_exn args bound_flags
          | None -> SimpleFormula.mk_bind_with_filter binder bounds fml)
        else if SimpleFormula.is_cond fml then
          SimpleFormula.mk_bind_with_filter binder bounds fml
        else assert false
      (* [top] holds on the query's root and on what it reaches through conjunctions only *)
      and erase_quantifiers_rep ?(top = false) fml =
        erase_memoised fml (if top then 9 else 8) [] (fun () ->
            erase_quantifiers_rep_node ~top fml)
      and erase_quantifiers_rep_node ~top fml =
        if SimpleFormula.is_and fml then
          SimpleFormula.let_and fml
          |> List.map ~f:(erase_quantifiers_rep ~top)
          |> SimpleFormula.mk_and
        else if SimpleFormula.is_or fml then
          SimpleFormula.let_or fml
          |> List.map ~f:erase_quantifiers_rep
          |> SimpleFormula.mk_or
        else if SimpleFormula.is_bind fml then
          let binder, bounds, fml' = SimpleFormula.let_bind fml in
          if
            Stdlib.(
              (elim_forall && binder = Formula.Forall)
              || (elim_exists && binder = Formula.Exists))
          then
            erase_quantifiers_rep_bind ~keep:(top && keep_query_binder) binder
              bounds fml'
          else fml
        else if SimpleFormula.is_atom fml then fml
        else assert false
      in
      let erase_quantifiers ?(top = false) fml =
        try
          Debug.print
          @@ lazy (sprintf "erase_quantifiers before: " ^ Formula.str_of fml);
          erase_memo := PhysKey.create 1024;
          let fml =
            LogicOld.share_checked "erase-normalise"
              ~plain:(fun () -> SimpleFormula.of_formula @@ Formula.nnf_of fml)
              ~shared:(fun () ->
                SimpleFormula.of_formula_shared @@ Formula.nnf_of_shared fml)
          in
          Debug.print
          @@ lazy
               (sprintf "erase_quantifiers normalized: "
               ^ SimpleFormula.string_of fml);
          let erased = erase_quantifiers_rep ~top fml in
          erase_memo := PhysKey.create 16;
          LogicOld.share_checked "erase-back"
            ~plain:(fun () -> SimpleFormula.formula_of erased)
            ~shared:(fun () -> SimpleFormula.formula_of_shared erased)
        with exn_ when not (Common.Timer.is_async exn_) -> fml
      in
      if Option.is_some (Sys.getenv "COAR_ERASURE_CENSUS") then (
        eprintf "erasure-census-run: preds=%d\n%!" (Array.length preds);
        (* the predicates in the problem's order, outermost first, with their fixpoints *)
        eprintf "erasure-census-order:%s\n%!"
          (String.concat
             (Array.to_list
                (Array.map preds ~f:(fun (p : Pred.t) ->
                     sprintf " %s:%s" (Ident.name_of_pvar p.name)
                       (Predicate.str_of_fop p.kind))))));
      (* init queue *)
      Array.iter preds ~f:(fun pred -> Queue.enqueue queue pred.name);
      owner := None;
      let query = erase_quantifiers ~top:true muclp.Problem.query in
      while Fn.non Queue.is_empty queue do
        let pvar = Queue.dequeue_exn queue in
        let pred = Hashtbl.Poly.find_exn pvar_to_pred pvar in
        assert (Stdlib.( = ) pvar pred.name);
        Debug.print @@ lazy (sprintf "%s: " (Ident.name_of_pvar pvar));
        owner := Some pvar;
        Hashtbl.Poly.set pvar_to_pred ~key:pvar
          ~data:{ pred with body = erase_quantifiers pred.body };
        Hash_set.add erased_bodies pvar
      done;
      (* A projected block: each of its made predicates gets its source's final body under the
         binder of the flagged parameters (its one-level projection), oldest first, so that a
         source made earlier already has its own body (a source is in the same block and made
         before the predicate it is the source of).  Under [Project_final] every source is an
         original predicate: a fold happens only while the query or an original body is
         erased, and those mention only original predicates until they are erased.  Under
         [Hybrid] a source can be a projected predicate whose occurrence an erased body of
         another block folded.  The body is not erased again. *)
      List.iter (List.rev !made_later) ~f:(fun (name, binder, qbounds, src) ->
          let pred = Hashtbl.Poly.find_exn pvar_to_pred name in
          let src_body = (Hashtbl.Poly.find_exn pvar_to_pred src).Pred.body in
          Hashtbl.Poly.set pvar_to_pred ~key:name
            ~data:
              {
                pred with
                body =
                  (if miniscope_projected then miniscope binder qbounds src_body
                   else Formula.mk_bind_if_bounded binder qbounds src_body);
              });
      (* With [COAR_ERASURE_CENSUS] set, one stderr line per made predicate: whether its final
         body is equivalent, for every interpretation of the predicates, to the one-level
         projection of its source's final body (the body [Project_final] gives it).  Asked of
         Z3 with the predicates uninterpreted, 3 s each; [unknown] is any other answer. *)
      if Option.is_some (Sys.getenv "COAR_ERASURE_CENSUS") then
        List.iter (List.rev !made_info) ~f:(fun ((name, binder, qbounds, src), _) ->
            let body = (Hashtbl.Poly.find_exn pvar_to_pred name).Pred.body in
            let proj =
              Formula.mk_bind_if_bounded binder qbounds
                (Hashtbl.Poly.find_exn pvar_to_pred src).Pred.body
            in
            let answer =
              if String.equal (Formula.str_of body) (Formula.str_of proj) then "equal"
              else
                match
                  Z3Smt.Z3interface.check_valid ~timeout:(Some 3000) ~id:None
                    (LogicOld.get_fenv ()) (Formula.mk_iff body proj)
                with
                | `Valid -> "equivalent"
                | `Invalid _ -> "differs"
                | _ -> "unknown"
                | exception exn_ when not (Common.Timer.is_async exn_) ->
                    "unknown"
            in
            eprintf "erasure-census-shat: %s %s\n%!" (Ident.name_of_pvar name) answer);
      (* reconstruct preds from startpvar, endpvar, pvar_to_nxtpvar, pvar_to_pred, processed_pvars(reached) *)
      let preds_queue = Queue.create () in
      let current_pvar = ref startpvar in
      while Stdlib.(!current_pvar <> endpvar) do
        Queue.enqueue preds_queue
        @@ Hashtbl.Poly.find_exn pvar_to_pred !current_pvar;
        current_pvar := Hashtbl.Poly.find_exn pvar_to_nxtpvar !current_pvar
      done;
      let made =
        List.rev_map !made_info
          ~f:(fun ((name, binder, bounds, source), (origin, projected, unerased)) ->
            let folds p =
              Option.value ~default:[] (Hashtbl.Poly.find folds_of p)
            in
            let delta =
              if projected then []
              else
                List.dedup_and_sort ~compare:Ident.pvar_compare
                  (folds name @ if unerased then folds source else [])
            in
            { name; binder; bounds; source; origin; projected; delta })
      in
      (Problem.make ((*ToDo*) Queue.to_list preds_queue) query, origin, made)

    (* The original predicates whose call-graph component the erasure [erased] grew: those in
       the original component of an original predicate [q] with two representatives (by
       [origin]) in one strongly connected component of [erased]'s call graph restricted to
       the predicates the query reaches.  Each call edge of [erased] maps by [origin] to a
       call edge of the original problem (a fresh predicate's body is its original's body with
       some quantified calls renamed to fresh copies of their callees), so each component of
       [erased] maps into one original component; two representatives of one original in a
       component are therefore exactly a component larger than the original's image. *)
    let grown_sccs ?(splits = false) ~original ~erased ~origin () =
      (* Each question below is asked of component numbers ([scc_ids_of_callees]) rather
         than pair by pair: [same_scc_er a b] for [a <> b] holds iff [a] and [b] have one
         number in [comp_er], and [same_scc_orig x y] iff [x] and [y] have one class
         [class_orig] (the number, or the name itself for a name in no call graph), so the
         two quadratic loops over pairs of members are one pass each that groups the members
         by number.  The sets returned are the ones the pairwise definitions give. *)
      let comp_orig = scc_ids_of_callees (callees_of_preds original.Problem.preds) in
      let class_orig x =
        match Hashtbl.find comp_orig x with Some c -> Either.First c | None -> Either.Second x
      in
      let callees = callees_of_preds erased.Problem.preds in
      let comp_er = scc_ids_of_callees callees in
      let reached =
        let rec go seen = function
          | [] -> seen
          | q :: rest ->
              let next =
                Set.diff
                  (Option.value ~default:Set.Poly.empty (Map.Poly.find callees q))
                  seen
              in
              go (Set.union seen next) (Set.to_list next @ rest)
        in
        let roots = Formula.pvs_of erased.Problem.query in
        go roots (Set.to_list roots)
      in
      let members =
        List.filter_map erased.Problem.preds ~f:(fun (p : Pred.t) ->
            if Set.mem reached p.name then Some p.name else None)
      in
      (* every member has a number: it is a predicate of [erased] *)
      let num_er a = Hashtbl.find_exn comp_er a in
      (* the original names with two distinct members of one origin in one component of
         [erased]: the members grouped by (component, origin), a group of two or more
         distinct names *)
      let dup_origins =
        let groups = Hashtbl.Poly.create () in
        List.iter members ~f:(fun a ->
            Hashtbl.update groups (num_er a, origin a) ~f:(function
              | None -> Set.Poly.singleton a
              | Some s -> Set.add s a));
        Hashtbl.fold groups ~init:Set.Poly.empty ~f:(fun ~key:(_, o) ~data acc ->
            if Set.length data >= 2 then Set.add acc o else acc)
      in
      (* [splits]: also the original components with representatives in two distinct
         recursive components of [erased].  A member is recursive when it reaches itself by
         one or more calls: it calls itself, or its component has another vertex. *)
      let dup_origins =
        if not splits then dup_origins
        else
          let comp_size = Hashtbl.Poly.create () in
          Hashtbl.iter comp_er ~f:(fun c ->
              Hashtbl.update comp_size c ~f:(function None -> 1 | Some n -> n + 1));
          let reaches_self a =
            Hashtbl.find_exn comp_size (num_er a) >= 2
            || Set.mem
                 (Option.value ~default:Set.Poly.empty (Map.Poly.find callees a))
                 a
          in
          let recursive = List.filter members ~f:reaches_self in
          (* a recursive [a] counts when another recursive member of [a]'s original class
             of origins lies in another component of [erased]: when that class's members
             lie in two or more components *)
          let comps_of_class = Hashtbl.Poly.create () in
          List.iter recursive ~f:(fun b ->
              Hashtbl.update comps_of_class (class_orig (origin b)) ~f:(function
                | None -> Set.Poly.singleton (num_er b)
                | Some s -> Set.add s (num_er b)));
          List.fold recursive ~init:dup_origins ~f:(fun acc a ->
              if Set.length (Hashtbl.find_exn comps_of_class (class_orig (origin a))) >= 2
              then Set.add acc (origin a)
              else acc)
      in
      let dup_classes = Set.Poly.map dup_origins ~f:class_orig in
      fun q -> Set.mem dup_classes (class_orig q)

    (* One application of the erasure under [made_bodies], with its report.  Under [Hybrid]
       the run is repeated, each time also projecting the blocks the last run left
       [Uncovered], until no block is [Uncovered]; so every block of the output is projected
       (its made bodies are the projections of their sources' final bodies) or accepted by
       [classify].  It terminates within one run per original plus one: a projected block's
       members have empty difference sets, so it is never [Uncovered], and the projected set
       grows strictly.  The first run projects nothing, so where it leaves nothing
       [Uncovered] the output is [Copy_and_erase]'s.  With [COAR_ERASURE_CENSUS] set, one
       stderr line per application gives the blocks with a made predicate by class (the
       projected ones apart), the runs taken and the projected originals; it changes
       nothing. *)
    let run_mode ~keep_query_binder ~decline_scc ~made_bodies ~elim_forall
        ~elim_exists muclp =
      let order =
        List.map muclp.Problem.preds ~f:(fun (p : Pred.t) -> (p.name, p.kind))
      in
      let rec go rounds projected =
        let out, origin, made =
          run ~keep_query_binder ~decline_scc ~made_bodies
            ~project_origin:(Set.mem projected) ~elim_forall ~elim_exists muclp
        in
        let classes = classify ~order made in
        let uncovered =
          List.filter_map classes ~f:(function
            | o, Uncovered -> Some o
            | _ -> None)
        in
        match made_bodies with
        | (Opt.Hybrid | Hybrid_miniscoped) when not (List.is_empty uncovered) ->
            go (rounds + 1) (Set.union projected (Set.Poly.of_list uncovered))
        | _ ->
            let fallback =
              List.filter_map classes ~f:(fun (o, _) ->
                  if Set.mem projected o then Some o else None)
            in
            (if Option.is_some (Sys.getenv "COAR_ERASURE_CENSUS") then
               let count c =
                 List.count classes ~f:(fun (o, c') ->
                     Stdlib.(c = c') && not (Set.mem projected o))
               in
               eprintf
                 "erasure-census-cover: mode=%s blocks=%d exact=%d robust=%d \
                  fusion=%d uncovered=%d fallback=%d rounds=%d fallback_origins=%s\n%!"
                 (match made_bodies with
                 | Opt.Copy_and_erase -> "copy"
                 | Project_final -> "project"
                 | Hybrid -> "hybrid"
                 | Hybrid_miniscoped -> "hybrid-miniscoped")
                 (List.length classes) (count Exact) (count Robust) (count Fusion)
                 (count Uncovered) (List.length fallback) rounds
                 (String.concat ~sep:"," (List.map fallback ~f:Ident.name_of_pvar)));
            (out, origin, { order; made; classes; fallback; rounds })
      in
      go 1 Set.Poly.empty

    let optimize_report ?(keep_query_binder = false)
        ?(same_scc_calls = Opt.Erase_same_scc)
        ?(made_bodies = Opt.Copy_and_erase) ?(elim_forall = true)
        ?(elim_exists = true) muclp =
      let drop_origin (out, _, report) = (out, report) in
      match same_scc_calls with
      | Opt.Erase_same_scc | Keep_same_scc ->
          let keep = Stdlib.(same_scc_calls = Opt.Keep_same_scc) in
          drop_origin
          @@ run_mode ~keep_query_binder
               ~decline_scc:(fun _ -> keep)
               ~made_bodies ~elim_forall ~elim_exists muclp
      | (Keep_same_scc_if_grows | Keep_same_scc_if_grows_or_splits) as rule ->
          let erased, origin, report =
            run_mode ~keep_query_binder
              ~decline_scc:(fun _ -> false)
              ~made_bodies ~elim_forall ~elim_exists muclp
          in
          let splits = Stdlib.(rule = Opt.Keep_same_scc_if_grows_or_splits) in
          let grown = grown_sccs ~splits ~original:muclp ~erased ~origin () in
          if
            List.for_all muclp.Problem.preds ~f:(fun (p : Pred.t) ->
                not (grown p.name))
          then (erased, report)
          else
            drop_origin
            @@ run_mode ~keep_query_binder ~decline_scc:grown ~made_bodies
                 ~elim_forall ~elim_exists muclp

    let optimize ?keep_query_binder ?same_scc_calls ?made_bodies ?elim_forall
        ?elim_exists muclp =
      fst
        (optimize_report ?keep_query_binder ?same_scc_calls ?made_bodies
           ?elim_forall ?elim_exists muclp)
  end

  (* exists x. 0 <= x /\ x <= 100 -> true *)
  module CheckAndReplaceToTopOrBot : sig
    val optimize :
      id:int option -> ?timeout_milliseconds:int -> Problem.t -> Problem.t
  end = struct
    let bind_free_tvas_with_forall fml =
      let bounds = Set.to_list @@ Formula.term_sort_env_of fml in
      Formula.mk_forall_if_bounded bounds fml ~info:Dummy

    (* One Z3 context per optimisation pass, not per query: creating a context
       costs about nine milliseconds, and this pass asks two questions of every
       quantified subformula, so on a muCLP with a few dozen of them the
       context creation was 80% of the pass (0.32 s of 0.40 s, 35 questions).
       The solver is still fresh for every question. *)
    let gen_smt_solver ctx = Z3.Solver.mk_simple_solver ctx

    (* the number of questions [check_always_true] has left undecided (Z3's
       unknown or an error, its timeout among them), read by the memo of
       [replace_to_topbot]; only compared before and after a computation on
       the calling domain *)
    let undecided = Atomic.make 0

    (* [decide_always_true ~id ~ctx fml]: [Some true] when Z3 finds the
       negation of [fml]'s universal closure unsatisfiable, [Some false] when
       it finds it satisfiable or [fml] mentions a predicate variable (no
       question is asked then), [None] when Z3 answers unknown or fails *)
    let decide_always_true ~id ~ctx fml =
      if Fn.non Set.is_empty @@ Formula.pvs_of fml then Some false
      else (
        Debug.print @@ lazy "\n[optimize][check_always_true]";
        Debug.print @@ lazy (sprintf "input: %s" (Formula.str_of fml));
        (* x >= 10 -> forall (x: int). x >= 10 *)
        let fml = bind_free_tvas_with_forall fml in
        (* to smt format and solve it with z3 *)
        let solver = gen_smt_solver ctx in
        let fenv =
          Map.Poly.empty
          (*ToDo*)
          (*PCSP.Problem.fenv_of APCSP.problem*)
        in
        let dtenv =
          (* The datatypes have to be declared to the solver before a term over
             them is converted for it, and this used to pass the EMPTY set with
             the correct call commented out beside it.  A formula mentioning a
             constructor or a selector then ended the run in an uncaught
             failure naming a datatype that the input had declared perfectly
             well -- no verdict, a backtrace -- because the set the conversion
             searches had size zero.  A fixpoint-logic problem has no
             environment of its own to read, so the process-wide one is the
             source; whatever reduced a constraint problem to this one
             registers it there on the way in. *)
          Z3Smt.Z3interface.z3_dtenv_of_formula ctx fml
        in
        let expr = Z3Smt.Z3interface.of_formula ~id ctx [] [] fenv dtenv fml in
        Debug.print @@ lazy (sprintf "expr: %s" (Z3.Expr.to_string expr));
        try
          (* ALWAYS TRUE IS NOT SATISFIABLE.  The question asked here decides
             whether a subformula may be replaced by true, so it has to be
             "true in every model of the theory" -- which is the negation being
             unsatisfiable.  Asking whether the formula itself is satisfiable
             answers "true in SOME model", and the two part company exactly
             where the theory leaves a term open: a read outside a sequence, a
             selector on a datatype with several constructors, an uninterpreted
             function, a division.  A twenty-line input asserting that two
             out-of-range reads of different sequences agree is satisfiable and
             not valid, and it was being replaced by true, which turned a
             refutation into "satisfiable" for the whole problem.

             The caller's second arm is then right as it stands: a formula is
             always false exactly when its negation is always true.

             An undecided or failed query leaves the formula alone, which is
             the safe direction -- the replacement is an optimisation and not
             an obligation. *)
          let z3result =
            Z3.Solver.check solver [ Z3.Boolean.mk_not ctx expr ]
          in
          Debug.print
          @@ lazy
               (sprintf "Z3 on the negation: %s\n"
                  (Z3.Solver.string_of_status z3result));
          match z3result with
          | Z3.Solver.UNSATISFIABLE -> Some true
          | Z3.Solver.SATISFIABLE -> Some false
          | Z3.Solver.UNKNOWN -> None
        with Z3.Error reason ->
          (* timeout *)
          Debug.print @@ lazy (sprintf "Z3 Error: %s" reason);
          None)

    let check_always_true ~id ~ctx fml =
      match decide_always_true ~id ~ctx fml with
      | Some b -> b
      | None ->
          Atomic.incr undecided;
          false

    (* the counts of the passes with [topbot_exact_qe], printed at the end of
       each: quantified predicate-free subformulas met, those
       [LinearQe.eliminate] turned quantifier-free, and the questions the
       quantifier-free form decided (valid / not valid) or left undecided *)
    let qe_binds = Atomic.make 0
    let qe_covered = Atomic.make 0
    let qe_valid = Atomic.make 0
    let qe_invalid = Atomic.make 0
    let qe_undecided = Atomic.make 0

    (* census only (COAR_TOPBOT_QE_SHADOW set): each question the
       quantifier-free form decided is asked of the quantified form too, and
       the outcome counted -- unknown, the same answer, or a different one
       (which would be a defect of the elimination); the answer used is the
       quantifier-free form's either way *)
    let shadow = Option.is_some (Sys.getenv "COAR_TOPBOT_QE_SHADOW")
    let sh_unknown = Atomic.make 0
    let sh_agree = Atomic.make 0
    let sh_disagree = Atomic.make 0

    (* [questions ~id ~ctx phi]: the two questions asked of a quantified
       [phi], "is it valid" and "is its negation valid", each a thunk.
       Without [topbot_exact_qe] they are [check_always_true] of [phi] and
       of its negation.  With it, when [LinearQe.eliminate] gives a
       quantifier-free [psi] equivalent to [phi] in every structure, each is
       asked of [psi] (of its negation) first, and of [phi] only when that
       is undecided.  CONTRACT: each thunk returns [true] only when Z3 found
       the negation of the closure of a formula equivalent to the question's
       formula unsatisfiable, so the replacement is the one the questions
       on [phi] license. *)
    let questions ~id ~ctx phi =
      let neg_phi () = Evaluator.simplify_neg phi in
      let plain () =
        ( (fun () -> check_always_true ~id ~ctx phi),
          fun () -> check_always_true ~id ~ctx (neg_phi ()) )
      in
      if not config.topbot_exact_qe then plain ()
      else if Fn.non Set.is_empty @@ Formula.pvs_of phi then plain ()
      else (
        Atomic.incr qe_binds;
        match LinearQe.eliminate phi with
        | None -> plain ()
        | Some psi ->
            Atomic.incr qe_covered;
            let ask qf orig () =
              match decide_always_true ~id ~ctx qf with
              | Some b ->
                  Atomic.incr (if b then qe_valid else qe_invalid);
                  (if shadow then
                     match decide_always_true ~id ~ctx (orig ()) with
                     | None -> Atomic.incr sh_unknown
                     | Some b' ->
                         Atomic.incr
                           (if Bool.equal b b' then sh_agree else sh_disagree));
                  b
              | None ->
                  Atomic.incr qe_undecided;
                  check_always_true ~id ~ctx (orig ())
            in
            (ask psi (fun () -> phi), ask (Formula.mk_neg psi) neg_phi))

    (* each node's result remembered by physical identity for the pass, so
       that a subformula shared on many paths is rebuilt (and its quantified
       parts asked of Z3) once, and stays shared.
       Only a result whose every Z3 question was decided is remembered: a
       decided answer (unsatisfiable or satisfiable negation) is the same
       whenever the same question is asked again, so standing in for the
       recomputation changes nothing; an undecided one (the 1 s timeout, an
       error) depends on the moment it was asked, and a node whose result rests
       on one is computed again at its next occurrence, asking Z3 again, as
       without the memo.  Hence the pass returns, for every timing of Z3's
       answers, what the pass without the memo can return. *)
    let rec replace_to_topbot ~tbl ~id ~ctx phi =
      match PhysMemo.find tbl phi () () with
      | Some r -> r
      | None ->
          let u0 = Atomic.get undecided and stamp = Ident.fresh_stamp () in
          let r = replace_to_topbot_node ~tbl ~id ~ctx phi in
          if Atomic.get undecided = u0 && Ident.fresh_stamp () = stamp then
            PhysMemo.store tbl phi () () r;
          r

    and replace_to_topbot_node ~tbl ~id ~ctx =
      let replace_to_topbot = replace_to_topbot ~tbl in
      function
      | Formula.BinaryOp (op, phi1, phi2, info) ->
          Formula.mk_binop ~info op
            (replace_to_topbot ~id ~ctx phi1)
            (replace_to_topbot ~id ~ctx phi2)
      | Formula.UnaryOp (op, phi1, info) ->
          Formula.mk_unop ~info op (replace_to_topbot ~id ~ctx phi1)
      | Formula.Atom (_, _) as phi -> phi
      | Formula.Bind (binder, bounds, fml, info) as phi ->
          let always_true, always_false = questions ~id ~ctx phi in
          if always_true () then Formula.mk_true ()
          else if always_false () then Formula.mk_false ()
          else
            Formula.mk_bind binder bounds ~info
            @@ replace_to_topbot ~id ~ctx fml
      | _ -> failwith "replace_to_topbot"

    let optimize ~id ?(timeout_milliseconds = 1000) muclp =
      let ctx =
        Z3.mk_context [ ("timeout", string_of_int timeout_milliseconds) ]
      in
      let tbl = PhysMemo.create () in
      let counts () =
        List.map ~f:Atomic.get
          [
            qe_binds; qe_covered; qe_valid; qe_invalid; qe_undecided;
            sh_unknown; sh_agree; sh_disagree;
          ]
      in
      let before = counts () in
      let res = Problem.map_formula (replace_to_topbot ~tbl ~id ~ctx) muclp in
      (if config.topbot_exact_qe then
         match List.map2_exn (counts ()) before ~f:( - ) with
         | [ b; c; v; i; u; su; sa; sd ] ->
             eprintf
               "[topbot-qe] binds=%d covered=%d qf_valid=%d qf_invalid=%d \
                qf_undecided=%d shadow_unknown=%d shadow_agree=%d \
                shadow_disagree=%d\n%!"
               b c v i u su sa sd
         | _ -> ());
      res
  end

  module EraseConstVariables : sig
    val optimize :
      ?record:(Ident.pvar * Ident.tvar * Term.t) list ref ->
      Problem.t ->
      Problem.t
    (** [optimize ?record muclp] removes every argument position that receives the
        same constant at every application, substituting the constant for the
        parameter in the body.  With [record], each removed position is added to it
        as [(predicate, parameter, constant)]: the removed predicate's solution is
        the reduced one conjoined with [parameter = constant] (only tuples with
        that value at the position are ever reached), which is how a caller
        restores a solution over the original parameters. *)
  end = struct
    type vartype =
      | UnReached
      | ConstInt of Z.t
      | ConstReal of Q.t
      | ConstBool of bool
      | NonConst

    let merge_vt vt1 vt2 =
      match (vt1, vt2) with
      | UnReached, vt | vt, UnReached -> vt
      | ConstInt x, ConstInt y -> if Z.(equal x y) then ConstInt x else NonConst
      | ConstReal x, ConstReal y ->
          if Q.(equal x y) then ConstReal x else NonConst
      | ConstBool x, ConstBool y ->
          if Stdlib.(x = y) then ConstBool x else NonConst
      | _ -> NonConst

    let is_const = function
      | ConstInt _ -> true
      | ConstReal _ -> true
      | ConstBool _ -> true
      | _ -> false

    let string_of_vt = function
      | UnReached -> "unreached"
      | NonConst -> "nonconst"
      | ConstInt x -> sprintf "const %s" (Z.to_string x)
      | ConstReal x -> sprintf "const %s" (Q.to_string x)
      | ConstBool x -> sprintf "const %s" (Bool.to_string x)

    let seed = 1007

    let vt_of_pt ht_vt (pvar, tvar) =
      Hashtbl.Poly.(find_exn (find_exn ht_vt pvar) tvar)

    let init_ht_vt muclp =
      let ht_vt : (Ident.pvar, (Ident.tvar, vartype) Hashtbl.t) Hashtbl.t =
        Hashtbl.Poly.create ~size:seed ()
      in
      List.iter muclp.Problem.preds ~f:(fun pred ->
          let ht = Hashtbl.Poly.create ~size:seed () in
          List.iter pred.args ~f:(fun (tvar, _) ->
              Hashtbl.Poly.set ht ~key:tvar ~data:UnReached);
          Hashtbl.Poly.set ht_vt ~key:pred.name ~data:ht);
      ht_vt

    let rec nonconst_update ht_vt graph pt =
      let pvar, tvar = pt in
      Hashtbl.Poly.set
        (Hashtbl.Poly.find_exn ht_vt pvar)
        ~key:tvar ~data:NonConst;
      Hashtbl.Poly.find_exn graph pt
      |> List.iter ~f:(fun (nxt_pvar, nxt_tvar, _) ->
          let nxt_pt = (nxt_pvar, nxt_tvar) in
          let env = Hashtbl.Poly.find_exn ht_vt nxt_pvar in
          if Stdlib.( <> ) (Hashtbl.Poly.find_exn env nxt_tvar) NonConst then
            nonconst_update ht_vt graph nxt_pt)

    let rec vt_of_term env = function
      | Term.Var (tvar, _, _) ->
          if Hashtbl.Poly.mem env tvar then Hashtbl.Poly.find_exn env tvar
          else NonConst
      | Term.FunApp (funsym, args, _) -> (
          let arg_vts = List.map ~f:(vt_of_term env) args in
          if List.exists ~f:(Stdlib.( = ) NonConst) arg_vts then NonConst
          else if List.exists ~f:(Stdlib.( = ) UnReached) arg_vts then UnReached
          else
            match (funsym, arg_vts) with
            | T_bool.Formula (Formula.Atom (Atom.True _, _)), [] ->
                ConstBool true
            | T_bool.Formula (Formula.Atom (Atom.False _, _)), [] ->
                ConstBool false
            | T_int.Int x, [] -> ConstInt x
            | T_int.Neg, [ ConstInt x ] -> ConstInt (Z.neg x)
            | T_int.Nop, [ ConstInt x ] -> ConstInt x
            | T_int.Abs, [ ConstInt x ] -> ConstInt (Z.abs x)
            | T_int.Add, [ ConstInt x; ConstInt y ] -> ConstInt (Z.( + ) x y)
            | T_int.Sub, [ ConstInt x; ConstInt y ] -> ConstInt (Z.( - ) x y)
            | T_int.Mul, [ ConstInt x; ConstInt y ] -> ConstInt (Z.( * ) x y)
            | T_int.Div m, [ ConstInt x; ConstInt y ]
              when Z.Compare.(y <> Z.zero) ->
                ConstInt (Value.div_of m x y)
            | T_int.Rem m, [ ConstInt x; ConstInt y ]
              when Z.Compare.(y <> Z.zero) ->
                ConstInt (Value.rem_of m x y)
            | T_int.Power, [ ConstInt x; ConstInt y ] -> (
                (* not folded where the exponent is negative or too large for
                   the power to be computed: the term is then left as it is *)
                match Value.pow_of x y with
                | Some z -> ConstInt z
                | None -> NonConst)
            | T_real.Real x, [] -> ConstReal x
            | T_real.RNeg, [ ConstReal x ] -> ConstReal (Q.neg x)
            | T_real.RAbs, [ ConstReal x ] -> ConstReal (Q.abs x)
            | T_real.RAdd, [ ConstReal x; ConstReal y ] ->
                ConstReal (Q.( + ) x y)
            | T_real.RSub, [ ConstReal x; ConstReal y ] ->
                ConstReal (Q.( - ) x y)
            | T_real.RMul, [ ConstReal x; ConstReal y ] ->
                ConstReal (Q.( * ) x y)
            | T_real.RDiv, [ ConstReal x; ConstReal y ] ->
                ConstReal (Q.( / ) x y)
            | T_real.RPower, [ ConstReal _x; ConstReal _y ] ->
                NonConst
                (*ToDo*)
                (*ConstReal (Q.pow x y)*)
            | T_bv.BVNum (_, _), []
            | ( T_bv.(BVNot _ | BVNeg _ | BVEXTRACT _ | BVSEXT _ | BVZEXT _),
                [ _ ] )
            | ( T_bv.(
                  ( BVAnd _ | BVOr _ | BVXor _ | BVNand _ | BVNor _ | BVXnor _
                  | BVCONCAT _ | BVAdd _ | BVSub _ | BVMul _ | BVDiv _ | BVRem _
                  | BVSMod _ | BVSHL _ | BVLSHR _ | BVASHR _ )),
                [ _; _ ] ) ->
                NonConst (*ToDo*)
            | _ ->
                (* any other term (an embedded formula such as a Boolean
                   argument [x < c], a conditional term, ...) is read as not
                   constant: that only keeps the argument, so it is sound,
                   where refusing the term lost the problem's answer *)
                NonConst)
      | _ -> failwith "vt_of_term"

    let value_of_const_term term =
      match vt_of_term (Hashtbl.Poly.create ~size:seed ()) term with
      | ConstInt x -> ConstInt x
      | ConstReal x -> ConstReal x
      | ConstBool x -> ConstBool x
      | _ -> assert false

    (* a node met again under the same [arg_tvars] (by identity, within one
       body) adds nothing: its constants, non-constants and edges are those it
       added the first time, and the propagation below reads them as sets (a
       repeated constant merges with itself, a repeated edge or non-constant
       makes the same update) *)
    let rec get_vargraph_rep ?(seen = PhysMemo.create ())
        (tvars_of_pvar : Ident.pvar -> Ident.tvar list)
        (pvar : Ident.pvar) arg_tvars consts nonconsts graph fml =
      match PhysMemo.find seen fml arg_tvars () with
      | Some () -> (consts, nonconsts)
      | None ->
          let r =
            get_vargraph_rep_node ~seen tvars_of_pvar pvar arg_tvars consts
              nonconsts graph fml
          in
          PhysMemo.store seen fml arg_tvars () ();
          r

    and get_vargraph_rep_node ~seen (tvars_of_pvar : Ident.pvar -> Ident.tvar list)
        (pvar : Ident.pvar) arg_tvars consts nonconsts graph =
      let get_vargraph_rep = get_vargraph_rep ~seen in
      function
      | Formula.UnaryOp (_, fml, _) ->
          get_vargraph_rep tvars_of_pvar pvar arg_tvars consts nonconsts graph
            fml
      | Formula.BinaryOp (_, fml1, fml2, _) ->
          let consts, nonconsts =
            get_vargraph_rep tvars_of_pvar pvar arg_tvars consts nonconsts graph
              fml1
          in
          get_vargraph_rep tvars_of_pvar pvar arg_tvars consts nonconsts graph
            fml2
      | Formula.Atom (Atom.App (Predicate.Var (pvar', _), args, _), _) ->
          List.zip_exn args (tvars_of_pvar pvar')
          |> List.fold_left ~init:(consts, nonconsts)
               ~f:(fun (consts, nonconsts) (arg, tvar') ->
                 let ftv = Term.tvs_of arg in
                 if Set.is_empty ftv then
                   try
                     ( (pvar', tvar', value_of_const_term arg) :: consts,
                       nonconsts )
                   with exn_ when not (Common.Timer.is_async exn_) ->
                     (* a ground argument whose value cannot be computed
                        (division by zero, ite, datatype constructors, select,
                        ...) is not known to agree with the other call sites'
                        values, so the position is not constant *)
                     (consts, (pvar', tvar') :: nonconsts)
                 else if Set.is_empty @@ Set.diff ftv arg_tvars then (
                   Set.iter (Set.inter ftv arg_tvars) ~f:(fun tvar ->
                       let pt = (pvar, tvar) in
                       let edges = Hashtbl.Poly.find_exn graph pt in
                       Hashtbl.Poly.set graph ~key:pt
                         ~data:((pvar', tvar', arg) :: edges));
                   (consts, nonconsts))
                 else (consts, (pvar', tvar') :: nonconsts))
      | Formula.Atom (_, _) -> (consts, nonconsts)
      | Formula.Bind (_, bounds, fml, _) ->
          let arg_tvars =
            Set.diff arg_tvars @@ Set.Poly.of_list @@ List.map ~f:fst bounds
          in
          get_vargraph_rep tvars_of_pvar pvar arg_tvars consts nonconsts graph
            fml
      | _ -> failwith "get_vargraph_rep"

    let tvars_of_pvar_of_muclp muclp =
      let tvars_of_pvar_ht = Hashtbl.Poly.create ~size:seed () in
      List.iter muclp.Problem.preds ~f:(fun pred ->
          Hashtbl.Poly.set tvars_of_pvar_ht ~key:pred.name
            ~data:(List.map ~f:fst pred.args));
      fun pvar -> Hashtbl.find_exn tvars_of_pvar_ht pvar

    let get_vargraph muclp =
      let dummy_pvar = Ident.Pvar "dummy" in
      let consts : (Ident.pvar * Ident.tvar * vartype) list = [] in
      let nonconsts : (Ident.pvar * Ident.tvar) list = [] in
      let graph :
          ( Ident.pvar * Ident.tvar,
            (Ident.pvar * Ident.tvar * Term.t) list )
          Hashtbl.Poly.t =
        Hashtbl.Poly.create ~size:seed ()
      in
      let tvars_of_pvar = tvars_of_pvar_of_muclp muclp in
      List.iter (Pred.pvars_of_list muclp.Problem.preds) ~f:(fun pvar ->
          List.iter (tvars_of_pvar pvar) ~f:(fun tvar ->
              Hashtbl.Poly.set graph ~key:(pvar, tvar) ~data:[]));
      let consts, nonconsts =
        List.fold_left muclp.Problem.preds
          ~init:
            (get_vargraph_rep tvars_of_pvar dummy_pvar Set.Poly.empty consts
               nonconsts graph muclp.Problem.query)
          ~f:(fun (consts, nonconsts) pred ->
            let arg_tvars = Set.Poly.of_list @@ List.map ~f:fst pred.args in
            get_vargraph_rep tvars_of_pvar pred.name arg_tvars consts nonconsts
              graph pred.body)
      in
      (consts, nonconsts, graph)

    let gen_ht_vt muclp =
      let ht_vt = init_ht_vt muclp in
      let consts, nonconsts, graph = get_vargraph muclp in
      if false then
        printf "nonconsts: %s\n"
          (String.concat_map_list ~sep:" "
             ~f:(fun (pvar, tvar) ->
               sprintf "(%s, %s)" (Ident.name_of_pvar pvar)
                 (Ident.name_of_tvar tvar))
             nonconsts);
      List.iter nonconsts ~f:(nonconst_update ht_vt graph);
      let queue = Queue.create () in
      let update_ht_vt pt const =
        let current_vt = vt_of_pt ht_vt pt in
        if Stdlib.(current_vt <> NonConst) then
          let new_vt = merge_vt current_vt const in
          if Stdlib.(new_vt <> current_vt) then (
            let pvar, tvar = pt in
            Hashtbl.Poly.set
              (Hashtbl.find_exn ht_vt pvar)
              ~key:tvar ~data:new_vt;
            if Stdlib.(new_vt = NonConst) then nonconst_update ht_vt graph pt
            else Queue.enqueue queue pt)
      in
      List.iter consts ~f:(fun (pvar, tvar, value) ->
          update_ht_vt (pvar, tvar) value);
      while Fn.non Queue.is_empty queue do
        let pt = Queue.dequeue_exn queue in
        let pvar, tvar = pt in
        if false then (
          printf "%s, %s: %s\n" (Ident.name_of_pvar pvar)
            (Ident.name_of_tvar tvar)
            (string_of_vt (vt_of_pt ht_vt pt));
          Out_channel.flush stdout);
        if Stdlib.(vt_of_pt ht_vt pt <> NonConst) then
          List.iter (Hashtbl.Poly.find_exn graph pt)
            ~f:(fun (nxt_pvar, nxt_tvar, term) ->
              let nxt_pt = (nxt_pvar, nxt_tvar) in
              let current_vt = vt_of_pt ht_vt nxt_pt in
              if Stdlib.(current_vt <> NonConst) then
                let env = Hashtbl.Poly.find_exn ht_vt pvar in
                (* it's ok *)
                match vt_of_term env term with
                | NonConst -> nonconst_update ht_vt graph nxt_pt
                | (ConstBool _ | ConstInt _ | ConstReal _) as con ->
                    update_ht_vt nxt_pt con
                | UnReached -> ())
      done;
      ht_vt

    let filter_nonconst_args tvars_of_pvar ht_vt =
      map_atom_shared ~f:(function
        | Atom.App (Predicate.Var (pvar, sorts), args, info) ->
            let ht_vt_of_tvar = Hashtbl.Poly.find_exn ht_vt pvar in
            let args, sorts =
              List.zip_exn (List.zip_exn args sorts) (tvars_of_pvar pvar)
              |> List.filter
                   ~f:
                     (snd
                     >> Hashtbl.Poly.find_exn ht_vt_of_tvar
                     >> is_const >> not)
              |> List.map ~f:fst |> List.unzip
            in
            Formula.mk_atom @@ Atom.mk_pvar_app pvar sorts args ~info
        | atm -> Formula.mk_atom atm)

    let optimize ?record muclp =
      if false then (
        printf "[ReplaceConstVariables]\n";
        printf "Input: %s\n\n" (Problem.str_of muclp));
      let ht_vt = gen_ht_vt muclp in
      let tvars_of_pvar = tvars_of_pvar_of_muclp muclp in
      let query =
        filter_nonconst_args tvars_of_pvar ht_vt muclp.Problem.query
      in
      let preds =
        List.map muclp.Problem.preds ~f:(fun pred ->
            let ht_vt_of_tvar = Hashtbl.Poly.find_exn ht_vt pred.name in
            let subst =
              List.fold_left pred.args ~init:Map.Poly.empty
                ~f:(fun tsub (tvar, _) ->
                  match Hashtbl.Poly.find_exn ht_vt_of_tvar tvar with
                  | ConstBool x ->
                      Map.Poly.set tsub ~key:tvar ~data:(T_bool.make x)
                  | ConstInt x ->
                      Map.Poly.set tsub ~key:tvar ~data:(T_int.mk_int x)
                  | ConstReal x ->
                      Map.Poly.set tsub ~key:tvar ~data:(T_real.mk_real x)
                  | _ -> tsub)
            in
            Option.iter record ~f:(fun r ->
                Map.Poly.iteri subst ~f:(fun ~key ~data ->
                    r := (pred.name, key, data) :: !r));
            let kept (x, _) =
              not (is_const (Hashtbl.Poly.find_exn ht_vt_of_tvar x))
            in
            {
              pred with
              args = List.filter pred.args ~f:kept;
              (* the name table follows the positions when it describes them
                 one to one (the transition-system route's): without this a
                 predicate that lost a constant position kept a table one
                 longer than its arguments, and a consumer pairing the two
                 dropped the predicate *)
              arg_original_names =
                (if List.length pred.arg_original_names = List.length pred.args
                 then
                   List.filteri pred.arg_original_names ~f:(fun i _ ->
                       kept (List.nth_exn pred.args i))
                 else pred.arg_original_names);
              (* the body is a DAG after inlining (one argument term placed at
                 every occurrence of a parameter), and a substitution walks it
                 as a tree: rebuilding each shared node once per path filled
                 15 GB on a body that is small as a DAG.  In the
                 [with_shared_subst] scope each node is rebuilt once, with the
                 same value and the same fresh-name draws *)
              body =
                filter_nonconst_args tvars_of_pvar ht_vt
                @@ with_shared_subst (fun () -> Formula.subst subst pred.body);
              (* the declared candidate atoms (over the parameter names) take
                 the same substitution as the body, so an atom over a removed
                 position is the same fact over the kept ones rather than an
                 atom over a parameter that is gone: every application has the
                 constant there, so the atom holds of a reached tuple exactly
                 when its instance holds of the tuple's restriction *)
              candidates =
                (if Map.Poly.is_empty subst then pred.candidates
                 else
                   List.map pred.candidates ~f:(fun phi ->
                       if
                         Set.are_disjoint (Map.key_set subst)
                           (Formula.tvs_of phi)
                       then phi
                       else (
                         Common.PhaseTime.event "cand-carry/muclp-const-carried";
                         Formula.subst subst phi)));
            })
      in
      Problem.make preds query
  end

  (* Removal of determined argument positions.

     A position [k] of a predicate [P] with formals [x_1 .. x_n] is determined
     by a term [t] over [P]'s other formals when every application [P(a_1 ..
     a_n)] in the problem -- in the query, in other predicates' bodies and in
     [P]'s own body -- passes at [k] a term equal to [t] with each [x_j]
     replaced by [a_j].  Then [P] is only ever applied to tuples with [x_k =
     t(x)], its value elsewhere is never read, and the position can go: [x_k]
     is replaced by [t] in [P]'s body and the argument is dropped at every
     application.  The typical source is a value read once before an inner
     loop and carried through it unchanged beside what it was read from (an
     array cell [select(a, i)] carried with [a] and [i]): the loop head's
     predicate then has a parameter whose relation to the others every
     solution must restate, and no candidate the solver proposes states it.

     Exactness, for least and greatest fixpoints alike: the interpretations
     restricted to the tuples satisfying every chosen dependence form the image
     of a map that preserves all meets and joins, the body operator commutes
     with it (each body reads its predicates only at such tuples), so the
     restriction of each fixpoint is the fixpoint of the restricted operator,
     and a restricted interpretation of [P] is one over its kept positions.

     The test is syntactic and decides only one direction: a term printed
     equal is equal under every interpretation of the underspecified symbols
     (both sides are the same term), and a dependence the test does not see
     is simply kept.  The determining terms are drawn from the applications
     of [P] outside its own body: in one application, the first argument that
     is a bare variable [v] gives the basis position for [v], and an argument
     whose free variables are all such basis variables, and which contains no
     binder (no quantified formula, no array lambda, no let), offers the
     candidate [t], itself with each [v] replaced by its basis formal.  A
     position takes the first candidate offered for it that mentions no
     chosen position and whose own formal no chosen term mentions, so the
     terms of one predicate never mention each other's positions.  The
     candidates are then checked at every application, inside bodies already
     rewritten under their own predicate's candidates, and a failing one is
     dropped until none fails: the greatest set that checks.  The pass
     declines (returns the problem unchanged) on a shape [covered] does not
     cover, and on a predicate with two parameters of one name. *)
  module EraseDeterminedArgs : sig
    val optimize :
      ?record:(Ident.pvar * Ident.tvar * Term.t) list ref ->
      Problem.t ->
      Problem.t
    (** [optimize ?record muclp] removes every determined argument position
        (above).  With [record], each removed position is added to it as
        [(predicate, parameter, term)], the term over the predicate's kept
        parameters: the removed predicate's solution is the reduced one
        conjoined with [parameter = term], as for a removed constant. *)
  end = struct
    (* [binder_free tbl t]: [t] contains no quantified formula, array lambda
       or let, so substituting into it cannot capture and its value is a
       function of its free variables' values alone.  Shared nodes are
       answered once ([tbl] by physical identity). *)
    let rec binder_free tbl t =
      PhysMemo.memo tbl t () () (fun () ->
          match t with
          | Term.Var _ -> true
          | Term.LetTerm _ -> false
          | Term.FunApp ((T_array.ALambda _ | T_bool.Formula _), _, _) -> false
          | Term.FunApp (_, args, _) -> List.for_all args ~f:(binder_free tbl))

    (* syntactic equality, by [Stdlib.compare], which (unlike [Stdlib.( = )])
       does not descend into physically equal parts, so two argument terms
       sharing a large subterm are compared without walking it; a comparison
       polymorphic compare cannot make (a functional value inside a term)
       counts as different, which only keeps the position *)
    let same_term (t1 : Term.t) (t2 : Term.t) =
      phys_equal t1 t2
      || (try Stdlib.compare t1 t2 = 0 with Invalid_argument _ -> false)

    (* [same_value t1 t2]: [same_term t1 t2], or the two are the same term
       once [Evaluator.simplify_term] has rewritten each.  Contained in
       equality under every interpretation as far as the simplifier is
       meaning-preserving, which the optimizer's own simplification steps
       already assume of it on every problem.  It is what lets an entry
       application whose arguments are constants (a [sext] of a 32-bit zero
       against the 64-bit zero the frontend folded) meet a term drawn from a
       recursive application.  A simplifier failure counts as different,
       which only keeps the position. *)
    let same_value t1 t2 =
      same_term t1 t2
      ||
      try same_term (Evaluator.simplify_term t1) (Evaluator.simplify_term t2)
      with exn_ when not (Common.Timer.is_async exn_) -> false

    (* every application of a defined predicate in [phi]: [(callee, args)];
       the traversal is the one the rewriting below uses ([map_atom_shared]),
       so the applications checked are the applications rewritten *)
    let calls_of phi =
      let acc = ref [] in
      ignore
        (map_atom_shared phi ~f:(fun atm ->
             (match atm with
             | Atom.App (Predicate.Var (pvar, _), args, _) ->
                 acc := (pvar, args) :: !acc
             | _ -> ());
             Formula.mk_atom atm));
      !acc

    (* the candidates of the predicate with formals [formals] drawn from the
       application [args]: [(k, t)] with [t] over the basis formals *)
    let candidates_of_site tbl formals args =
      let basis = Hashtbl.Poly.create () in
      List.iteri args ~f:(fun j a ->
          match a with
          | Term.Var (v, _, _) ->
              if not (Hashtbl.Poly.mem basis v) then
                Hashtbl.Poly.set basis ~key:v ~data:j
          | _ -> ());
      let formal_term j =
        let x, s = List.nth_exn formals j in
        Term.mk_var x s
      in
      List.filter_mapi args ~f:(fun k a ->
          match a with
          | Term.Var (v, _, _) -> (
              match Hashtbl.Poly.find basis v with
              | Some j when j <> k -> Some (k, formal_term j)
              | _ -> None)
          | _ ->
              let fvs = Term.tvs_of a in
              if
                binder_free tbl a
                && Set.for_all fvs ~f:(Hashtbl.Poly.mem basis)
              then
                let sub =
                  Map.Poly.of_alist_exn
                  @@ List.map (Set.to_list fvs) ~f:(fun v ->
                         (v, formal_term (Hashtbl.Poly.find_exn basis v)))
                in
                Some (k, Term.subst sub a)
              else None)

    (* [term_candidates_of_site tbl formals args ~open_]: the candidates of
       the second draw, for the positions [k] with [open_ k].  The basis is
       wider than [candidates_of_site]'s: besides the first position of each
       bare variable, the first position of each argument that is not a
       variable, mentions a variable and has no binder.  [a_k] offers itself
       with each maximal subterm equal to another position's basis term
       replaced by that position's formal and each remaining variable by its
       basis formal; an argument with a variable left over offers nothing.  A
       recursive application [P (..., vold[sext (i + 1)], ..., i + 1, ...,
       vold)] so offers [x_vold[sext x_i]] for the first position, which the
       bare-variable basis cannot, [i + 1] being no variable.  The abstraction
       is replaced back by [args] to [a_k] itself, so the offered term holds
       at the drawing application; [settle] checks every other one. *)
    let term_candidates_of_site tbl formals args ~open_ =
      let var_basis = Hashtbl.Poly.create () in
      let term_basis = ref [] in
      List.iteri args ~f:(fun j a ->
          match a with
          | Term.Var (v, _, _) ->
              if not (Hashtbl.Poly.mem var_basis v) then
                Hashtbl.Poly.set var_basis ~key:v ~data:j
          | _ ->
              if
                (not (Set.is_empty (Term.tvs_of a)))
                && binder_free tbl a
                && not (List.exists !term_basis ~f:(fun (u, _) -> same_term u a))
              then term_basis := !term_basis @ [ (a, j) ]);
      let formal_term j =
        let x, s = List.nth_exn formals j in
        Term.mk_var x s
      in
      List.filter_mapi args ~f:(fun k a ->
          let rec go a =
            match
              List.find !term_basis ~f:(fun (u, j) -> j <> k && same_term u a)
            with
            | Some (_, j) -> Some (formal_term j)
            | None -> (
                match a with
                | Term.Var (v, _, _) -> (
                    match Hashtbl.Poly.find var_basis v with
                    | Some j when j <> k -> Some (formal_term j)
                    | _ -> None)
                | Term.FunApp (sym, ts, info) ->
                    Option.map (Option.all (List.map ts ~f:go)) ~f:(fun ts ->
                        Term.mk_fsym_app ~info sym ts)
                | Term.LetTerm _ -> None)
          in
          if open_ k && binder_free tbl a then
            Option.map (go a) ~f:(fun t -> (k, t))
          else None)

    (* [covered phi]: [phi] is built only from predicate-variable
       applications whose arguments mention no predicate, other atoms that
       mention none, connectives and ordinary quantifiers -- the shapes the
       collection and the rewriting below see whole.  An application inside an
       argument term or an atom, a fixpoint predicate inside a formula, a
       [let] or a random binder would be an application the arity change
       misses, so the pass declines on it, as the irrelevant-argument removal
       does.  Shared nodes are answered once. *)
    let covered phi =
      let seen = PhysMemo.create () in
      let rec go phi =
        PhysMemo.memo seen phi () () (fun () ->
            match phi with
            | Formula.Atom (Atom.App (Predicate.Var _, args, _), _) ->
                List.for_all args ~f:(fun a -> Set.is_empty (Term.pvs_of a))
            | Formula.Atom (Atom.App (Predicate.Fixpoint _, _, _), _) -> false
            | Formula.Atom (atm, _) -> Set.is_empty (Atom.pvs_of atm)
            | Formula.UnaryOp (_, f, _) -> go f
            | Formula.BinaryOp (_, f1, f2, _) -> go f1 && go f2
            | Formula.Bind ((Formula.Forall | Formula.Exists), _, f, _) -> go f
            | _ -> false)
      in
      go phi

    let once ?record muclp =
      let preds = muclp.Problem.preds in
      if
        not
          (covered muclp.Problem.query
          && List.for_all preds ~f:(fun (p : Pred.t) ->
                 (not
                    (List.contains_dup p.args ~compare:(fun (x, _) (y, _) ->
                         Ident.tvar_compare x y)))
                 && covered p.body))
      then muclp
      else
      let formals_of = Hashtbl.Poly.create () in
      List.iter preds ~f:(fun (p : Pred.t) ->
          Hashtbl.Poly.set formals_of ~key:p.name ~data:p.args);
      let tbl = PhysMemo.create () in
      (* the candidates of each predicate, drawn first from its applications
         outside its own body in order (the query's first), then, for the
         positions left open, by the second draw below: a position takes the first
         term offered for it whose formals are no chosen position's and which
         mentions no chosen position's formal, so the chosen terms of one
         predicate never mention each other's positions *)
      let cands : (Ident.pvar, (int * Term.t) list) Hashtbl.Poly.t =
        Hashtbl.Poly.create ()
      in
      (* [draw ~self ~offers caller phi]: add to [cands] what [offers] gives at
         each application in [phi] -- of a predicate other than [caller]'s,
         or with [self] of [caller]'s own only *)
      let draw ~self ~offers caller phi =
        List.iter (List.rev (calls_of phi)) ~f:(fun (callee, args) ->
            match Hashtbl.Poly.find formals_of callee with
            | Some formals
              when List.length formals = List.length args
                   && Bool.equal self
                        (Option.exists caller ~f:(Ident.pvar_equal callee)) ->
                let chosen =
                  Option.value ~default:[] (Hashtbl.Poly.find cands callee)
                in
                let chosen =
                  List.fold (offers callee formals args) ~init:chosen
                    ~f:(fun chosen (k, t) ->
                      let xk = fst (List.nth_exn formals k) in
                      let chosen_x =
                        List.map chosen ~f:(fun (j, _) ->
                            fst (List.nth_exn formals j))
                      in
                      if
                        List.exists chosen ~f:(fun (j, t') ->
                            j = k || Set.mem (Term.tvs_of t') xk)
                        || List.exists chosen_x
                             ~f:(Set.mem (Term.tvs_of t))
                      then chosen
                      else chosen @ [ (k, t) ])
                in
                Hashtbl.Poly.set cands ~key:callee ~data:chosen
            | _ -> ())
      in
      let offers1 _ formals args = candidates_of_site tbl formals args in
      draw ~self:false ~offers:offers1 None muclp.Problem.query;
      List.iter preds ~f:(fun (p : Pred.t) ->
          draw ~self:false ~offers:offers1 (Some p.name) p.body);
      let cands_of p =
        Option.value ~default:[] (Hashtbl.Poly.find cands p)
      in
      let any () = not (Hashtbl.Poly.for_all cands ~f:List.is_empty) in
      (* [x_k := t] for each surviving candidate of [p] *)
      let subst_of (p : Pred.t) =
        List.fold (cands_of p.name) ~init:Map.Poly.empty
          ~f:(fun m (k, t) ->
            Map.Poly.set m ~key:(fst (List.nth_exn p.args k)) ~data:t)
      in
      let rewritten (p : Pred.t) =
        let sub = subst_of p in
        if Map.Poly.is_empty sub then p.body
        else with_shared_subst (fun () -> Formula.subst sub p.body)
      in
      (* drop each candidate failing at some application, until none does *)
      let rec settle () =
        let failing = Hash_set.Poly.create () in
        let check phi =
          List.iter (calls_of phi) ~f:(fun (callee, args) ->
              match (cands_of callee, Hashtbl.Poly.find formals_of callee) with
              | [], _ | _, None -> ()
              | cs, Some formals ->
                  if List.length formals <> List.length args then
                    List.iter cs ~f:(fun (k, _) ->
                        Hash_set.add failing (callee, k))
                  else
                    let sub =
                      Map.Poly.of_alist_exn
                      @@ List.map2_exn formals args ~f:(fun (x, _) a ->
                             (x, a))
                    in
                    List.iter cs ~f:(fun (k, t) ->
                        if
                          not
                            (same_value (List.nth_exn args k)
                               (Term.subst sub t))
                        then Hash_set.add failing (callee, k)))
        in
        check muclp.Problem.query;
        List.iter preds ~f:(fun p -> check (rewritten p));
        if not (Hash_set.is_empty failing) then (
          Hashtbl.Poly.filter_mapi_inplace cands ~f:(fun ~key ~data ->
              Some
                (List.filter data ~f:(fun (k, _) ->
                     not (Hash_set.mem failing (key, k)))));
          settle ())
      in
      if any () then settle ();
      (* the second draw, for the positions the first left without a
         surviving candidate: the term basis of [term_candidates_of_site],
         from each predicate's applications in its own body first (a
         recursive application shows how a position moves with the others,
         where an entry application often fixes them all to constants), then
         from the query and the other bodies as above; then [settle] again,
         which keeps the greatest closed subset of all the candidates *)
      let before = Hashtbl.Poly.map cands ~f:List.length in
      let offers2 callee formals args =
        let taken = cands_of callee in
        term_candidates_of_site tbl formals args ~open_:(fun k ->
            not (List.exists taken ~f:(fun (j, _) -> j = k)))
      in
      List.iter preds ~f:(fun (p : Pred.t) ->
          draw ~self:true ~offers:offers2 (Some p.name) p.body);
      draw ~self:false ~offers:offers2 None muclp.Problem.query;
      List.iter preds ~f:(fun (p : Pred.t) ->
          draw ~self:false ~offers:offers2 (Some p.name) p.body);
      if
        Hashtbl.Poly.existsi cands ~f:(fun ~key ~data ->
            List.length data
            <> Option.value ~default:0 (Hashtbl.Poly.find before key))
      then settle ();
      if not (any ()) then muclp
      else
        let dropped p k =
          List.exists (cands_of p) ~f:(fun (k', _) -> k = k')
        in
        let drop_args =
          map_atom_shared ~f:(function
            | Atom.App (Predicate.Var (pvar, sorts), args, info)
              when not (List.is_empty (cands_of pvar)) ->
                let args, sorts =
                  List.filteri (List.zip_exn args sorts) ~f:(fun k _ ->
                      not (dropped pvar k))
                  |> List.unzip
                in
                Formula.mk_atom @@ Atom.mk_pvar_app pvar sorts args ~info
            | atm -> Formula.mk_atom atm)
        in
        let preds =
          List.map preds ~f:(fun (p : Pred.t) ->
              let sub = subst_of p in
              List.iter (cands_of p.name) ~f:(fun (k, t) ->
                  Common.PhaseTime.event "muclp-determined-args/erased";
                  Option.iter record ~f:(fun r ->
                      r := (p.name, fst (List.nth_exn p.args k), t) :: !r));
              let kept k = not (dropped p.name k) in
              {
                p with
                args = List.filteri p.args ~f:(fun k _ -> kept k);
                arg_original_names =
                  (if
                     List.length p.arg_original_names = List.length p.args
                   then List.filteri p.arg_original_names ~f:(fun k _ -> kept k)
                   else p.arg_original_names);
                body = drop_args (rewritten p);
                (* a declared candidate atom over a removed parameter is the
                   same fact over the kept ones at every reached tuple *)
                candidates =
                  (if Map.Poly.is_empty sub then p.candidates
                   else List.map p.candidates ~f:(Formula.subst sub));
              })
        in
        Problem.make preds (drop_args muclp.Problem.query)

    (* rounds until one removes nothing: a round draws its candidates from
       the bodies as they are, so a position whose generating application
       passes a parameter the same round removes from the caller is drawn in
       the next one.  Each further round removes at least one position, so
       there are at most as many rounds as positions. *)
    let rec optimize ?record muclp =
      let res = once ?record muclp in
      if phys_equal res muclp then res else optimize ?record res
  end

  (* Removal of irrelevant argument positions.

     A set [irr] of argument positions [(P, k)] is irrelevant when, for each of them, the
     formal parameter [x_k] of [P] occurs free in [P]'s body only inside argument terms at
     positions that are themselves in [irr].  The greatest such set is the complement of the
     positions reachable, along "the formal occurs in an argument at that position", from
     those whose formal occurs free anywhere else (a constraint, a call of an undefined
     predicate); [irrelevant] computes it with one traversal and a worklist.

     Exactness, for least and greatest fixpoints alike and for any nesting: call an
     interpretation of the predicates invariant when each [P] gives the same truth value to
     two argument tuples that differ only at positions in [irr].  The invariant
     interpretations contain the least and the greatest interpretation and are closed under
     arbitrary pointwise meets and joins, so they form a complete sublattice; and the body
     operator maps invariant interpretations to invariant ones, because under an invariant
     interpretation a body's value does not depend on a formal that occurs only at
     irrelevant positions.  Hence every fixpoint approximant, and every nested fixpoint of
     the hierarchical solution, is invariant: an invariant [P] is determined by its value
     at the kept positions (every sort is nonempty), and the system that drops the
     positions, with each call's arguments at them removed, has exactly those restrictions
     as its solution.  A quantifier whose variables no longer occur after the removal is
     then vacuous over a nonempty sort and is dropped.

     The pass removes what quantifier erasure would otherwise reach by making a fresh
     predicate: a loop's self-call quantified over havocked variables that nothing reads
     becomes an unquantified call of a smaller predicate, so no copy of the recursion is
     made beside the original.

     It declines (returns the problem unchanged) on any formula it does not cover
     syntactically: a [let], a [let rec], a fixpoint predicate inside a formula, a random
     binder, or a predicate application inside an argument term.  It must run before any
     consumer that relies on the original arities, which is what [elim_pvar_args] guards. *)
  module EraseIrrelevantArgs : sig
    val optimize : Problem.t -> Problem.t
  end = struct
    exception Unsupported

    let dropped irr pvar =
      match Map.Poly.find irr pvar with Some s -> s | None -> Set.Poly.empty

    (* [rewrite tbl irr fml]: [tbl] remembers each node's result by physical
       identity ([PhysMemo]; [irr] is fixed for a table), so a subformula
       shared on many paths is rewritten once and its result stays shared;
       the result of a node is a function of the node and [irr] *)
    let rec rewrite tbl irr fml =
      match fml with
      | Formula.Atom _ | Formula.UnaryOp _ | Formula.BinaryOp _ | Formula.Bind _ ->
          PhysMemo.memo tbl fml irr () (fun () -> rewrite_node tbl irr fml)
      | _ -> rewrite_node tbl irr fml

    and rewrite_node tbl irr fml =
      let rewrite = rewrite tbl in
      match fml with
      | Formula.Atom (Atom.App (Predicate.Var (pvar, sorts), args, info), _) ->
          let drop = dropped irr pvar in
          if Set.is_empty drop then fml
          else
            let kept =
              List.filteri (List.zip_exn sorts args) ~f:(fun i _ ->
                  not (Set.mem drop i))
            in
            let sorts, args = List.unzip kept in
            Formula.mk_atom (Atom.mk_pvar_app ~info pvar sorts args)
      | Formula.Atom _ -> fml
      (* a node whose parts come back unchanged is returned itself, so the
         rewritten problem shares what the rewrite does not touch *)
      | Formula.UnaryOp (op, f, info) ->
          let f' = rewrite irr f in
          if phys_equal f' f then fml else Formula.mk_unop ~info op f'
      | Formula.BinaryOp (op, f1, f2, info) ->
          let f1' = rewrite irr f1 and f2' = rewrite irr f2 in
          if phys_equal f1' f1 && phys_equal f2' f2 then fml
          else Formula.mk_binop ~info op f1' f2'
      | Formula.Bind (((Formula.Forall | Formula.Exists) as b), bounds, f, info)
        ->
          let f' = rewrite irr f in
          let fvs = Formula.tvs_of f' in
          let bounds' = List.filter bounds ~f:(fun (x, _) -> Set.mem fvs x) in
          if phys_equal f' f && (not (List.is_empty bounds))
             && List.length bounds' = List.length bounds then fml
          else Formula.mk_bind_if_bounded ~info b bounds' f'
      | _ -> raise Unsupported

    (* the greatest set of irrelevant positions, as a map from a predicate to its
       irrelevant indices (0-based), every predicate of [muclp] a key.

       Computed as the complement of the least set [R] of relevant positions, a
       reachability question answered by one traversal and a worklist.  [(P, i)] is in
       [R] when the formal [x_i] of [P] occurs free in [P]'s body (1) outside every
       argument term of a call, or in an argument term of a call to a predicate that is not
       defined in [muclp], or at a position beyond its arity (the seeds), or (2) in the
       argument term at position [j] of a call to a defined [Q] with [(Q, j)] in [R] (an
       edge from [(Q, j)] to [(P, i)]).  The least such [R] is the set of positions
       reachable from the seeds along the edges, and its complement is the greatest [irr]
       closed under the defining condition, the fixed point that iterating over all
       predicates until nothing changes reaches from the full set (a monotone operator
       on a finite lattice has one greatest fixed point).  Each body is traversed once and
       each edge followed at most once, so the cost is linear in the problem's size; the
       iteration over all predicates cost a traversal of every body per round, and the
       number of rounds grows with the length of the longest chain of calls passing a
       variable on.

       Raises [Unsupported] on the shapes the pass declines (see above), in any body or
       in the query, whatever the set computed, as the iteration did.  The query's calls
       make no position relevant: the query is not a predicate body, and its arguments at
       dropped positions are simply removed. *)
    let irrelevant muclp =
      let preds = muclp.Problem.preds in
      let arity =
        Map.Poly.of_alist_exn
        @@ List.map preds ~f:(fun p -> (p.Pred.name, List.length p.args))
      in
      let relevant_pos : (Ident.pvar * int) Hash_set.t =
        Hash_set.Poly.create ()
      in
      let edges : (Ident.pvar * int, (Ident.pvar * int) list) Hashtbl.t =
        Hashtbl.Poly.create ()
      in
      let work = Queue.create () in
      let mark pos =
        if not (Hash_set.mem relevant_pos pos) then (
          Hash_set.add relevant_pos pos;
          Queue.enqueue work pos)
      in
      (* [on_hard v] for each free variable [v] in a seed occurrence, [on_call q j v] for
         each free variable [v] of the argument at in-range position [j] of a call to a
         defined [q]; [bound] holds the variables bound on the path from the root *)
      (* a node met again under the same bound set (by identity) is not
         scanned again: its callbacks only mark positions and add edges, and
         doing so twice changes neither the marks nor the reachable set *)
      (* [Term.tvs_of] and [Atom.tvs_of], with each term node's set computed
         once by physical identity: a term is a function of its node, and the
         operands of an ordinary function symbol bind nothing, so its set is
         the union of theirs ([Term.tvs_of] on the other nodes, which bind or
         read the defined function variables).  [Term.tvs_of] walks a term as a
         tree, and the arguments the inlining placed at every occurrence of a
         parameter are shared. *)
      let tvs_tbl = PhysMemo.create () in
      let rec term_tvs t =
        match t with
        | Term.Var (x, _, _) -> Set.Poly.singleton x
        | Term.FunApp ((T_bool.Formula _ | T_array.ALambda _ | FVar _), _, _)
        | Term.LetTerm _ ->
            Term.tvs_of t
        | Term.FunApp (_, args, _) ->
            PhysMemo.memo tvs_tbl t () () (fun () ->
                Set.Poly.union_list (List.map args ~f:term_tvs))
      in
      let atom_tvs = function
        | Atom.App (pred, args, _) ->
            Set.Poly.union_list (Predicate.tvs_of pred :: List.map args ~f:term_tvs)
        | atm -> Atom.tvs_of atm
      in
      let scan ~on_hard ~on_call bound fml =
        let seen = PhysMemo.create () in
        let rec scan ~on_hard ~on_call bound fml =
          match PhysMemo.find seen fml bound () with
          | Some () -> ()
          | None ->
              scan_node ~on_hard ~on_call bound fml;
              PhysMemo.store seen fml bound () ()
        and scan_node ~on_hard ~on_call bound fml =
        match fml with
        | Formula.Atom (Atom.App (Predicate.Var (pvar, _), args, _), _) ->
            let n = Map.Poly.find arity pvar in
            List.iteri args ~f:(fun j arg ->
                if not (Set.is_empty (Term.pvs_of arg)) then raise Unsupported;
                Set.iter (term_tvs arg) ~f:(fun v ->
                    if not (Set.mem bound v) then
                      match n with
                      | Some n when j < n -> on_call pvar j v
                      | _ -> on_hard v))
        | Formula.Atom (Atom.App (Predicate.Fixpoint _, _, _), _) ->
            raise Unsupported
        | Formula.Atom (atm, _) ->
            if not (Set.is_empty (Atom.pvs_of atm)) then raise Unsupported;
            Set.iter (atom_tvs atm) ~f:(fun v ->
                if not (Set.mem bound v) then on_hard v)
        | Formula.UnaryOp (_, f, _) -> scan ~on_hard ~on_call bound f
        | Formula.BinaryOp (_, f1, f2, _) ->
            scan ~on_hard ~on_call bound f1;
            scan ~on_hard ~on_call bound f2
        | Formula.Bind ((Formula.Forall | Formula.Exists), bounds, f, _) ->
            scan ~on_hard ~on_call
              (Set.union bound (Set.Poly.of_list (List.map ~f:fst bounds)))
              f
        | _ -> raise Unsupported
        in
        scan ~on_hard ~on_call bound fml
      in
      scan
        ~on_hard:(fun _ -> ())
        ~on_call:(fun _ _ _ -> ())
        Set.Poly.empty muclp.Problem.query;
      List.iter preds ~f:(fun p ->
          (* the formal positions of each parameter name (a name given twice names
             both positions, as the iteration's test by name did) *)
          let formals =
            List.foldi p.Pred.args ~init:Map.Poly.empty ~f:(fun i acc (x, _) ->
                Map.Poly.add_multi acc ~key:x ~data:i)
          in
          let positions v =
            match Map.Poly.find formals v with Some is -> is | None -> []
          in
          scan
            ~on_hard:(fun v ->
              List.iter (positions v) ~f:(fun i -> mark (p.name, i)))
            ~on_call:(fun q j v ->
              List.iter (positions v) ~f:(fun i ->
                  Hashtbl.add_multi edges ~key:(q, j) ~data:(p.name, i)))
            Set.Poly.empty p.body);
      while not (Queue.is_empty work) do
        let pos = Queue.dequeue_exn work in
        List.iter (Hashtbl.find_multi edges pos) ~f:mark
      done;
      Map.Poly.of_alist_exn
      @@ List.map preds ~f:(fun p ->
          ( p.Pred.name,
            Set.Poly.of_list
            @@ List.filter
                 (List.init (List.length p.args) ~f:Fn.id)
                 ~f:(fun i -> not (Hash_set.mem relevant_pos (p.name, i))) ))

    (* The value a dropped position receives at every application, when there
       is one.  [Unreached]: no application gives the position a value (yet);
       [Const t]: every application gives the closed term [t]; [Varying]:
       anything else. *)
    type received = Unreached | Const of Term.t | Varying

    (* two closed terms are one value when they are equal as values of OCaml;
       a term polymorphic equality cannot compare (it raises) counts as
       different, which only loses a substitution *)
    let same_term t1 t2 =
      try Stdlib.( = ) t1 t2
      with exn_ when not (Common.Timer.is_async exn_) -> false

    let join v1 v2 =
      match (v1, v2) with
      | Unreached, v | v, Unreached -> v
      | Const t1, Const t2 when same_term t1 t2 -> v1
      | _ -> Varying

    (* [received_constants irr muclp]: for each dropped position [(P, i)] (as
       [irr] gives them) whose argument at every application of [P] in the
       query and in the bodies is one closed term [c] -- written there as [c]
       itself, or as the formal of a dropped position of the caller that
       itself receives [c] -- the term [c], keyed by [(P, i)].  It is the
       least solution of "a position receives the join of what its
       applications pass", over the lattice [Unreached < Const c < Varying]
       (a monotone system of finite height, solved by iterating to its
       fixed point), so a position on a cycle of pass-throughs fed by one
       constant receives that constant.  An argument with a free variable
       bound on the path, or a formal of a kept position, is [Varying].
       Guarantee: if [(P, i) |-> c] is returned, then in every unfolding of
       the problem from its query every application of [P] has [c] at
       position [i] (induction on the depth of the unfolding).  Assumes the
       shapes [irrelevant] accepts (it raised [Unsupported] otherwise). *)
    let received_constants irr muclp =
      (* each edge: (target position, `Closed c | `From position | `Other) *)
      let edges = ref [] in
      let add tgt src = edges := (tgt, src) :: !edges in
      let scan_body formals fml =
        let seen = PhysMemo.create () in
        let rec scan bound fml =
          match PhysMemo.find seen fml bound () with
          | Some () -> ()
          | None ->
              scan_node bound fml;
              PhysMemo.store seen fml bound () ()
        and scan_node bound fml =
          match fml with
          | Formula.Atom (Atom.App (Predicate.Var (pvar, _), args, _), _) ->
              let drop = dropped irr pvar in
              if not (Set.is_empty drop) then
                List.iteri args ~f:(fun i arg ->
                    if Set.mem drop i then
                      let tgt = (pvar, i) in
                      match arg with
                      | Term.Var (y, _, _) when not (Set.mem bound y) -> (
                          match Map.Poly.find formals y with
                          | Some srcs ->
                              List.iter srcs ~f:(fun src -> add tgt (`From src))
                          | None -> add tgt `Other)
                      | _ ->
                          if
                            Set.is_empty (Term.tvs_of arg)
                            && Set.is_empty (Term.pvs_of arg)
                          then add tgt (`Closed arg)
                          else add tgt `Other)
          | Formula.Atom _ -> ()
          | Formula.UnaryOp (_, f, _) -> scan bound f
          | Formula.BinaryOp (_, f1, f2, _) ->
              scan bound f1;
              scan bound f2
          | Formula.Bind (_, bounds, f, _) ->
              scan (Set.union bound (Set.Poly.of_list (List.map ~f:fst bounds))) f
          | _ -> ()
        in
        scan Set.Poly.empty fml
      in
      scan_body Map.Poly.empty muclp.Problem.query;
      List.iter muclp.Problem.preds ~f:(fun p ->
          (* a formal maps to the dropped positions it is the parameter of; a
             formal of a kept position is not in the map, so passing it on is
             [`Other] *)
          let drop = dropped irr p.Pred.name in
          let kept_names =
            Set.Poly.of_list
            @@ List.filter_mapi p.Pred.args ~f:(fun i (x, _) ->
                   if Set.mem drop i then None else Some x)
          in
          let formals =
            List.foldi p.Pred.args ~init:Map.Poly.empty ~f:(fun i acc (x, _) ->
                if Set.mem drop i && not (Set.mem kept_names x) then
                  Map.Poly.add_multi acc ~key:x ~data:(p.Pred.name, i)
                else acc)
          in
          scan_body formals p.Pred.body);
      let value = Hashtbl.Poly.create () in
      let get pos = Option.value (Hashtbl.find value pos) ~default:Unreached in
      let changed = ref true in
      while !changed do
        changed := false;
        List.iter !edges ~f:(fun (tgt, src) ->
            let v =
              match src with
              | `Closed c -> Const c
              | `From pos -> get pos
              | `Other -> Varying
            in
            let old = get tgt in
            let nv = join old v in
            let moved =
              match (old, nv) with
              | Unreached, Unreached | Varying, Varying -> false
              | Const _, Const _ -> false
              | _ -> true
            in
            if moved then (
              Hashtbl.set value ~key:tgt ~data:nv;
              changed := true))
      done;
      Hashtbl.filter_map value ~f:(function Const c -> Some c | _ -> None)

    (* [carry_candidates irr muclp p]: [p]'s declared candidate atoms
       ([Pred.t]'s [candidates], over [p]'s parameter names) for [p] without
       its dropped positions.  An atom that mentions a dropped formal [x_i]
       receiving the constant [c] at every application
       ([received_constants]) becomes [phi[c/x_i]]; one that mentions a
       dropped formal receiving no single constant is returned unchanged, so
       that the reader of the candidates finds it over a parameter that is no
       longer there and reports it as not carried, as before.  Exact for the
       candidates' purpose: every application of [p] reached from the query
       has [c] at [i], so [phi] holds of every reached argument tuple exactly
       when [phi[c/x_i]] holds of its restriction to the kept positions; and
       the candidates are hints that every consumer checks, so no answer
       depends on them.  [c] is closed, so the substitution captures
       nothing.  Costs nothing when no atom mentions a dropped formal (the
       constants are computed lazily, once for the problem). *)
    let carry_candidates irr consts (p : Pred.t) =
      let drop = dropped irr p.name in
      if Set.is_empty drop || List.is_empty p.candidates then p.candidates
      else
        let dropped_formals =
          Set.Poly.of_list
          @@ List.filter_mapi p.args ~f:(fun i (x, _) ->
                 if Set.mem drop i then Some x else None)
        in
        let mentions phi =
          not (Set.are_disjoint dropped_formals (Formula.tvs_of phi))
        in
        if not (List.exists p.candidates ~f:mentions) then p.candidates
        else
          let consts = Lazy.force consts in
          let sub =
            List.foldi p.args ~init:Map.Poly.empty ~f:(fun i acc (x, _) ->
                if Set.mem drop i then
                  match Hashtbl.find consts (p.name, i) with
                  | Some c -> Map.Poly.set acc ~key:x ~data:c
                  | None -> acc
                else acc)
          in
          List.map p.candidates ~f:(fun phi ->
              if not (mentions phi) then phi
              else
                let phi' = Formula.subst sub phi in
                (* the phase account's act counters: a candidate atom over a
                   dropped position carried by its constant, or left over a
                   parameter that is gone; nothing reads them to decide *)
                if Set.are_disjoint dropped_formals (Formula.tvs_of phi') then
                  Common.PhaseTime.event "cand-carry/muclp-irrelevant-carried"
                else Common.PhaseTime.event "cand-carry/muclp-irrelevant-lost";
                phi')

    let optimize muclp =
      try
        let irr = irrelevant muclp in
        if Map.Poly.for_all irr ~f:Set.is_empty then muclp
        else
          let tbl = PhysMemo.create () in
          let consts = lazy (received_constants irr muclp) in
          let preds =
            List.map muclp.Problem.preds ~f:(fun p ->
                let drop = dropped irr p.Pred.name in
                let keep i _ = not (Set.mem drop i) in
                {
                  p with
                  args = List.filteri p.args ~f:keep;
                  arg_original_names =
                    (if List.length p.arg_original_names = List.length p.args
                     then List.filteri p.arg_original_names ~f:keep
                     else p.arg_original_names);
                  body = rewrite tbl irr p.body;
                  candidates = carry_candidates irr consts p;
                })
          in
          Problem.make preds (rewrite tbl irr muclp.Problem.query)
      with Unsupported -> muclp
  end

  let print_log = false

  (* With COAR_OPTIMIZER_STEP_TRACE set, every step prints one line to stderr saying
     whether its output prints differently from its input, then the step's wall time
     and the problem's formula size ([Problem.ast_size_of]) and predicate count before
     and after it (the third field stays [same] or [changed]); set to [dump], a step
     that changes the problem also prints its input and its output; unset, [step] is
     the step. *)
  let step_trace = Option.is_some (Sys.getenv "COAR_OPTIMIZER_STEP_TRACE")

  let step_dump =
    Option.exists (Sys.getenv "COAR_OPTIMIZER_STEP_TRACE") ~f:(String.equal "dump")

  (* With COAR_OPTIMIZER_STEP_MEM set, every step also prints one line to
     stderr: its wall time and the live heap, after a full major collection,
     before and after it (an instrument: it changes no step's result, and it
     costs two full collections per step) *)
  let step_mem = Option.is_some (Sys.getenv "COAR_OPTIMIZER_STEP_MEM")

  (* With COAR_OPTIMIZER_STEP_CENSUS set as well, each such line is followed
     by the census of the step's result ([Common.DagCensus.count]: physically
     and structurally distinct blocks), so a step that turns shared parts into
     copies shows as phys > distinct (an instrument: prints only) *)
  let step_census = Option.is_some (Sys.getenv "COAR_OPTIMIZER_STEP_CENSUS")

  let live_mb () =
    Stdlib.Gc.full_major ();
    (Stdlib.Gc.stat ()).Stdlib.Gc.live_words * 8 / 1_000_000

  (* [clear_shared_tables ()]: empty the memo tables of the sharing scopes the
     caller may have opened around the optimizer (the simplifier's and the
     let passes'; MuVal's [optimizer_shared_simplify] opens both around the
     whole of [f]).  Called before and after every step, so a step's input,
     which a table holds as a key, dies when the step returns.  Exact: a memo
     table only stands in for a recomputation of the same value with the same
     fresh-name draws, so emptying one between two steps changes no step's
     result, only which results are one block in memory. *)
  let clear_shared_tables () =
    Evaluator.clear_shared_simplify_tables ();
    LogicOld.clear_let_pass_tables ()

  (* [step_cleared name g muclp]: [g muclp] between two [clear_shared_tables];
     with COAR_SHARE_CHECK set, [g] is also run first without the clearing,
     from the same fresh-name counters, and the two results are compared
     ([LogicOld.share_checked], one "[share-check] opt-clear-NAME" line) *)
  let step_cleared name g muclp =
    let res =
      LogicOld.share_checked ("opt-clear-" ^ name) ~show:Problem.str_of
        ~plain:(fun () -> g muclp)
        ~shared:(fun () ->
          clear_shared_tables ();
          g muclp)
    in
    clear_shared_tables ();
    res

  let step name g muclp =
    let g = step_cleared name g in
    let g =
      if step_mem then (fun muclp ->
        let before = live_mb () in
        let t0 = Common.Clock.now_s () in
        let res = g muclp in
        let secs = Common.Clock.now_s () -. t0 in
        Out_channel.eprintf "[optimizer-mem] %s %.3fs live_mb=%d->%d\n%!"
          name secs before (live_mb ());
        if step_census then (
          let phys, distinct = Common.DagCensus.count res in
          Out_channel.eprintf "[optimizer-census] %s phys=%d distinct=%d\n%!"
            name phys distinct);
        res)
      else g
    in
    if step_trace then (
      let t0 = Common.Clock.now_s () in
      let res = g muclp in
      let secs = Common.Clock.now_s () -. t0 in
      let before = Problem.str_of muclp and after = Problem.str_of res in
      let same = String.equal before after in
      Out_channel.eprintf "[optimizer-step] %s %s %.3fs nodes=%d->%d preds=%d->%d\n%!"
        name
        (if same then "same" else "changed")
        secs (Problem.ast_size_of muclp) (Problem.ast_size_of res)
        (List.length muclp.Problem.preds) (List.length res.Problem.preds);
      if step_dump && not same then
        Out_channel.eprintf "[optimizer-step] %s before:\n%s\n[optimizer-step] %s after:\n%s\n%!"
          name before name after;
      res)
    else g muclp

  let f ?(id = None) ?(elim_forall = true) ?(elim_exists = true)
      ?(elim_pvar_args = true) ?erased_constants muclp =
    (* the redundant quantifiers removed with one table for the query and
       every body ([Formula.elim_redundant_quantifiers_in]: the same values,
       each shared node rebuilt once); a fresh table per step, so nothing the
       step was asked about stays alive after it *)
    let simplify muclp =
      LogicOld.share_checked "opt-redundant-quantifiers" ~show:Problem.str_of
        ~plain:(fun () ->
          Problem.map_formula
            Formula.(elim_redundant_quantifiers >> elim_let (*ToDo*))
            muclp)
        ~shared:(fun () ->
          let tbl = PhysMemo.create () in
          Problem.map_formula
            Formula.(elim_redundant_quantifiers_in tbl >> elim_let (*ToDo*))
            muclp)
    in
    Debug.set_id id;
    if config.enable then
      muclp
      |> step "one-point"
           (if config.one_point_quantifiers then
              if config.one_point_split then (fun muclp ->
                let splits0 = Atomic.get OnePoint.split_count in
                let factors0 = Atomic.get OnePoint.factor_count in
                let groups0 = Atomic.get OnePoint.group_count in
                let nested0 = Atomic.get OnePoint.nested_count in
                let res =
                  OnePoint.problem_split
                    ~factor:config.one_point_split_factor
                    ~linear_real:config.one_point_linear_real
                    ~linear_real_atomic:config.one_point_linear_real_atomic
                    muclp
                in
                (* with the step trace on: the distributions (S2/S3),
                   factorings (S5) and regroupings (S6) this step made, the
                   distributions only the nested guard (S3') accepted, and
                   the predicates it added, so a census can tell where the
                   split acts (prints only) *)
                if step_trace then
                  Out_channel.eprintf
                    "[optimizer-step] one-point-split splits=%d factors=%d groups=%d nested=%d preds_added=%d\n%!"
                    (Atomic.get OnePoint.split_count - splits0)
                    (Atomic.get OnePoint.factor_count - factors0)
                    (Atomic.get OnePoint.group_count - groups0)
                    (Atomic.get OnePoint.nested_count - nested0)
                    (List.length res.Problem.preds
                    - List.length muclp.Problem.preds);
                res)
              else OnePoint.problem
            else Fn.id)
      |> step "simplify" simplify
      |> (fun muclp ->
      if print_log then
        Debug.print @@ lazy ("simplified: " ^ Problem.str_of muclp);
      muclp)
      |> step "inline"
           (InlineExtension.optimize
              ~cycle_passthrough:config.inline_cycle_passthrough
              ?growth_bound:config.passthrough_growth_bound
              ?passthrough_cap:config.passthrough_size_cap
              ~quantified:(fun m ->
                (* the predicates the quantifier erasure makes a quantified copy
                   of, in an erasure of the problem the next steps build without
                   this inlining, taking every same-component erasure: a
                   quantifier the
                   irrelevant-argument step or the erasure removes (a havoc
                   nothing reads, an assignment written as a quantified
                   equation) withholds nothing *)
                match config.quantifier_erasure with
                | Erase { keep_query_binder; same_scc_calls; made_bodies } ->
                    let m =
                      if config.elim_irrelevant_args && elim_pvar_args then
                        EraseIrrelevantArgs.optimize m
                      else m
                    in
                    (* every same-component erasure taken, so a quantifier the
                       configured rule would decline is still seen as a copy *)
                    ignore same_scc_calls;
                    (* the probe draws fresh predicate names; the counter is put
                       back so the problem built afterwards gets the names it
                       gets without the probe (the optimizer runs before any
                       solver domain starts, so nothing else draws meanwhile) *)
                    let names = Atomic.get Ident.pvar_count in
                    let _, report =
                      EraseQuantifiers.optimize_report ~keep_query_binder
                        ~same_scc_calls:Opt.Erase_same_scc ~made_bodies
                        ~elim_forall ~elim_exists m
                    in
                    Atomic.set Ident.pvar_count names;
                    let withheld =
                      Set.Poly.of_list
                        (List.concat_map report.made ~f:(fun r ->
                             [ r.EraseQuantifiers.source; r.origin ]))
                    in
                    Debug.print
                    @@ lazy
                         (sprintf "inline: withheld pass-through candidates: %s"
                            (String.concat ~sep:" "
                               (List.map ~f:Ident.name_of_pvar
                                  (Set.to_list withheld))));
                    withheld
                | No_erasure -> InlineExtension.quantified_occurrences m))
      |> (fun muclp ->
      if print_log then
        Debug.print @@ lazy ("\ninlined: " ^ Problem.str_of muclp);
      muclp)
      |> step "irrelevant-args"
           (if config.elim_irrelevant_args && elim_pvar_args then
              EraseIrrelevantArgs.optimize
            else Fn.id)
      |> step "erase-quantifiers" (match config.quantifier_erasure with
         | Erase { keep_query_binder; same_scc_calls; made_bodies } ->
             (* the erasure's output maximally shared ([Common.DagShare.share]:
                an equal value): the erasure rebuilds every body it reads as a
                tree (on an SV-COMP pthread input, 49 million blocks of which
                about 26 thousand are distinct, from a shared input of 30
                thousand), and the steps after it keep the sharing they are
                given (their memos are keyed by node identity), so they work
                on the graph rather than on its tree.  COAR_INLINE_SHARE=off
                turns it off with the inlining's sharing (measurement only). *)
             EraseQuantifiers.optimize ~keep_query_binder ~same_scc_calls
               ~made_bodies ~elim_forall ~elim_exists
             >> (if InlineExtension.share_inline then Common.DagShare.share
                 else Fn.id)
         | No_erasure -> Fn.id)
      |> (fun muclp ->
      if print_log then
        Debug.print @@ lazy ("\nquantifiers eliminated: " ^ Problem.str_of muclp);
      muclp)
      |> step "unreached" EraseUnreachedPredicates.optimize
      |> step "const-args"
           (if elim_pvar_args then EraseConstVariables.optimize ?record:erased_constants
            else Fn.id)
      |> step "determined-args"
           (if elim_pvar_args && config.erase_determined_args then
              EraseDeterminedArgs.optimize ?record:erased_constants
            else Fn.id)
      |> step "top-bot" (CheckAndReplaceToTopOrBot.optimize ~id)
      |> step "simplify-final" Problem.simplify
      |> step "inline-final"
           (InlineExtension.optimize
              ~cycle_passthrough:config.inline_cycle_passthrough
              ?growth_bound:config.passthrough_growth_bound
              ?passthrough_cap:config.passthrough_size_cap)
    else muclp |> simplify
end

let make (config : Config.t) =
  (module Make (struct
    let config = config
  end) : OptimizerType)
