open Core
open Common.Ext
open Ast
open Ast.LogicOld

(* Assumptions on functional unknowns, refuted by the examples.

   The shape it is for.  A problem with several functional unknowns [f(x, r)]
   (single-valued and total in their last argument [r]) whose joint search
   does not converge, while the search for the other unknowns converges at
   once when every functional unknown is fixed to the right function.  A
   wrong choice for one functional unknown is not refuted by finitely many
   examples while another functional unknown stays open: a refutation has to
   hold for every function the open one may still be, and when that one
   picks a bound (say a lag bound [b] over an unbounded range) no finite set
   of ground examples covers them all.  With every functional unknown fixed,
   a wrong tuple is typically refuted in a few CEGIS rounds.

   The step.  An assumption [A] is a tuple of closed definitions, one per
   functional unknown.  Under [A], each assumed unknown's template is its
   definition (no parameters), and the labeler forces the label of every
   ground atom of an assumed unknown to the definition's value there, as an
   oracle labelling does.  Every example is an instance of the problem's
   clauses, so an unsatisfiable example set under [A] proves that no solution
   of the problem extends [A]: the solve answers [unsat], which refutes [A]
   only (never the problem).  A [sat] under [A] is validated against the
   problem's clauses as any candidate is, so it is a solution of the problem.
   Neither answer is a heuristic; the heuristic is only which assumptions are
   tried and for how long.

   State.  [assumed_here ()] holds the names of the assumed unknowns for the solve
   that runs under the assumption; the assumption's definitions are passed
   to that solve as its oracle.  The state is inherited by a child solver
   domain and isolated from concurrent overrides, then reset on every exit.

   Candidates ([candidates]).  For a functional unknown whose parameters are
   all integers, with [n] input parameters, the definitions tried are the
   constants [r = v] and the two-case functions [r = ite(g, v1, v2)],
   [v1 <> v2], with [g] a comparison [xi < xj], [xi <= xj] or [xi = xj]
   between two input parameters, and [v], [v1], [v2] from the values [0], [1].
   The order is: every unknown constant; then one unknown two-case and the
   others constant, the unknowns with fewer input parameters first (a
   smaller hypothesis space first), and for each the others' constants
   (all [0] first) outermost, then the guards, then the values.  A functional unknown of another shape
   makes the problem ineligible. *)

let assumed : string list ref = ref [] (* global-ok: direct-caller fallback; solver operations use inherited domain-local state *)
let assumed_key = Domain.DLS.new_key ~split_from_parent:Fn.id (fun () -> None)
let assumed_here () =
  Option.value (Domain.DLS.get assumed_key) ~default:!assumed

let active () = not (List.is_empty (assumed_here ()))
let mem name = List.mem (assumed_here ()) name ~equal:String.equal

(* [with_assumed names f]: [f ()] with [names] assumed, reset on every exit *)
let with_assumed names f =
  let saved = Domain.DLS.get assumed_key in
  Domain.DLS.set assumed_key (Some names);
  Exn.protect ~f ~finally:(fun () -> Domain.DLS.set assumed_key saved)

type unknown = {
  pvar : Ident.pvar;
  params : sort_env_list;  (** the inputs, then the result *)
}

(* [functional_unknowns pcsp]: every functional unknown of [pcsp] with
   integer parameters only and at least one input, ordered by input count and
   then by name; [None] when [pcsp] has no functional unknown or one of
   another shape *)
let functional_unknowns pcsp =
  let senv = PCSP.Problem.senv_of pcsp in
  let kind_map = PCSP.Problem.kind_map_of pcsp in
  let fns =
    Map.Poly.to_alist senv
    |> List.filter ~f:(fun (tvar, _) ->
        match Map.Poly.find kind_map tvar with
        | Some k -> Kind.is_fn k
        | None -> false)
  in
  if List.is_empty fns then None
  else
    let read (tvar, sort) =
      let sorts =
        List.map (Logic.Sort.args_of sort) ~f:Logic.ExtTerm.to_old_sort
      in
      if
        List.length sorts >= 2
        && List.for_all sorts ~f:(Stdlib.( = ) T_int.SInt)
      then
        Some
          {
            pvar = Ident.tvar_to_pvar tvar;
            params =
              List.mapi sorts ~f:(fun i s ->
                  (Ident.Tvar (sprintf "x%d" i), s));
          }
      else None
    in
    match Option.all (List.map fns ~f:read) with
    | None -> None
    | Some us ->
        Some
          (List.sort us ~compare:(fun a b ->
               match
                 Int.compare (List.length a.params) (List.length b.params)
               with
               | 0 ->
                   String.compare (Ident.name_of_pvar a.pvar)
                     (Ident.name_of_pvar b.pvar)
               | c -> c))

let values = [ Z.zero; Z.one ]

let inputs_and_result u =
  let inputs, result = List.split_n u.params (List.length u.params - 1) in
  (inputs, List.hd_exn result)

let var (v, s) = Term.mk_var v s

(* the definition [r = v] *)
let const_def u v =
  let _, r = inputs_and_result u in
  (u.pvar, (u.params, Formula.eq (var r) (T_int.mk_int v)))

(* the comparisons between two input parameters: every [xi < xj], then every
   [xi <= xj], then every [xi = xj] with [i < j] *)
let guards u =
  let inputs, _ = inputs_and_result u in
  let ins = List.mapi inputs ~f:(fun i b -> (i, var b)) in
  let pairs ~sym =
    List.concat_map ins ~f:(fun (i, a) ->
        List.filter_map ins ~f:(fun (j, b) ->
            if i = j || (sym && i > j) then None else Some (a, b)))
  in
  List.map (pairs ~sym:false) ~f:(fun (a, b) -> Formula.lt a b)
  @ List.map (pairs ~sym:false) ~f:(fun (a, b) -> Formula.leq a b)
  @ List.map (pairs ~sym:true) ~f:(fun (a, b) -> Formula.eq a b)

(* the definition [r = ite(g, v1, v2)] *)
let ite_def u g v1 v2 =
  let _, r = inputs_and_result u in
  let r = var r in
  ( u.pvar,
    ( u.params,
      Formula.or_of
        [
          Formula.and_of [ g; Formula.eq r (T_int.mk_int v1) ];
          Formula.and_of [ Formula.negate g; Formula.eq r (T_int.mk_int v2) ];
        ] ) )

(* [const_tuples us]: every tuple of constant definitions [r = v] of [us], one
   per unknown in the order of [us], the first unknown's value outermost and
   [0] before [1] at every position; built on demand (there are [2^|us|]). *)
let rec const_tuples = function
  | [] -> Sequence.singleton []
  | u :: us ->
      Sequence.concat_map (Sequence.of_list values) ~f:(fun v ->
          Sequence.map (const_tuples us) ~f:(fun rest -> const_def u v :: rest))

(* [candidate_tuples ~max us]: the definition tuples [candidates] tries for
   the functional unknowns [us], in order (the header): every constant tuple,
   then every tuple with one two-case definition.
   Post: exactly the first [max] elements (all when there are fewer) of
   [candidate_tuples_def us], in its order, each tuple's definitions in the
   same order.  Only those are built: the full list has
   [2^k + k * 2^(k-1) * |guards| * 2] tuples for [k] unknowns, which with
   sixteen unknowns of fourteen to eighteen integer inputs took more than
   6 GB before the first [max] were taken. *)
let candidate_tuples ~max us =
  let level0 = const_tuples us in
  let level1 =
    Sequence.concat_map (Sequence.of_list us) ~f:(fun u ->
        let others = List.filter us ~f:(fun u' -> not (phys_equal u u')) in
        let gs = guards u in
        Sequence.concat_map (const_tuples others) ~f:(fun rest ->
            Sequence.of_list
              (List.concat_map gs ~f:(fun g ->
                   List.concat_map values ~f:(fun v1 ->
                       List.filter_map values ~f:(fun v2 ->
                           if Z.equal v1 v2 then None
                           else Some (ite_def u g v1 v2 :: rest)))))))
  in
  Sequence.to_list (Sequence.take (Sequence.append level0 level1) (Int.max 0 max))

(* [candidate_tuples_def us]: the reference definition of [candidate_tuples],
   every tuple built at once; kept for the property test that compares the
   two, never called by the solver. *)
let candidate_tuples_def us =
  let rec const_tuples = function
    | [] -> [ [] ]
    | u :: us ->
        List.concat_map values ~f:(fun v ->
            List.map (const_tuples us) ~f:(fun rest -> const_def u v :: rest))
  in
  let level0 = const_tuples us in
  let level1 =
    List.concat_map us ~f:(fun u ->
        let others = List.filter us ~f:(fun u' -> not (phys_equal u u')) in
        List.concat_map (const_tuples others) ~f:(fun rest ->
            List.concat_map (guards u) ~f:(fun g ->
                List.concat_map values ~f:(fun v1 ->
                    List.filter_map values ~f:(fun v2 ->
                        if Z.equal v1 v2 then None
                        else Some (ite_def u g v1 v2 :: rest))))))
  in
  level0 @ level1

(* [candidates pcsp]: the assumptions to try, in order, each the definitions
   of every functional unknown of [pcsp], at most [max] of them; [[]] when
   [pcsp] is not eligible (see the header).  Only the assumptions returned
   are built ([candidate_tuples]).
   Post: every element defines each functional unknown exactly once, by a
   closed formula over the unknown's parameters that is single-valued and
   total in the result. *)
let candidates ~max pcsp =
  match functional_unknowns pcsp with
  | None -> []
  | Some us ->
      candidate_tuples ~max us
      |> List.map ~f:(fun defs ->
          ( List.map us ~f:(fun u -> Ident.name_of_pvar u.pvar),
            (Map.Poly.empty, Set.Poly.of_list defs) ))

(* Ranked sign assumptions.

   The shape they are for.  A functional unknown [u(x, c)] whose result the
   clauses read only through its sign (continue upwards, downwards, or stop),
   and a well-foundedness unknown [w(y, y')] that ranks exactly the steps
   [u] chooses: every atom of [w] occurs in a clause head together with a
   premise [u(x, c)] whose inputs [x] are [w]'s current-state arguments [y].
   When [u] and [w] are both open, a choice that steers towards a target is
   not found by the joint search, and a ranking of the steps it takes is not
   found for a choice that is still open.

   The step.  The assumption fixes [u := c = sgn(L(x))] for a linear form
   [L] with coefficients in [-1, 0, 1] over [u]'s inputs, the other
   functional unknowns to constants, and [w] to the ranking that such a
   choice implies, [|L(y')| < |L(y)|] (well-founded: [|L|] is a natural
   number that strictly decreases).  Only the remaining unknowns are left to
   the solve.  An assumption is kept only when it discharges every clause
   with [w] in its head on its own: the clause with its premises of the
   unknowns the assumption does not fix dropped (true) and its head atoms of
   those unknowns dropped (false), and the assumption's definitions
   substituted, is valid.  This filter decides only which assumptions are
   tried, so it costs no answer that the step's soundness would allow.

   Order: by goal score (below), highest first; then by the number of nonzero
   coefficients, fewest first, then by the coefficients read from the first
   input with [1] before [-1] before [0]; for each, the other functional
   unknowns' constants as in [candidates]. *)

let sign_def ?(classes = (Z.one, Z.minus_one, Z.zero)) u coeffs =
  let vpos, vneg, vzero = classes in
  let inputs, r = inputs_and_result u in
  let lin =
    List.fold2_exn coeffs inputs ~init:(T_int.zero ()) ~f:(fun acc a b ->
        if a = 0 then acc
        else if a > 0 then T_int.mk_add acc (var b)
        else T_int.mk_sub acc (var b))
  in
  let r = var r in
  let zero = T_int.zero () in
  ( lin,
    ( u.pvar,
      ( u.params,
        Formula.or_of
          [
            Formula.and_of [ Formula.gt lin zero; Formula.eq r (T_int.mk_int vpos) ];
            Formula.and_of [ Formula.lt lin zero; Formula.eq r (T_int.mk_int vneg) ];
            Formula.and_of [ Formula.eq lin zero; Formula.eq r (T_int.mk_int vzero) ];
          ] ) ) )

(* the ranking [|L(y')| < |L(y)|] of a well-foundedness unknown with
   parameters [y @ y'], [L] given over [u]'s inputs *)
let rank_def u lin (w, wparams) =
  let inputs, _ = inputs_and_result u in
  let n = List.length inputs in
  let ys, ys' = List.split_n wparams n in
  let at ps =
    Term.subst (Map.Poly.of_alist_exn (List.map2_exn inputs ps ~f:(fun (x, _) p -> (x, var p)))) lin
  in
  let l = at ys and l' = at ys' in
  let zero = T_int.zero () in
  ( w,
    ( wparams,
      Formula.or_of
        [
          Formula.and_of
            [ Formula.gt l zero; Formula.lt (T_int.mk_neg l) l'; Formula.lt l' l ];
          Formula.and_of
            [ Formula.lt l zero; Formula.lt l l'; Formula.lt l' (T_int.mk_neg l) ];
        ] ) )

(* Which values a sign class stands for.  The clauses may read the choice's
   result not through its sign but through equalities with a few constants,
   one per branch it selects (a generated encoding numbers the branches [0],
   [1], [2], ...).  [result_values clauses u] are the integers [c] in
   [[-max_class_value, max_class_value]] such that some clause with a
   premise [u(.., r)] has an equality atom over [r] alone that holds at
   [r = c].  With fewer than two such values (a hand encoding that reads
   [c = 0] and the sign of [c]) the classes are the signs themselves,
   [(1, -1, 0)] for (positive, negative, zero), as before.  With two or
   more, every map of each class to one of those values but the constant
   ones (a constant choice is a plain candidate), then the signs: first,
   because the goal-directed order below has a budget of solver queries that
   the maps enumerated first spend (with the signs first, a TS-GNI choice's
   maps were all left unscored, so the right one sank below the cap on
   assumptions); two maps that
   differ by swapping the positive and the negative class are taken once,
   since a form [L] and its negation [-L] swap them and both forms are
   enumerated.  The map need not be injective: a loop that counts towards a
   target leaves it both at the target and past it (a run whose prophecy is
   wrong can be past it), so its choice is "continue while [L > 0], stop
   otherwise", and a class that selects no branch at all would make the
   choice partial where the clauses ask it to be total.  At most
   [max_class_values] read values (16 maps for three, 5 for two), beyond
   which only the signs are tried.  The definitions stay single-valued and
   total, so the soundness of the step is unchanged; only which assumptions
   are tried grows. *)
let max_class_value = 8
let max_class_values = 3

let result_values clauses u =
  let n = List.length u.params - 1 in
  Set.Poly.of_list
  @@ List.concat_map clauses ~f:(fun (_, _, ns, phi) ->
      let results =
        Set.to_list ns
        |> List.filter_map ~f:(fun a ->
            match a with
            | Atom.App (Predicate.Var (p, _), args, _)
              when Ident.pvar_equal p u.pvar && List.length args = n + 1 -> (
                match List.last_exn args with
                | Term.Var (r, _, _) -> Some r
                | _ -> None)
            | _ -> None)
      in
      if List.is_empty results then []
      else
        let pos, neg = Formula.atoms_of phi in
        Set.to_list (Set.union pos neg)
        |> List.concat_map ~f:(fun atm ->
            match (atm, Set.to_list (Atom.tvs_of atm)) with
            | Atom.App (Predicate.Psym T_bool.Eq, [ _; _ ], _), [ r ]
              when List.mem results r ~equal:Ident.tvar_equal ->
                List.filter
                  (List.range (-max_class_value) (max_class_value + 1))
                  ~f:(fun c ->
                    try
                      Formula.is_true
                        (Evaluator.simplify
                           (Formula.subst
                              (Map.Poly.singleton r (T_int.from_int c))
                              (Formula.mk_atom atm)))
                    with exn_ when not (Common.Timer.is_async exn_) -> false)
            | _ -> []))
  |> Set.to_list

(* [read_only_by_equalities clauses u]: in every clause with a premise
   [u(.., r)] whose result [r] is a variable, [r] occurs only in the last
   argument of [u]'s premises and in equalities and disequalities over
   results of [u] alone ([r = c] false and [r <> c] true at every value of
   [unread], or [r1 = r2] of the single-valuedness clause) -- so every value
   of [unread] makes the clauses read the result as none of the values they
   compare it with.
   Under [COAR_FN_GOAL_TRACE] the first atom that reads [r] otherwise is
   printed *)
let read_only_by_equalities ~unread clauses u =
  let n = List.length u.params - 1 in
  List.for_all clauses ~f:(fun (_, ps, ns, phi) ->
      let results =
        Set.to_list ns
        |> List.filter_map ~f:(fun a ->
            match a with
            | Atom.App (Predicate.Var (p, _), args, _)
              when Ident.pvar_equal p u.pvar && List.length args = n + 1 -> (
                match List.last_exn args with
                | Term.Var (r, _, _) -> Some r
                | _ -> None)
            | _ -> None)
      in
      List.is_empty results
      ||
      let mentions atm =
        Set.exists (Atom.tvs_of atm) ~f:(fun x ->
            List.mem results x ~equal:Ident.tvar_equal)
      in
      let pos, neg = Formula.atoms_of phi in
      let ok_pure atm =
        (not (mentions atm))
        ||
        match (atm, Set.to_list (Atom.tvs_of atm)) with
        | Atom.App (Predicate.Psym ((T_bool.Eq | T_bool.Neq) as op), [ _; _ ], _), xs
          when List.for_all xs ~f:(fun x ->
                   List.mem results x ~equal:Ident.tvar_equal) -> (
            match xs with
            | [ r ] ->
                (* [r = c] false and [r <> c] true at every unread value:
                   the atom tells an unread value from no other value it
                   tells apart *)
                List.for_all unread ~f:(fun v ->
                    try
                      let phi =
                        Evaluator.simplify
                          (Formula.subst
                             (Map.Poly.singleton r (T_int.from_int v))
                             (Formula.mk_atom atm))
                      in
                      match op with
                      | T_bool.Eq -> Formula.is_false phi
                      | _ -> Formula.is_true phi
                    with exn_ when not (Common.Timer.is_async exn_) -> false)
            | _ ->
                (* [r1 = r2] between two results of the choice
                   (single-valuedness): equal at equal values *)
                true)
        | _ -> false
      in
      let pure_ok =
        Set.for_all (Set.union pos neg) ~f:(fun atm ->
            ok_pure atm
            ||
            (if Option.is_some (Sys.getenv "COAR_FN_GOAL_TRACE") then
               eprintf "[fn-goal] result read by a non-equality: %s\n%!"
                 (Atom.str_of atm);
             false))
      in
      pure_ok
      && Set.for_all (Set.union ps ns) ~f:(fun atm ->
          (not (mentions atm))
          ||
          (match atm with
          | Atom.App (Predicate.Var (p, _), args, _)
            when Ident.pvar_equal p u.pvar && List.length args = n + 1 ->
              let ins, _ = List.split_n args n in
              not
                (List.exists ins ~f:(fun t ->
                     Set.exists (Term.tvs_of t) ~f:(fun x ->
                         List.mem results x ~equal:Ident.tvar_equal)))
          | _ -> false)
          ||
          (if Option.is_some (Sys.getenv "COAR_FN_GOAL_TRACE") then
             eprintf "[fn-goal] result read by an unknown: %s\n%!"
               (Atom.str_of atm);
           false)))

(* the (positive, negative, zero) value maps tried for [u] (see above).
   [drop_unread_signs]: with two or three read values and [u]'s result read
   only through equalities over it ([read_only_by_equalities]), the plain
   signs [(1, -1, 0)] are left out when one of [1], [-1], [0] is not a read
   value.  A state of such a class then makes every equality the clauses ask
   of the result false: the choice selects none of the cases they tell apart
   (in a generated encoding, no branch, which the enabledness clause
   refutes wherever that class is reachable; where it is not, the class map
   that sends the class to a read value agrees with the signs on every
   reachable state and is enumerated above).  Which assumptions are tried is
   all this decides. *)
let sign_classes ?(drop_unread_signs = false) clauses u =
  let signs = [ (Z.one, Z.minus_one, Z.zero) ] in
  let vs = result_values clauses u in
  if List.length vs < 2 || List.length vs > max_class_values then signs
  else (
    (* the census of this rule counts this event *)
    Common.PhaseTime.event "fn-assumption/value-classes";
    List.concat_map vs ~f:(fun z ->
        List.concat_map vs ~f:(fun a ->
            List.filter_map vs ~f:(fun b ->
                if (a = b && b = z) || a > b then None
                else Some (Z.of_int a, Z.of_int b, Z.of_int z))))
    @
    if
      drop_unread_signs
      &&
      let unread =
        List.filter [ 1; -1; 0 ] ~f:(fun v ->
            not (List.mem vs v ~equal:Int.equal))
      in
      (not (List.is_empty unread)) && read_only_by_equalities ~unread clauses u
    then (
      (* the census of [drop_unread_signs] counts this event *)
      Common.PhaseTime.event "fn-assumption/unread-signs-dropped";
      [])
    else signs)

(* [coefficient_vectors n]: every vector of [n] coefficients from [1], [-1],
   [0] with at least one nonzero, those with fewer nonzeros first and, among
   those with as many, in the lexicographic order that puts [1] before [-1]
   before [0]; built on demand (there are [3^n - 1]).
   Post: the elements of [coefficient_vectors_def n], in its order. *)
let coefficient_vectors n =
  (* the vectors of length [k] with exactly [c] nonzeros, in that order *)
  let rec exactly k c =
    if c < 0 || c > k then Sequence.empty
    else if k = 0 then Sequence.singleton []
    else
      Sequence.concat_map (Sequence.of_list [ 1; -1; 0 ]) ~f:(fun a ->
          Sequence.map
            (exactly (k - 1) (if a <> 0 then c - 1 else c))
            ~f:(fun r -> a :: r))
  in
  Sequence.concat_map (Sequence.range 1 n ~stop:`inclusive) ~f:(exactly n)

(* [coefficient_vectors_def n]: the reference definition of
   [coefficient_vectors], every vector built and then sorted; kept for the
   property test that compares the two, never called by the solver. *)
let coefficient_vectors_def n =
  let rec all k =
    if k = 0 then [ [] ]
    else List.concat_map [ 1; -1; 0 ] ~f:(fun a -> List.map (all (k - 1)) ~f:(fun r -> a :: r))
  in
  all n
  |> List.filter ~f:(List.exists ~f:(fun a -> a <> 0))
  |> List.stable_sort ~compare:(fun a b ->
         Int.compare
           (List.count a ~f:(fun x -> x <> 0))
           (List.count b ~f:(fun x -> x <> 0)))

(* the old clauses of [pcsp], or [None] when they cannot be read *)
let old_clauses pcsp =
  try
    let cnf =
      PCSP.Problem.to_cnf @@ PCSP.Problem.to_nnf @@ PCSP.Problem.normalize pcsp
    in
    let exi_senv = PCSP.Problem.senv_of cnf in
    Option.map (PCSP.Problem.clauses_of_opt cnf) ~f:(fun cs ->
        Set.to_list cs |> List.map ~f:(Clause.to_old_clause exi_senv))
  with exn_ when not (Common.Timer.is_async exn_) -> None

let pvar_args atm =
  match atm with
  | Atom.App (Predicate.Var (p, _), args, _) -> Some (p, args)
  | _ -> None

(* the well-foundedness unknowns paired with [u] (see the header above):
   integer parameters, twice [u]'s input count, never in a premise, and each
   of their atoms in a head beside a premise of [u] on the same current-state
   arguments *)
let paired_wfs pcsp clauses u =
  let n = List.length u.params - 1 in
  let senv = PCSP.Problem.senv_of pcsp in
  let kind_map = PCSP.Problem.kind_map_of pcsp in
  Map.Poly.to_alist senv
  |> List.filter_map ~f:(fun (tvar, sort) ->
         let sorts = List.map (Logic.Sort.args_of sort) ~f:Logic.ExtTerm.to_old_sort in
         let w = Ident.tvar_to_pvar tvar in
         let is_w a =
           match pvar_args a with Some (p, _) -> Ident.pvar_equal p w | None -> false
         in
         let same_terms a b =
           List.length a = List.length b
           && List.for_all2_exn a b ~f:(fun s t ->
                  String.equal (Term.str_of s) (Term.str_of t))
         in
         if
           (match Map.Poly.find kind_map tvar with Some k -> Kind.is_wf k | None -> false)
           && List.length sorts = 2 * n
           && List.for_all sorts ~f:(Stdlib.( = ) T_int.SInt)
           && List.for_all clauses ~f:(fun (_, ps, ns, _) ->
                  (not (Set.exists ns ~f:is_w))
                  && Set.for_all ps ~f:(fun a ->
                         (not (is_w a))
                         ||
                         let wargs = Option.value_map (pvar_args a) ~default:[] ~f:snd in
                         Set.exists ns ~f:(fun b ->
                             match pvar_args b with
                             | Some (p, bargs) ->
                                 Ident.pvar_equal p u.pvar
                                 && same_terms (List.take bargs n) (List.take wargs n)
                             | None -> false)))
           && List.exists clauses ~f:(fun (_, ps, _, _) -> Set.exists ps ~f:is_w)
         then
           Some (w, List.mapi sorts ~f:(fun i s -> (Ident.Tvar (sprintf "y%d" i), s)))
         else None)

(* whether the definitions [defs] discharge every clause with an unknown of
   [ws] in its head on their own (see the header above) *)
let discharges ~id fenv clauses ws defs =
  let dmap = Map.Poly.of_alist_reduce defs ~f:(fun a _ -> a) in
  let fixed a =
    match pvar_args a with Some (p, _) -> Map.Poly.mem dmap p | None -> false
  in
  let in_ws a =
    match pvar_args a with
    | Some (p, _) -> List.mem ws p ~equal:Ident.pvar_equal
    | None -> false
  in
  List.for_all clauses ~f:(fun (_, ps, ns, phi) ->
      (not (Set.exists ps ~f:in_ws))
      ||
      let body = Formula.and_of (List.map (Set.to_list (Set.filter ns ~f:fixed)) ~f:Formula.mk_atom) in
      let head =
        Formula.or_of (phi :: List.map (Set.to_list (Set.filter ps ~f:fixed)) ~f:Formula.mk_atom)
      in
      let goal = Formula.subst_preds dmap (Formula.mk_imply body head) in
      try Z3Smt.Z3interface.is_valid ~timeout:(Some 2000) ~id fenv goal
      with exn_ when not (Common.Timer.is_async exn_) -> false)

(* Goal-directed order of the ranked assumptions.

   Why.  The discharge filter above keeps every sign choice that steers
   towards the zero of its form [L]; it says nothing about where the run
   stops.  The goal clauses (no unknown in the head) say what must hold where
   it stops, and a choice whose stopping region does not imply them is
   refuted only after a whole solve, or spends its slice.  So the kept
   assumptions are ordered by how much of the goal they decide by
   themselves, before any solve.

   The resolvents.  A *step clause* has an atom of the choice [u] in its
   premises and exactly one head atom [P(t')] of another unknown; a *goal
   clause* has no head atom.  For a step clause [S] and a premise [P(s)] of a
   goal clause [G] (renamed apart), the resolvent on [P] reads
   [ns_S /\ ns_G' /\ s = t' => phi_S \/ phi_G], [ns_G'] the premises of [G]
   but [P(s)].  Its body is split into the cases of the step: the disjuncts
   [D] of the DNF of [not phi_S] (at most [max_cases]; more, and the clause
   is one case), keeping only the cases that read a result of the choice:
   a case that does not constrains the choice nowhere and scores every
   assumption alike (in the TS-GNI-shaped encodings, the stuttering case of a
   copy that has already stopped is such a case, and it never implies the
   goal without the invariant).  Under an assumption, a case is *decided* when, with the
   premises of unknowns the assumption does not fix dropped (true) and its
   definitions substituted, its body [B = fixed(ns_S, ns_G') /\ s = t' /\ D]
   is satisfiable and implies [phi_G].  Dropping premises strengthens the
   case, so a decided case says the assumption makes the goal hold one step
   after that case of the step from every state, whatever the other unknowns
   are; a satisfiable body excludes the vacuous cases (an empty cell of the
   choice).  The *goal score* of an assumption is its number of decided
   cases over every such pair.

   The order.  Stable, by goal score, highest first; the order of
   [ranked_candidates]'s header breaks ties.  The score decides only the
   order in which assumptions are tried, never an answer: every assumption
   is still tried, and each answer is the solve's.  Cost: one Z3 query per
   distinct substituted case (memoised on the formulas), and a second when
   it is valid, at
   most [max_goal_queries] in all, each within 1 s; beyond the cap a case
   counts as undecided, so the order then falls back to the header's. *)

let max_cases = 64
let max_goal_queries = 4000

(* the step/goal resolvents of [clauses] for the choice [u] (see above), each
   as (its premise atoms, [s = t'], the step's cases, [phi_G]) *)
(* [COAR_FN_GOAL_TRACE] set (instrument only): the resolvents and each
   assumption's goal score on stderr *)
let goal_trace = Option.is_some (Sys.getenv "COAR_FN_GOAL_TRACE")

(* the disjuncts of a DNF of the formula [phi] in negation normal form,
   splitting only its conjunctions and disjunctions; [None] beyond
   [max_cases] disjuncts *)
let dnf_cases phi =
  let rec go phi =
    match phi with
    | Formula.BinaryOp (Formula.Or, a, b, _) -> (
        match (go a, go b) with
        | Some xs, Some ys when List.length xs + List.length ys <= max_cases ->
            Some (xs @ ys)
        | _ -> None)
    | Formula.BinaryOp (Formula.And, a, b, _) -> (
        match (go a, go b) with
        | Some xs, Some ys when List.length xs * List.length ys <= max_cases ->
            Some
              (List.concat_map xs ~f:(fun x ->
                   List.map ys ~f:(fun y -> Formula.and_of [ x; y ])))
        | _ -> None)
    | _ -> Some [ phi ]
  in
  go phi

let goal_resolvents clauses u =
  if goal_trace then
    List.iter clauses ~f:(fun c ->
        eprintf "[fn-goal] clause: %s\n%!" (ClauseOld.str_of c));
  let is_u a =
    match pvar_args a with Some (p, _) -> Ident.pvar_equal p u.pvar | None -> false
  in
  let steps =
    List.filter_map clauses ~f:(fun ((_, ps, ns, _) as c) ->
        if not (Set.exists ns ~f:is_u) then None
        else
          match Set.to_list ps with
          | [ a ] -> (
              match pvar_args a with
              | Some (p, targs) when not (Ident.pvar_equal p u.pvar) ->
                  Some (c, p, targs)
              | _ -> None)
          | _ -> None)
  in
  let goals = List.filter clauses ~f:(fun (_, ps, _, _) -> Set.is_empty ps) in
  if goal_trace then
    eprintf "[fn-goal] %s: %d step clauses, %d goal clauses\n%!"
      (Ident.name_of_pvar u.pvar) (List.length steps) (List.length goals);
  List.concat_map steps ~f:(fun ((_, _, ns1, phi1), p, targs) ->
      (* the variables of the choice's results in this clause *)
      let results =
        Set.to_list ns1
        |> List.filter_map ~f:(fun a ->
               match pvar_args a with
               | Some (q, args) when Ident.pvar_equal q u.pvar ->
                   Option.map (List.last args) ~f:Term.fvs_of
               | _ -> None)
        |> Set.Poly.union_list
      in
      let whole = Formula.nnf_of (Formula.mk_neg phi1) in
      let cases =
        match dnf_cases whole with
        | None -> [ whole ]
        | Some ds ->
            (* a case that does not read a result constrains the choice
               nowhere, so it scores every assumption alike: skipped *)
            List.filter ds ~f:(fun d ->
                not (Set.is_empty (Set.inter (Formula.fvs_of d) results)))
      in
      List.concat_map goals ~f:(fun g ->
          let _, _, ns2, phi2 = ClauseOld.refresh_tvar g in
          let ns2 = Set.to_list ns2 in
          List.filter_mapi ns2 ~f:(fun i b ->
              match pvar_args b with
              | Some (p', sargs)
                when Ident.pvar_equal p p'
                     && List.length sargs = List.length targs ->
                  let eqs = List.map2_exn sargs targs ~f:Formula.eq in
                  let rest = List.filteri ns2 ~f:(fun j _ -> j <> i) in
                  Some (Set.to_list ns1 @ rest, eqs, cases, phi2)
              | _ -> None)))

(* [goal_score ~id fenv ~queries memo resolvents defs]: the goal score of the
   assumption [defs] (see above); [queries] counts the Z3 queries left *)
let goal_score ~id fenv ~queries memo resolvents defs =
  let dmap = Map.Poly.of_alist_reduce defs ~f:(fun a _ -> a) in
  let fixed a =
    match pvar_args a with Some (p, _) -> Map.Poly.mem dmap p | None -> false
  in
  let score =
  List.sum (module Int) resolvents ~f:(fun (body, eqs, cases, concl) ->
      let fb = List.map (List.filter body ~f:fixed) ~f:Formula.mk_atom in
      List.count cases ~f:(fun d ->
          let hyp = Formula.subst_preds dmap (Formula.and_of (fb @ eqs @ [ d ])) in
          let key = Formula.str_of hyp ^ " => " ^ Formula.str_of concl in
          match Hashtbl.find memo key with
          | Some b -> b
          | None ->
              let b =
                !queries > 0
                &&
                (queries := !queries - 1;
                 try
                   Z3Smt.Z3interface.is_valid ~timeout:(Some 1000) ~id fenv
                     (Formula.mk_imply hyp concl)
                   && Z3Smt.Z3interface.is_sat ~timeout:(Some 1000) ~id fenv hyp
                 with exn_ when not (Common.Timer.is_async exn_) -> false)
              in
              Hashtbl.set memo ~key ~data:b;
              if goal_trace then
                eprintf "[fn-goal] case %b: %s => %s\n%!" b
                  (Formula.str_of hyp) (Formula.str_of concl);
              b))
  in
  if goal_trace then
    eprintf "[fn-goal] score %d (%d resolvents, %d queries left): %s\n%!" score
      (List.length resolvents) !queries
      (String.concat_map_list ~sep:"; " defs ~f:(fun (Ident.Pvar p, (_, phi)) ->
           sprintf "%s := %s" p (Formula.str_of phi)));
  score

(* [ranked_candidates ~max pcsp]: the ranked sign assumptions of [pcsp] (the
   header above), in order, at most [max]; [[]] when [pcsp] is not eligible
   for [candidates] or no functional unknown has a paired well-foundedness
   unknown.
   Post: every element defines each functional unknown exactly once
   (single-valued and total in the result) and each paired
   well-foundedness unknown by a well-founded relation, all closed.
   The assumptions are ranked by score, so every one is scored before any is
   returned; they are generated on demand ([const_tuples],
   [coefficient_vectors]) and only those that discharge their clauses are
   held. *)
let ranked_candidates ?(drop_unread_signs = false) ~max pcsp =
  match functional_unknowns pcsp with
  | None -> []
  | Some us -> (
      match old_clauses pcsp with
      | None -> []
      | Some clauses ->
          let id = PCSP.Problem.id_of pcsp in
          let fenv = PCSP.Problem.fenv_of pcsp in
          let fn_names = List.map us ~f:(fun u -> Ident.name_of_pvar u.pvar) in
          Sequence.concat_map (Sequence.of_list us) ~f:(fun u ->
              match paired_wfs pcsp clauses u with
              | [] -> Sequence.empty
              | wfs ->
                  let ws = List.map wfs ~f:fst in
                  let others = List.filter us ~f:(fun u' -> not (phys_equal u u')) in
                  (* lazy: renaming apart draws fresh names, which only an
                     input with a kept assumption should pay *)
                  let resolvents = lazy (goal_resolvents clauses u) in
                  let memo = Hashtbl.create (module String) in
                  let queries = ref max_goal_queries in
                  let classes = sign_classes ~drop_unread_signs clauses u in
                  Sequence.concat_map (const_tuples others) ~f:(fun rest ->
                      Sequence.concat_map (Sequence.of_list classes) ~f:(fun classes ->
                      Sequence.filter_map
                        (coefficient_vectors (List.length u.params - 1))
                        ~f:(fun coeffs ->
                          let lin, d = sign_def ~classes u coeffs in
                          let defs = (d :: rest) @ List.map wfs ~f:(rank_def u lin) in
                          if discharges ~id fenv clauses ws defs then
                            Some
                              ( goal_score ~id fenv ~queries memo (Lazy.force resolvents) defs,
                                ( fn_names @ List.map ws ~f:Ident.name_of_pvar,
                                  (Map.Poly.empty, Set.Poly.of_list defs) ) )
                          else None))))
          |> Sequence.to_list
          |> List.stable_sort ~compare:(fun (a, _) (b, _) -> Int.compare b a)
          |> List.map ~f:snd
          |> fun l -> List.take l max)

(* the assumption's definitions as a substitution of closed lambdas for
   the assumed unknowns *)
let substitution ((_, defs) : CandSolOld.t) : Logic.term_subst_map =
  Set.to_list defs
  |> List.map ~f:(fun (pvar, (params, phi)) ->
         ( Ident.pvar_to_tvar pvar,
           Logic.Term.mk_lambda
             (Logic.of_old_sort_env_list params)
             (Logic.ExtTerm.of_old_formula phi) ))
  |> Map.Poly.of_alist_reduce ~f:(fun a _ -> a)

(* one line describing an assumption, for traces *)
let str_of ((_, defs) : CandSolOld.t) =
  String.concat_map_set ~sep:"; " defs ~f:(fun (Ident.Pvar p, (_, phi)) ->
      sprintf "%s := %s" p (Formula.str_of phi))
