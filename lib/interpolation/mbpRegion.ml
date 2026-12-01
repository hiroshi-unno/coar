(* A chain pair's region by model-based projection of its derivation segment.

   A counter-play is a derivation of a strategy check; a chain pair (s, t) is
   the pair of states of two visits of a ranked predicate along one path of it.
   The constraint of the segment -- the clause instances along the path from
   the visit at s to the visit at t, with fresh variables for every node's
   arguments -- is satisfied by the model the derivation gives (every node's
   ground arguments, the clauses' own variables completed by one satisfiability
   call).  Projecting every variable but the two visits' states away at that
   model gives one cube of literals that hold at the model: a convex set of
   pairs that contains (s, t) and implies the existential closure of the
   segment constraint.  So when the segment constraint is the conjunction of
   the instances of a whole derivation fragment, every pair of the region is
   joined by such a fragment: requiring a ranking to contain the region asks
   for no pair a play of the same derivation shape could not produce.  The
   projection is the one MuCyc's refinement runs: model-based projection as
   Komuravelli, Gurfinkel and Chaki define it ("SMT-Based Model Checking for
   Recursive Programs", CAV 2014), per theory as Bjorner and Janota give it
   (LPAR-20, 2015), over the theories [Mbp] implements, the input first reduced
   to the literals the model makes true.  So a segment that is not convex -- a
   disjunction in a clause body -- yields the cube of the disjunct the model
   satisfies. *)

open Core
open Common.Ext
open Ast
open Ast.LogicOld

(* [project ~model ~kept phi]: the projection of [phi] onto the variables
   [kept] at [model].

   Pre: [model] assigns a ground term to variables of [phi] and is meant to be
   extendable to a model of [phi] (the projection extends it to [phi]'s other
   free variables by asking Z3).
   Post: [Some region] only when [model] satisfies [phi] (checked here when
   [model] assigns every free variable of [phi]; otherwise the projection's
   own extension of the model refuses an unsatisfiable rest), and [region] is
   quantifier-free, mentions some variable and only variables of [kept], and
   evaluates to true at [model] restricted to [kept] -- so a region always
   contains the model's point, and, the projection's own contract, implies
   the existential closure of [phi] over the variables not in [kept].  [None]
   when any of these fails.  Raises what the projection raises (a [model] that
   cannot be extended to [phi], or a theory the projection does not handle);
   a caller treats that as no region.

   The model's completion over the segment's clause-local variables is read
   off the segment's own equations when they force every one of them (the
   satisfiability call it replaces has that one answer), so the region is the
   one the call would give.

   With [eq_before_value] the projection eliminates a variable whose theory
   rule fails through an affine equation solving for it, when one is among
   its literals, before using its model value ([MbpProject.get_mbp_with]); the
   contract above is unchanged, and the region is no longer a single point in
   the directions such an equation reaches.

   The region is returned after [drop_weaker_bounds], which removes integer
   bounds another conjunct with the same linear part implies; the result is
   equivalent, so the contract above is unchanged.

   Why the model is checked: the projection reads the sign of every literal
   at [model] and trusts it; at an assignment that falsifies [phi] it returns
   a cube of the literals as that assignment signs them, which can hold at
   the kept point and still describe pairs no instance of [phi] joins. *)
(* [drop_weaker_bounds region]: [region] with each integer linear conjunct
   removed that another conjunct with the same non-constant part implies.

   Every conjunct of the form [t1 R t2] with [R] one of [<=], [>=], [<], [>]
   over integers, or [=] over integers, whose difference [t1 - t2] is linear,
   is read as [p + c >= 0] or [p + c = 0] for a linear form [p] without
   constant and an integer [c] (a strict comparison is [p + c - 1 >= 0], exact
   over the integers).  An inequality [p + c >= 0] is dropped when
   - another inequality [p + c' >= 0] with [c' < c] is kept, or one with
     [c' = c] occurs earlier (it implies this one), or
   - an equality fixes [p] (as [p + d = 0] or [-p + d = 0]) at a value that
     satisfies it;
   an equality is dropped only when the same equality (same [p], same
   constant, either sign) occurs earlier.  Any other conjunct is kept, and so
   is one whose terms the linear reading does not handle.

   Post: the result is the conjunction of a sub-list of [region]'s conjuncts,
   in their order, and it is equivalent to [region] over the integers: each
   dropped conjunct is implied by one kept conjunct, by a syntactic
   comparison of constants, with no solver call.  [region] itself is returned
   when nothing is dropped.

   Why: a region projected out of a play that unrolls a loop k times carries,
   for one bound of the loop guard, the k instances [0 <= j + x] (j = 1..k)
   that the eliminated iterations leave behind; only the tightest says
   anything, and the others multiply the ranking's linear-programming rows and
   keep equal regions apart under a textual comparison. *)
let drop_weaker_bounds region =
  let conjuncts = Formula.conjuncts_list_of region in
  if List.length conjuncts < 2 then region
  else
    let linear t1 t2 =
      try
        let m =
          Normalizer.linear_int_monomials_of (Value.Int Z.one)
            (T_int.mk_sub t1 t2)
        in
        let c =
          Option.value_map (Map.Poly.find m None) ~default:Z.zero
            ~f:Value.int_of
        in
        let p =
          Map.Poly.fold m ~init:[] ~f:(fun ~key ~data acc ->
              match key with
              | None -> acc
              | Some t ->
                  let k = Value.int_of data in
                  if Z.equal k Z.zero then acc else (Term.str_of t, k) :: acc)
          |> List.sort ~compare:(fun (a, _) (b, _) -> String.compare a b)
        in
        if List.is_empty p then None else Some (p, c)
      with exn_ when not (Common.Timer.is_async exn_) -> None
    in
    let key p =
      String.concat ~sep:" "
      @@ List.map p ~f:(fun (x, k) -> Z.to_string k ^ "*" ^ x)
    in
    let neg p = List.map p ~f:(fun (x, k) -> (x, Z.neg k)) in
    (* [`Ge (p, c)]: p + c >= 0; [`Eq (p, c)]: p + c = 0 *)
    let read c =
      match c with
      | Formula.Atom (Atom.App (Predicate.Psym psym, [ t1; t2 ], _), _) -> (
          let is_int =
            match Term.sort_of t1 with T_int.SInt -> true | _ -> false
          in
          if not is_int then None
          else
            match psym with
            | T_int.Geq ->
                Option.map (linear t1 t2) ~f:(fun (p, c) -> `Ge (p, c))
            | T_int.Leq ->
                Option.map (linear t2 t1) ~f:(fun (p, c) -> `Ge (p, c))
            | T_int.Gt ->
                Option.map (linear t1 t2) ~f:(fun (p, c) ->
                    `Ge (p, Z.(c - one)))
            | T_int.Lt ->
                Option.map (linear t2 t1) ~f:(fun (p, c) ->
                    `Ge (p, Z.(c - one)))
            | T_bool.Eq ->
                Option.map (linear t1 t2) ~f:(fun (p, c) -> `Eq (p, c))
            | _ -> None)
      | _ -> None
    in
    let read_all = List.map conjuncts ~f:(fun c -> (c, read c)) in
    let tightest = Hashtbl.create (module String) in
    let fixed = Hashtbl.create (module String) in
    List.iter read_all ~f:(function
      | _, Some (`Ge (p, c)) ->
          Hashtbl.update tightest (key p) ~f:(function
            | Some c' when Z.leq c' c -> c'
            | _ -> c)
      | _, Some (`Eq (p, c)) ->
          (* p = -c, and so -p = c *)
          Hashtbl.add_multi fixed ~key:(key p) ~data:(Z.neg c);
          Hashtbl.add_multi fixed ~key:(key (neg p)) ~data:c
      | _, None -> ());
    let seen_ge = Hash_set.create (module String) in
    let seen_eq = Hash_set.create (module String) in
    let kept =
      List.filter_map read_all ~f:(fun (conj, r) ->
          match r with
          | None -> Some conj
          | Some (`Ge (p, c)) ->
              let k = key p in
              let by_eq =
                (* p fixed at v: p + c >= 0 holds iff v + c >= 0 *)
                List.exists (Hashtbl.find_multi fixed k) ~f:(fun v ->
                    Z.geq Z.(v + c) Z.zero)
              in
              let tight = Z.equal (Hashtbl.find_exn tightest k) c in
              if by_eq || (not tight) || Hash_set.mem seen_ge k then None
              else (
                Hash_set.add seen_ge k;
                Some conj)
          | Some (`Eq (p, c)) ->
              let k1 = key p ^ " = " ^ Z.to_string c
              and k2 = key (neg p) ^ " = " ^ Z.to_string (Z.neg c) in
              if Hash_set.mem seen_eq k1 then None
              else (
                Hash_set.add seen_eq k1;
                Hash_set.add seen_eq k2;
                Some conj))
    in
    let dropped = List.length conjuncts - List.length kept in
    if dropped = 0 then region
    else (
      Common.PhaseTime.event "mbp-region-weaker-bounds";
      Formula.and_of kept)

let project ?(print = fun _ -> ()) ?(eq_before_value = false) ~model ~kept phi =
  let kept_set = Set.Poly.of_list (List.map kept ~f:fst) in
  let eliminated =
    Set.filter (Formula.term_sort_env_of phi) ~f:(fun (x, _) ->
        not (Set.mem kept_set x))
  in
  let model_satisfies =
    let phi_m = Evaluator.simplify @@ Formula.subst model phi in
    (not (Set.is_empty (Formula.fvs_of phi_m)))
    ||
      try Evaluator.eval @@ Evaluator.simplify phi_m
      with exn_ when not (Common.Timer.is_async exn_) -> false
  in
  if not model_satisfies then None
  else
    let region =
      Evaluator.simplify
      @@ MbpProject.get_mbp_with
           ~conditionals:(MbpProject.All_paths_up_to 1_000)
           ~forced_completion:true ~eq_before_value ~check_validity:false ~print model
           eliminated phi
    in
    let fvs = Formula.fvs_of region in
    let holds =
      try
        Evaluator.eval @@ Evaluator.simplify
        @@ Formula.subst
             (Map.Poly.filter_keys model ~f:(Set.mem kept_set))
             region
      with exn_ when not (Common.Timer.is_async exn_) -> false
    in
    if holds && Set.is_subset fvs ~of_:kept_set && not (Set.is_empty fvs) then
      Some (drop_weaker_bounds region)
    else None

(* [drop_implied ?timeout_ms ?implies region]: [region] with each conjunct
   that the other remaining conjuncts imply removed.

   The conjuncts are visited in the order [Formula.conjuncts_list_of] gives
   them; one equal to a conjunct still kept is dropped without a question,
   and any other is dropped when [implies rest c] answers true, [rest] being
   the conjuncts kept so far and those not yet visited.  The default [implies]
   asks Z3 whether [rest => c] is valid within [timeout_ms] (per question),
   refusing to ask a question whose shape may not return; an undecided or
   refused question keeps the conjunct.

   Post: the result is a conjunction of a sub-list of [region]'s conjuncts, in
   their order, and it is equivalent to [region] whenever every [true] that
   [implies] answered is a valid implication: each drop removes a conjunct the
   rest implies, so the conjunction is unchanged at every step.  A region with
   fewer than two conjuncts is returned as it is.  The cost is at most one
   question per conjunct. *)
let drop_implied ?(timeout_ms = 500) ?implies region =
  let implies =
    match implies with
    | Some f -> f
    | None -> (
        fun rest c ->
          let phi = Formula.mk_imply (Formula.and_of rest) c in
          (not (Z3Smt.Z3interface.may_not_return phi))
          &&
          match
            Z3Smt.Z3interface.check_valid ~timeout:(Some timeout_ms) ~id:None
              (get_fenv ()) phi
          with
          | `Valid -> true
          | _ -> false
          | exception exn_ when not (Common.Timer.is_async exn_) -> false)
  in
  let conjuncts = Formula.conjuncts_list_of region in
  if List.length conjuncts < 2 then region
  else
    let rec go kept = function
      | [] -> List.rev kept
      | c :: todo ->
          if
            List.mem kept c ~equal:Stdlib.( = )
            || implies (List.rev_append kept todo) c
          then go kept todo
          else go (c :: kept) todo
    in
    let kept = go [] conjuncts in
    if List.length kept = List.length conjuncts then region
    else Formula.and_of kept
