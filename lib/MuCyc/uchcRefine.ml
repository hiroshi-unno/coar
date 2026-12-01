(* A property-directed procedure for universally quantified constrained Horn
   clauses (UCHC): clauses whose bodies may quantify universally over predicate
   occurrences, as in [(forall y. x > 0 /\ y = x - 1 => T y) => T x].

   The procedure is Tsukada's and Unno's (in preparation): solve the depth-k
   unfolding of the system, whose satisfiability is a first-order question with
   quantifier alternation, by a recursive refinement [refine] that keeps for
   every node an over-approximation [O] of the witnesses of its existential
   quantifier and an under-approximation [U] of its clause matrix (the duality of
   over- and under-approximations in quantified SMT solving: Bocevska et al.), and
   that generalises each model it meets by model-based term selection (Farzan and
   Kincaid, "Linear Arithmetic Satisfiability via Strategy Improvement", IJCAI
   2016) or, for a failed constraint, by model-based projection (Komuravelli,
   Gurfinkel and Chaki, "SMT-Based Model Checking for Recursive Programs", CAV
   2014).  When the unfolding is safe, a level of over-approximations that
   contains the next one is an inductive solution; otherwise the depth grows.

   The clause class.  Every clause defining a predicate [P] is brought to
     [P(x) <= exists y. forall z. tau(x, y, z) /\ /\_i (g_i(x, y, z) => Q_i(t_i(x, y, z)))]
   with [tau] and the guards [g_i] quantifier-free and predicate-free; a
   goal clause is a clause of a fresh nullary predicate, so the system is
   unsatisfiable exactly when that predicate holds in the least solution.  A
   body is accepted when every predicate occurrence is positive, no existential
   lies under a universal, and no universal has two alternatives that both
   carry predicate occurrences (each clause of the universal matrix's
   conjunctive form has at most one predicate occurrence); anything else is
   refused, never approximated.

   The frames.  Levels are counted from the leaves: level [j] of [P] is the set
   [P^j] of states with a derivation of height at most [j] (level [-1] is
   empty), so a level's frames do not depend on the depth of the unfolding and
   are kept when it grows.  For every predicate [P], level [j] and clause [c]:
     [O(P,j,c)(x, y)]: true of every witness [y] that can establish [c]'s body
       at level [j]; kept as [exists w. O^(x, y, w)], [O^] quantifier-free;
     [U(P,j,c)(x, y, z)]: implies [c]'s matrix at level [j]; kept as
       [forall u. U^(x, y, z, u)], [U^] quantifier-free.
   Writing [Over(P,j)(x) = \/_c exists y. O(P,j,c)(x, y)] and
   [Under(P,j)(x) = \/_c exists y. forall z. U(P,j,c)(x, y, z)], the invariant
   (local consistency) is
     [O(P,j,c) <= forall z. tau_c /\ /\_i (g_i => Over(Q_i, j-1)(t_i))]
     [U(P,j,c) => tau_c /\ /\_i (g_i => Under(Q_i, j-1)(t_i))]
   with [Over(_, -1) = Under(_, -1) = false]; by induction on [j] it gives
   [Under(P,j) => P^j => Over(P,j)] (the sandwich lemma).  The base case of the
   draft's normal form, a clause [iota(x) => P(x)], is the clause without
   premises here, so the base case is a disjunct of [Over] like any other clause
   and an over-approximation never loses it.

   Every query [refine] asks is quantifier-free: [O] is existential, [U] is
   universal, and each is asked in the polarity in which its quantifiers are
   existential.  Only the closure test, [Over(P,j) => Over(P,j-1)], has an
   alternation; it is decided by MuCyc's QSAT solver where its theory allows,
   and an undecided test counts as not closed.

   Soundness of the two answers: [Invalid] (unsatisfiable) is reported only on a
   [Win] at the goal, which by the sandwich lemma means a state of the least
   solution violates a goal clause; [Valid] (satisfiable) only when for some [j]
   every predicate satisfies [Over(P,j) => Over(P,j-1)] and [Over(goal, j+1)] is
   empty, so that [Over(_, j)] is a prefixed point of the clauses that falsifies
   every goal body.  Neither direction is complete: there are unsatisfiable
   systems no finite unfolding refutes (unsatisfiability over the integers is
   not recursively enumerable), and a refinement may not terminate. *)

open Core
open Common.Ext
open Ast
open Ast.LogicOld

(* raised by a question no answer may rest on; [Query]'s *)
exception Undecided = Query.Undecided

(** {6 The clause class} *)

type premise = { guard : Formula.t; pvar : Ident.pvar; args : Term.t list }

type clause = {
  ex : sort_env_list;  (** [y] *)
  univ : sort_env_list;  (** [z] *)
  constr : Formula.t;  (** [tau] *)
  prems : premise list;
}

type pred = {
  name : Ident.pvar;
  params : sort_env_list;
  clauses : clause array;
  move : bool;
      (** a fresh predicate naming a disjunction under a universal, whose
          clauses are its alternatives: the existential player's choice of
          move after the universal one's (see [system_of]) *)
}

let str_of_clause params cl =
  sprintf "exists %s. forall %s. %s%s"
    (str_of_sort_env_list Term.str_of_sort cl.ex)
    (str_of_sort_env_list Term.str_of_sort cl.univ)
    (Formula.str_of cl.constr)
    (String.concat
    @@ List.map cl.prems ~f:(fun p ->
        sprintf " /\\ (%s => %s(%s))" (Formula.str_of p.guard)
          (Ident.name_of_pvar p.pvar)
          (String.concat_map_list ~sep:"," p.args ~f:Term.str_of)))
  |> fun s ->
  sprintf "(%s) <= %s" (str_of_sort_env_list Term.str_of_sort params) s

let refuse fmt =
  Printf.ksprintf
    (fun msg ->
      Common.Refusal.refuse
        "MuCyc's UCHC procedure does not take this input: %s" msg)
    fmt

let pred_app_of pvars = function
  | Formula.Atom (Atom.App (Predicate.Var (p, _), args, _), _)
    when Set.mem pvars p ->
      Some (p, args)
  | _ -> None

let has_pred pvars phi =
  not (Set.is_empty (Set.inter pvars (Formula.pvs_of phi)))

let empty_disjunct =
  { ex = []; univ = []; constr = Formula.mk_true (); prems = [] }

(* [guarded_body pvars senv body]: the one disjunct [forall senv. body] is,
   for [body] in negation normal form with no existential and every binder
   distinct.  The body is split into the clauses of its conjunctive form
   (nested universals lifted, theory subformulas kept whole): a clause without
   a predicate occurrence is a conjunct of the constraint, a clause with one,
   [l_1 \/ ... \/ Q(t)], is the premise [~(l_1 \/ ...) => Q(t)], and a clause
   with two is outside the Horn fragment (refused).  The disjunctive form,
   used here before, multiplied a conjunction of guarded premises (an LTS's
   [forall x'. (t_1 => Q_1 x') /\ (t_2 => Q_2 x')]) into alternatives with
   several premises each and refused it.
   Post: the result is equivalent to [forall senv. body] (conjunctive form). *)
let guarded_body pvars senv body =
  let univ = ref senv in
  let rec clauses phi =
    if
      (not (has_pred pvars phi))
      && Formula.number_of_quantifiers phi = 0
    then [ [ phi ] ]
    else
      match pred_app_of pvars phi with
      | Some _ -> [ [ phi ] ]
      | None -> (
          match phi with
          | Formula.BinaryOp (And, a, b, _) -> clauses a @ clauses b
          | Formula.BinaryOp (Or, a, b, _) ->
              let ca = clauses a and cb = clauses b in
              List.concat_map ca ~f:(fun x ->
                  List.map cb ~f:(fun y -> x @ y))
          | Formula.Bind (Forall, senv', body', _) ->
              univ := !univ @ senv';
              clauses body'
          | Formula.Bind (Exists, _, _, _) ->
              refuse
                "an existential quantifier under a universal one in \
                 %s"
                (Formula.str_of phi)
          | Formula.UnaryOp (Not, phi', _) when has_pred pvars phi' ->
              refuse
                "a clause outside the Horn fragment this procedure \
                 decides: a predicate occurs positively in the \
                 clause inside a body (in %s)"
                (Formula.str_of phi)
          | _ ->
              refuse "a body formula of unsupported shape: %s"
                (Formula.str_of phi))
  in
  let cs = clauses body in
  let constr, prems =
    List.fold cs ~init:([], []) ~f:(fun (cs, ps) clause ->
        let atoms, rest =
          List.partition_map clause ~f:(fun l ->
              match pred_app_of pvars l with
              | Some (pvar, args) -> First (pvar, args)
              | None -> Second l)
        in
        match atoms with
        | [] -> (Formula.or_of rest :: cs, ps)
        | [ (pvar, args) ] ->
            ( cs,
              {
                guard =
                  Formula.nnf_of (Formula.mk_neg (Formula.or_of rest));
                pvar;
                args;
              }
              :: ps )
        | _ ->
            refuse
              "a clause of a universal's body with two predicate \
               occurrences (not Horn) in %s"
              (Formula.str_of body))
  in
  {
    ex = [];
    univ = !univ;
    constr = Formula.and_of (List.rev constr);
    prems = List.rev prems;
  }

(* [shape_counts pvars phi]: for [phi] in negation normal form, the number
   of disjuncts [disjuncts_of] makes of it, and [Some n] when [guarded_body]
   takes it whole into [n] clauses of its conjunctive form with at most one
   predicate occurrence each ([None] when it has an existential, a negated
   predicate occurrence, or a disjunction with a predicate occurrence on both
   sides).  Both counts saturate at [count_cap]; nothing is built. *)
let count_cap = 1 lsl 20

let shape_counts pvars phi =
  let ( +! ) a b = min count_cap (a + b) and ( *! ) a b = min count_cap (a * b) in
  (* (disjuncts, clauses, has a predicate occurrence, has a quantifier) *)
  let rec go phi =
    match phi with
    | _ when Option.is_some (pred_app_of pvars phi) -> (1, Some 1, true, false)
    | Formula.BinaryOp (Or, a, b, _) ->
        let da, ca, pa, qa = go a and db, cb, pb, qb = go b in
        if not (pa || pb || qa || qb) then (1, Some 1, false, false)
        else
          ( da +! db,
            (match (ca, cb) with
            | Some x, Some y when not (pa && pb) -> Some (x *! y)
            | _ -> None),
            pa || pb,
            qa || qb )
    | Formula.BinaryOp (And, a, b, _) ->
        let da, ca, pa, qa = go a and db, cb, pb, qb = go b in
        if not (pa || pb || qa || qb) then (1, Some 1, false, false)
        else (da *! db, Option.map2 ca cb ~f:( +! ), pa || pb, qa || qb)
    | Formula.Bind (Forall, _, body, _) ->
        let _, c, p, _ = go body in
        (1, c, p, true)
    | Formula.Bind (Exists, _, body, _) ->
        let d, _, p, _ = go body in
        (d, None, p, true)
    | _ ->
        let p = has_pred pvars phi and q = Formula.number_of_quantifiers phi > 0 in
        if p || q then (1, None, p, q) else (1, Some 1, false, false)
  in
  let d, c, _, _ = go phi in
  (d, c)

(* Whether a body without an existential is read whole into one guarded
   disjunct (its conjunctive form, as under a universal) when its disjunctive
   form would have more than this many disjuncts.  A transition system's
   location without a nondeterministic choice has the body [/\_i (~g_i \/
   Q_i(t_i))], whose disjunctive form has [2^n] disjuncts, one clause each:
   a C program's encoding with a few dozen such transitions out of one
   location exhausted a 6 GB memory cap before the search began, where its
   conjunctive form is [n] guarded premises in one clause.  Both forms are
   equivalent to the body, but they lead the search differently, and on small
   bodies the disjunctive form is the better one: read whole from two
   disjuncts up, a transition system whose locations have two or three
   guarded transitions ran out of memory where its clauses answered in 2 s.
   So the whole reading is kept for the bodies whose disjunctive form is
   large.  [COAR_UCHC_GUARDED_MIN] overrides the bound, for measuring. *)
let guarded_min =
  match Option.bind (Sys.getenv "COAR_UCHC_GUARDED_MIN") ~f:Int.of_string_opt with
  | Some n -> n
  | None -> 64

(* [disjuncts_of pvars phi]: [phi] (negation normal form, every binder
   distinct) as a disjunction of bodies of the clause class, each read as
   [exists ex. forall univ. constr /\ /\ (guard => pvar(args))].
   Pre: no free variable of a subformula is bound elsewhere in [phi].
   Post: the disjunction of the results is equivalent to [phi] (every sort is
   non-empty, which merging two universals across a conjunction or a
   disjunction relies on); raises a refusal outside the class. *)
let rec disjuncts_of pvars phi =
  match pred_app_of pvars phi with
  | Some (pvar, args) ->
      [
        {
          empty_disjunct with
          prems = [ { guard = Formula.mk_true (); pvar; args } ];
        };
      ]
  | None -> (
      if (not (has_pred pvars phi)) && Formula.number_of_quantifiers phi = 0
      then [ { empty_disjunct with constr = phi } ]
      else
        match (phi, shape_counts pvars phi) with
        | (Formula.BinaryOp _, (d, Some n)) when d > guarded_min && n < d ->
            [ guarded_body pvars [] phi ]
        | _ ->
        match phi with
        | Formula.BinaryOp (Or, phi1, phi2, _) ->
            disjuncts_of pvars phi1 @ disjuncts_of pvars phi2
        | Formula.BinaryOp (And, phi1, phi2, _) ->
            let ds1 = disjuncts_of pvars phi1
            and ds2 = disjuncts_of pvars phi2 in
            List.concat_map ds1 ~f:(fun d1 ->
                List.map ds2 ~f:(fun d2 ->
                    {
                      ex = d1.ex @ d2.ex;
                      univ = d1.univ @ d2.univ;
                      constr = Formula.mk_and d1.constr d2.constr;
                      prems = d1.prems @ d2.prems;
                    }))
        | Formula.Bind (Exists, senv, body, _) ->
            List.map (disjuncts_of pvars body) ~f:(fun d ->
                { d with ex = senv @ d.ex })
        | Formula.Bind (Forall, senv, body, _) -> [ guarded_body pvars senv body ]
        | Formula.UnaryOp (Not, phi', _) when has_pred pvars phi' ->
            refuse
              "a clause outside the Horn fragment this procedure decides: a \
               predicate occurs positively in the clause inside a body (in %s)"
              (Formula.str_of phi)
        | _ ->
            refuse "a body formula of unsupported shape: %s"
              (Formula.str_of phi))

(* [strip_forall phi]: the leading universal binders of [phi] and its matrix *)
let rec strip_forall = function
  | Formula.Bind (Forall, senv, body, _) ->
      let senv', body = strip_forall body in
      (senv @ senv', body)
  | phi -> ([], phi)

(* [top_disjuncts phi]: the variables of the universals at positive polarity
   on [phi]'s disjunctive spine, and the spine's disjuncts with those
   universals removed; [phi] is equivalent to the universal closure of their
   disjunction over the variables ([A \/ forall v. B] is [forall v. A \/ B],
   [v] not free in [A], which the distinct binders ensure).  This is how a
   head [forall k. g => P(k)] -- a clause whose head is a universally
   quantified implication -- becomes the clause [B /\ g => P(k)].
   Pre: [phi] in negation normal form, every binder distinct. *)
let rec top_disjuncts = function
  | Formula.BinaryOp (Or, phi1, phi2, _) ->
      let v1, d1 = top_disjuncts phi1 and v2, d2 = top_disjuncts phi2 in
      (v1 @ v2, d1 @ d2)
  | Formula.Bind (Forall, senv, body, _) ->
      let v, d = top_disjuncts body in
      (senv @ v, d)
  | phi -> ([], [ phi ])

(* [eliminate_witnesses cl]: [cl] with each existential variable that a
   top-level conjunct of the constraint defines removed by the one-point rule:
   [y = t] ([y] not in [t]) gives [y := t]; [t = C(..., y_i, ...)] for a
   datatype constructor [C], with the [y_i] distinct existentials not in [t],
   gives [y_i := sel_i(t)] and leaves the tester [is_C(t)] and the equalities
   of the other arguments to their selectors.  The clause body is unchanged in
   meaning ([exists y. y = t /\ phi] is [phi[t/y]], and a constructor term
   equals [t] exactly when [t] has that constructor and those selectors).
   Why: a witness reaches the refinement only through the over-approximation's
   models, and a witness the constraint determines would otherwise be found
   by blocking every other value; term selection has no case for datatypes.
   With [~ite_defs] a conjunct that is a Boolean [ite] whose every branch
   defines [y] also defines it: see [ite_definition]. *)

(* [bool_term_of_conjunct c]: the Boolean term [b] with [c] equivalent to
   [b = true], when [c] is written so ([b = true], [true = b], [b <> false],
   [false <> b]) and [b] is an [ite] or an embedded formula; the reader of
   SMT-LIB gives a formula-valued [ite] that shape *)
let bool_term_of_conjunct = function
  | Formula.Atom (Atom.App (Predicate.Psym T_bool.Eq, [ t1; t2 ], _), _)
    when T_bool.is_true t2 ->
      Some t1
  | Formula.Atom (Atom.App (Predicate.Psym T_bool.Eq, [ t1; t2 ], _), _)
    when T_bool.is_true t1 ->
      Some t2
  | Formula.Atom (Atom.App (Predicate.Psym T_bool.Neq, [ t1; t2 ], _), _)
    when T_bool.is_false t2 ->
      Some t1
  | Formula.Atom (Atom.App (Predicate.Psym T_bool.Neq, [ t1; t2 ], _), _)
    when T_bool.is_false t1 ->
      Some t2
  | _ -> None

(* [ite_definition y c]: [Some t], [y] not free in [t], when the conjunct [c]
   implies [y = t] by cases: [c] is (the Boolean term of) [ite(b, A, B)]
   with [y] not free in [b], and each of [A], [B] is again such an [ite] or a
   formula one of whose top-level conjuncts is [y = s] or [s = y] with [y]
   not free in [s]; then [t] is [ite(b, t_A, t_B)].
   Contract: [c => y = t] is valid.  Proof, by induction on the nesting:
   where [b] holds, [c] is [A], which implies [y = t_A = t]; elsewhere [B]
   and [t_B].  So [exists y. c /\ phi] is [(c /\ phi)[t/y]] (one-point rule),
   and [eliminate_witnesses] may substitute [t] for [y] while keeping [c].
   Why: a successor defined move by move inside a formula-valued [ite] kept
   every successor coordinate as a witness of the clause, which made the
   closure test an alternating query with tens of universals (a total-move
   Nim game: 27-36 witnesses, the run spent in that query); written as
   [y = ite(b, s_A, s_B)] the same game was decided in seconds. *)
let ite_definition y c =
  let free_of t = not (Set.mem (Term.tvs_of t) y) in
  let rec of_term = function
    | Term.FunApp (T_bool.IfThenElse, [ b; ta; tb ], _) when free_of b ->
        Option.both (of_term ta) (of_term tb)
        |> Option.map ~f:(fun (sa, sb) -> T_bool.mk_if_then_else b sa sb)
    | Term.FunApp (T_bool.Formula phi, [], _) -> of_formula phi
    | _ -> None
  and of_formula phi =
    List.find_map (Formula.conjuncts_list_of phi) ~f:(fun c ->
        match c with
        | Formula.Atom (Atom.App (Predicate.Psym T_bool.Eq, [ a; b ], _), _)
          -> (
            match (a, b) with
            | Term.Var (x, _, _), s when Ident.tvar_equal x y && free_of s ->
                Some s
            | s, Term.Var (x, _, _) when Ident.tvar_equal x y && free_of s ->
                Some s
            | _ -> Option.bind (bool_term_of_conjunct c) ~f:of_term)
        | _ -> Option.bind (bool_term_of_conjunct c) ~f:of_term)
  in
  match bool_term_of_conjunct c with
  | Some (Term.FunApp (T_bool.IfThenElse, _, _) as t) -> of_term t
  | _ -> None

let eliminate_witnesses ?(ite_defs = false) cl =
  let is_ex y = List.Assoc.mem cl.ex ~equal:Ident.tvar_equal y in
  let free t = Term.tvs_of t in
  let subst_clause sub keep_conjuncts cl dropped =
    {
      ex =
        List.filter cl.ex ~f:(fun (y, _) ->
            not (List.mem dropped y ~equal:Ident.tvar_equal));
      univ = cl.univ;
      constr = Formula.subst sub (Formula.and_of keep_conjuncts);
      prems =
        List.map cl.prems ~f:(fun p ->
            {
              p with
              guard = Formula.subst sub p.guard;
              args = List.map p.args ~f:(Term.subst sub);
            });
    }
  in
  let rec loop cl =
    let conjuncts = Set.to_list (Formula.conjuncts_of cl.constr) in
    let is_ex y = List.Assoc.mem cl.ex ~equal:Ident.tvar_equal y in
    let step c =
      match c with
      | Formula.Atom (Atom.App (Predicate.Psym T_bool.Eq, [ a; b ], _), _) -> (
          let var_def a b =
            match a with
            | Term.Var (y, _, _) when is_ex y && not (Set.mem (free b) y) ->
                Some ([ y ], Map.Poly.singleton y b, [])
            | _ -> None
          in
          let cons_def a b =
            match a with
            | Term.FunApp (T_dt.DTCons (name, _, dt), args, _) ->
                let ys =
                  List.filter_map args ~f:(function
                    | Term.Var (y, _, _) when is_ex y -> Some y
                    | _ -> None)
                in
                if
                  List.is_empty ys
                  || List.contains_dup ys ~compare:Ident.tvar_compare
                  || List.exists ys ~f:(fun y -> Set.mem (free b) y)
                then None
                else
                  let sub, rest =
                    List.foldi args ~init:(Map.Poly.empty, [])
                      ~f:(fun i (sub, rest) arg ->
                        let sel = T_dt.mk_sel_by_cons dt name i b in
                        match arg with
                        | Term.Var (y, _, _)
                          when is_ex y && not (Map.Poly.mem sub y) ->
                            (Map.Poly.set sub ~key:y ~data:sel, rest)
                        | _ -> (sub, Formula.eq arg sel :: rest))
                  in
                  Some
                    ( Map.Poly.keys sub,
                      sub,
                      Formula.mk_atom (T_dt.mk_is_cons dt name b) :: rest )
            | _ -> None
          in
          (* [a = b] linear in an existential [y] of integer sort with
             coefficient 1 or -1, or of real sort with a nonzero coefficient,
             solved for [y] ([AffineTerm.extract_term ~exact_coeff:true]
             returns only roots): the normaliser writes [y = t] as
             [0 = y - t], which [var_def] does not read *)
          let lin_def a b =
            (* over the reals only a constant root: the witnesses of a
               game's move ([z_1 + ... + z_n = y_1 + ... + y_n + 1]) solved
               into a parameter's expression made the real-region search,
               whose directions are read off the clauses' atoms, lose
               [cinderella3] (sat at once before, no answer in 120 s); a
               witness the equation pins to a constant ([r - 1 = 0], an
               initial state's component written as an existential) is
               replaced by that constant, which every model agrees on, and
               the clause then has one witness fewer (none, for a goal that
               fixes its state) *)
            let real = Term.is_real_sort (Term.sort_of a) in
            let d =
              if Term.is_int_sort (Term.sort_of a) then Some (T_int.mk_sub a b)
              else if real then Some (T_real.mk_rsub a b)
              else None
            in
            Option.bind d ~f:(fun d ->
                List.find_map cl.ex ~f:(fun (y, s) ->
                    if
                      (not (Set.mem (free d) y))
                      || not (Stdlib.( = ) s (Term.sort_of a))
                      || (real && not (Set.equal (free d) (Set.Poly.singleton y)))
                    then None
                    else
                      AffineTerm.extract_term ~exact_coeff:true (y, s) Fn.id d
                      |> Set.to_list
                      |> List.find ~f:(fun t ->
                          if real then Set.is_empty (free t)
                          else not (Set.mem (free t) y))
                      |> Option.map ~f:(fun t ->
                          Common.PhaseTime.event_here
                            (if real then "uchc-fire-real-constant-witness"
                             else "uchc-fire-linear-witness");
                          ([ y ], Map.Poly.singleton y t, []))))
          in
          match var_def a b with
          | Some d -> Some d
          | None -> (
              match var_def b a with
              | Some d -> Some d
              | None -> (
                  match cons_def a b with
                  | Some d -> Some d
                  | None -> (
                      match cons_def b a with
                      | Some d -> Some d
                      | None -> (
                          try lin_def a b
                          with e when not (Common.Timer.is_async e) -> None)))))
      | _ -> None
    in
    let step c =
      match step c with
      | Some d -> Some d
      | None when ite_defs ->
          (* the conjunct is kept: it still says which case holds *)
          List.find_map cl.ex ~f:(fun (y, _) ->
              Option.map (ite_definition y c) ~f:(fun t ->
                  Common.PhaseTime.event_here "uchc-fire-ite-witness";
                  ([ y ], Map.Poly.singleton y t, [ c ])))
      | None -> None
    in
    match
      List.find_map conjuncts ~f:(fun c ->
          Option.map (step c) ~f:(fun d -> (c, d)))
    with
    | None -> cl
    | Some (c, (dropped, sub, added)) ->
        let keep =
          added @ List.filter conjuncts ~f:(fun c' -> not (phys_equal c c'))
        in
        loop (subst_clause sub keep cl dropped)
  in
  ignore is_ex;
  loop cl

(* [split_records cl]: [cl] with each existential variable of an inductive
   datatype that has exactly one constructor [C] replaced by [C(y_1, ..., y_n)]
   over fresh existentials, repeatedly (a field of record sort is split in
   turn).  Exact: every value of such a sort is built by [C].  Why: term
   selection has no case for datatypes, and a record witness would otherwise
   be found one value at a time. *)
let rec split_records cl =
  match
    List.find_map cl.ex ~f:(fun (y, s) ->
        match s with
        | T_dt.SDT dt when Datatype.is_dt dt -> (
            match Datatype.conses_of dt with
            | [ cons ] ->
                let sorts = Datatype.sorts_of_cons dt cons in
                let fresh =
                  List.map sorts ~f:(fun s -> (Ident.mk_fresh_tvar (), s))
                in
                Some
                  ( y,
                    fresh,
                    T_dt.mk_cons dt
                      (Datatype.name_of_cons cons)
                      (Term.of_sort_env fresh) )
            | _ -> None)
        | _ -> None)
  with
  | None -> cl
  | Some (y, fresh, t) ->
      let sub = Map.Poly.singleton y t in
      split_records
        {
          ex =
            List.concat_map cl.ex ~f:(fun (y', s') ->
                if Ident.tvar_equal y y' then fresh else [ (y', s') ]);
          univ = cl.univ;
          constr = Formula.subst sub cl.constr;
          prems =
            List.map cl.prems ~f:(fun p ->
                {
                  p with
                  guard = Formula.subst sub p.guard;
                  args = List.map p.args ~f:(Term.subst sub);
                });
        }

(* [collapse_bounded cl]: [cl] with its universal variables instantiated by
   their finitely many values where the bounded decomposition finds them: a
   premise [g => P(t)] whose guard is [\/_i (z = f_i /\ dom_i)] becomes the
   premises [dom_i => P(t[f_i/z])], and a constraint conjunct [c] mentioning
   a universal becomes [~dom_i] for each branch [(f_i, dom_i)] of [~c]
   (premises [~c => false]).  Exact in every model of the theory: on branch
   [i] the universal is determined, so [forall z] and the instance coincide
   (the one-point rule), and [forall z] distributes over the premises (the
   draft's corollary for a bounded Safe player; Faella and Parlato, AAAI
   2023).  [cl] unchanged when any part mentioning a universal is not
   recognised.  Why: a universal premise makes every query an alternating
   one and its selection point-wise; instantiated, the clause is an ordinary
   one with guarded premises. *)
let collapse_bounded cl =
  if List.is_empty cl.univ then cl
  else
    let univ_names = List.map cl.univ ~f:fst in
    let mentions_univ vars = List.exists univ_names ~f:(Set.mem vars) in
    let pending_of vars =
      List.filter cl.univ ~f:(fun (z, _) -> Set.mem vars z)
    in
    try
      let free, bound =
        List.partition_tf (Formula.conjuncts_list_of cl.constr) ~f:(fun c ->
            not (mentions_univ (Formula.tvs_of c)))
      in
      let bound_constr =
        match bound with
        | [] -> []
        | _ ->
            let what = "a constraint" in
            let neg = Formula.nnf_of (Formula.mk_neg (Formula.and_of bound)) in
            List.concat_map (UchcBranches.dnf ~what neg) ~f:(fun d ->
                let pending = pending_of (Formula.tvs_of (Formula.and_of d)) in
                List.map (UchcBranches.branches ~what pending d)
                  ~f:(fun (_, dom) ->
                    Evaluator.simplify (Formula.mk_neg (Formula.and_of dom))))
      in
      let prems =
        List.concat_map cl.prems ~f:(fun p ->
            let vars =
              Set.union (Formula.tvs_of p.guard)
                (Set.Poly.union_list (List.map p.args ~f:Term.tvs_of))
            in
            let pending = pending_of vars in
            if List.is_empty pending then [ p ]
            else
              let what = "a premise" in
              List.concat_map
                (UchcBranches.dnf ~what (Formula.nnf_of p.guard))
                ~f:(fun d ->
                  List.filter_map (UchcBranches.branches ~what pending d)
                    ~f:(fun (sub, dom) ->
                      let guard = Evaluator.simplify (Formula.and_of dom) in
                      if Formula.is_false guard then None
                      else
                        Some
                          {
                            p with
                            guard;
                            args =
                              List.map p.args ~f:(fun t ->
                                  Evaluator.simplify_term (Term.subst sub t));
                          })))
      in
      let constr = Formula.and_of (free @ bound_constr) in
      if
        mentions_univ (Formula.tvs_of constr)
        || List.exists prems ~f:(fun p ->
            mentions_univ (Formula.tvs_of p.guard)
            || List.exists p.args ~f:(fun t -> mentions_univ (Term.tvs_of t)))
      then cl
      else (
        Common.PhaseTime.event_here "uchc-fire-collapse";
        { cl with univ = []; constr; prems })
    with Common.Refusal.Refused _ -> cl

(* [read_only_arrays cl]: [cl] with each existential array variable [x] that
   occurs only as reads [select x i_1], ..., [select x i_m] (no [i_k]
   mentioning [x]) replaced by fresh existentials [v_1], ..., [v_m] of the
   element sort, with [i_k = i_l => v_k = v_l] for each pair (Ackermann's
   reduction).  Exact in every model of the array theory: given values [v_k]
   agreeing wherever their indices do, the array that stores [v_k] at [i_k]
   over any base reads them back, and conversely the reads of any [x] are
   such values.  Why: term selection has no case for arrays, so a witness read
   at one place was found one array value per round, and each region blocked
   was the point of that array (an auxiliary array whose read the constraint
   pins, [x[0] = b[j]], kept the goal's regions points for the whole budget). *)
let read_only_arrays cl =
  let elim cl (x, s) =
    match s with
    | T_array.SArray (_, se) ->
        let (constr, prems), rs =
          ReadOnlyArrays.replace_reads x se (fun map_t map_f ->
              ( map_f cl.constr,
                List.map cl.prems ~f:(fun p ->
                    { p with guard = map_f p.guard; args = List.map p.args ~f:map_t })
              ))
        in
        let still =
          Set.mem (Formula.tvs_of constr) x
          || List.exists prems ~f:(fun p ->
              Set.mem (Formula.tvs_of p.guard) x
              || List.exists p.args ~f:(fun t -> Set.mem (Term.tvs_of t) x))
        in
        if still then None
        else
          let () = Common.PhaseTime.event_here "uchc-fire-read-only-array" in
          Some
            {
              ex =
                List.concat_map cl.ex ~f:(fun (y, s') ->
                    if Ident.tvar_equal x y then
                      List.map rs ~f:(fun (_, v) -> (v, se))
                    else [ (y, s') ]);
              univ = cl.univ;
              constr = Formula.and_of (constr :: ReadOnlyArrays.ackermann se rs);
              prems;
            }
    | _ -> None
  in
  let rec loop cl =
    match List.find_map cl.ex ~f:(elim cl) with
    | None -> cl
    | Some cl -> loop cl
  in
  loop cl

(* [open_app t]: when [t]'s head is an operation whose value SMT-LIB leaves
   unspecified on part of its domain and [t] is not evidently in the specified
   part, a key naming the operation (two applications with one key denote one
   function of their arguments in each model) and the formula saying that [t]'s
   arguments lie in the specified part.  The operations: an SMT-LIB integer
   division or remainder (Euclidean) and a real division by a divisor that is
   not a nonzero numeral, [seq.nth], and a selector of a datatype with several
   constructors applied to a term that is not built by the selector's own
   constructor.  A division of another rounding mode comes from a C front end
   and is left alone: whether it shares its zero-divisor values with the
   Euclidean one is not an SMT-LIB question. *)
let open_app t =
  let nonzero_int = function
    | Term.FunApp (T_int.Int z, [], _) -> not (Z.equal z Z.zero)
    | _ -> false
  in
  match t with
  | Term.FunApp (T_int.Div Value.Euclidean, [ _; d ], _)
    when not (nonzero_int d) ->
      Some ("div", Formula.neq d (T_int.zero ()))
  | Term.FunApp (T_int.Rem Value.Euclidean, [ _; d ], _)
    when not (nonzero_int d) ->
      Some ("mod", Formula.neq d (T_int.zero ()))
  | Term.FunApp (T_real.RDiv, [ _; d ], _) -> (
      match d with
      | Term.FunApp (T_real.Real q, [], _) when not (Q.equal q Q.zero) -> None
      | _ -> Some ("rdiv", Formula.neq d (T_real.rzero ())))
  | Term.FunApp (T_seq.SqNth se, [ sq; i ], _) ->
      Some
        ( "nth:" ^ Term.str_of_sort se,
          Formula.and_of
            [ Formula.leq (T_int.zero ()) i; Formula.lt i (T_seq.mk_len se sq) ]
        )
  | Term.FunApp (T_dt.DTSel (sel, dt, _), [ arg ], _)
    when List.length (Datatype.conses_of dt) > 1 -> (
      match Datatype.look_up_cons_of_sel dt sel with
      | None -> None
      | Some cons -> (
          let c = Datatype.name_of_cons cons in
          match arg with
          | Term.FunApp (T_dt.DTCons (c', _, _), _, _) when String.equal c c' ->
              None
          | _ ->
              Some
                ( "sel:" ^ sel ^ ":" ^ Datatype.name_of dt,
                  Formula.mk_atom (T_dt.mk_is_cons dt c arg) )))
  | _ -> None

let args_of_app = function Term.FunApp (_, args, _) -> args | _ -> []
let max_witness_cases = 64

(* [split_witness_cases cl]: [cl] as one clause per disjunct of a conjunct
   [D_1 \/ ... \/ D_n] of its constraint that mentions no universal
   variable, when the witnesses of each resulting clause are thereby defined
   ([eliminate_witnesses] removes at least one from every one of them); [[cl]]
   otherwise.  Exact: with [D] free of the universals [z],
   [exists y. forall z. D /\ R] is [exists y. D /\ forall z. R], which is the
   disjunction over [i] of [exists y. D_i /\ forall z. R], and clauses with
   one head are the disjunction of their bodies.  Why: a transition whose
   successor is defined case by case (one equation per variable in each case)
   kept the successor as a witness, because no top-level equation defines it.
   The over-approximation then quantified over it, the closure test became an
   alternating query, and on a finite-state game that query took most of the
   run (about 1 s each, 267 of them in 300 s).
   A disjunction that holds an underspecified application ([open_app]) is
   not split: there it is the guard [in(t) => w = t] of a purified system,
   and a split case [w = t] gave the application back to the clause body
   outside its guard, which the purified system must not have (a refutation
   of it then no longer says anything of the input, and the solve answered
   [unknown] where it had answered [sat]). *)
let mentions_open phi =
  let found = (* global-ok: local to one call *) ref false in
  Formula.iter_term phi ~f:(fun t ->
      if Option.is_some (open_app t) then found := true);
  !found

let split_witness_cases cl =
  if List.is_empty cl.ex then [ cl ]
  else
    let univ = Set.Poly.of_list (List.map cl.univ ~f:fst) in
    let conjuncts = Formula.conjuncts_list_of cl.constr in
    let case_split =
      List.find_map conjuncts ~f:(fun c ->
          match Formula.disjuncts_list_of c with
          | _ :: _ :: _ as ds
            when List.length ds <= max_witness_cases
                 && Set.is_empty (Set.inter (Formula.tvs_of c) univ)
                 && not (mentions_open c) ->
              Some (c, ds)
          | _ -> None)
    in
    match case_split with
    | None -> [ cl ]
    | Some (c, ds) ->
        let rest = List.filter conjuncts ~f:(fun c' -> not (phys_equal c c')) in
        let n = List.length cl.ex in
        let split =
          List.map ds ~f:(fun d ->
              eliminate_witnesses
                { cl with constr = Formula.and_of (d :: rest) })
        in
        if List.for_all split ~f:(fun cl' -> List.length cl'.ex < n) then (
          Common.PhaseTime.with_phase "uchc-split-witness-cases" (fun () -> ());
          split)
        else [ cl ]

(* [fvar_names_of_term t]: the defined functions [t] applies, at any depth
   (binders and embedded formulas included) *)
let fvar_names_of_term t =
  let names = (* global-ok: local to one call *) ref Set.Poly.empty in
  Term.iter_term t ~f:(function
    | Term.FunApp (FVar (v, _, _), _, _) -> names := Set.add !names v
    | _ -> ());
  !names

(* [reachable_defs fenv roots]: the defined functions of [fenv] whose names
   are in [roots] or that the body of one of those applies, transitively *)
let reachable_defs (fenv : FunEnv.t) roots =
  let rec go seen = function
    | [] -> seen
    | v :: rest when Set.mem seen v -> go seen rest
    | v :: rest -> (
        match Map.Poly.find fenv v with
        | None -> go seen rest
        | Some (_, _, body, _, _) ->
            go (Set.add seen v) (Set.to_list (fvar_names_of_term body) @ rest))
  in
  go Set.Poly.empty (Set.to_list roots)

let fvar_names_of_formulas phis =
  Set.Poly.union_list
    (List.map phis ~f:(fun phi ->
         let names = (* global-ok: local to one call *) ref Set.Poly.empty in
         Formula.iter_term phi ~f:(fun t ->
             names := Set.union !names (fvar_names_of_term t));
         !names))

(* [lift_underspecified pvars phis]: [phis] with each ground underspecified
   term -- a division or remainder by zero, [seq.nth] of a literal sequence
   outside its length, a selector applied to another constructor -- replaced by
   a fresh variable, one per term up to simplification, and every application
   of a predicate of [pvars] given those variables as extra trailing arguments;
   and the variables.  The terms are collected from [phis] and from the bodies
   of the defined functions [phis] reach (the global function environment), and
   the replacement is closed under those definitions: each reached definition
   [f] that mentions a lifted term, applies the operation of one at arguments
   that are not ground ([open_app]), or applies such a definition, is replaced
   by a new definition [f'] that takes the variables as extra trailing
   parameters, registered in the function environment, and every application
   of [f] in [phis] and in those bodies by one of [f'] passing them on.  An
   application [op(a)] that [open_app] names, in [phis] or in such a body,
   becomes [ite(a = g_1, u_1, ... ite(a = g_k, u_k, op(a)))] over the lifted
   terms [op(g_i)] of its operation (each [g_i] free of any application
   [open_app] names) with their variables [u_i].
   Why: satisfiability is per model of the theory (for every model, a solution),
   and such a term takes a value fixed by the model.  For a model [M] and
   values [v] of the variables, the lifted system read in [M] at [u = v] is
   the input read in the model [M_v] that agrees with [M] except that each
   lifted term [op(g_i)] takes [v_i] -- clauses and definitions alike, because
   every place where [op] could be applied at [g_i] now reads [u_i] instead.
   So the input holds in every model iff the lifted system, whose predicates
   receive the values as parameters passed through every clause unchanged, has
   a solution for every value of the parameters: both answers carry over.
   Without the closure the definitions kept reading [op] at [g_i] from the
   model while the clauses read [u_i]: a formula equating the two (a defined
   function whose body divides by zero, at the point a clause names) was no
   longer valid, and a formula about a call of such a function at ground
   arguments depended on the model, so the refinement gave up.
   This rests on two assumptions about the terms lifted: distinct terms (after
   simplification) take independent values across the models, and each takes
   every value of its sort in some model, as SMT-LIB leaves an out-of-range
   [seq.nth], a division by zero or a selector of another constructor
   unspecified ([M_v] is then a model of the theory).  A lifted term whose
   arguments still apply an operation [open_app] names gets no guard, and the
   exactness above then holds only where [op] is not applied at its arguments
   elsewhere.  Without the lifting the refinement asked the solver whether a
   formula about such a term held, which depends on the model, and looped or
   gave up.
   The third result pairs each lifted term (simplified) with its variable. *)
let lift_underspecified ~print pvars phis =
  let lifted = (* global-ok: local to one call *) Hashtbl.Poly.create () in
  (* only the shapes SMT-LIB leaves unspecified, listed: a term the evaluator
     merely cannot reduce is not one ([seq.empty] is a specified constant, and
     lifting it to an arbitrary sequence would make the system stronger, the
     unsound direction) *)
  let rec seq_len = function
    | Term.FunApp (T_seq.SqEmpty _, [], _) -> Some 0
    | Term.FunApp (T_seq.SqUnit _, [ _ ], _) -> Some 1
    | Term.FunApp (T_seq.SqConcat _, [ a; b ], _) -> (
        match (seq_len a, seq_len b) with
        | Some m, Some n -> Some (m + n)
        | _ -> None)
    | _ -> None
  in
  let underspecified t =
    Set.is_empty (Term.tvs_of t)
    &&
    match t with
    | Term.FunApp
        ((T_int.Div _ | T_int.Rem _), [ _; Term.FunApp (T_int.Int z, [], _) ], _)
      ->
        Z.equal z Z.zero
    | Term.FunApp (T_real.RDiv, [ _; Term.FunApp (T_real.Real q, [], _) ], _) ->
        Q.equal q Q.zero
    | Term.FunApp (T_seq.SqNth _, [ sq; Term.FunApp (T_int.Int i, [], _) ], _)
      -> (
        match seq_len sq with
        | Some n -> Z.(lt i zero) || Z.(geq i (of_int n))
        | None -> false)
    | Term.FunApp
        ( T_dt.DTSel (sel, dt, _),
          [ Term.FunApp (T_dt.DTCons (c, _, _), _, _) ],
          _ ) -> (
        match Datatype.look_up_cons_of_sel dt sel with
        | Some cons -> not (String.equal (Datatype.name_of_cons cons) c)
        | None -> false)
    | _ -> false
  in
  let lift t =
    if underspecified t then
      let t' = Evaluator.simplify_term t in
      let key = Term.str_of t' in
      let x, s, _ =
        Hashtbl.find_or_add lifted key ~default:(fun () ->
            (Ident.mk_fresh_tvar (), Term.sort_of t', t'))
      in
      Term.mk_var x s
    else t
  in
  let phis =
    List.map phis ~f:(fun phi ->
        Formula.map_term (Formula.elim_let phi) ~f:lift)
  in
  let fenv = get_fenv () in
  let reached = reachable_defs fenv (fvar_names_of_formulas phis) in
  let bodies =
    Set.to_list reached
    |> List.map ~f:(fun v ->
        let params, ret, body, is_rec, _ = Map.Poly.find_exn fenv v in
        (v, (params, ret, Term.map_term true body ~f:lift, is_rec)))
  in
  let terms = Hashtbl.data lifted in
  let us = List.map terms ~f:(fun (x, s, _) -> (x, s)) in
  let terms = List.map terms ~f:(fun (x, s, t) -> (t, x, s)) in
  if List.is_empty us then (phis, [], [])
  else
    let extra_sorts = List.map us ~f:snd in
    let extra_args = Term.of_sort_env us in
    let term_has_open t =
      let found = (* global-ok: local to one call *) ref false in
      Term.iter_term t ~f:(fun t' ->
          if Option.is_some (open_app t') then found := true);
      !found
    in
    (* by operation key: the lifted terms' arguments and variables *)
    let guards =
      List.filter_map terms ~f:(fun (t, x, s) ->
          match open_app t with
          | Some (k, _) when not (List.exists (args_of_app t) ~f:term_has_open)
            ->
              Some (k, (args_of_app t, Term.mk_var x s))
          | _ -> None)
    in
    let guarded t =
      match open_app t with
      | None -> None
      | Some (k, _) -> (
          match
            List.filter_map guards ~f:(fun (k', g) ->
                if String.equal k k' then Some g else None)
          with
          | [] -> None
          | gs ->
              let args = args_of_app t in
              print
              @@ lazy
                   (sprintf
                      "[uchc] guarded an open application at a lifted point: %s"
                      (Term.str_of t));
              Some
                (List.fold_right gs ~init:t ~f:(fun (gargs, u) acc ->
                     T_bool.ifte
                       (Formula.and_of (List.map2_exn args gargs ~f:Formula.eq))
                       u acc)))
    in
    let needs = (* global-ok: local to one call *) Hashtbl.Poly.create () in
    List.iter bodies ~f:(fun (v, (_, _, body, _)) ->
        let own = (* global-ok: local to one call *) ref false in
        Term.iter_term body ~f:(fun t ->
            match t with
            | Term.Var (x, _, _)
              when List.Assoc.mem us ~equal:Ident.tvar_equal x ->
                own := true
            | _ -> if Option.is_some (guarded t) then own := true);
        if !own then Hashtbl.set needs ~key:v ~data:());
    let rec close () =
      let changed =
        List.fold bodies ~init:false ~f:(fun changed (v, (_, _, body, _)) ->
            if Hashtbl.mem needs v then changed
            else if Set.exists (fvar_names_of_term body) ~f:(Hashtbl.mem needs)
            then (
              Hashtbl.set needs ~key:v ~data:();
              true)
            else changed)
      in
      if changed then close ()
    in
    close ();
    let renamed =
      Hashtbl.keys needs
      |> List.map ~f:(fun (Ident.Tvar n as v) ->
          (v, Ident.mk_fresh_tvar ~prefix:(Some (n ^ "_lifted")) ()))
      |> Map.Poly.of_alist_exn
    in
    (* bottom-up, so a guard's own arguments are already rewritten; the
       guards' [then] branches are variables and their conditions compare the
       arguments with ground terms, so nothing they add is rewritten again *)
    let rewrite_node t =
      match t with
      | Term.FunApp (FVar (v, sorts, ret), args, info) -> (
          match Map.Poly.find renamed v with
          | Some v' ->
              Term.mk_fsym_app ~info
                (FVar (v', sorts @ extra_sorts, ret))
                (args @ extra_args)
          | None -> t)
      | _ -> Option.value (guarded t) ~default:t
    in
    let rewrite t = Term.map_term true t ~f:rewrite_node in
    let defs =
      List.filter_map bodies ~f:(fun (v, (params, ret, body, is_rec)) ->
          Option.map (Map.Poly.find renamed v) ~f:(fun v' ->
              (v', (params @ us, ret, rewrite body, is_rec, Formula.mk_true ()))))
    in
    if not (List.is_empty defs) then update_fenv (Map.Poly.of_alist_exn defs);
    List.iter defs ~f:(fun (v', (params, _, body, _, _)) ->
        print
        @@ lazy
             (sprintf "[uchc] lifted into the definition %s(%s) = %s"
                (Ident.name_of_tvar v')
                (String.concat ~sep:","
                   (List.map params ~f:(fun (x, _) -> Ident.name_of_tvar x)))
                (Term.str_of body)));
    ( List.map phis ~f:(fun phi ->
          Formula.map_atom (Formula.map_term phi ~f:rewrite_node) ~f:(function
            | Atom.App (Predicate.Var (p, sorts), args, _) when Set.mem pvars p
              ->
                Formula.mk_atom
                  (Atom.mk_pvar_app p (sorts @ extra_sorts) (args @ extra_args))
            | atm -> Formula.mk_atom atm)),
      us,
      terms )

(* [map_open senv matrix ~f]: [matrix] with each application [t] that
   [open_app] names (with its key and range condition), whose variables are
   all free in [matrix] or in [senv] and not none, replaced by [f t key
   in_range]; bottom-up, so [t]'s own arguments are already replaced.  A
   quantifier, a [let] and an array lambda are not entered (a variable they
   bind is not the clause's), an embedded formula (an [ite] condition) is. *)
let map_open senv matrix ~f =
  let scope =
    Set.union (Set.Poly.of_list (List.map senv ~f:fst)) (Formula.tvs_of matrix)
  in
  let rec term t =
    match t with
    | Term.Var _ | Term.LetTerm _ -> t
    | Term.FunApp (T_bool.Formula phi, [], info) ->
        Term.mk_fsym_app ~info (T_bool.Formula (formula phi)) []
    | Term.FunApp ((T_array.ALambda _ | T_bool.Formula _), _, _) -> t
    | Term.FunApp (fsym, args, info) -> (
        let t = Term.mk_fsym_app ~info fsym (List.map args ~f:term) in
        let tvs = Term.tvs_of t in
        match open_app t with
        | Some (key, in_range)
          when (not (Set.is_empty tvs)) && Set.is_subset tvs ~of_:scope ->
            f t key in_range
        | _ -> t)
  and formula phi =
    match phi with
    | Formula.Atom (Atom.App (pred, args, i), info) -> (
        match pred with
        | Predicate.Fixpoint _ -> phi
        | _ ->
            Formula.mk_atom ~info
              (Atom.mk_app ~info:i pred (List.map args ~f:term)))
    | Formula.Atom _ -> phi
    | Formula.UnaryOp (op, phi1, info) ->
        Formula.mk_unop ~info op (formula phi1)
    | Formula.BinaryOp (op, phi1, phi2, info) ->
        Formula.mk_binop ~info op (formula phi1) (formula phi2)
    | Formula.Bind _ | Formula.LetRec _ | Formula.LetFormula _ -> phi
  in
  formula matrix

(* [has_open_left phi]: whether [phi], binders and embedded formulas
   included, still has an application that [open_app] names and that is not
   ground with a value the evaluator finds (an in-range [seq.nth] of a literal
   sequence is evaluated away; an application at a variable is not) *)
let has_open_left phi =
  let found = (* global-ok: local to one call *) ref false in
  let check t =
    match open_app t with
    | None -> ()
    | Some _ ->
        if not (Set.is_empty (Term.tvs_of t)) then found := true
        else
          let t' =
            try Evaluator.simplify_term t
            with e when not (Common.Timer.is_async e) -> t
          in
          if Option.is_some (open_app t') then found := true
  in
  Formula.iter_term phi ~f:check;
  !found

(* [fenv_has_open phis]: whether the body of a defined function that [phis]
   reach (applied in [phis] or in the body of one reached) has an application
   that [open_app] names: its value would move with the model built for a
   refutation of a purified system (see [solve_assertions]).  A definition
   nothing reaches is not asked: no instance of a derivation mentions it, so
   changing the model where only it reads cannot falsify one; this matters
   since [lift_underspecified] leaves the definition it replaces in the
   function environment. *)
let fenv_has_open phis =
  let fenv = get_fenv () in
  Set.exists
    (reachable_defs fenv (fvar_names_of_formulas phis))
    ~f:(fun v ->
      match Map.Poly.find fenv v with
      | None -> false
      | Some (_, _, body, _, _) ->
          let found = (* global-ok: local to one call *) ref false in
          Term.iter_term body ~f:(fun t ->
              if Option.is_some (open_app t) then found := true);
          !found)

(* [purify_open lifted phis]: each assertion of [phis] (a closed formula
   [forall v. matrix]) with every application [t] that [open_app] names, whose
   variables are all the clause's own (not bound inside the matrix), replaced
   by a fresh variable [w], and the matrix [M] replaced by
   [D => M[w/t]], where [D] holds for each such [t] the definition
   [in_range(t) => w = t] and for each two of one operation the
   congruence [args = args' => w = w'] (Ackermann's reduction), also against
   the ground terms [lifted_underspecified] made parameters ([lifted]:
   term, variable, sort); whether the assertion had such a term; and whether
   an application [open_app] names is left in the result outside [D] (under a
   binder, see [has_open_left]).  The variables [w] are left free, so the
   clause quantifies them universally.
   Why it is sound for a satisfiable answer: in a model of the theory each
   such application has a value, and taking it for [w] meets [D], so every
   instance of an assertion in that model is an instance of the result; a
   solution of the result is therefore one of [phis] in every model, the
   definition of satisfiability.  The converse fails: an assertion used twice
   in a refutation may choose two values for one application, so a refutation
   of the result is one of [phis] only when it uses at most one instance of an
   assertion that had such a term (see [open_instances]) and no application
   [open_app] names is left anywhere else (the body of a defined function the
   assertions reach included, see [fenv_has_open]): then the model that agrees with the refuting one except that
   the operations take the chosen values at that instance's points is a model
   of the theory (SMT-LIB fixes nothing of these values, and [D]'s congruences
   make the choices a function), every other instance of the refutation means
   the same in it, and the one instance becomes an instance of [phis].
   Applications under a binder of the matrix are left as they are. *)
let purify_open lifted phis =
  List.map phis ~f:(fun phi ->
      let senv, matrix = strip_forall phi in
      let defs = (* global-ok: local to one call *) ref [] in
      let matrix' =
        map_open senv matrix ~f:(fun t key in_range ->
            let str = Term.str_of t in
            match
              List.find !defs ~f:(fun (_, s, _, _, _) -> String.equal s str)
            with
            | Some (_, _, w, _, _) -> w
            | None ->
                let w = Term.mk_var (Ident.mk_fresh_tvar ()) (Term.sort_of t) in
                defs := (key, str, w, t, in_range) :: !defs;
                w)
      in
      let defs = List.rev !defs in
      if List.is_empty defs then (phi, false, has_open_left phi)
      else
        let congruent (args, w) (args', w') =
          Formula.or_of
            (List.map2_exn args args' ~f:Formula.neq @ [ Formula.eq w w' ])
        in
        let rec pairs = function
          | [] -> []
          | (k, _, w, t, _) :: rest ->
              List.filter_map rest ~f:(fun (k', _, w', t', _) ->
                  if String.equal k k' then
                    Some (congruent (args_of_app t, w) (args_of_app t', w'))
                  else None)
              @ pairs rest
        in
        let with_lifted =
          List.concat_map defs ~f:(fun (k, _, w, t, _) ->
              List.filter_map lifted ~f:(fun (t', x, s) ->
                  match open_app t' with
                  | Some (k', _) when String.equal k k' ->
                      Some
                        (congruent
                           (args_of_app t, w)
                           (args_of_app t', Term.mk_var x s))
                  | _ -> None))
        in
        let d =
          List.map defs ~f:(fun (_, _, w, t, in_range) ->
              Formula.mk_imply in_range (Formula.eq w t))
          @ pairs defs @ with_lifted
        in
        ( Formula.mk_forall_if_bounded senv
            (Formula.mk_imply (Formula.and_of d) matrix'),
          true,
          has_open_left matrix' ))

(* [open_instances pvars phis]: an upper bound, capped at 2, on the number of
   instances of a marked assertion of [phis] (pairs of a closed assertion and a
   mark) that a derivation of a goal (an assertion without a positive predicate
   occurrence) uses.  Per assertion, its own mark plus each other predicate
   occurrence's bound for its predicate, doubled when the occurrence lies under
   a binder (a universal premise has many instances); per predicate, the
   largest over the assertions whose head it is; the least fixpoint of these
   equations, which the cap makes finite.  A cycle through a marked assertion
   reaches the cap. *)
let open_instances pvars phis =
  let entries =
    List.map phis ~f:(fun (phi, marked) ->
        let _, matrix =
          strip_forall (Formula.aconv_tvar (Formula.elim_let phi))
        in
        let _, disjuncts = top_disjuncts (Formula.nnf_of matrix) in
        let head, rest =
          match
            List.partition_tf disjuncts ~f:(fun d ->
                Option.is_some (pred_app_of pvars d))
          with
          | [ h ], rest -> (Option.map (pred_app_of pvars h) ~f:fst, rest)
          | hs, rest -> (None, hs @ rest)
        in
        let occs = (* global-ok: local to one call *) ref [] in
        let rec go under = function
          | Formula.Atom (Atom.App (Predicate.Var (p, _), _, _), _)
            when Set.mem pvars p ->
              occs := (p, if under then 2 else 1) :: !occs
          | Formula.UnaryOp (_, phi, _) -> go under phi
          | Formula.BinaryOp (_, phi1, phi2, _) ->
              go under phi1;
              go under phi2
          | Formula.Bind (_, _, phi, _) -> go true phi
          | Formula.LetRec (_, phi, _) -> go true phi
          | Formula.LetFormula (_, _, _, phi, _) -> go true phi
          | _ -> ()
        in
        List.iter rest ~f:(go false);
        (head, (if marked then 1 else 0), !occs))
  in
  let bound = (* global-ok: local to one call *) Hashtbl.Poly.create () in
  let get key = Option.value ~default:0 (Hashtbl.find bound key) in
  let rec fix () =
    let changed =
      List.fold entries ~init:false ~f:(fun changed (head, own, occs) ->
          let v =
            min 2
              (List.fold occs ~init:own ~f:(fun acc (q, m) ->
                   acc + (m * get (Some (Ident.name_of_pvar q)))))
          in
          let key = Option.map head ~f:Ident.name_of_pvar in
          if v > get key then (
            Hashtbl.set bound ~key ~data:v;
            true)
          else changed)
    in
    if changed then fix ()
  in
  fix ();
  get None

(* [system_of phis exi_senv]: the predicates of the assertions [phis] (each a
   closed formula [forall v. body => head], [head] a predicate application or
   a predicate-free formula) with a fresh nullary goal predicate, which holds
   in the least solution exactly when the assertions are unsatisfiable.
   [exi_senv] names the predicates.  Refuses outside the clause class.
   [flat]: a disjunction under a universal is named as a whole (one fresh
   predicate, one clause per alternative) rather than per binary node; the
   least solution is the same, the derivation heights are not.
   [ite_defs]: passed to [eliminate_witnesses]. *)
let system_of ?(purify = false) ?(flat = false) ?(ite_defs = false) ~print phis
    (exi_senv : sort_env_map) =
  let pvars =
    Set.Poly.map ~f:(fun (Ident.Tvar n) -> Ident.Pvar n) (Map.key_set exi_senv)
  in
  let phis, lifted, lifted_terms = lift_underspecified ~print pvars phis in
  List.iter lifted ~f:(fun (x, s) ->
      print
      @@ lazy
           (sprintf
              "[uchc] lifted an underspecified term to the parameter %s:%s"
              (Ident.name_of_tvar x) (Term.str_of_sort s)));
  let phis, open_bound =
    if not purify then (phis, None)
    else
      let marked =
        purify_open lifted_terms
          (List.map phis ~f:(fun phi ->
               Formula.aconv_tvar @@ Formula.elim_let phi))
      in
      if not (List.exists marked ~f:(fun (_, m, _) -> m)) then (phis, None)
      else (
        List.iter marked ~f:(fun (phi, m, _) ->
            if m then
              print
              @@ lazy
                   ("[uchc] purified open applications: " ^ Formula.str_of phi));
        let left =
          List.exists marked ~f:(fun (_, _, r) -> r) || fenv_has_open phis
        in
        if left then
          print
          @@ lazy
               "[uchc] an open application is left under a binder or in a \
                defined function: a refutation of the purified system is not \
                one of the input";
        ( List.map marked ~f:(fun (phi, _, _) -> phi),
          Some
            (if left then 2
             else
               open_instances pvars
                 (List.map marked ~f:(fun (phi, m, _) -> (phi, m)))) ))
  in
  let goal = Ident.mk_fresh_pvar () in
  let params = (* global-ok: local to one call *) Hashtbl.Poly.create () in
  let params_of p sorts =
    Hashtbl.find_or_add params p ~default:(fun () ->
        List.map sorts ~f:(fun s -> (Ident.mk_fresh_tvar (), s)))
  in
  let bodies = (* global-ok: local to one call *) Hashtbl.Poly.create () in
  let add p body = Hashtbl.add_multi bodies ~key:p ~data:body in
  List.iter phis ~f:(fun phi ->
      let phi = Formula.aconv_tvar @@ Formula.elim_let phi in
      let senv, matrix = strip_forall phi in
      (* the predicates are in [exi_senv]; every other free variable is a
         variable of the clause *)
      let free =
        List.filter
          (Set.to_list (Formula.sort_env_of matrix))
          ~f:(fun (x, _) ->
            (not (List.Assoc.mem senv ~equal:Ident.tvar_equal x))
            && not (Map.Poly.mem exi_senv x))
      in
      let lifted, disjuncts = top_disjuncts (Formula.nnf_of matrix) in
      let vars = senv @ free @ lifted in
      let heads, rest =
        List.partition_map disjuncts ~f:(fun d ->
            match pred_app_of pvars d with
            | Some (p, args) -> First (p, args, d)
            | None -> Second d)
      in
      let body = Formula.nnf_of (Formula.mk_neg (Formula.or_of rest)) in
      match heads with
      | [] -> add goal (Formula.mk_exists_if_bounded vars body)
      | [ (p, args, atom) ] ->
          let sorts =
            match atom with
            | Formula.Atom (Atom.App (Predicate.Var (_, sorts), _, _), _) ->
                sorts
            | _ -> assert false
          in
          let xs = params_of p sorts in
          (* an argument that is a clause variable not seen at an earlier
             argument is renamed to the parameter (the one-point rule:
             [exists v. x = v /\ phi(v)] is [phi(x)]); the others are bound by
             an equality.  Without the renaming the parameter's value would
             reach the clause only through a witness, which the refinement
             can only discover by blocking every other value. *)
          let ren, eqs =
            List.fold2_exn xs args ~init:(Map.Poly.empty, [])
              ~f:(fun (ren, eqs) (x, s) t ->
                match t with
                | Term.Var (v, _, _)
                  when List.Assoc.mem vars ~equal:Ident.tvar_equal v
                       && not (Map.Poly.mem ren v) ->
                    (Map.Poly.set ren ~key:v ~data:(Term.mk_var x s), eqs)
                | _ -> (ren, Formula.eq (Term.mk_var x s) t :: eqs))
          in
          let vars =
            List.filter vars ~f:(fun (v, _) -> not (Map.Poly.mem ren v))
          in
          let eqs = List.rev_map eqs ~f:(Formula.subst ren) in
          add p
            (Formula.mk_exists_if_bounded vars
               (Formula.subst ren (Formula.and_of (eqs @ [ body ]))))
      | _ ->
          refuse
            "an assertion with more than one positive predicate occurrence: %s"
            (Formula.str_of phi));
  Hashtbl.set params ~key:goal ~data:[];
  (* predicates no clause defines are empty in the least solution; they still
     need parameters and an entry *)
  Set.iter pvars ~f:(fun p ->
      if not (Hashtbl.mem params p) then
        match Map.Poly.find exi_senv (Ident.pvar_to_tvar p) with
        | Some s ->
            let args, _ = Sort.args_ret_of s in
            ignore (params_of p (args @ List.map lifted ~f:snd))
        | None -> ());
  (* An existential with a predicate occurrence under a universal (the
     alternation [forall y. safe(x, y) => exists z. reach(y, z) /\ A(z)] of a
     reachability game's least fixpoint) is named by a fresh predicate [R] over
     its free variables, with the definition [R(fv) <= exists z. phi] as a
     clause of its own.  For least fixpoints this changes no solution: [R]'s
     least interpretation is the subformula's meaning, and the subformula
     occurs positively.  Without it such a body is outside the class. *)
  let pvars = (* global-ok: local to one call *) ref pvars in
  (* the fresh predicates naming a disjunction under a universal *)
  let moves = (* global-ok: local to one call *) ref Set.Poly.empty in
  (* [named what phi]: the atom [R(fv)] for a fresh [R] whose definition
     [R(fv) <= phi] is added as a clause of its own *)
  let rec named ?(move = false) what phi =
    let fv =
      Set.to_list (Formula.sort_env_of phi)
      |> List.filter ~f:(fun (x, _) ->
          not (Set.mem !pvars (Ident.tvar_to_pvar x)))
    in
    let r = Ident.mk_fresh_pvar () in
    if move then moves := Set.add !moves r;
    let xs = params_of r (List.map fv ~f:snd) in
    let sub =
      Map.Poly.of_alist_exn
      @@ List.map2_exn fv xs ~f:(fun (x, _) (x', s) -> (x, Term.mk_var x' s))
    in
    pvars := Set.add !pvars r;
    add r (name false (Formula.subst sub phi));
    print
    @@ lazy
         (sprintf "[uchc] named %s under a universal by %s" what
            (Ident.name_of_pvar r));
    Formula.mk_atom
      (Atom.mk_pvar_app r (List.map fv ~f:snd) (Term.of_sort_env fv))
  (* A disjunction under a universal with a predicate occurrence on both
     sides (a move of the existential player among several, [forall y. g =>
     P(x + y) \/ P(x - y)]) is named the same way: its conjunctive form has
     a clause with two predicate occurrences, outside the Horn fragment, while
     [R(fv) <= phi_1] and [R(fv) <= phi_2] are two clauses of the class, and
     [R]'s least interpretation is the disjunction's meaning. *)
  and name under phi =
    match phi with
    | Formula.Bind (Exists, _, body, _) when under && has_pred !pvars body ->
        named "an existential" phi
    (* an existential without a predicate occurrence under a universal (a
       constraint with alternation, [forall y. exists a. c(y, a)]) is named
       too: the argument is the same, and the clause class needs a
       quantifier-free constraint under its universal *)
    | Formula.Bind (Exists, _, _, _)
      when under
           && Option.is_none (Sys.getenv "COAR_UCHC_NO_NAME_DISJUNCTION") ->
        named "an existential constraint" phi
    | Formula.Bind (Forall, senv, body, _) ->
        Formula.mk_bind Forall senv (name true body)
    | Formula.Bind (Exists, senv, body, _) ->
        Formula.mk_bind Exists senv (name under body)
    | Formula.BinaryOp (And, a, b, _) ->
        Formula.mk_and (name under a) (name under b)
    | Formula.BinaryOp (Or, _, _, _) when flat ->
        (* the alternatives of the whole [\/]-tree, each named first (an
           alternative's existential becomes an atom); one name for the
           tree, so that each alternative is one clause of [R] and a move
           costs one level whatever the number of alternatives.  A nested
           [R2 <= R1 \/ c], [R1 <= a \/ b] has the same least solution but
           derives [c]'s states one level later than [a]'s. *)
        let rec alternatives acc = function
          | Formula.BinaryOp (Or, a, b, _) -> alternatives (alternatives acc b) a
          | phi -> phi :: acc
        in
        let ds = List.map (alternatives [] phi) ~f:(name under) in
        if
          under
          && List.count ds ~f:(has_pred !pvars) >= 2
          && Option.is_none (Sys.getenv "COAR_UCHC_NO_NAME_DISJUNCTION")
        then
          named ~move:true
            (sprintf "a disjunction of %d alternatives"
               (List.count ds ~f:(has_pred !pvars)))
            (Formula.or_of ds)
        else Formula.or_of ds
    | Formula.BinaryOp (Or, a, b, _) ->
        (* the sides are named first: a side's existential becomes an atom *)
        let a = name under a and b = name under b in
        if
          under && has_pred !pvars a && has_pred !pvars b
          && Option.is_none (Sys.getenv "COAR_UCHC_NO_NAME_DISJUNCTION")
        then
          named ~move:true "a disjunction of predicate occurrences"
            (Formula.mk_or a b)
        else Formula.mk_or a b
    | _ -> phi
  in
  List.iter (Hashtbl.to_alist bodies) ~f:(fun (p, bs) ->
      Hashtbl.set bodies ~key:p
        ~data:
          (List.map bs ~f:(fun b ->
               name false (Formula.nnf_of (Formula.aconv_tvar b)))));
  let pvars = !pvars in
  let preds =
    Hashtbl.to_alist params
    |> List.map ~f:(fun (p, params) ->
        let clauses =
          Hashtbl.find_multi bodies p
          |> List.concat_map ~f:(fun body ->
              disjuncts_of pvars (Formula.nnf_of (Formula.aconv_tvar body)))
          |> List.map ~f:(fun cl ->
              if Option.is_some (Sys.getenv "COAR_UCHC_COLLAPSE") then
                collapse_bounded cl
              else cl)
          |> List.map ~f:read_only_arrays
          |> List.concat_map ~f:split_witness_cases
          |> List.map ~f:(eliminate_witnesses ~ite_defs)
          |> List.map ~f:split_records
          |> List.map ~f:(fun cl ->
              {
                cl with
                constr = Evaluator.simplify cl.constr;
                prems =
                  List.map cl.prems ~f:(fun p ->
                      { p with guard = Evaluator.simplify p.guard });
              })
          |> Array.of_list
        in
        (p, { name = p; params; clauses; move = Set.mem !moves p }))
    |> Map.Poly.of_alist_exn
  in
  Map.Poly.iteri preds ~f:(fun ~key:p ~data:pr ->
      Array.iteri pr.clauses ~f:(fun ci cl ->
          print
          @@ lazy
               (sprintf "[uchc] %s%s clause %d: %s" (Ident.name_of_pvar p)
                  (if Ident.pvar_equal p goal then " (goal)" else "")
                  ci
                  (str_of_clause pr.params cl))));
  (preds, goal, open_bound)

(** {6 Frames} *)

(* Why a lemma of an over-approximation is valid, which says whether it also
   holds one level up.  [Level_free]: valid at every level, because its pairs
   fail the clause's constraint, which no level changes, or because they send
   a premise into a region of a family disjoint from the over-approximation
   by such lemmas alone (see [inductive_region]).  [Outside (q, r)]: its pairs send an active premise
   into the region [r] over [q]'s parameters, valid at level [j] while [r] is
   disjoint from [Over(q, j-1)].  [Opaque]: an exact copy of a lower level,
   never moved. *)
type reason = Level_free | Outside of Ident.pvar * Formula.t | Opaque

type lemma = {
  id : int;
  keep : Formula.t;  (** over the clause's parameters and witnesses *)
  wvars : sort_env_list;  (** its existential variables *)
  reason : reason;
}

(* [ofml] is the conjunction of the [keep]s of [lemmas], [owit] the union of
   their [wvars]; [ids] is the set of the [id]s of [lemmas] and [nlem] the
   length of [lemmas], kept beside the list so that membership and the
   frame's version ([over_version]) are not read by walking it: on a
   termination problem whose frames held tens of thousands of lemmas, the
   list scans of propagation and of the syntactic closure test were a large
   share of the time no phase accounted for.  Both are functions of
   [lemmas], so every test reading them answers as the scan did. *)
type oframe = {
  owit : sort_env_list;
  ofml : Formula.t;
  lemmas : lemma list;
  ids : Core.Int.Set.t;
  nlem : int;
}
type uframe = { uvars : sort_env_list; ufml : Formula.t }

type state = {
  preds : (Ident.pvar, pred) Map.Poly.t;
  goal : Ident.pvar;
  over : (string * int * int, oframe) Hashtbl.t;
  under : (string * int * int, uframe) Hashtbl.t;
  level_free : (string * int, lemma list) Hashtbl.t;
      (** the [Level_free] lemmas of a clause, which every level holds *)
  mutable next_id : int;
  outside : (string * int, Formula.t list) Hashtbl.t;
      (** cubes found outside [Over(q, j)], by [(q, j)]: each stays outside,
          since a frame only shrinks, so a later state inside one reuses it *)
  push_failed : (int * int, int) Hashtbl.t;
      (** [(lemma id, level)] of a failed push, with the version of the lower
          level it was tested against *)
  prop_sessions : (string * int, Formula.t) Query.Kept.t;
      (** the propagation's sessions, by [(q, j mod 2)], each holding some
          [Over(q, j)] with the version [over_version * 65536 + j] *)
  monotone : (string, unit) Hashtbl.t;
      (** the predicates whose frames are kept monotone (see [is_monotone]) *)
  cube_session : Query.Session.t Lazy.t;
      (** the solver session [cube_avoiding] asserts its formula in, once per
          cube, its literal sets then asked as extensions; its conversion memo
          lives as long as the solve. Created on first use: a solve that never
          asks it (a real-valued game) creates no context for it *)
  directions : (string, Term.t list) Hashtbl.t;
      (** by predicate: the linear real terms over its parameters read off the
          clauses (see [real_directions]) *)
  closure_memo : (string * int * int list, int list * bool) Hashtbl.t;
      (** by [(p, j, levels)]: a decided closure query [Q => Over(p, j-1)],
          [Q] the conjunction of [Over(p, j')] over the upper [levels] left
          after the syntactic filter (see [included]), with the versions
          ([over_version]) of level [j-1] and of each level of [levels] it was
          asked at *)
  closure_shared_memo : (string * int, (int * int) * bool) Hashtbl.t;
      (** by [(p, j)]: the answer of the clause-wise test of [included] (every
          [O(p, j, c) => O(p, j-1, c)] with shared witnesses), with the
          versions of levels [j-1] and [j] it was asked at *)
  mutable in_ctg : bool;
      (** a refinement called on a counterexample to generalisation is
          running: regions found inside it take no counterexamples of their
          own (depth 1) *)
  dig_since : (string * int * string, int) Hashtbl.t;
      (** by [(q, j, printed state)] ([uchc_blame_dig_reuse]): the lemma id
          the first dig of that state began at within the current depth;
          emptied at every depth *)
  alt_backoff : (string * int, int * int * int) Hashtbl.t;
      (** by [(q, ci)] ([uchc_blame_alternative_backoff]): the value of
          [lf_regions] at the clause's last alternative opportunity, its
          consecutive misses, and how many opportunities are still to skip *)
  alt_asked : (string * int * int * string, unit) Hashtbl.t;
      (** [(q, j, ci, printed state)] ([uchc_blame_alternative_once]): an
          alternative was asked there within the current depth; emptied at
          every depth *)
  alt_region_asked : (string * int * string * string * string, unit) Hashtbl.t;
      (** [(q, j, printed state, p, printed region)]
          ([uchc_blame_alternative_sibling_once]): an alternative was asked
          there, at some clause of [q], for a premise over [p] lost in that
          region, within the current depth; emptied at every depth *)
  alt_lemmas : (int, unit) Hashtbl.t;
      (** the ids of the lemmas other than [Level_free] ones added while an
          alternative was open ([alt_nest > 0]); read only with
          [uchc_blame_alternative_private] *)
  mutable hide_alt : bool;
      (** [uchc_blame_alternative_private]: while set, [over_parts] (and so
          [over_at]) reads each frame without the lemmas of [alt_lemmas];
          set only around the region search of a premise lost outside every
          alternative *)
  blamed : (string * int * string * int, unit) Hashtbl.t;
      (** [(q, ci, p, j)] ([uchc_blame_alternative_recurrent]): a premise
          over [p] of clause [ci] of [q] lost at level [j] in a region not
          generalised to every level *)
  mutable lf_regions : int;
      (** how many regions have had their lemmas added at every level by a
          blame (a lose region generalised, an inductive obligation region,
          a family found level-free) *)
  mutable alt_time : float;
      (** processor seconds spent under closed alternatives
          ([uchc_blame_alternatives]): their universal choices and the
          refinements, blocks and generalisations of the premises met under
          them; an alternative nested in another counts once, in the
          outermost *)
  mutable alt_nest : int;
      (** how many alternatives are open on the stack *)
  mutable alt_open : float;
      (** processor time at which the outermost open alternative began *)
  alt_clock0 : float;
      (** processor time when this state was made *)
  blame_prefs : (string * int, Formula.t list) Hashtbl.t;
      (** by [(q, ci)] ([uchc_blame_preference]): at most two formulas over
          clause [ci]'s variables, each [~(g /\ r(args))] for a premise that
          lost in a region [r] not generalised to every level, newest first *)
  failed_searches : (string, int * int) Hashtbl.t;
      (** by predicate ([uchc_constant_search_fail_cap]): the count of
          level-free lemmas at its last failed constant search, and how many
          searches have failed since that count was reached *)
  failed_consts : (string * string, int) Hashtbl.t;
      (** by [(q, vector)] ([uchc_constant_search_memo]): the constant vectors
          a failed constant search of [q] passed through, each printed as its
          faces [d <= c] (directions by their printed form, so the key does not
          depend on the search's fresh constant names), with the count of
          level-free lemmas the search read *)
  won_states :
    (string, (Term.t list * (string, Q.t option) Hashtbl.t) list) Hashtbl.t;
      (** by predicate ([uchc_constant_search_won_prune]): the states at which
          a refinement of it answered [Win] (so each lies in some level of
          the predicate), each with its memo of the values of directions
          (by their printed form) at it *)
  won_seen : (string * string, unit) Hashtbl.t;
      (** the keys [(q, printed state)] of [won_states], against duplicates *)
  win_memo : (string * int * int * string, Formula.t * bool) Hashtbl.t;
      (** by [(q, j, ci, state)] ([uchc_win_first_choice]): whether
          [forall z. U(q,j,ci)] held at the state, with the [ufml] it was
          asked of; a [true] stays true (an under-approximation only grows),
          a [false] is reused only while [ufml] is physically the same *)
  family_model_selections : int;
      (** [uchc_family_model_selections]: how many instances [family] reads
          off models per premise (0: none) *)
  family_model_misses : (string * int * int * string, int * int) Hashtbl.t;
      (** by premise [(p, ci, pi, target)] of [family]'s model selections:
          [(m, s)], the number [m] of consecutive generalisations in which
          the premise gave no instance, and the number [s] of further
          generalisations that skip it *)
}

let key p j ci = (Ident.name_of_pvar p, j, ci)

let get_over st p j ci =
  Hashtbl.find_or_add st.over (key p j ci) ~default:(fun () ->
      let lemmas =
        Option.value ~default:[]
          (Hashtbl.find st.level_free (Ident.name_of_pvar p, ci))
      in
      {
        owit = [];
        ofml = Formula.and_of (List.map lemmas ~f:(fun l -> l.keep));
        lemmas;
        ids = Core.Int.Set.of_list (List.map lemmas ~f:(fun l -> l.id));
        nlem = List.length lemmas;
      })

(* the initial under-approximation: the constraint with every premise
   inactive, which implies the matrix at any level *)
let get_under st p j ci =
  Hashtbl.find_or_add st.under (key p j ci) ~default:(fun () ->
      let cl = (Map.Poly.find_exn st.preds p).clauses.(ci) in
      {
        uvars = [];
        ufml =
          Formula.and_of
            (cl.constr
            :: List.map cl.prems ~f:(fun pr -> Formula.mk_neg pr.guard));
      })

let freshen senv =
  let ren = List.map senv ~f:(fun (x, s) -> (x, Ident.mk_fresh_tvar (), s)) in
  ( List.map ren ~f:(fun (_, x', s) -> (x', s)),
    Map.Poly.of_alist_reduce ~f:(fun a _ -> a)
    @@ List.map ren ~f:(fun (x, x', s) -> (x, Term.mk_var x' s)) )

let subst_params pr ts =
  Map.Poly.of_alist_exn (List.map2_exn pr.params ts ~f:(fun (x, _) t -> (x, t)))

(* [over_at st q j ts]: [Over(q, j)(ts)] as [(vars, phi)] with [phi]
   quantifier-free and [Over(q, j)(ts) = exists vars. phi], the variables fresh *)
(* [over_parts st q j ts]: for each clause [ci] of [q], [(vars, sub, phi)]
   with [exists vars. phi = exists w. O(q,j,ci)(ts, w)], [sub] the renaming
   of the clause's witnesses and the frame's variables to the fresh [vars]
   together with [q]'s parameters to [ts].  Pre: [j >= 0]. *)
let over_parts st q j ts =
  let pr = Map.Poly.find_exn st.preds q in
  List.init (Array.length pr.clauses) ~f:(fun ci ->
      let o = get_over st q j ci in
      let o =
        if st.hide_alt && List.exists o.lemmas ~f:(fun l -> Hashtbl.mem st.alt_lemmas l.id)
        then
          let lemmas =
            List.filter o.lemmas ~f:(fun l -> not (Hashtbl.mem st.alt_lemmas l.id))
          in
          {
            owit = List.concat_map lemmas ~f:(fun l -> l.wvars);
            ofml = Formula.and_of (List.map lemmas ~f:(fun l -> l.keep));
            lemmas;
            ids = Core.Int.Set.of_list (List.map lemmas ~f:(fun l -> l.id));
            nlem = List.length lemmas;
          }
        else o
      in
      let vars, ren = freshen (pr.clauses.(ci).ex @ o.owit) in
      let sub =
        Map.Poly.merge_skewed ren (subst_params pr ts)
          ~combine:(fun ~key:_ a _ -> a)
      in
      (vars, sub, Formula.subst sub o.ofml))

let over_at st q j ts =
  Common.PhaseTime.with_phase "uchc-over-at" @@ fun () ->
  if j < 0 then ([], Formula.mk_false ())
  else
    let parts = over_parts st q j ts in
    ( List.concat_map parts ~f:(fun (vars, _, _) -> vars),
      Formula.or_of (List.map parts ~f:(fun (_, _, phi) -> phi)) )

(* [win_at st q j ci t ts]: [forall z. U(q,j,ci)(ts, t(ts), z)] as
   [(vars, phi)] with [phi] quantifier-free, read universally over the fresh
   [vars]; [t] gives the clause's witness terms over [q]'s parameters *)
let win_at st q j ci (t : TermSubst.t) ts =
  Common.PhaseTime.with_phase "uchc-win-at" @@ fun () ->
  let pr = Map.Poly.find_exn st.preds q in
  let cl = pr.clauses.(ci) in
  let u = get_under st q j ci in
  let vars, ren = freshen (cl.univ @ u.uvars) in
  let xsub = subst_params pr ts in
  let ysub = Map.Poly.map t ~f:(Term.subst xsub) in
  let sub =
    Map.Poly.merge_skewed ren
      (Map.Poly.merge_skewed xsub ysub ~combine:(fun ~key:_ a _ -> a))
      ~combine:(fun ~key:_ a _ -> a)
  in
  (vars, Formula.subst sub u.ufml)

(** {6 Queries} *)

(* The definitions every query of the procedure is asked under: the global
   function environment, or, while [solve_system] runs with a scope
   ([with_fenv_scope]), the part of it the system reaches.  Domain-local, so a
   solve in another domain keeps its own scope. *)
let fenv_scope : FunEnv.t option Stdlib.Domain.DLS.key =
  Stdlib.Domain.DLS.new_key (fun () -> None)

let fenv () =
  match Stdlib.Domain.DLS.get fenv_scope with
  | Some scoped -> scoped
  | None -> get_fenv ()

(* [with_fenv_scope scoped f]: [f ()] with every query asked under [scoped];
   the previous scope is restored however [f] ends *)
let with_fenv_scope scoped f =
  let saved = Stdlib.Domain.DLS.get fenv_scope in
  Stdlib.Domain.DLS.set fenv_scope (Some scoped);
  Common.Timer.protect
    ~finally:(fun () -> Stdlib.Domain.DLS.set fenv_scope saved)
    f

let restrict_to sub vars =
  Map.Poly.filter_keys sub ~f:(fun x ->
      List.Assoc.mem vars ~equal:Ident.tvar_equal x)

let subst_of_model = Query.subst_of_model

(* [sat ~print phi]: [Query.sat] under the global function environment: a
   model of the quantifier-free [phi] over every free variable of [phi], or
   [None] when it has none; an undecided query raises [Undecided], since no
   answer may rest on it *)
(* A question over a floating-point variable is asked in a fresh context:
   Z3 5.1.0 in the pooled context held one such question (a division by a
   constant, three float32 variables) past 115 s, which its command-line
   solver answers in under 2 s, with or without a push. *)
(* [mentions_float phi]: a free variable of [phi] has a floating-point
   sort.  [Z3interface.may_mention_float] decides the common case without
   building the free-variable set; its [false] implies this one's, so the
   answer is the set's own.  Why the walk: [Formula.sort_env_of] builds the
   set of every free variable with its sort, and asking it of every question
   of a lose-region generalisation (tens of thousands of questions, some over
   the whole level-free frame) took about a tenth of a termination run's
   time, on inputs with no floating-point sort at all. *)
let mentions_float phi =
  if not (Z3Smt.Z3interface.may_mention_float phi) then (
    if Z3Smt.Z3interface.check_fp_walk then
      Z3Smt.Z3interface.check_fp_walk_against ~what:"uchc mentions_float"
        (lazy (Formula.sort_env_of phi))
        phi;
    false)
  else
    Set.exists (Formula.sort_env_of phi) ~f:(fun (_, s) ->
        match s with T_fp.SFP _ -> true | _ -> false)

(* [~isolated:true] asks in a pooled context of its own (pool key
   [isolated_pool_id]), for a caller whose questions must not move the shared
   context's state, from which the refinement's later questions get their
   models.  A pooled context, not a fresh one: a fresh context per question
   starts with a forced full major collection, and on a termination input
   where the test asked about 6,000 questions, fresh contexts made a 9 s solve
   take 56 s, 51 s of it outside the solver *)
let isolated_pool_id = Some (-1101)

let sat ?(isolated = false) ?timeout_ms ?senv ~print phi =
  let fresh_solver =
    Common.PhaseTime.with_phase "uchc-float-check" (fun () -> mentions_float phi)
    && Option.is_none (Sys.getenv "COAR_UCHC_POOLED_FP")
  in
  if fresh_solver then Common.PhaseTime.event_here "uchc-fire-fresh-float";
  Query.sat ~phase:"uchc-sat" ~fresh_solver ?timeout_ms ?senv
    ~pool_id:(if isolated then isolated_pool_id else None)
    ~print ~fenv:(fenv ()) phi

(* [is_sat ~print phi]: [Option.is_some (sat ~print phi)], the same
   question in the same kind of context, with Z3's model asked and decoded
   but neither restricted nor turned into a substitution ([Query.is_sat]);
   for a caller that reads only whether [phi] has one.
   Raises [Undecided] exactly where [sat] does. *)
let is_sat ?model_free ~print phi =
  let fresh_solver =
    mentions_float phi && Option.is_none (Sys.getenv "COAR_UCHC_POOLED_FP")
  in
  if fresh_solver then Common.PhaseTime.event_here "uchc-fire-fresh-float";
  Query.is_sat ?model_free ~phase:"uchc-sat" ~fresh_solver ~print
    ~fenv:(fenv ()) phi

let value_of model t = Evaluator.simplify_term (Term.subst model t)

(* [holds ~print model phi]: [Query.holds] under the global function
   environment: whether [phi] holds at [model], which values every free
   variable of [phi]; asked of the solver where the evaluator cannot decide
   it, as validity or unsatisfiability, and [Undecided] when the answer
   depends on the model of the theory *)
let holds ~print model phi =
  Query.holds ~phase:"uchc-holds" ~sat_phase:"uchc-sat" ~print ~fenv:(fenv ())
    model phi

(* [holds_or_false ~print model phi]: [holds], with an undecided question
   read as [false] ([Query.holds_or_false]) *)
let holds_or_false ~print model phi =
  Query.holds_or_false ~phase:"uchc-holds" ~sat_phase:"uchc-sat" ~print
    ~fenv:(fenv ()) model phi

(* [select ~print model vars phi]: terms for [vars] over the other free
   variables of the quantifier-free [phi], such that [model] (given a default
   value at each of [vars] it leaves out) satisfies [phi]
   with [vars] replaced by them: the model-based term selection of
   [ModelBased.Select.select], and where it declines, the finite candidates
   below, then the model's own values, which satisfy the same contract with
   no generalisation.  Pre: [model] satisfies [phi] and values its free
   variables other than [vars]; a variable of [vars] [model] leaves out does
   not occur in [phi].  Raises [Undecided] where [holds] does.
   With [implicant], the selection is asked of [implicant_by_eval model phi] when
   that is defined (see there): the terms then keep a conjunction of
   literals of [phi] true at [model], which implies [phi], so the contract
   above holds unchanged. *)
(* [implicant_by_eval model phi]: [Some r], [r] the conjunction of the literals of
   the negation normal form of [phi] met by reading every conjunct and, of
   each disjunction, its left side when that is true at [model] and else its
   right side; [r] holds at [model] and implies [phi].  [None] when [phi] is
   false at [model] or a literal cannot be evaluated there (the caller then
   keeps [phi]).  One evaluation per literal visited, none of a subformula
   twice: linear in [phi].
   Why: a negated under-approximation whose constraint came from a C
   program's long loop-free path (a 4 MB formula, 844 universal variables,
   177,000 atoms) took the term selection minutes per call over every atom
   true at the model, where one true disjunct of each disjunction suffices. *)
let implicant_by_eval model phi =
  let exception Undetermined in
  let true_at l =
    match Evaluator.eval (Formula.subst model l) with
    | b -> b
    | exception e when not (Common.Timer.is_async e) -> raise Undetermined
  in
  (* [go acc phi]: [Some] the literals of [phi]'s implicant prepended to
     [acc] when [phi] is true at [model], [None] when it is false *)
  let rec go acc phi =
    match phi with
    | Formula.BinaryOp (And, a, b, _) -> (
        match go acc a with None -> None | Some acc -> go acc b)
    | Formula.BinaryOp (Or, a, b, _) -> (
        match go acc a with Some acc -> Some acc | None -> go acc b)
    | _ -> if true_at phi then Some (phi :: acc) else None
  in
  match go [] (Formula.nnf_of phi) with
  | Some lits -> Some (Formula.and_of (List.rev lits))
  | None -> None
  | exception Undetermined -> None

(* [atoms_exceed n phi]: [phi] has more than [n] atoms, counted only up to
   [n + 1] (nothing is built) *)
let atoms_exceed n phi =
  let count = ref 0 in
  let exception Exceeded in
  let rec go = function
    | Formula.Atom _ ->
        incr count;
        if !count > n then raise Exceeded
    | Formula.UnaryOp (_, phi, _) | Formula.Bind (_, _, phi, _) -> go phi
    | Formula.BinaryOp (_, a, b, _) -> go a; go b
    | Formula.LetFormula (_, _, _, phi, _) -> go phi
    | Formula.LetRec (_, phi, _) -> go phi
  in
  try go phi; false with Exceeded -> true

(* With [implicant_min = n], the implicant is taken only of a formula with
   more than [n] atoms (decided from the formula's shape before any
   selection): below it the selection reads every true atom, as without
   [implicant]. *)
let select ?(implicant = false) ?(implicant_min = 0) ?share ~print model vars
    phi =
  Common.PhaseTime.with_phase "uchc-select" @@ fun () ->
  let model = ModelBased.Select.with_defaults model vars in
  let phi =
    if not (implicant && atoms_exceed implicant_min phi) then phi
    else
      match
        Common.PhaseTime.with_phase "uchc-select-implicant" (fun () ->
            implicant_by_eval model phi)
      with
      | Some r ->
          print
          @@ lazy
               (sprintf "[uchc] selection over an implicant of %d literals"
                  (List.length (Formula.conjuncts_list_of r)));
          r
      | None -> phi
  in
  (* Where the selection declines: for each variable in turn, the first of a
     finite set of candidate terms under which [model] still satisfies [phi]
     -- the roots of [phi]'s atoms solved for the variable (and, for an
     integer, their neighbours, which a strict bound needs), then the sort's
     default value -- and only when none fits, the model's value.  The
     candidates depend on [phi] alone, so this step has finite image (the
     hypothesis of the draft's termination theorem) except where it reaches
     the model's value, which is counted in the phase
     [uchc-select-model-value].  A candidate may mention only variables
     outside [vars], so the terms are over the variables that remain. *)
  let fallback () =
    let others = List.map vars ~f:fst in
    (* a candidate under which [phi]'s truth depends on the model of the
       theory (it puts an underspecified application at a point outside its
       specified domain) does not fit: no answer may rest on it, and taking it
       ended the solve in [unknown] where a later candidate fitted *)
    let fits phi' =
      match holds ~print model phi' with
      | b -> b
      | exception Undecided _ -> false
    in
    let candidates x s phi' =
      let roots =
        if Term.is_int_sort s || Term.is_real_sort s then
          let pos, neg = Formula.atoms_of phi' in
          Set.to_list (Set.union pos neg)
          |> List.concat_map ~f:(function
            | Atom.App
                ( Predicate.Psym
                    ( T_bool.Eq | T_bool.Neq | T_int.Leq | T_int.Geq | T_int.Lt
                    | T_int.Gt | T_real.RLeq | T_real.RGeq | T_real.RLt
                    | T_real.RGt ),
                  [ l; r ],
                  _ )
              when Set.mem (Term.tvs_of l) x || Set.mem (Term.tvs_of r) x ->
                let diff =
                  if Term.is_int_sort s then T_int.mk_sub l r
                  else T_real.mk_rsub l r
                in
                Set.to_list
                  (AffineTerm.extract_term ~exact_coeff:true (x, s)
                     Evaluator.simplify_term diff)
            | _ -> [])
          |> List.filter ~f:(fun t ->
              Set.for_all (Term.tvs_of t) ~f:(fun y ->
                  not (List.mem others y ~equal:Ident.tvar_equal)))
        else []
      in
      let neighbours =
        if Term.is_int_sort s then
          List.concat_map roots ~f:(fun t ->
              [
                Evaluator.simplify_term (T_int.mk_add t (T_int.one ()));
                Evaluator.simplify_term (T_int.mk_sub t (T_int.one ()));
              ])
        else []
      in
      (* the terms of [s] the formula mentions without the variables chosen
         here (an array it stores into, a list it compares with), and for a
         datatype each constructor over default fields: finitely many, and
         without them a datatype or array witness fell to the model's value
         and was found one value at a time *)
      let mentioned =
        Set.to_list
          (Formula.filtered_terms_of phi' ~f:(fun t ->
               Stdlib.(Term.sort_of t = s)
               && Set.for_all (Term.tvs_of t) ~f:(fun y ->
                   not (List.mem others y ~equal:Ident.tvar_equal))))
      in
      let constructed =
        match s with
        | T_dt.SDT dt when Datatype.is_dt dt ->
            List.map (Datatype.conses_of dt) ~f:(fun cons ->
                T_dt.mk_cons dt
                  (Datatype.name_of_cons cons)
                  (List.map (Datatype.sorts_of_cons dt cons) ~f:Term.mk_dummy))
        | _ -> []
      in
      (* only terms over the formula's free variables: a root or a term
         read under one of the formula's binders mentions the bound
         variable, and substituted for [x] it left that variable free
         outside its binder, so the candidate could not be evaluated and the
         solve ended in [unknown] *)
      let free = Formula.tvs_of phi' in
      List.filter
        (roots @ neighbours @ mentioned @ constructed)
        ~f:(fun t -> Set.is_subset (Term.tvs_of t) ~of_:free)
      @ [ Term.mk_dummy s ]
    in
    (* The candidates that cannot fit because [phi'] blocks them: [t] such
       that a conjunct of [phi'] is a disjunction of [x != t] (or
       [not (x = t)], either side) and of disjuncts that do not mention [x]
       and evaluate to [false] at [model].  Under [x := t] that conjunct is
       [t != t \/ false], false in every model, so [fits] would answer
       [false] for [t]: leaving [t] out changes no choice, only the cost.  A
       blocked value is a term [phi'] mentions, so without this every block a
       refinement added became one more candidate tested against the whole
       formula, one more per round: tens of thousands of [holds] calls and
       most of a run's time on the files whose blocks are single values.
       Evaluation only (no solver): a disjunct left undecided by
       [Evaluator.simplify] keeps its conjunct, and so its candidate. *)
    let blocked x phi' =
      let neq_other d =
        let other l r =
          match (l, r) with
          | Term.Var (y, _, _), t when Ident.tvar_equal x y -> Some t
          | t, Term.Var (y, _, _) when Ident.tvar_equal x y -> Some t
          | _ -> None
        in
        match d with
        | Formula.Atom (Atom.App (Predicate.Psym T_bool.Neq, [ l; r ], _), _)
        | Formula.UnaryOp
            ( Not,
              Formula.Atom
                (Atom.App (Predicate.Psym T_bool.Eq, [ l; r ], _), _),
              _ ) ->
            other l r
        | _ -> None
      in
      Formula.conjuncts_list_of phi'
      |> List.filter_map ~f:(fun c ->
          let ts, rest =
            List.partition_map (Formula.disjuncts_list_of c) ~f:(fun d ->
                match neq_other d with Some t -> First t | None -> Second d)
          in
          match ts with
          | [ t ]
            when (not (Set.mem (Term.tvs_of t) x))
                 && List.for_all rest ~f:(fun d ->
                     (not (Set.mem (Formula.tvs_of d) x))
                     && Formula.is_false
                          (Evaluator.simplify (Formula.subst model d))) ->
              Some t
          | _ -> None)
      |> Set.Poly.of_list
    in
    fst
    @@ List.fold vars ~init:(Map.Poly.empty, phi) ~f:(fun (sub, phi') (x, s) ->
        let t =
          let blocked = blocked x phi' in
          match
            List.find
              (List.filter (candidates x s phi') ~f:(fun t ->
                   not (Set.mem blocked t)))
              ~f:(fun t ->
                fits (Formula.subst (Map.Poly.singleton x t) phi'))
          with
          | Some t -> t
          | None ->
              Common.PhaseTime.with_phase "uchc-select-model-value" (fun () ->
                  Map.Poly.find_exn model x)
        in
        ( Map.Poly.set sub ~key:x ~data:t,
          Formula.subst (Map.Poly.singleton x t) phi' ))
  in
  match
    (* [share] is given only by a caller that selects in one formula at
       several models, never with [implicant], whose formula depends on the
       model *)
    let share = if implicant then None else share in
    ModelBased.Select.select ?share ~print ~holds:(holds_or_false ~print) model
      ~vars phi
  with
  | Some sub -> sub
  | None ->
      print
      @@ lazy
           (sprintf
              "[uchc] no term selected for %s in %s; using finite candidates"
              (str_of_sort_env_list Term.str_of_sort vars)
              (Formula.str_of phi));
      Common.PhaseTime.with_phase "uchc-select-fallback" fallback

(* [project ~config ~print model elim phi]: a quantifier-free [g] over the free
   variables of [phi] other than [elim], true at [model], implying
   [exists elim. phi] ([ModelBased.Project.project]); where the projection
   fails, the instance of [phi] at terms selected for [elim], which has the
   same contract *)
let project ~config ~print model elim phi =
  Common.PhaseTime.with_phase "uchc-project" @@ fun () ->
  match
    ModelBased.Project.project ~config ~print ~holds:(holds_or_false ~print)
      model ~elim phi
  with
  | Some g -> g
  | None -> Formula.subst (select ~print model elim phi) phi

(* [cube_avoiding ~print params v phi]: a conjunction [r] of literals over
   [params] that holds at [params := v] and is inconsistent with [phi] (whose
   other free variables are read existentially), or [None] when no such
   conjunction of the candidate literals exists or a query is undecided.  The
   candidates are the bounds [x <= v_x], [x >= v_x] of an arithmetic parameter
   and the equality [x = v_x] of any other, together with the coordinates
   described at [gen] below (record fields, sequence lengths, array reads);
   every candidate holds at [params := v]; the full set is shrunk by
   dropping each parameter's literals, then each literal, whose removal leaves
   the rest inconsistent (the generalisation of a blocked cube in IC3: Bradley,
   "SAT-Based Model Checking without Unrolling", VMCAI 2011).  [r] therefore
   implies [~ exists. phi]; with [phi] the over-approximation of a level,
   [r] is a quantifier-free region outside it, and with [phi] the negation
   of a winning condition, a quantifier-free region inside it.
   [None] outright when a parameter is real, unless [over_reals]: on a
   real-valued game, blocking with cubes lost a refutation that the exact
   region found in seconds, while cubes on the winning side were part of the
   configuration that found it (measured on one input).  No caller passes
   [over_reals] by default: a block over a real parameter takes
   [region_by_projection], and the winning side [region_inside]; the winning
   side passes it under an experiment switch only.
   With [bounds_first], the deletion is offered the bounds only and the
   differences are made from the bounds it kept, as under [relative] (the
   callers pass it on the winning side).
   With [relative], the conjunction [r] need only be inconsistent with
   [phi /\ relative r]: the caller's [relative r] is the lemma [r] would
   become, read where it constrains [phi] (relative induction, below).
   With [extra_terms] (integer terms over [params]), each is also a
   coordinate bounded at its value at [v], offered last to the deletion, so
   kept where it is the most general; the bounds hold at [v] like the others.
   Pre: [phi] with [params := v] is unsatisfiable. *)
(* [obligation_region ~params ~v ~over ~model ~xsub ~s ~ex phi args]: the
   region of a premise's parameters where the clause's constraint and the
   premise's guard [phi] hold at the clause's state ([xsub]) and universal
   selection ([s]), the arguments [args] named by [params], its witnesses
   [ex] projected out at [model] (exact when none is free); [Some] only when
   it holds at [params := v] and is disjoint from [over].  Any region with
   both properties may be blocked, as the cube may; this one is the
   obligation the failing premise was asked to discharge, read as a region
   rather than at its point (IC3 blocks the generalised predecessor of a bad
   state; Spacer, Komuravelli, Gurfinkel and Chaki, CAV 2014, the model-based
   projection of it).  Why: over an array the cube's literals are equalities
   to values, so a block excluded one array per round, and a frame whose
   witnesses are free has no quantifier-free complement; the goal's own
   constraint, [b != store c j b[j]], is the invariant's negation and blocks
   every one of those points at once. *)
let obligation_region ~config ~print ~st ~pvar ~params ~v ~over ~model ~xsub
    ~s ~ex phi args =
  Common.PhaseTime.with_phase "uchc-obligation-region" @@ fun () ->
  try
    let ps = Term.of_sort_env params in
    let args = List.map args ~f:(fun t -> Term.subst xsub (Term.subst s t)) in
    let body =
      Formula.and_of
        (Formula.subst xsub (Formula.subst s phi)
        :: List.map2_exn ps args ~f:Formula.eq)
    in
    let pset = Set.Poly.of_list (List.map params ~f:fst) in
    let elim =
      List.filter ex ~f:(fun (y, _) -> Set.mem (Formula.tvs_of body) y)
    in
    let model =
      List.fold2_exn params v ~init:model ~f:(fun m (x, _) t ->
          Map.Poly.set m ~key:x ~data:t)
    in
    let r =
      Evaluator.simplify
        (if List.is_empty elim then body
         else project ~config ~print model elim body)
    in
    let decline why =
      Common.PhaseTime.event_here "uchc-fire-obligation-declined";
      print
      @@ lazy
           (sprintf "[uchc] obligation region %s declined: %s"
              (Formula.str_of r) why);
      None
    in
    if not (Set.is_subset (Formula.tvs_of r) ~of_:pset) then
      decline "other variables"
    else if Formula.is_false r then decline "false"
    else if not (holds ~print model r) then decline "not at the state"
    else
      match is_sat ~print (Formula.mk_and r over) with
      | false -> Some (r, false)
      | true -> (
          (* [r] meets the level, possibly only at states whose own
             predecessors the level has not yet been refined to exclude.
             When no clause of [pvar] derives a state in [r] from premises
             over [pvar] outside [r] (premises over other predicates, and
             each universal read existentially, left free), [~r] holds of
             every state the clauses derive, so of [pvar]'s least solution
             and of every level: it is a lemma for every premise over
             [pvar] (IC3's inductive generalisation, the check that a
             cube's negation is inductive, asked here of the obligation). *)
          let ppr = Map.Poly.find_exn st.preds pvar in
          let rin ts = Formula.subst (subst_params ppr ts) r in
          (* a premise's state read through one step of [pvar]'s clauses:
             some clause's constraint holds of it, with fresh witnesses and
             universals and the clause's own premises left free; every state
             of the least solution is derived by some clause, so this only
             strengthens the induction hypothesis by what is true of it
             (two-step induction) *)
          let derived ts =
            Formula.or_of
              (Array.to_list ppr.clauses
              |> List.map ~f:(fun cl ->
                  let ren =
                    Map.Poly.of_alist_exn
                      (List.map (cl.ex @ cl.univ) ~f:(fun (y, sy) ->
                           (y, Term.mk_var (Ident.mk_fresh_tvar ()) sy)))
                  in
                  Formula.subst (subst_params ppr ts)
                    (Formula.subst ren cl.constr)))
          in
          let bodies =
            Array.to_list ppr.clauses
            |> List.map ~f:(fun cl ->
                Formula.and_of
                  (cl.constr
                  :: List.filter_map cl.prems ~f:(fun p ->
                      if Ident.pvar_equal p.pvar pvar then
                        Some
                          (Formula.mk_imply p.guard
                             (Formula.mk_and
                                (Formula.mk_neg (rin p.args))
                                (derived p.args)))
                      else None)))
          in
          match is_sat ~print (Formula.mk_and r (Formula.or_of bodies)) with
          | false -> Some (r, true)
          | true -> decline "meets the level and is not inductive")
  with e when not (Common.Timer.is_async e) ->
    print
    @@ lazy ("[uchc] obligation region raised " ^ Exn.to_string e);
    None

(* [point_region r]: every conjunct of [r] is an equality [t = g] with [g]
   ground and [t] of a sort with no order the cube bounds (neither [Int] nor
   [Real]); [r] then holds of one value of each coordinate it names *)
let point_region r =
  let conjs = Set.to_list (Formula.conjuncts_of r) in
  (not (List.is_empty conjs))
  && List.for_all conjs ~f:(fun c ->
      Formula.is_eq c
      &&
      let t1, t2, _ = Formula.let_eq c in
      let s = Term.sort_of t1 in
      (not (Term.is_int_sort s || Term.is_real_sort s))
      && (Set.is_empty (Term.tvs_of t1) || Set.is_empty (Term.tvs_of t2)))

let cube_avoiding ?(over_reals = false) ?(bounds_first = false)
    ?(pair_one_side = false) ?(widen_exact = false) ?(pair_sums = false)
    ?session ?relative ?(extra_terms = []) ~print params v phi =
  Common.PhaseTime.with_phase "uchc-cube" @@ fun () ->
  (* each candidate literal with the real parameter it bounds, if any *)
  if
    (not over_reals)
    && List.exists params ~f:(fun (_, s) -> Term.is_real_sort s)
  then None
  else
    (* the coordinates of the parameters: each arithmetic parameter, and
       each field of a record parameter (one constructor), with its value at
       the state; a non-arithmetic coordinate is only compared for equality *)
    (* The candidate literals of a coordinate [t] with value [value]: an
       arithmetic one is bounded at its value; a datatype one, built by a
       constructor [C], gets the fields of [C] recursively (to depth 3) under
       the tester [is_C t] when the datatype has several constructors (a
       selector applied to a value of another constructor is unspecified, so
       a field literal carries the tester), and then the tester alone, last,
       so that deletion, which tries literals in order, keeps the most general
       one; a sequence whose value has a structurally fixed length gets its
       equality and then its length's bounds; anything else is compared for
       equality.  The equality of a whole
       datatype value, the only literal before, pins a point, and a list
       parameter was blocked one list at a time.  [Some x] tags a bound of a
       real coordinate of the parameter [x]. *)
    (* the integer bounds [t <= n] / [t >= n] offered to the deletion, each
       with the bound it becomes when widened by [d] ([t <= n + d],
       [t >= n - d]) *)
    (* [COAR_UCHC_WHOLE_ARRAYS] (an experiment switch) restores the
       coordinates of an array before reads at parameter indices and through
       stores, tuple fields and the deletion order below: an array read only
       at constant indices, and a tuple compared whole *)
    let whole_arrays = Option.is_some (Sys.getenv "COAR_UCHC_WHOLE_ARRAYS") in
    (* [COAR_UCHC_SEQ_WHOLE] (an experiment switch) restores the equality of
       a whole sequence as its only coordinate, without its length bounds *)
    let seq_whole_only = Option.is_some (Sys.getenv "COAR_UCHC_SEQ_WHOLE") in
    (* the elements of a sequence offered as coordinates: the first four
       (the literals grow with them, and each costs a deletion check) *)
    let seq_elems = 4 in
    let widenable = (* global-ok: local to one call *) ref [] in
    (* every integer bound [t <= n] / [t >= n] made here (widened ones too),
       by its literal: [(t, upper, n)], for the pairing into differences *)
    let bound_info = (* global-ok: local to one call *) ref [] in
    let rec mk_bound ?(pairable = true) ~upper t n =
      let l =
        if upper then Formula.leq t (T_int.mk_int n)
        else Formula.geq t (T_int.mk_int n)
      in
      if pairable then bound_info := (l, (t, upper, n)) :: !bound_info;
      widenable :=
        ( l,
          fun d ->
            mk_bound ~pairable ~upper t (if upper then Z.(n + d) else Z.(n - d))
        )
        :: !widenable;
      l
    in
    let int_bound ~upper t value =
      match value with
      | Term.FunApp (T_int.Int n, [], _) -> mk_bound ~upper t n
      | _ -> if upper then Formula.leq t value else Formula.geq t value
    in
    (* [guarded_bound guard l]: [guard /\ l], widenable like [l] when [l]
       is (the widening keeps the guard, which holds at the point) *)
    let guarded_bound guard l =
      let gl = Formula.mk_and guard l in
      (match List.Assoc.find !widenable ~equal:phys_equal l with
      | Some widen ->
          widenable :=
            (gl, fun d -> Formula.mk_and guard (widen d)) :: !widenable
      | None -> ());
      gl
    in
    (* [wg]: under a sequence's range guard, whose bounds stay widenable *)
    let rec gen ?(wg = false) depth guard x t value s =
      let under l =
        if Formula.is_true guard then l
        else if wg then guarded_bound guard l
        else Formula.mk_and guard l
      in
      if Term.is_int_sort s || Term.is_real_sort s then
        let tag = if Term.is_real_sort s then Some x else None in
        [
          ( under
              (if Term.is_int_sort s then int_bound ~upper:true t value
               else Formula.leq t value),
            tag );
          ( under
              (if Term.is_int_sort s then int_bound ~upper:false t value
               else Formula.geq t value),
            tag );
        ]
      else
        match (s, value) with
        | T_dt.SDT dt, Term.FunApp (T_dt.DTCons (name, _, _), args, _)
          when Datatype.is_dt dt && depth < 3 ->
            let multi = List.length (Datatype.conses_of dt) > 1 in
            let tester = Formula.mk_atom (T_dt.mk_is_cons dt name t) in
            let guard' = if multi then Formula.mk_and guard tester else guard in
            let guard' = Evaluator.simplify guard' in
            List.concat_mapi args ~f:(fun i a ->
                gen ~wg (depth + 1) guard' x
                  (T_dt.mk_sel_by_cons dt name i t)
                  a (Term.sort_of a))
            @ if multi then [ (under tester, None) ] else []
        | _, Term.FunApp (T_tuple.TupleCons sorts, args, _)
          when depth < 3 && not whole_arrays ->
            (* a tuple is a record without a tester: its fields, as for a
               one-constructor datatype; a program's memory model stores
               tuples, and their equality pinned one field value per cube *)
            List.concat_mapi args ~f:(fun i a ->
                gen ~wg (depth + 1) guard x
                  (T_tuple.mk_tuple_sel sorts t i)
                  a (Term.sort_of a))
        | T_seq.SSeq se, _
          when Option.is_some (Evaluator.seq_len_of value)
               && not seq_whole_only ->
            (* a sequence: its equality, then its first [seq_elems] elements
               as coordinates ([seq.nth t k] for each [k] below the value's
               length, recursively, each under the guard [k < seq.len t]),
               then its length bounded at the value's length [n]
               ([seq.len t <= n], [seq.len t >= n]).  Each literal holds at
               the point: [value] is [t]'s value there,
               [Evaluator.seq_len_of] gives a length, and
               [Evaluator.seq_nth_of_literal] an element, only where the
               value's own structure (empty, unit, concatenation, store) fixes
               it in every model of the sequence theory, and [k < n] there.
               An element literal carries its range guard because a read
               outside the sequence is unspecified: unguarded, the cube would
               not decide at a shorter sequence.  With the equality alone a
               block pinned one sequence, and a refinement whose blocks
               differed in one element or in the length enumerated sequences
               one value per round.  The order is the deletion's: the
               equality is offered for removal first (it implies the rest),
               the length last (the most general) *)
            let n = Option.value_exn (Evaluator.seq_len_of value) in
            let len = T_seq.mk_len se t in
            let elems =
              if depth >= 3 then []
              else
                List.concat
                @@ List.init (min (Z.to_int n) seq_elems) ~f:(fun k ->
                    match
                      Evaluator.seq_nth_of_literal value (Z.of_int k)
                    with
                    | None -> []
                    | Some ev ->
                        let guard' =
                          Evaluator.simplify
                            (Formula.mk_and guard
                               (Formula.lt (T_int.mk_int (Z.of_int k)) len))
                        in
                        gen ~wg:true (depth + 1) guard' x
                          (T_seq.mk_nth se t (T_int.mk_int (Z.of_int k)))
                          (Evaluator.simplify_term ev) se)
            in
            ((under (Formula.eq t value), None) :: elems)
            @ [
                (under (mk_bound ~upper:true len n), None);
                (under (mk_bound ~upper:false len n), None);
              ]
        | _ -> [ (under (Formula.eq t value), None) ]
    in
    (* an array parameter is read at the indices [phi] reads it at that are
       constants or terms over the parameters (at most eight per array), each
       read a coordinate beside the equality of the whole array, which pins a
       point.  An index over the parameters is what a program's memory or a
       table indexed by a loop counter gives ([a[i] = 2] for a loop that
       spins while the entry at its counter is 2): with constant indices
       only, the cube kept the whole array, and both the winning side and
       the blocks enumerated arrays one value at a time.  The read [x[i]] is
       a term over the parameters, so its literals are cube literals like
       any other; its value at the state is the array's value read at [i]'s
       value. *)
    let pvars = Set.Poly.of_list (List.map params ~f:fst) in
    let index_ok i =
      if whole_arrays then Set.is_empty (Term.tvs_of i)
      else Set.is_subset (Term.tvs_of i) ~of_:pvars
    in
    let psub =
      Map.Poly.of_alist_reduce
        ~f:(fun a _ -> a)
        (List.map2_exn params v ~f:(fun (x, _) value -> (x, value)))
    in
    (* A read through stores, [(store x j e)[i]], also gives the coordinate
       [x[i]]: it is what a successor's condition on the array becomes in its
       predecessor's (a loop that writes [a[j]] and a test of [a[0]] after the
       loop), and without it the predecessor's cube kept the whole array. *)
    let rec base_array = function
      | Term.Var (y, _, _) -> Some y
      | Term.FunApp (T_array.AStore _, [ a; _; _ ], _) -> base_array a
      | _ -> None
    in
    let reads x s =
      Formula.filtered_terms_of phi ~f:(function
        | Term.FunApp (T_array.ASelect _, [ a; i ], _) -> (
            index_ok i
            &&
            match (a, base_array a) with
            | Term.Var (y, _, _), _ -> Ident.tvar_equal x y
            | _, Some y -> (not whole_arrays) && Ident.tvar_equal x y
            | _, None -> false)
        | _ -> false)
      |> Set.Poly.map ~f:(function
        | t when whole_arrays -> t
        | Term.FunApp (T_array.ASelect (s1, s2), [ _; i ], _) ->
            T_array.mk_select s1 s2 (Term.mk_var x s) i
        | t -> t)
      |> Set.to_list
      |> fun l -> if whole_arrays then l else List.take l 8
    in
    let bounds =
      List.concat
      @@ List.map2_exn params v ~f:(fun (x, s) value ->
          let read_lits =
            if T_array.is_sarray s then
              List.concat_map (reads x s) ~f:(fun r ->
                  match r with
                  | Term.FunApp (T_array.ASelect (s1, s2), [ _; i ], _) ->
                      let rv =
                        Evaluator.simplify_term
                          (T_array.mk_select s1 s2 value (Term.subst psub i))
                      in
                      gen 1 (Formula.mk_true ()) x r rv s2
                  | _ -> [])
            else []
          in
          (* the whole value first: deletion tries literals in order, so the
             strongest is offered for removal before the reads it implies,
             which would otherwise all be dropped in its favour *)
          gen 0 (Formula.mk_true ()) x (Term.mk_var x s) value s @ read_lits)
    in
    (* The equality of a whole array is offered for deletion before every
       other literal, not only before its own reads: an array value fixes
       its reads at any index, so with [a = v] still in the cube the bounds
       of an index were dropped as implied ([a[i] = 1] and the value of [a]
       pin [i] to the few places [v] holds 1), and the equality then could
       not be: the blocks kept whole arrays and the refinement enumerated
       them one value at a time. *)
    let bounds =
      let whole, rest =
        List.partition_tf bounds ~f:(fun (l, _) ->
            match l with
            | Formula.Atom
                ( Atom.App
                    (Predicate.Psym T_bool.Eq, [ Term.Var (y, s, _); value ], _),
                  _ ) ->
                (T_array.is_sarray s
                (* a sequence with its length coordinate, for the same
                   reason: its value fixes its length *)
                || T_seq.is_sseq s && (not seq_whole_only)
                   && Option.is_some (Evaluator.seq_len_of value))
                && List.exists params ~f:(fun (x, _) -> Ident.tvar_equal x y)
            | _ -> false)
      in
      if whole_arrays then bounds else whole @ rest
    in
    (* the unguarded integer coordinates (the parameters and the fields of
       records), for the differences below *)
    let rec int_coords depth t value s =
      if Term.is_int_sort s then [ (t, value) ]
      else
        match (s, value) with
        | T_dt.SDT dt, Term.FunApp (T_dt.DTCons (name, _, _), args, _)
          when Datatype.is_dt dt && depth < 3
               && List.length (Datatype.conses_of dt) = 1 ->
            List.concat_mapi args ~f:(fun i a ->
                int_coords (depth + 1)
                  (T_dt.mk_sel_by_cons dt name i t)
                  a (Term.sort_of a))
        | _ -> []
    in
    let ints =
      List.concat
      @@ List.map2_exn params v ~f:(fun (x, s) value ->
          int_coords 0 (Term.mk_var x s) value s)
    in
    (* the first two elements of an integer sequence parameter, each with
       its range guard [k < seq.len x], paired below with the unguarded
       integer coordinates: an invariant relating a sequence's element to a
       counter ([seq.nth s 0 > n], [seq.nth s 0 = x]) is outside every box
       of bounds, and the blocks pinned the element and the counter one value
       at a time *)
    let elem_coords =
      if seq_whole_only then []
      else
        List.concat
        @@ List.map2_exn params v ~f:(fun (x, s) value ->
            match s with
            | T_seq.SSeq se when Term.is_int_sort se -> (
                match Evaluator.seq_len_of value with
                | None -> []
                | Some n ->
                    List.filter_map
                      (List.init (min (Z.to_int n) 2) ~f:Fn.id)
                      ~f:(fun k ->
                        let kt = T_int.mk_int (Z.of_int k) in
                        Option.map
                          (Evaluator.seq_nth_of_literal value (Z.of_int k))
                          ~f:(fun ev ->
                            ( Formula.lt kt (T_seq.mk_len se (Term.mk_var x s)),
                              T_seq.mk_nth se (Term.mk_var x s) kt,
                              Evaluator.simplify_term ev ))))
            | _ -> [])
    in
    (* the differences of two integer coordinates, bounded at their value:
       a box of bounds cannot say [c = i], which an invariant relating two
       parameters needs (with bounds alone the blocks counted up one value per
       depth); only for at most six integer coordinates, since their number is
       quadratic *)
    let diffs =
      if List.length ints > 6 then []
      else
        List.concat_mapi ints ~f:(fun i (a, va) ->
            List.concat_mapi ints ~f:(fun j (b, vb) ->
                if j <= i then []
                else
                  let d = T_int.mk_sub a b in
                  let dv = Evaluator.simplify_term (T_int.mk_sub va vb) in
                  [
                    (int_bound ~upper:true d dv, None);
                    (int_bound ~upper:false d dv, None);
                  ]))
        (* an element against each integer coordinate, under the element's
           guard (which holds at the point), when the value is a numeral *)
        @ List.concat_map elem_coords ~f:(fun (g, e, ve) ->
            List.concat_map ints ~f:(fun (b, vb) ->
                match
                  Evaluator.simplify_term (T_int.mk_sub ve vb)
                with
                | Term.FunApp (T_int.Int _, [], _) as dv ->
                    let d = T_int.mk_sub e b in
                    [
                      (guarded_bound g (int_bound ~upper:true d dv), None);
                      (guarded_bound g (int_bound ~upper:false d dv), None);
                    ]
                | _ -> []))
    in
    (* the remainders [t rem k] and [t mod k] ([k] a non-zero numeral, [t]
       over the parameters) that [phi] reads, bounded at their value: a
       guard periodic in a parameter (a remainder at least 995 modulo 1000)
       is outside any box of bounds around one point but a few of its
       neighbours, and the blocks counted up one value at a time (433 blocks
       in 30 s on a termination problem).  A remainder literal holds of
       every value of the parameter with the same residue, so the deletion
       can keep it in place of the parameter's bounds. *)
    let rems =
      let sub = psub in
      Formula.filtered_terms_of phi ~f:(function
        | Term.FunApp (T_int.Rem _, [ a; Term.FunApp (T_int.Int k, [], _) ], _)
          ->
            (not (Z.equal k Z.zero))
            && (not (Set.is_empty (Term.tvs_of a)))
            && Set.is_subset (Term.tvs_of a) ~of_:pvars
        | _ -> false)
      |> Set.to_list |> Fn.flip List.take 8
      |> List.concat_map ~f:(fun m ->
          match Evaluator.simplify_term (Term.subst sub m) with
          | Term.FunApp (T_int.Int _, [], _) as mv ->
              [
                (int_bound ~upper:true m mv, None);
                (int_bound ~upper:false m mv, None);
              ]
          | _ -> [])
    in
    (* With [relative] or [bounds_first], the differences are not offered to
       the deletion but made afterwards from the bounds it kept (below).  At a point every
       literal is implied by the others, so the deletion, which drops the
       first literals it tries, kept the differences listed last and dropped
       the single bounds they imply: a cube [a - c = 13 /\ -14 <= c <= -10]
       where [a <= -1] was the fact, which no successor of a loop stays in,
       so relative induction found nothing and the cubes stayed pinned to one
       level.  On the winning side the same order kept [pkt - res = 1] for a
       child that wins whenever [res <> 0] and [pkt >= 10], so each winning
       disjunct covered one value of a nondeterministically chosen [res] and
       the refinement enumerated them one by one; with the bounds kept and
       widened the cube is [pkt >= 10 /\ res >= 1]. *)
    let extras =
      List.concat_map extra_terms ~f:(fun t ->
          if not (Set.is_subset (Term.tvs_of t) ~of_:pvars) then []
          else
            match Evaluator.simplify_term (Term.subst psub t) with
            | Term.FunApp (T_int.Int _, [], _) as tv ->
                [
                  (int_bound ~upper:true t tv, None);
                  (int_bound ~upper:false t tv, None);
                ]
            | _ -> [])
    in
    let lits =
      if Option.is_some relative || bounds_first then bounds @ rems @ extras
      else bounds @ diffs @ rems @ extras
    in
    (* With [session], [phi] is converted and asserted once and each literal
       set is an extension of it, its literals converted once through the
       session's memo: asked through [sat], every deletion re-converted [phi],
       which was most of the time (11.8 s of 20 s in 4,571 checks on a
       termination problem, 5.4 s of it inside Z3).  The session's [unsat] is
       Z3's own, so as in the propagation no session is used for a formula
       that mentions sequences of sequences; nor for a shape on which Z3 may
       not keep its timeout, which [sat]'s path refuses before asking (the
       literals are bounds and equalities over the parameters and add no such
       shape); nor when [phi] or a parameter (so a literal) is real: a solver that has been pushed is Z3's
       incremental core, not the non-linear real procedure [sat]'s one-shot
       solver selects, and on a real-valued game the cube's checks then grew
       until the memory cap killed the run that [sat] answered in 11 s; an
       undecided session check falls back to [sat]. *)
    let session =
      match session with
      | Some s
        when (not
                (List.exists params ~f:(fun (_, s) -> Term.is_real_sort s)
                || Set.exists (Formula.term_sort_env_of phi) ~f:(fun (_, s) ->
                    Term.is_real_sort s)))
             && (not (Z3Smt.Z3interface.mentions_nested_sequence [ phi ]))
             && (not (Z3Smt.Z3interface.may_ignore_timeout phi))
             && (match relative with
               | None -> true
               | Some rel ->
                   not
                     (Z3Smt.Z3interface.may_ignore_timeout
                        (rel (Formula.and_of (List.map lits ~f:fst)))))
             && Query.Session.set (Lazy.force s) ~fenv:(fenv ()) [ phi ] ->
          Some (Lazy.force s)
      | _ -> None
    in
    let inconsistent lits =
      let cube = Formula.and_of (List.map lits ~f:fst) in
      let ext =
        match relative with
        | None -> cube
        | Some rel -> Formula.mk_and cube (rel cube)
      in
      let plain () =
        match sat ~print (Formula.mk_and phi ext) with
        | None -> true
        | Some _ -> false
        | exception Undecided _ -> false
      in
      match session with
      | None -> plain ()
      | Some s -> (
          match
            Common.PhaseTime.with_phase "uchc-cube-session" @@ fun () ->
            Query.Session.check ~read_model:false s
              ~timeout:(Z3Smt.Z3interface.armed_budget_ms ())
              ~fenv:(fenv ()) ext
          with
          | `Unsat -> true
          | `Sat _ -> false
          | `Unknown -> plain ())
    in
    (* Deletion only, cheapest first: each parameter's literals are dropped
     together, then each remaining literal alone; every test is one
     satisfiability question on the pooled solver.  An unsat core asked of a
     solver context of its own per call cost more than the deletions it saves
     (6.0 s of a 7.5 s solve went to 45 cubes that way); asked of the session
     that already holds [phi], below, it costs one question. *)
    (* Without [relative], each deletion question is asked with the literals
       as assumptions on the session, so that an unsatisfiable answer comes
       with Z3's core; a later removal of literals none of which is in the
       last core leaves a superset of that core, still inconsistent with
       [phi], and is made without a question.  Every removal the deletion
       below makes this way is one it makes by asking, so the cube is the
       one the plain deletion keeps (up to the solver's answers): taking the
       core itself as the set to delete from, tried first, lost two answers
       (a termination problem's NO in 3 s, a datatype system's sat in 1 s),
       since the deletion's order keeps the most general literals, listed
       last, and a core need not contain them.  Why: on a transition system
       with a hundred variables the plain deletion asked about 300 questions
       per cube, 90 of 120 s (IC3 implementations shrink by the core: Een,
       Mishchenko and Brayton, FMCAD 2011).  [COAR_UCHC_NO_CUBE_CORE] asks
       every question plainly (an experiment switch). *)
    let use_core =
      Option.is_some session && Option.is_none relative
      && Option.is_none (Sys.getenv "COAR_UCHC_NO_CUBE_CORE")
    in
    (* the last core found, as the literals themselves *)
    let core = (* global-ok: local to one call *) ref None in
    let inconsistent lits =
      match (use_core, session) with
      | true, Some s -> (
          match
            Common.PhaseTime.with_phase "uchc-cube-core" @@ fun () ->
            Query.Session.core s
              ~timeout:(Z3Smt.Z3interface.armed_budget_ms ())
              ~fenv:(fenv ()) (List.map lits ~f:fst)
          with
          | `Unsat idx ->
              core :=
                Some
                  (List.filteri lits ~f:(fun i _ ->
                       List.mem idx i ~equal:( = )));
              true
          | `Sat -> false
          | `Unknown -> inconsistent lits)
      | _ -> inconsistent lits
    in
    (* [rest] (a subset of the last set found inconsistent) contains the
       last core *)
    let holds_core rest =
      match !core with
      | Some c ->
          List.for_all c ~f:(fun l -> List.exists rest ~f:(phys_equal l))
      | None -> false
    in
    let inconsistent_rest rest = holds_core rest || inconsistent rest in
    let groups =
      List.map params ~f:(fun (x, _) ->
          List.filter lits ~f:(fun (l, _) -> Set.mem (Formula.tvs_of l) x))
    in
    if not (inconsistent lits) then None
    else
      let kept =
        List.fold groups ~init:lits ~f:(fun kept group ->
            let rest =
              List.filter kept ~f:(fun l ->
                  not (List.exists group ~f:(fun g -> phys_equal g l)))
            in
            if List.length rest < List.length kept && inconsistent_rest rest
            then rest
            else kept)
      in
      let pass kept =
        List.fold kept ~init:kept ~f:(fun kept l ->
            let rest = List.filter kept ~f:(fun l' -> not (phys_equal l l')) in
            if inconsistent_rest rest then rest else kept)
      in
      (* With [relative], a literal kept in one pass can become removable
         after a later one is removed, since the lemma tested with the cube
         grows with it: at a point, a decreasing counter's successor leaves
         the cube until the counter's lower bound is gone, and only then are
         the bounds that pinned the other coordinates removable.  So the
         passes repeat while one removes a literal (at most three) *)
      let rec passes n kept =
        let kept' = pass kept in
        if
          Option.is_some relative && n > 1
          && List.length kept' < List.length kept
        then passes (n - 1) kept'
        else kept'
      in
      let cube = passes 3 kept in
      (* each integer bound left is then widened while the cube stays
         disjoint from [phi], by 1, 2, 4, ... up to 2^20: with bounds placed
         at the state's value only, a guard such as [x <> 4] or [x >= 995]
         left the point and its deletion-free neighbours, and the blocks
         counted a parameter up one value per refinement (0, 1, 2, ... on a
         termination problem).  Widening keeps the state inside the cube and
         every test is the same disjointness question, so the cube's meaning
         is unchanged; it only grows.  Only with the session: through [sat]
         (real parameters) the up to 21 extra checks per bound cost more than
         the blocks they save (two real-valued games lost) *)
      (* [widen_lit lit cube]: [lit] replaced in [cube] by its widest
         widening that keeps the cube disjoint, or removed when every
         widening up to the largest does (the literal then constrains
         nothing the test sees) *)
      let widen_lit ((l, tag) as lit) cube =
        match List.Assoc.find !widenable ~equal:phys_equal l with
        | None -> cube
        | Some widen -> (
            let others =
              List.filter cube ~f:(fun l' -> not (phys_equal l' lit))
            in
            let cap = Z.shift_left Z.one 20 in
            let rec go d best =
              if Z.gt d cap then `All best
              else
                let cand = (widen d, tag) in
                if inconsistent (cand :: others) then go Z.(d + d) (Some cand)
                else `Some (best, d)
            in
            (* With [widen_exact]: between the last widening that kept the
               cube disjoint ([lo]) and the first that did not ([hi], twice
               [lo]), the largest that does, by bisection (at most 20 more
               questions).  Doubling alone stopped at the power of two below
               the face: on a loop [x := x] while [x >= 0] entered at [x =
               1003] the region was [x >= 491] where [x >= 0] is inductive,
               and each level's cube got its own constant, so no lemma
               propagated and no level closed. *)
            let rec bisect lo hi best =
              if Z.(leq (hi - lo) one) then best
              else
                let mid = Z.((lo + hi) / of_int 2) in
                let cand = (widen mid, tag) in
                if inconsistent (cand :: others) then bisect mid hi cand
                else bisect lo mid best
            in
            match go Z.one None with
            | `Some (None, _) | `All None -> cube
            | `Some (Some cand, hi) when widen_exact ->
                bisect Z.(hi / of_int 2) hi cand :: others
            | `Some (Some cand, _) -> cand :: others
            | `All (Some cand) ->
                if inconsistent others then others else cand :: others)
      in
      let cube =
        if Option.is_none session then cube
        else List.fold cube ~init:cube ~f:(fun cube lit -> widen_lit lit cube)
      in
      (* With [relative] or [bounds_first]: two kept bounds on different integer coordinates,
         [t1 <= n1] and [t2 >= n2], are replaced by the difference they
         imply, [t1 - t2 <= n1 - n2] (and [t1 >= n1], [t2 <= n2] by [t1 - t2
         >= n1 - n2]), when the cube stays disjoint, and the difference is
         then widened like a bound.  Each replacement only enlarges the cube,
         so its meaning is unchanged.  A loop that keeps [c <= v] while it
         runs leaves every box: [v >= 0 /\ c <= 0] becomes [v - c >= 0]. *)
      let cube =
        if
          (Option.is_none relative && not bounds_first)
          || Option.is_none session
        then cube
        else
          let info (l, _) = List.Assoc.find !bound_info ~equal:phys_equal l in
          let rec pair cube =
            let bounds =
              List.filter_map cube ~f:(fun lit ->
                  Option.map (info lit) ~f:(fun i -> (lit, i)))
            in
            let cands =
              List.concat_map bounds ~f:(fun (l1, (t1, up1, n1)) ->
                  List.filter_map bounds ~f:(fun (l2, (t2, up2, n2)) ->
                      if
                        phys_equal l1 l2 || Bool.equal up1 up2
                        || Stdlib.(t1 = t2)
                        || not up1
                      then None
                      else
                        (* [t1 <= n1], [t2 >= n2] *)
                        Some
                          ( l1,
                            l2,
                            mk_bound ~pairable:false ~upper:true
                              (T_int.mk_sub t1 t2)
                              Z.(n1 - n2) )))
            in
            (* With [pair_sums], also the sums of two bounds of one direction
               ([t1 <= n1], [t2 <= n2] by [t1 + t2 <= n1 + n2], and the lower
               ones alike), tried after the differences: implied by the two
               bounds, so the cube only grows.  A recurrence set of a loop that
               moves two coordinates in opposite directions has a sum as its
               face ([x + y >= 5] while [x] falls and [y] rises), which no
               difference and no box reaches. *)
            let sums =
              if not pair_sums then []
              else
                List.concat_map bounds ~f:(fun (l1, (t1, up1, n1)) ->
                      List.filter_map bounds ~f:(fun (l2, (t2, up2, n2)) ->
                          if
                            phys_equal l1 l2
                            || (not (Bool.equal up1 up2))
                            || Stdlib.(t1 = t2)
                            || Stdlib.compare t1 t2 > 0
                          then None
                          else
                            Some
                              ( l1,
                                l2,
                                mk_bound ~pairable:false ~upper:up1
                                  (T_int.mk_add t1 t2)
                                  Z.(n1 + n2) )))
            in
            let without ls =
              List.filter cube ~f:(fun l ->
                  not (List.exists ls ~f:(phys_equal l)))
            in
            (* a term the cube bounds from both sides is pinned when the two
               bounds meet; a difference with it says no more than a bound,
               so the one-sided step below leaves such pairs alone (on
               [n-7] it otherwise took [x8 - x7 <= 1] beside [x7 = 0] and
               lost the bound the region [x8 - x9 <= -2] was made from) *)
            let pinned t =
              List.exists bounds ~f:(fun (_, (t', up, n)) ->
                  up && Stdlib.(t' = t)
                  && List.exists bounds ~f:(fun (_, (t'', up', n')) ->
                      (not up') && Stdlib.(t'' = t) && Z.equal n n'))
            in
            let term_of l = Option.map (info l) ~f:(fun (t, _, _) -> t) in
            (* the replacement of both bounds, over every pair first *)
            let rec try_ = function
              | [] -> None
              | (l1, l2, d) :: rest ->
                  let cand = (d, None) :: without [ l1; l2 ] in
                  if inconsistent cand then Some (widen_lit (d, None) cand)
                  else try_ rest
            in
            (* With [pair_one_side], only where no pair can replace both of
               its bounds: the difference replaces one bound while the other
               is kept and then widened ([t1 <= n1] by [t1 - t2 <= n1 - n2]
               beside [t2 >= n2], or the converse).  The old cube implies the
               new one, so this too only enlarges the cube.  Why: a recurrence
               set [x = y /\ y >= 1] needs both the difference and one bound;
               replacing the pair dropped the bound the region needs, and the
               relative cubes stayed pinned at the state's value ([x >= 11 /\
               y <= 11]), one more per level.  The pairable bounds decrease by
               one at each replacement, so the pairing still ends. *)
            let rec try_one = function
              | [] -> None
              | (l1, l2, d) :: rest -> (
                  let free l =
                    match term_of l with Some t -> not (pinned t) | None -> false
                  in
                  let one kept dropped =
                    let cand = (d, None) :: without [ dropped ] in
                    if inconsistent cand then
                      Some (widen_lit kept (widen_lit (d, None) cand))
                    else None
                  in
                  if not (free l1 && free l2) then try_one rest
                  else
                    match one l2 l1 with
                    | Some c -> Some c
                    | None -> (
                        match one l1 l2 with
                        | Some c -> Some c
                        | None -> try_one rest))
            in
            (* the steps in order: a difference replacing both bounds, then
               (with [pair_one_side]) a difference replacing one, then (with
               [pair_sums]) a sum replacing both, and last a sum replacing one.
               Measured one run each: sums tried before the one-sided
               differences lost [Ex2.14] (a fixed point the box closes on at
               depth 8), and without the one-sided sums the two-coordinate
               recurrence sets of [Singapore] and [alternDivWidening] were
               lost *)
            let first_of steps =
              List.find_map steps ~f:(fun step -> step ())
            in
            match
              first_of
                [
                  (fun () -> try_ cands);
                  (fun () -> if pair_one_side then try_one cands else None);
                  (fun () -> try_ sums);
                  (fun () -> if pair_one_side then try_one sums else None);
                ]
            with
            | Some c -> pair c
            | None -> cube
          in
          pair cube
      in
      Some (Formula.and_of (List.map cube ~f:fst))

(* [implicant_at ~print model phi]: literals of the negation-normal-form [phi],
   every conjunct's and one true disjunct's, whose conjunction is true at
   [model] and implies [phi] ([ModelBased.Implicant.at]).  Pre: [phi] holds at
   [model]. *)
let implicant_at ~print model phi =
  ModelBased.Implicant.at ~holds:(holds ~print) model phi

(* [separating ~print vmodel l]: a literal true at [vmodel] that implies [~l],
   for a literal [l] false there: [~l] itself, except that the disequality
   [t1 != t2] of two arithmetic terms becomes the strict inequality of the
   side [vmodel] is on, so that the region stays a convex polyhedron. *)
let separating ~print vmodel l =
  match Formula.nnf_of (Formula.mk_neg l) with
  | Formula.Atom (Atom.App (Predicate.Psym T_bool.Neq, [ t1; t2 ], _), _)
    when Term.is_int_sort (Term.sort_of t1)
         || Term.is_real_sort (Term.sort_of t1) ->
      let lt = Formula.lt t1 t2 in
      if holds ~print vmodel lt then lt else Formula.gt t1 t2
  | nl -> nl

(* [slack_of l]: for a comparison [l] of two real terms (or its negation),
   [Some (e, strict)] with [l] equivalent to [e < 0] (strict) or [e <= 0], so
   that [e < d] / [e <= d] for [d > 0] is a weaker literal; [None] for
   anything else. *)
let slack_of l =
  let real t = Term.is_real_sort (Term.sort_of t) in
  let of_atom neg = function
    | Atom.App (Predicate.Psym sym, [ t1; t2 ], _) when real t1 -> (
        let lt = T_real.mk_rsub t1 t2 and gt = T_real.mk_rsub t2 t1 in
        match (sym, neg) with
        | T_real.RLt, false | T_real.RGeq, true -> Some (lt, true)
        | T_real.RLeq, false | T_real.RGt, true -> Some (lt, false)
        | T_real.RGt, false | T_real.RLeq, true -> Some (gt, true)
        | T_real.RGeq, false | T_real.RLt, true -> Some (gt, false)
        | _ -> None)
    | _ -> None
  in
  match l with
  | Formula.Atom (a, _) -> of_atom false a
  | Formula.UnaryOp (Formula.Not, Formula.Atom (a, _), _) -> of_atom true a
  | _ -> None

let widened (e, strict) d =
  let c = T_real.mk_real (Q.of_int d) in
  if strict then Formula.lt e c else Formula.leq e c

(* [region_by_projection ~config ~print params v phi]: a conjunction [r] of
   literals over [params] that holds at [params := v] and is inconsistent with
   [phi] (its other free variables read existentially), or [None] when the
   construction fails or exceeds its round limit.  For a blocked state over a
   real parameter, where the bounds of [cube_avoiding] are pinned to the
   state's arbitrary rationals.  Each round asks for a point [m] of [phi] that
   satisfies the literals so far; the model-based projection [g] of [phi] at
   [m] onto [params] implies [exists. phi], and so is false at [v] (Pre); some
   literal [l] of [g]'s implicant at [m] is false at [v], and the literal
   separating [v] from [l] is added.  The literals are thus the projected
   region's own faces, not bounds at [v]; a deletion pass then drops each
   literal whose removal keeps the conjunction inconsistent with [phi].
   Each round excludes the implicant of the round before, and the projection
   of linear real arithmetic has a finite image (Komuravelli, Gurfinkel and
   Chaki, CAV 2014), so the rounds are finitely many; the limit bounds them
   where that does not apply (integer or mixed terms, a projection falling
   back to a selection).  With [relative], as in [cube_avoiding]: the deletion
   keeps a conjunction [r] once [phi /\ relative r /\ r] is unsatisfiable
   (the region before deletion is disjoint from [phi] alone, which is
   stronger).  With [init], the rounds start from those literals in place
   of none; each must hold at [params := v] (the result then still holds
   there, and the deletion may drop them like any other).
   With [ctg] (counterexamples to generalisation, Hassan, Bradley and
   Somenzi, FMCAD 2013): when a deletion fails at a point [w] of [phi] inside
   the enlarged region, [ctg w] may try to exclude [w] from the level [phi]
   stands for; [Some phi'] says it did, [phi'] being the level now (it
   implies [phi], since frames only gain lemmas), and the deletion is asked
   again against [phi'].  At most [max_ctgs] such calls per region.  The
   region returned is disjoint from the last [phi'], which is what the caller's
   lemma needs (the level only shrinks afterwards).  Not used with [session],
   which holds [phi].
   Pre: [phi] with [params := v] is unsatisfiable. *)
let max_ctgs = 3

let region_by_projection ?session ?relative ?(init = []) ?ctg ~config ~print
    params v phi =
  Common.PhaseTime.with_phase "uchc-region" @@ fun () ->
  (* Every one-shot question below is [phi] (or the [phi'] a counterexample
     to generalisation put in its place) conjoined with literals, it first, so under the conjunct memo ([Z3interface.with_conjunct_memo])
     the Z3 terms of [phi]'s conjuncts, physically shared by consecutive
     questions, are converted once instead of once per question.  The
     question Z3 is given is the same: Z3 hash-conses its terms, so the held
     term is the one a new conversion would build, and the memo's n-ary
     [and] is what Z3's rewriting makes of the binary nest (the memo's own
     contract).  The memo holds the last question's conjuncts only, so a
     question in between (a projection's, an evaluation's) costs one
     conversion more, never a different question. *)
  Z3Smt.Z3interface.with_conjunct_memo @@ fun () ->
  let phi_now = (* global-ok: local to one call *) ref phi in
  (* Every question of the rounds is [phi] with literals added, so where
     [phi] reads an array it is held in [session] (when given) and only the
     literals are converted per question: on a C program's heap (an array of
     tuples) the conversion of [phi] was 53 of 75 s of 1,113 one-shot checks.
     Arrays only: a game over reals alone keeps the one-shot check, whose
     procedure the incremental core is not (a real-valued game lost a
     refutation when its real literals were sent to a session).  A session's
     [unknown] falls back to the one-shot check. *)
  let session =
    match session with
    | Some s
      when Formula.is_quantifier_free phi
           && (not (Z3Smt.Z3interface.mentions_nested_sequence [ phi ]))
           && Set.exists (Formula.sort_env_of phi) ~f:(fun (_, s) ->
               match s with T_array.SArray _ -> true | _ -> false)
           && Option.is_none (Sys.getenv "COAR_UCHC_NO_REGION_SESSION") ->
        let s = Lazy.force s in
        if Query.Session.set s ~fenv:(fenv ()) [ phi ] then Some s else None
    | _ -> None
  in
  let sat_with ~print lits =
    let phi = !phi_now in
    let one_shot () = sat ~print (Formula.and_of (phi :: lits)) in
    match session with
    | None -> one_shot ()
    | Some s -> (
        match
          Query.Session.check ~read_model:true s
            ~timeout:(Z3Smt.Z3interface.armed_budget_ms ())
            ~fenv:(fenv ()) (Formula.and_of lits)
        with
        | `Unsat -> None
        | `Sat model ->
            Some
              (Query.subst_of_model
                 (Set.to_list (Formula.sort_env_of (Formula.and_of (phi :: lits))))
                 model)
        | `Unknown -> one_shot ())
  in
  (* [meets ~print lits]: [Option.is_some (sat_with ~print lits)], the same
     questions (the session's, then the one-shot one where it says unknown)
     for the deletion and widening passes, which read only whether the
     region still meets [phi]; Z3 is not asked for a model at all here
     ([~model_free], [read_model:false]).  Unlike the other boolean
     questions, which still have Z3 build the model so that the pooled
     context's later answers are unchanged: skipping it changes the search's
     path, and on the termination inputs (whose boolean questions are the
     closure's) that lost proofs, while on the games, the inputs this loop
     serves, it was the larger part of the loop's saving and changed no
     verdict. *)
  let meets ~print lits =
    let phi = !phi_now in
    let one_shot () =
      is_sat ~model_free:true ~print (Formula.and_of (phi :: lits))
    in
    match session with
    | None -> one_shot ()
    | Some s -> (
        match
          Query.Session.check ~read_model:false s
            ~timeout:(Z3Smt.Z3interface.armed_budget_ms ())
            ~fenv:(fenv ()) (Formula.and_of lits)
        with
        | `Unsat -> false
        | `Sat _ -> true
        | `Unknown -> one_shot ())
  in
  let vmodel =
    Map.Poly.of_alist_exn (List.map2_exn params v ~f:(fun (x, _) t -> (x, t)))
  in
  let elim =
    Set.to_list
    @@ Set.filter (Formula.sort_env_of phi) ~f:(fun (x, _) ->
        not (List.Assoc.mem params ~equal:Ident.tvar_equal x))
  in
  let true_at_v l =
    match holds ~print vmodel l with
    | b -> b
    | exception e when not (Common.Timer.is_async e) -> true
  in
  let rec rounds n lits =
    if n > 64 then None
    else
      match sat_with ~print lits with
      | None -> Some lits
      | Some m -> (
          let m =
            List.fold params ~init:m ~f:(fun m (x, s) ->
                if Map.Poly.mem m x then m
                else Map.Poly.set m ~key:x ~data:(Term.mk_dummy s))
          in
          let g = Formula.nnf_of (project ~config ~print m elim phi) in
          let free_of_elim l =
            List.for_all elim ~f:(fun (x, _) ->
                not (Set.mem (Formula.tvs_of l) x))
          in
          match
            List.find (implicant_at ~print m g) ~f:(fun l ->
                free_of_elim l && not (true_at_v l))
          with
          | None -> None
          | Some l -> rounds (n + 1) (separating ~print vmodel l :: lits))
  in
  match rounds 0 init with
  | exception Undecided _ -> None
  | None | Some [] -> None
  | Some lits ->
      let ctgs_left =
        (* global-ok: local to one call *)
        ref (match (ctg, session) with Some _, None -> max_ctgs | _ -> 0)
      in
      let rec disjoint lits =
        let r = Formula.and_of lits in
        let rel = match relative with None -> [] | Some rel -> [ rel r ] in
        (* only a counterexample to generalisation reads the model; while
           none is left the question is asked without one ([meets]), which
           answers [Some _] / [None] as [sat_with] does *)
        if !ctgs_left <= 0 then
          match meets ~print (r :: rel) with
          | false -> true
          | true -> false
          | exception Undecided _ -> false
        else
        match sat_with ~print (r :: rel) with
        | None -> true
        | Some m when !ctgs_left > 0 -> (
            decr ctgs_left;
            let w =
              List.map params ~f:(fun (x, s) ->
                  match Map.Poly.find m x with
                  | Some t -> t
                  | None -> Term.mk_dummy s)
            in
            match Option.bind ctg ~f:(fun f -> f w) with
            | Some phi' ->
                Common.PhaseTime.event_here "uchc-fire-ctg-blocked";
                phi_now := phi';
                disjoint lits
            | None -> false
            | exception Undecided _ -> false)
        | Some _ -> false
        | exception Undecided _ -> false
      in
      (* deletion, repeated while a pass removes a literal: under [relative]
         removing one literal enlarges the lemmas [r] stands for, which can
         make another removable *)
      let rec shrink kept = function
        | [] -> kept
        | l :: rest ->
            if disjoint (kept @ rest) then shrink kept rest
            else shrink (l :: kept) rest
      in
      let rec passes n lits =
        let lits' = shrink [] lits in
        if n > 1 || List.length lits' = List.length lits then lits'
        else passes (n + 1) lits'
      in
      (* Under [relative], each real comparison [e <= 0] (or [e < 0]) is
         widened to [e <= d] for the largest [d] in [1, 2, 4, ..., 2^10]
         under which the region stays disjoint, and dropped when it widens all
         the way and the region stays disjoint without it.  The faces the
         projection finds are those of one level, and over the reals a level's
         faces can move with the level without reaching a limit in finitely
         many levels (a game's attractor), so a face of an inductive set
         (a sum bounded by the fixed point of a contraction) is never among
         them; widening offers coarser constants.  Each step only enlarges the
         region under the same test.  Reached only for predicates kept
         monotone, so only for a real parameter under the experiment switch
         of [monotone_preds]. *)
      let widen lits =
        if Option.is_none relative then lits
        else
          List.fold lits ~init:lits ~f:(fun lits l ->
              match slack_of l with
              | None -> lits
              | Some sl -> (
                  let others =
                    List.filter lits ~f:(fun l' -> not (phys_equal l l'))
                  in
                  let rec go best d =
                    if d > 1024 then if disjoint others then None else Some best
                    else
                      let w = widened sl d in
                      if disjoint (w :: others) then go w (2 * d) else Some best
                  in
                  match go l 1 with
                  | None -> others
                  | Some best -> best :: others))
      in
      (* Without [relative] and without counterexamples to generalisation,
         [disjoint] is monotone in the set of literals (fewer literals, a
         larger region, which meets [phi] if a smaller one did), so a literal
         one pass keeps cannot be dropped by a later pass, and [widen] is the
         identity: one pass gives the same region (up to undecided answers,
         which count as "meets").  [uchc_region_one_pass] asks only that
         pass; the passes after it asked again of every kept literal.  The
         search still differs (probably because the questions not asked
         change the pooled solver's history, and so later models). *)
      if
        config.Config.uchc_region_one_pass
        && Option.is_none relative
        && (match (ctg, session) with Some _, None -> false | _ -> true)
      then
        (* the same list the passes return: [shrink] reverses the kept
           literals, and the passes end on the reversed list exactly when
           the first pass dropped one (one more pass, then the outer one),
           on the original order otherwise.  The order is the region's
           conjunct order, which the lemmas and later deletions inherit: a
           version that always kept the original order made the same regions
           with their conjuncts reversed, and lost four of seven
           Cinderella games' answers in 600 s (1 run each) *)
        let kept_rev = shrink [] lits in
        Some
          (Formula.and_of
             (if List.length kept_rev < List.length lits then kept_rev
              else List.rev kept_rev))
      else Some (Formula.and_of (passes 0 (widen (passes 0 lits))))

(* [region_inside ~config ~print params v vars w]: a conjunction [r] of
   literals over [params] that holds at [params := v] and implies
   [forall vars. w], or [None] where none is found ([region_by_projection]'s
   failures).  The winning-side dual of [region_by_projection], for a state
   over a real parameter: [r] is [region_by_projection] of [~w] (whose
   variables other than [params], the [vars], are read existentially there,
   so [r /\ exists vars. ~w] is unsatisfiable), started, when [w] mentions no
   variable of [vars], from the literals of an implicant of [w] at the state,
   which already imply [w].  The faces are thus those of [w] itself (an open
   bound [y < 1], a plane [x1 = x2]), where [cube_avoiding] offers only
   bounds at the state's value: over the reals a winning region whose
   boundary is open or not a box was then covered one point per round, each
   next model nearer the boundary and its rationals longer.
   Pre: [~w] with [params := v] is unsatisfiable. *)
let region_inside ~config ~print params v vars w =
  Common.PhaseTime.with_phase "uchc-win-region" @@ fun () ->
  let init =
    let in_vars x = List.Assoc.mem vars ~equal:Ident.tvar_equal x in
    if Set.exists (Formula.tvs_of w) ~f:in_vars then []
    else
      let vmodel =
        Map.Poly.of_alist_exn
          (List.map2_exn params v ~f:(fun (x, _) t -> (x, t)))
      in
      match implicant_at ~print vmodel (Formula.nnf_of w) with
      | ls ->
          (* only literals over [params] that hold at the state (an implicant
             at the state satisfies both; the filter keeps the precondition
             of [init] without relying on it) *)
          List.filter ls ~f:(fun l ->
              Set.for_all (Formula.tvs_of l) ~f:(fun x ->
                  List.Assoc.mem params ~equal:Ident.tvar_equal x)
              &&
              match holds ~print vmodel l with
              | b -> b
              | exception e when not (Common.Timer.is_async e) -> false)
      | exception e when not (Common.Timer.is_async e) -> []
  in
  region_by_projection ~init ~config ~print params v (Formula.mk_neg w)

(** {6 Refinement} *)

(* [add_lemma st q j ci l]: [O(q,j,ci) := O(q,j,ci) /\ exists l.wvars. l.keep],
   unless the frame holds [l] already.  Pre: [~l.keep] holds only of pairs
   [(x, y)] whose witness [y] cannot establish clause [ci]'s body at level [j]
   even over [Over(_, j-1)] (its [reason] at level [j]); local consistency is
   then preserved. *)
let add_lemma st q j ci l =
  Common.PhaseTime.with_phase "uchc-add-lemma" @@ fun () ->
  let o = get_over st q j ci in
  if not (Set.mem o.ids l.id) then
    (* only the new conjunct is simplified: simplifying the whole conjunction
       at every addition made the additions quadratic in the frame's size (a
       C program's loop spent 81 of 120 s here, at a few thousand lemmas).
       [Formula.and_of] drops a [true] side, so a frame that held no lemma
       other than [true] still reads as initial. *)
    let keep = Evaluator.simplify l.keep in
    Hashtbl.set st.over ~key:(key q j ci)
      ~data:
        {
          owit = o.owit @ l.wvars;
          ofml = Formula.and_of [ o.ofml; keep ];
          lemmas = l :: o.lemmas;
          ids = Set.add o.ids l.id;
          nlem = o.nlem + 1;
        }

(* Monotone frames (IC3's [F_i => F_(i+1)]): every lemma of level [j] is
   also a lemma of every level below, so [Over(q, i) => Over(q, j)] for
   [i <= j], syntactically.  This is what makes a lemma valid below the level
   it was found at: its reason at level [j] (a region disjoint from
   [Over(q', j-1)], or an exact copy of [Over(q', j-1)]) implies the reason
   at level [i], since [Over(q', i-1) => Over(q', j-1)].  It also makes
   relative induction sound (in [refine]).  An extension of the published
   procedure, which keeps a lemma at the level it was found at: with
   [uchc_monotone_frames] off (or [COAR_UCHC_NO_MONOTONE] set) no predicate
   is kept monotone ([solve_system_in] leaves [st.monotone] empty), and
   relative induction, which needs it, is off as well. *)

(* [extension_on flag env]: an extension of the UCHC procedure is on when its
   configuration field [flag] says so and the environment variable [env] (a
   switch that predates the field, kept so that earlier experiment scripts
   still run) is unset. *)
let extension_on flag env = flag && Option.is_none (Sys.getenv env)

(* The predicates kept monotone: those without a real parameter whose
   clauses' premises are all over such predicates (the greatest such set).
   Copying a lemma of [q] below its level needs [Over(q', i-1) => Over(q',
   j-1)] for the predicate [q'] of its reason, which occurs in a premise of
   [q]; so the set must be closed under premises.  Real parameters are left
   out because their blocks are exact copies of a level (no cube is taken
   over a real parameter), and copying those below their level made a
   real-valued game's lower frames grow until a refutation found in 2-8 s
   without the copies timed out at 60 s (3 of 3 runs, one binary).  Blocks
   over a real parameter are now regions where [region_by_projection] finds
   one, so the reason is weaker; [COAR_UCHC_MONOTONE_REALS] admits real
   parameters (an experiment switch: on three real-valued games it changed no
   answer). *)
let monotone_preds ?(reals = false) (preds : (Ident.pvar, pred) Map.Poly.t) =
  let ok = (* global-ok: local to one call *) Hashtbl.create (module String) in
  Map.Poly.iteri preds ~f:(fun ~key:p ~data:pr ->
      if
        reals
        || Option.is_some (Sys.getenv "COAR_UCHC_MONOTONE_REALS")
        || not (List.exists pr.params ~f:(fun (_, s) -> Term.is_real_sort s))
      then Hashtbl.set ok ~key:(Ident.name_of_pvar p) ~data:());
  let rec fix () =
    let removed =
      Map.Poly.fold preds ~init:false ~f:(fun ~key:p ~data:pr removed ->
          let n = Ident.name_of_pvar p in
          if
            Hashtbl.mem ok n
            && Array.exists pr.clauses ~f:(fun cl ->
                List.exists cl.prems ~f:(fun pr' ->
                    not (Hashtbl.mem ok (Ident.name_of_pvar pr'.pvar))))
          then (
            Hashtbl.remove ok n;
            true)
          else removed)
    in
    if removed then fix ()
  in
  fix ();
  ok

let is_monotone st q = Hashtbl.mem st.monotone (Ident.name_of_pvar q)

(* [block st q j ci wvars keep reason]: a new lemma at level [j] and every
   level below it (at [j] alone when [q] is not kept monotone), and, for a [Level_free]
   one, at every level of the clause, present and future *)
let block st q j ci wvars keep reason =
  let l = { id = st.next_id; keep; wvars; reason } in
  st.next_id <- st.next_id + 1;
  (match reason with
  | Level_free -> ()
  | Outside _ | Opaque ->
      if st.alt_nest > 0 then Hashtbl.set st.alt_lemmas ~key:l.id ~data:());
  match reason with
  | Level_free ->
      Hashtbl.add_multi st.level_free ~key:(Ident.name_of_pvar q, ci) ~data:l;
      List.iter (Hashtbl.keys st.over) ~f:(fun (n, j', ci') ->
          if String.equal n (Ident.name_of_pvar q) && ci' = ci then
            add_lemma st q j' ci l);
      add_lemma st q j ci l
  | Outside _ | Opaque ->
      if is_monotone st q then
        for i = 0 to j do
          add_lemma st q i ci l
        done
      else add_lemma st q j ci l

(* [block_everywhere st p r]: the [Level_free] lemma [~(g /\ r(args))] for
   every premise [g => p(args)] of every clause whose guard and arguments
   mention no universal variable of the clause.  Pre: [~r] holds of every
   state of [p]'s least solution (so of every level). *)
let block_everywhere st p r =
  let ppr = Map.Poly.find_exn st.preds p in
  Map.Poly.iteri st.preds ~f:(fun ~key:q ~data:qpr ->
      Array.iteri qpr.clauses ~f:(fun ci cl ->
          let univ = Set.Poly.of_list (List.map cl.univ ~f:fst) in
          List.iter cl.prems ~f:(fun pr ->
              if
                Ident.pvar_equal pr.pvar p
                && Set.is_empty (Set.inter univ (Formula.tvs_of pr.guard))
                && List.for_all pr.args ~f:(fun t ->
                    Set.is_empty (Set.inter univ (Term.tvs_of t)))
              then
                block st q 0 ci []
                  (Formula.mk_neg
                     (Formula.mk_and pr.guard
                        (Formula.subst (subst_params ppr pr.args) r)))
                  Level_free)))

(* An experiment switch, [COAR_UCHC_SEED_LEMMAS] set: the claims a solver
   was handed ([seed_lemmas], each a closed [forall x. P(x) => phi(x)], for
   instance another solver's solution) are added as [Level_free] lemmas
   [phi] of every clause of [P] before the search.  Pre (not checked): each
   claim holds of [P]'s least solution; it is the experimenter's
   responsibility, and an answer obtained with an invalid claim means
   nothing.  It exists to ask whether the frames close once given an
   invariant found elsewhere.  A claim of another shape is reported and
   skipped. *)
let seed_lemmas : Formula.t list ref = (* global-ok: an experiment switch read once per solve *) ref []

let add_seed_lemmas ~print st =
  if Option.is_some (Sys.getenv "COAR_UCHC_SEED_LEMMAS") then
    List.iter !seed_lemmas ~f:(fun lemma ->
        let rec strip = function
          | Formula.Bind (Formula.Forall, _, phi, _) -> strip phi
          | phi -> phi
        in
        let body = strip lemma in
        let apps =
          let acc = ref [] in
          ignore
            (Formula.map_atom body ~f:(fun a ->
                 (match a with
                 | Atom.App (Predicate.Var (q, _), args, _)
                   when Map.Poly.mem st.preds q ->
                     acc := (q, args) :: !acc
                 | _ -> ());
                 Formula.mk_atom a));
          !acc
        in
        match apps with
        | [ (q, args) ]
          when List.for_all args ~f:(function Term.Var _ -> true | _ -> false)
          ->
            let pr = Map.Poly.find_exn st.preds q in
            let phi =
              Formula.map_atom body ~f:(function
                | Atom.App (Predicate.Var (q', _), _, _)
                  when Ident.pvar_equal q q' ->
                    (* [body] is [P(x) => phi]: at [P(x)] true it is [phi] *)
                    Formula.mk_true ()
                | a -> Formula.mk_atom a)
            in
            let sub =
              Map.Poly.of_alist_exn
                (List.map2_exn args pr.params ~f:(fun t (x, s) ->
                     match t with
                     | Term.Var (y, _, _) -> (y, Term.mk_var x s)
                     | _ -> assert false))
            in
            let phi = Evaluator.simplify (Formula.subst sub phi) in
            print
            @@ lazy
                 (sprintf "[uchc] seed lemma for %s: %s" (Ident.name_of_pvar q)
                    (Formula.str_of phi));
            Array.iteri pr.clauses ~f:(fun ci _ ->
                block st q 0 ci [] phi Level_free)
        | _ ->
            Out_channel.eprintf "[uchc] seed lemma skipped (shape): %s\n%!"
              (Formula.str_of lemma))

(** {6 Inductive regions with unknown constants} *)

(* [real_directions st q]: linear terms [sum_i a_i x_i] (no constant) over
   [q]'s real parameters, each with its negation, read off the clauses: for
   every real comparison [t1 op t2] in a constraint or a guard, the part of
   [t1 - t2] over the clause's own parameters when the clause is [q]'s, and
   over the arguments of a premise over [q] when those are distinct
   variables, renamed to [q]'s parameters.  A transition [sum b' = sum b + 1]
   thus gives the direction [sum b] on both sides.  With
   [uchc_shifted_directions], also through a premise whose arguments are
   shifted by the clause's own quantified variables ([shift_of] below), and
   with [uchc_clause_shifted_directions] through one change of variables
   for the whole clause ([clause_shift_of] below).  Normalised so that the first coefficient is [1] or [-1].  The result only
   offers faces to a template search, so any set of directions is sound. *)
(* The most directions [real_directions] pairs under
   [uchc_direction_pair_sums]: the sums grow quadratically, and each is a
   face the constant search may raise. *)
let max_pair_sum_bases = 16

let real_directions ~config st q =
  let name = Ident.name_of_pvar q in
  match Hashtbl.find st.directions name with
  | Some ds -> ds
  | None ->
      let qpr = Map.Poly.find_exn st.preds q in
      let real_params =
        List.filter qpr.params ~f:(fun (_, s) -> Term.is_real_sort s)
      in
      let seen =
        (* global-ok: local to one call *) Hashtbl.create (module String)
      in
      let dirs = (* global-ok: local to one call *) ref [] in
      let monos = (* global-ok: local to one call *) ref [] in
      let add mono =
        match Map.Poly.min_elt mono with
        | None -> ()
        | Some (_, c0) ->
            (* normalised so that its first coefficient is [1] *)
            monos := Map.Poly.map mono ~f:(fun c -> Q.(c / c0)) :: !monos;
            let k = Q.abs c0 in
            List.iter
              [ k; Q.neg k ]
              ~f:(fun k ->
                let d =
                  Evaluator.simplify_term @@ AffineTerm.mk_real_term
                  @@ Map.Poly.of_alist_exn
                  @@ List.map (Map.Poly.to_alist mono) ~f:(fun (x, c) ->
                      (Some (Term.mk_var x T_real.SReal), Value.Real Q.(c / k)))
                in
                let key = Term.str_of d in
                if not (Hashtbl.mem seen key) then (
                  Hashtbl.set seen ~key ~data:();
                  dirs := d :: !dirs))
      in
      (* the monomials of [e] over the variables [ren] maps, renamed *)
      let part ren e =
        match Normalizer.linear_real_monomials_of (Value.Real Q.one) e with
        | exception e when not (Common.Timer.is_async e) -> ()
        | mono ->
            add
            @@ Map.Poly.fold mono ~init:Map.Poly.empty ~f:(fun ~key ~data acc ->
                match (key, data) with
                | Some (Term.Var (x, _, _)), Value.Real c -> (
                    match List.Assoc.find ren ~equal:Ident.tvar_equal x with
                    | Some p -> Map.Poly.set acc ~key:p ~data:c
                    | None -> acc)
                | _ -> acc)
      in
      (* the monomials of a linear real term, the constant dropped; [None]
         when it is not linear *)
      let mono_of e =
        match Normalizer.linear_real_monomials_of (Value.Real Q.one) e with
        | exception e when not (Common.Timer.is_async e) -> None
        | m ->
            Map.Poly.fold m ~init:(Some Map.Poly.empty)
              ~f:(fun ~key ~data acc ->
                match (acc, key, data) with
                | None, _, _ -> None
                | Some acc, None, _ -> Some acc
                | Some acc, Some (Term.Var (x, _, _)), Value.Real c ->
                    Some
                      (Map.Poly.update acc x ~f:(function
                        | None -> c
                        | Some c' -> Q.(c + c')))
                | Some _, _, _ -> None)
      in
      (* [shift_of cl pm] for a premise [pm] of [cl] whose arguments are not
         all distinct variables: when every real argument [t_i] has a
         variable [w_i] of the clause's own quantifiers ([ex], then [univ])
         with a non-zero coefficient [c_i] that occurs in no other argument,
         the change of variables [w_i := (y_i - (t_i - c_i w_i)) / c_i], with
         [y_i] fresh and standing for the premise's [i]-th parameter, as a map
         on monomials, and the pairs [(y_i, q_i)] naming those parameters.
         The change is a bijection between [w] and [y] at fixed other
         variables, so a comparison [d(w, x) op 0] of the clause is the
         comparison [d'(y, x) op 0] of the premise's state and the clause's
         parameters: the stepmother's [sum a <= 1] at [P(x + a)] is [sum y -
         sum x <= 1], which offers [sum y] for [P] and [sum x] for the
         clause's predicate.  Off without [uchc_shifted_directions]. *)
      (* [change_vars picks m]: the monomials [m] with each [w] of [picks]
         replaced by [(y - rest) / c], in order; sound as a reading of [m]
         over [y] when no [rest] holds a later [w] (or the change is
         otherwise invertible, as [shift_of]'s per-argument one is) *)
      let change_vars picks m =
        List.fold picks ~init:m ~f:(fun m (y, w, c, rest) ->
            match Map.Poly.find m w with
            | None -> m
            | Some k ->
                let r = Q.(k / c) in
                let m = Map.Poly.set (Map.Poly.remove m w) ~key:y ~data:r in
                Map.Poly.fold rest ~init:m ~f:(fun ~key ~data m ->
                    Map.Poly.update m key ~f:(function
                      | None -> Q.(neg r * data)
                      | Some c' -> Q.(c' - (r * data)))))
      in
      let shift_of cl pm =
        let args = pm.args in
        if
          List.for_all args ~f:(function Term.Var _ -> true | _ -> false)
          && not
               (List.contains_dup ~compare:Ident.tvar_compare
                  (List.filter_map args ~f:(function
                    | Term.Var (x, _, _) -> Some x
                    | _ -> None)))
        then None
        else
          let pr' = Map.Poly.find_exn st.preds pm.pvar in
          let quant = List.map (cl.ex @ cl.univ) ~f:fst in
          let indexed = List.mapi args ~f:(fun i t -> (i, t)) in
          let pick (i, t) =
            match mono_of t with
            | None -> None
            | Some m ->
                List.find_map quant ~f:(fun w ->
                    match Map.Poly.find m w with
                    | Some c
                      when Q.(c <> zero)
                           && List.for_all indexed ~f:(fun (j, t') ->
                               j = i || not (Set.mem (Term.tvs_of t') w)) ->
                        Some (w, c, Map.Poly.remove m w)
                    | _ -> None)
          in
          let reals =
            List.filter (List.zip_exn indexed pr'.params)
              ~f:(fun ((_, t), (_, s)) ->
                Term.is_real_sort s
                (* with [uchc_clause_shifted_directions], a constant argument
                   is left out: it fixes the premise's parameter, has no
                   variable to change, and the others' change stays a
                   bijection without it *)
                && not
                     (config.Config.uchc_clause_shifted_directions
                     && Set.is_empty (Term.tvs_of t)))
          in
          let picks = List.map reals ~f:(fun (it, _) -> pick it) in
          if List.is_empty reals || not (List.for_all picks ~f:Option.is_some)
          then None
          else
            let picks =
              (* [y_i] named after the position: local monomial keys that
                 never enter a formula, and no fresh-name counter is moved *)
              List.mapi
                (List.zip_exn reals (List.filter_opt picks))
                ~f:(fun i ((_, (qi, _)), (w, c, rest)) ->
                  (Ident.Tvar (sprintf "#shifted_arg%d" i), qi, w, c, rest))
            in
            let sub =
              change_vars
                (List.map picks ~f:(fun (y, _, w, c, rest) -> (y, w, c, rest)))
            in
            (* counted for a firing census: a premise read only because a
               constant argument was left out *)
            if List.length reals < List.count pr'.params ~f:(fun (_, s) ->
                   Term.is_real_sort s)
            then
              Common.PhaseTime.with_phase "uchc-fire-shift-constant-skip"
                (fun () -> ());
            Some (List.map picks ~f:(fun (y, qi, _, _, _) -> (y, qi)), sub)
      in
      (* [clause_shift_of cl] (with [uchc_clause_shifted_directions]): the
         change of variables of [shift_of] made once for the whole clause.
         A quantified variable [w] of [cl] is picked when it occurs in some
         premise argument, every premise argument it occurs in is one same
         linear term [t = c w + r] ([c <> 0], the same monomials) at one
         same position [i] of premises over one same predicate [p'] whose
         [i]-th parameter is real, and [r] holds no quantified variable of
         [cl]; then [w := (y_w - r) / c] with [y_w] fresh.  Since every [r]
         is free of the picked variables, the change is a bijection between
         the picked [w] and the [y] at fixed other variables, so a
         comparison of the clause is the same comparison over [y] and the
         rest; [y_w] stands for [p']'s [i]-th parameter in every premise
         where [w] occurs.  The result: the pairs [(y_w, (p', q_i))] and
         the map on monomials, or [None] when nothing is picked.
         Deterministic: [w] in the clause's quantifier order. *)
      let clause_shift_of cl =
        let quant = List.map (cl.ex @ cl.univ) ~f:fst in
        let is_quant x = List.exists quant ~f:(Ident.tvar_equal x) in
        let picks =
          List.filter_map quant ~f:(fun w ->
              let sites =
                List.concat_map cl.prems ~f:(fun pm ->
                    List.filter_mapi pm.args ~f:(fun i t ->
                        if Set.mem (Term.tvs_of t) w then Some (pm.pvar, i, t)
                        else None))
              in
              match sites with
              | [] -> None
              | (pv, i, t) :: _ -> (
                  match mono_of t with
                  | None -> None
                  | Some m -> (
                      match Map.Poly.find m w with
                      | Some c when Q.(c <> zero) ->
                          let rest = Map.Poly.remove m w in
                          let same (pv', i', t') =
                            Ident.pvar_equal pv pv' && i = i'
                            &&
                            match mono_of t' with
                            | Some m' -> Map.Poly.equal Q.equal m m'
                            | None -> false
                          in
                          let pr' = Map.Poly.find_exn st.preds pv in
                          let qi, s = List.nth_exn pr'.params i in
                          if
                            Term.is_real_sort s
                            && (not
                                  (List.exists (Map.Poly.keys rest)
                                     ~f:is_quant))
                            && List.for_all sites ~f:same
                          then Some (w, c, rest, pv, qi)
                          else None
                      | _ -> None)))
        in
        if List.is_empty picks then None
        else
          let picks =
            (* local monomial keys that never enter a formula *)
            List.mapi picks ~f:(fun j (w, c, rest, pv, qi) ->
                (Ident.Tvar (sprintf "#clause_shifted_arg%d" j), w, c, rest, pv, qi))
          in
          Some
            ( List.map picks ~f:(fun (y, _, _, _, pv, qi) -> (y, (pv, qi))),
              change_vars
                (List.map picks ~f:(fun (y, w, c, rest, _, _) -> (y, w, c, rest)))
            )
      in
      let shifted = config.Config.uchc_shifted_directions in
      let diffs phi =
        let pos, neg = Formula.atoms_of phi in
        Set.to_list (Set.union pos neg)
        |> List.filter_map ~f:(function
          | Atom.App (Predicate.Psym _, [ t1; t2 ], _)
            when Term.is_real_sort (Term.sort_of t1) ->
              Some (T_real.mk_rsub t1 t2)
          | _ -> None)
      in
      Map.Poly.iteri st.preds ~f:(fun ~key:p ~data:pr ->
          Array.iter pr.clauses ~f:(fun cl ->
              let es =
                List.concat_map
                  (cl.constr :: List.map cl.prems ~f:(fun pm -> pm.guard))
                  ~f:diffs
              in
              let rens =
                (if Ident.pvar_equal p q then
                   [ List.map real_params ~f:(fun (x, _) -> (x, x)) ]
                 else [])
                @ List.filter_map cl.prems ~f:(fun pm ->
                    if not (Ident.pvar_equal pm.pvar q) then None
                    else
                      let vs =
                        List.map pm.args ~f:(function
                          | Term.Var (x, _, _) -> Some x
                          | _ -> None)
                      in
                      if
                        List.for_all vs ~f:Option.is_some
                        && not
                             (List.contains_dup ~compare:Ident.tvar_compare
                                (List.filter_opt vs))
                      then
                        Some
                          (List.filter_map
                             (List.zip_exn (List.filter_opt vs) qpr.params)
                             ~f:(fun (x, (p, s)) ->
                               if Term.is_real_sort s then Some (x, p) else None))
                      else None)
              in
              List.iter rens ~f:(fun ren ->
                  if not (List.is_empty ren) then List.iter es ~f:(part ren));
              let before = List.length !dirs in
              let own = Ident.pvar_equal p q in
              (* every comparison of [cl] read through the change [sub]:
                 with [own], over [q]'s parameters (the clause's own); and
                 over the parameters [ys] names for [q]'s premises *)
              let read_through ~ys sub =
                List.iter es ~f:(fun e ->
                    match mono_of e with
                    | None -> ()
                    | Some m ->
                        let m = sub m in
                        let keep f =
                          Map.Poly.fold m ~init:Map.Poly.empty
                            ~f:(fun ~key ~data acc ->
                              if Q.(data = zero) then acc
                              else
                                match f key with
                                | Some k -> Map.Poly.set acc ~key:k ~data
                                | None -> acc)
                        in
                        if own then
                          add
                            (keep (fun x ->
                                 if
                                   List.exists real_params ~f:(fun (y, _) ->
                                       Ident.tvar_equal x y)
                                 then Some x
                                 else None));
                        if not (List.is_empty ys) then
                          add
                            (keep (fun x ->
                                 List.Assoc.find ys ~equal:Ident.tvar_equal x)))
              in
              if shifted then
                List.iter cl.prems ~f:(fun pm ->
                    if own || Ident.pvar_equal pm.pvar q then
                      match shift_of cl pm with
                      | None -> ()
                      | Some (ys, sub) ->
                          read_through
                            ~ys:
                              (if Ident.pvar_equal pm.pvar q then ys else [])
                            sub);
              (* counted for a firing census: a direction only the shifted
                 reading offers *)
              if List.length !dirs > before then
                Common.PhaseTime.with_phase "uchc-fire-shifted-direction"
                  (fun () -> ());
              let before = List.length !dirs in
              if shifted && config.Config.uchc_clause_shifted_directions then (
                match clause_shift_of cl with
                | None -> ()
                | Some (ys, sub) ->
                    let ys =
                      List.filter_map ys ~f:(fun (y, (pv, qi)) ->
                          if Ident.pvar_equal pv q then Some (y, qi) else None)
                    in
                    if own || not (List.is_empty ys) then read_through ~ys sub);
              (* counted for a firing census: a direction only the
                 clause-wide change offers *)
              if List.length !dirs > before then
                Common.PhaseTime.with_phase
                  "uchc-fire-clause-shifted-direction" (fun () -> ())));
      (* With [uchc_direction_pair_sums]: the sum of every two directions
         read above whose supports are disjoint, when at most
         [max_pair_sum_bases] distinct directions were read.  A face over a
         sum is not a face of either summand, so a region whose faces bound
         two coordinates together (Cinderella's safe set at capacity 2 on
         five buckets, [b_i + b_(i+2) <= 1] beside [sum b <= 3/2]) lies in
         the template only with them.  Directions only offer faces to the
         search, so the added ones change what is found, never soundness. *)
      if config.Config.uchc_direction_pair_sums then begin
        let bases =
          (* the alists compared, with zarith's own comparison of the
             coefficients: a total order on the directions read *)
          List.dedup_and_sort !monos ~compare:(fun m1 m2 ->
              Stdlib.compare (Map.Poly.to_alist m1) (Map.Poly.to_alist m2))
        in
        if List.length bases <= max_pair_sum_bases then begin
          let before = List.length !dirs in
          List.iteri bases ~f:(fun i m1 ->
              List.iteri bases ~f:(fun j m2 ->
                  if
                    i < j
                    && Map.Poly.for_alli m1 ~f:(fun ~key ~data:_ ->
                           not (Map.Poly.mem m2 key))
                  then
                    add
                      (Map.Poly.merge m1 m2 ~f:(fun ~key:_ -> function
                         | `Left c | `Right c -> Some c
                         | `Both (c, _) -> Some c))));
          if List.length !dirs > before then
            Common.PhaseTime.event_here "uchc-fire-direction-pair-sums"
        end
      end;
      let ds = List.rev !dirs in
      Hashtbl.set st.directions ~key:name ~data:ds;
      ds

(* The most alternatives [guard_alternatives] returns; past it the
   remaining ones are dropped, which only loses selections. *)
let max_guard_alternatives = 256

(* [guard_alternatives univ g]: lists of literals [ls_1, ..., ls_n] of the
   guard [g], each [ls_i] the conjuncts of one disjunct of a disjunctive
   normal form of the part of [g] that mentions a variable of [univ], so
   that [g] implies [\/_i /\ ls_i] (at most [max_guard_alternatives] of them,
   when [g] has more the rest are left out and the implication is lost; the
   callers use the alternatives only to read terms off, never as [g]).
   Conjuncts free of [univ] are left out at every level: they cannot hold an
   equality that defines a variable of [univ].  So a guard that puts
   conditions on the state beside the list of moves,
   [(and cap_1 .. cap_k (or move_1 .. move_m))], has the [m] alternatives of
   its moves, as the distributed form [(or (and cap_1 .. cap_k move_1) ..)]
   has; a guard without a conjunct that is a disjunction keeps its top-level
   disjuncts, each with its conjuncts that mention [univ]. *)
let guard_alternatives univ g =
  let univ = Set.Poly.of_list (List.map univ ~f:fst) in
  let mentions phi = not (Set.is_empty (Set.inter (Formula.tvs_of phi) univ)) in
  let rec alts phi =
    match Formula.disjuncts_list_of phi with
    | _ :: _ :: _ as ds ->
        List.take (List.concat_map ds ~f:alts) max_guard_alternatives
    | _ -> (
        match Formula.conjuncts_list_of phi with
        | _ :: _ :: _ as cs ->
            List.fold (List.filter cs ~f:mentions) ~init:[ [] ] ~f:(fun acc c ->
                let cs' = alts c in
                List.take
                  (List.concat_map acc ~f:(fun ls ->
                       List.map cs' ~f:(fun ls' -> ls @ ls')))
                  max_guard_alternatives)
        | _ -> [ [ phi ] ])
  in
  alts g

(* [guard_selections univ g]: for each alternative of the guard [g]
   ([guard_alternatives]) that determines a value for every variable of
   [univ], those values as a selection (terms over the variables outside
   [univ]).  The values are read off the alternative's linear real
   literals in two ways, repeated until every variable has one or neither
   applies:
   - an equality that, under the values already chosen, mentions one
     variable of [univ] defines it (solved for it, the rest free of [univ]);
   - a variable no equality defines, and that no literal ties to a
     variable outside [univ] (a choice independent of the state), takes a
     value the alternative's literals over it and constants alone admit:
     the first of their roots, then of the midpoints of two consecutive
     roots, under which each literal that has become ground holds.  Such a
     value satisfies those literals at every state, so the selection
     covers every state where the rest of the alternative holds, as a
     definition by equalities does.  A variable whose range depends on the
     state (a Nim move [0 <= z /\ z + 1 <= x]) gets no value: a constant
     from its range would lie outside it at some states.
   A guard listing the moves of a player ([z = x] for the variables a move
   keeps, [z = 0] for those it clears) gives one selection per move, which
   covers every state, also when the moves sit in a conjunct beside
   conditions on the state (a capacity bound).  An opponent's choice that
   no literal ties to the state (a value [T] the guard only bounds,
   [1 <= T <= 5], and a component set to it, [R' = T]) is given a value of
   its range instead of leaving the alternative without a selection; such
   a value never makes the guard false where the alternative holds, since
   the literals that bound it hold under it.  A selection made at a model
   is valid only on the part of the guard the model satisfies.
   Why reading more alternatives, or choosing a value, cannot make an
   answer wrong: a selection is only a choice of instances for the guard's
   universal variables, and the lemmas built from it ([family]) are
   [~(g /\ r(ts))] with [g] the whole guard under the selection, whichever
   terms are selected; any terms are allowed there.  The alternatives and
   the values decide which instances are tried, never what a lemma
   states. *)
let guard_selections univ g =
  let is_univ x = List.Assoc.mem univ ~equal:Ident.tvar_equal x in
  let mentions_univ t =
    List.exists univ ~f:(fun (z, _) -> Set.mem (Term.tvs_of t) z)
  in
  (* [Some (us, rest)]: the literal's two sides as [sum us + rest], with
     [us] the nonzero coefficients of the variables of [univ] *)
  let linear t1 t2 =
    match
      Normalizer.linear_real_monomials_of (Value.Real Q.one)
        (T_real.mk_rsub t1 t2)
    with
    | exception e when not (Common.Timer.is_async e) -> None
    | mono ->
        let us =
          Map.Poly.fold mono ~init:[] ~f:(fun ~key ~data acc ->
              match (key, data) with
              | Some (Term.Var (x, _, _)), Value.Real c
                when is_univ x && not (Q.equal c Q.zero) ->
                  (x, c) :: acc
              | _ -> acc)
        in
        let rest =
          Map.Poly.filter_keys mono ~f:(function
            | Some (Term.Var (x, _, _)) -> not (is_univ x)
            | _ -> true)
        in
        if Map.Poly.for_alli rest ~f:(fun ~key ~data:_ ->
               match key with None -> true | Some t -> not (mentions_univ t))
        then Some (us, rest)
        else None
  in
  let solve rest c =
    Evaluator.simplify_term
      (AffineTerm.mk_real_term
         (AffineTerm.real_div rest (Value.Real (Q.neg c))))
  in
  let sides = function
    | Formula.Atom (Atom.App (Predicate.Psym _, [ t1; t2 ], _), _)
    | Formula.UnaryOp
        (Formula.Not, Formula.Atom (Atom.App (Predicate.Psym _, [ t1; t2 ], _), _), _)
      when Term.is_real_sort (Term.sort_of t1) ->
        Some (t1, t2)
    | _ -> None
  in
  let is_eq = function
    | Formula.Atom (Atom.App (Predicate.Psym T_bool.Eq, [ t1; _ ], _), _) ->
        Term.is_real_sort (Term.sort_of t1)
    | _ -> false
  in
  List.filter_map (guard_alternatives univ g) ~f:(fun d ->
      let under defs phi = Formula.subst defs phi in
      (* the equalities, until none defines one more variable *)
      let rec by_equalities defs =
        let next =
          List.find_map d ~f:(fun lit ->
              if not (is_eq lit) then None
              else
                match sides (under defs lit) with
                | None -> None
                | Some (t1, t2) -> (
                    match linear t1 t2 with
                    | Some ([ (z, c) ], rest) when not (Map.Poly.mem defs z) ->
                        Some (z, solve rest c)
                    | _ -> None))
        in
        match next with
        | None -> defs
        | Some (z, t) ->
            by_equalities
              (Map.Poly.set
                 (Map.Poly.map defs ~f:(Term.subst (Map.Poly.singleton z t)))
                 ~key:z ~data:t)
      in
      let ground_ok defs =
        List.for_all d ~f:(fun lit ->
            let lit = under defs lit in
            (not (Set.is_empty (Formula.tvs_of lit)))
            || not (Formula.is_false (Evaluator.simplify lit)))
      in
      (* a value for [z] from the literals over [z] and constants alone *)
      let by_range defs z =
        let roots =
          List.filter_map d ~f:(fun lit ->
              match sides (under defs lit) with
              | None -> None
              | Some (t1, t2) -> (
                  match linear t1 t2 with
                  | Some ([ (z', c) ], rest)
                    when Ident.tvar_equal z z'
                         && Map.Poly.for_alli rest ~f:(fun ~key ~data:_ ->
                                Option.is_none key) -> (
                      match Map.Poly.find rest None with
                      | Some (Value.Real k) -> Some Q.(neg k / c)
                      | None -> Some Q.zero
                      | Some _ -> None)
                  | _ -> None))
          |> List.dedup_and_sort ~compare:Q.compare
        in
        let mids =
          match roots with
          | [] -> []
          | _ :: tl ->
              List.map2_exn (List.drop_last_exn roots) tl ~f:(fun a b ->
                  Q.((a + b) / of_int 2))
        in
        List.find_map (roots @ mids) ~f:(fun q ->
            let defs' =
              Map.Poly.set
                (Map.Poly.map defs
                   ~f:(Term.subst (Map.Poly.singleton z (T_real.mk_real q))))
                ~key:z ~data:(T_real.mk_real q)
            in
            if ground_ok defs' then Some defs' else None)
      in
      (* [z] is constrained independently of the state: every literal
         that mentions it, under [defs], mentions no variable outside
         [univ] *)
      let state_free defs z =
        List.for_all d ~f:(fun lit ->
            let vs = Formula.tvs_of (under defs lit) in
            (not (Set.mem vs z)) || Set.for_all vs ~f:is_univ)
      in
      let rec complete defs =
        let defs = by_equalities defs in
        let open_ =
          List.filter univ ~f:(fun (z, _) -> not (Map.Poly.mem defs z))
        in
        if List.is_empty open_ then Some defs
        else
          List.find_map open_ ~f:(fun (z, s) ->
              if Term.is_real_sort s && state_free defs z then
                (* counted for a firing census: a selection that only a
                   value from a range completes *)
                Common.PhaseTime.with_phase "uchc-select-range" (fun () ->
                    by_range defs z)
              else None)
          |> Option.bind ~f:complete
      in
      complete Map.Poly.empty)

(* [thresholds st]: the numerals [k] of the real comparisons in the clauses
   (their constant parts, and [0]), and the sums and differences of two of
   them, each with both signs, in increasing order: the values a region's
   constants are widened to ([inductive_region]), as in widening with
   thresholds (Blanchet et al., "A Static Analyzer for Large Safety-Critical
   Software", PLDI 2003).  With [halves], also half of each of those: a
   game's inductive bound need not be a combination of its numerals (five
   buckets of which two are emptied after one unit is added keep
   [sum b <= t] exactly when [3 (t + 1) / 5 <= t], first at [t = 3/2], on a
   game whose numerals are [0, 1, 2]).  Thresholds only choose the
   constants a search tries, so any set is sound. *)
let thresholds ?(halves = false) st =
  let ks = (* global-ok: local to one call *) ref [ Q.zero ] in
  Map.Poly.iter st.preds ~f:(fun pr ->
      Array.iter pr.clauses ~f:(fun cl ->
          List.iter
            (cl.constr :: List.map cl.prems ~f:(fun pm -> pm.guard))
            ~f:(fun phi ->
              let pos, neg = Formula.atoms_of phi in
              Set.iter (Set.union pos neg) ~f:(function
                | Atom.App (Predicate.Psym _, [ t1; t2 ], _)
                  when Term.is_real_sort (Term.sort_of t1) -> (
                    match
                      Normalizer.linear_real_monomials_of (Value.Real Q.one)
                        (T_real.mk_rsub t1 t2)
                    with
                    | exception e when not (Common.Timer.is_async e) -> ()
                    | mono -> (
                        match Map.Poly.find mono None with
                        | Some (Value.Real c) -> ks := Q.abs c :: !ks
                        | _ -> ()))
                | _ -> ()))));
  let ks = List.dedup_and_sort ~compare:Q.compare !ks in
  let ts =
    List.concat_map ks ~f:(fun a ->
        List.concat_map ks ~f:(fun b ->
            [ a; Q.neg a; Q.(a + b); Q.(neg (a + b)); Q.(a - b) ]))
  in
  List.dedup_and_sort ~compare:Q.compare
  @@ if halves then ts @ List.map ts ~f:(fun t -> Q.(t / of_int 2)) else ts

(* A lemma of a region family: [fkeep = ~(fguard /\ r(fargs))] for clause
   [fci] of [fp], with [r] the region over [ftarget] its reason names; the
   guard and the arguments are over the clause's parameters and witnesses *)
type flemma = {
  fp : Ident.pvar;
  fci : int;
  fkeep : Formula.t;
  freason : reason;
  ftarget : Ident.pvar;
  fguard : Formula.t;
  fargs : Term.t list;
}

(* [family st q r]: the lemmas a region [r] over [q]'s parameters induces,
   and the regions they rest on.  First, for every premise [g => q(ts)] of
   every clause, the lemma [~(g /\ r(ts))], where [g] or [ts] mention a
   universal variable once for each selection of the clause's universal
   variables that [guard_selections] reads off [g] (none when it reads
   none), and, with [st.family_model_selections = n > 0] and a [sel_cache]
   (a lose-region generalisation's), once for each of at most [n] selections [select] reads off a model of [g /\ r(ts)] (with
   [r] at the clause's own state too when [p = q]), each model asked where
   the lemmas taken so far still hold.  Then, for
   every other predicate [p'] whose clauses all have no witness and each
   received a lemma, the region [r'] of [p']'s states that every clause
   blocks ([/\_c \/_l (g_l /\ r(ts_l))]), and the lemmas [~(g /\ r'(ts))] for
   the premises over [p'].  Each lemma's reason is the region over its
   premise's predicate.  [print] receives, under [verbose], each premise's
   model selections (guards and arguments) when they are read; it changes
   nothing else. *)
(* [restates pr cl]: the clause is [P(x) <= P(x)], one premise over its own
   predicate at its own parameters, unguarded and unconstrained.  Such a
   clause adds nothing to the least solution, and in a derived region its
   part is excluded by the region's own lemma at that premise, which the
   family adds with the other premises over the derived predicate. *)
let restates (pr : pred) cl =
  List.is_empty cl.ex && List.is_empty cl.univ
  && Formula.is_true (Evaluator.simplify cl.constr)
  &&
  match cl.prems with
  | [ pm ] ->
      Ident.pvar_equal pm.pvar pr.name
      && Formula.is_true (Evaluator.simplify pm.guard)
      && List.length pm.args = List.length pr.params
      && List.for_all2_exn pm.args pr.params ~f:(fun t (x, _) ->
          match t with Term.Var (y, _, _) -> Ident.tvar_equal x y | _ -> false)
  | _ -> false

(* Tables keyed by physical identity: a value found is the very value
   stored, so what was computed from it applies unchanged; the address hash
   only spreads the buckets (a value moved by the collector is missed and
   computed again, never confused with another). *)
module PhysFormulaTbl = Stdlib.Hashtbl.Make (struct
  type t = Formula.t

  let equal = phys_equal
  let hash = Common.Ext.Hashtbl.phys_hash
end)

(* [binder_free phi]: [phi] has no quantifier, no [let] and no array
   [lambda], so [Formula.subst] draws no fresh name on it and reads nothing of
   it beyond its own nodes *)
let binder_free phi =
  Formula.is_quantifier_free phi && Formula.is_let_free phi
  && not
       (Set.exists (Formula.funsyms_of phi) ~f:(function
         | T_array.ALambda _ -> true
         | _ -> false))

(* [subst_region sub memo region]: [Formula.subst sub region], structurally,
   with the image of each maximal non-conjunction subformula of [region]
   that is [binder_free] kept in [memo] by its physical identity and reused.
   Exact: [Formula.subst] maps a conjunction node to the conjunction of its
   operands' images with the node's own info, and the image of a
   binder-free subformula is a function of that subformula and [sub] alone
   (no fresh name is drawn, and the names spelled in the whole formula,
   which only a renaming binder reads, are not read).  Where [region] has a
   subformula that is not binder-free, the whole of [region] is substituted
   as before.  Why: in a lose-region generalisation the regions are
   sub-conjunctions of one region's literals, and each instance a premise's
   model selections gave is rebuilt at every deletion step; substituting
   the whole region again each time took 22 of 167 s of the generalisations
   on a termination input. *)
let subst_region sub memo region =
  let exception Whole in
  let rec go = function
    | Formula.BinaryOp (And, a, b, info) ->
        let a' = go a in
        let b' = go b in
        Formula.mk_and ~info a' b'
    | leaf -> (
        match PhysFormulaTbl.find_opt memo leaf with
        | Some (Some image) -> image
        | Some None -> raise Whole
        | None ->
            if binder_free leaf then (
              let image = Formula.subst sub leaf in
              PhysFormulaTbl.replace memo leaf (Some image);
              image)
            else (
              PhysFormulaTbl.replace memo leaf None;
              raise Whole))
  in
  try go region with Whole -> Formula.subst sub region

(* [subst_connectives sub memo phi]: [Formula.subst sub phi], structurally,
   with the image of each maximal subformula of [phi] that is neither a
   negation nor a binary connective (an atom, as a rule) kept in [memo] by
   its physical identity and reused, when that subformula is [binder_free].
   Exact: [Formula.subst] maps a negation or a binary connective node to the
   same node over its operands' images with the node's own info, and the
   image of a binder-free subformula is a function of that subformula and
   [sub] alone (as for [subst_region]).  Where [phi] has a subformula that is
   not binder-free, the whole of [phi] is substituted as before.  Why: a
   derived region of a lose-region generalisation ([family]) is rebuilt at
   every deletion step from the same atoms (the kept literal images and
   guards of the first-level lemmas) under new connective nodes, so a table
   keyed by the region's maximal conjuncts never hit; its atoms are the same
   values at every step.  Substituting the derived regions anew took 33 of
   151 s of the generalisations on a termination input. *)
let subst_connectives sub memo phi =
  let exception Whole in
  let rec go = function
    | Formula.UnaryOp (op, a, info) -> Formula.mk_unop ~info op (go a)
    | Formula.BinaryOp (op, a, b, info) ->
        let a' = go a in
        let b' = go b in
        Formula.mk_binop ~info op a' b'
    | leaf -> (
        match PhysFormulaTbl.find_opt memo leaf with
        | Some (Some image) -> image
        | Some None -> raise Whole
        | None ->
            if binder_free leaf then (
              let image = Formula.subst sub leaf in
              PhysFormulaTbl.replace memo leaf (Some image);
              image)
            else (
              PhysFormulaTbl.replace memo leaf None;
              raise Whole))
  in
  try go phi with Whole -> Formula.subst sub phi

(* [subst_ren ren phi]: [Formula.subst ren phi], and [phi] itself when
   [ren] is empty (the substitution is then the identity on the structure:
   no variable is replaced and no binder clashes, so nothing is renamed and
   no fresh name is drawn).  Why: a clause without witnesses renames
   nothing, and copying its level-free lemmas at every deletion step of a
   generalisation cost seconds on termination inputs. *)
let subst_ren ren phi =
  if Map.Poly.is_empty ren then phi else Formula.subst ren phi

let family ?(with_constraints = false) ?(with_restating = false) ?sel_cache
    ?static_cache ?extra_cache ?(print = fun _ -> ()) st q r =
  let lemmas_for target region =
    let tpr = Map.Poly.find_exn st.preds target in
    Map.Poly.fold st.preds ~init:[] ~f:(fun ~key:p ~data:pr acc ->
        Array.foldi pr.clauses ~init:acc ~f:(fun ci acc cl ->
            let univ = Set.Poly.of_list (List.map cl.univ ~f:fst) in
            let free_of_univ vs = Set.is_empty (Set.inter vs univ) in
            List.foldi cl.prems ~init:acc ~f:(fun pi acc pm ->
                if not (Ident.pvar_equal pm.pvar target) then acc
                else
                  (* with [memo], the region's image is built from the
                     images kept there: by [subst_region] over the region
                     the generalisation deletes from, whose literals are
                     the same values at every step, and by
                     [subst_connectives] over a derived region, whose atoms
                     are (the first-level lemmas' kept images and cached
                     guards, under new connectives) *)
                  let of_parts ?memo (g, ts) =
                    let sub = subst_params tpr ts in
                    {
                      fp = p;
                      fci = ci;
                      fkeep =
                        Formula.mk_neg
                          (Formula.mk_and g
                             (match memo with
                             | None -> Formula.subst sub region
                             | Some memo ->
                                 if Ident.pvar_equal target q then
                                   subst_region sub memo region
                                 else subst_connectives sub memo region));
                      freason = Outside (target, region);
                      ftarget = target;
                      fguard = g;
                      fargs = ts;
                    }
                  in
                  let inst_parts sub =
                    let g = Evaluator.simplify (Formula.subst sub pm.guard) in
                    let ts = List.map pm.args ~f:(Term.subst sub) in
                    if
                      free_of_univ (Formula.tvs_of g)
                      && List.for_all ts ~f:(fun t ->
                          free_of_univ (Term.tvs_of t))
                    then Some (g, ts)
                    else None
                  in
                  let inst sub = Option.map (inst_parts sub) ~f:of_parts in
                  (* [uchc_family_model_selections]: instances whose
                     terms come from models of the premise reaching the
                     region.  [select]'s terms satisfy the guard and put the
                     arguments in the region at the model, so the lemma
                     excludes the model's state; any terms give a valid
                     lemma, so a model or a selection that fails only means
                     fewer lemmas.  With [sel_cache] (one generalisation's
                     deletion loop), a premise's selections are read once,
                     at the first region asked, and reused for the larger
                     regions the deletions make: they stay valid instances,
                     and a larger region only widens what each excludes.
                     Most premises reach no region at all (their guard
                     contradicts it), and each such premise costs one
                     unsatisfiable question per generalisation: on a run
                     with 95 generalisations, 37,255 of 58,957 questions.  So,
                     with [sel_cache], a premise that gave no instance in 3
                     consecutive generalisations is skipped in the next
                     [2^(m-3)] (at most 32) after its [m]-th such miss, and
                     asked again after; one instance resets it.  A skip only
                     means fewer lemmas, by the same argument as a failed
                     model, and a premise that never reaches costs about
                     [3 + log2 G] questions over [G] generalisations
                     instead of [G].  Each question is bounded by 1 s: a
                     question that decides takes about a millisecond (58,957
                     on one termination input averaged 1.2 ms), and one on
                     another held the run for its whole 300 s budget; a
                     question that meets the bound gives no instance.  The
                     cache stores each instance's guard and arguments, so a
                     larger region rebuilds only the lemma.  Only within a
                     generalisation (with [sel_cache]): the template search
                     of [inductive_region] calls the family with another
                     region at every step and no cache, and on games whose
                     model questions took about 0.4 s each the selections
                     spent the whole budget there *)
                  let by_model () =
                    let n = st.family_model_selections in
                    if
                      n <= 0 || List.is_empty cl.univ
                      || Option.is_none sel_cache
                    then []
                    else
                      Common.PhaseTime.with_phase "uchc-family-model-select"
                      @@ fun () ->
                      let reach () =
                        Formula.mk_and pm.guard
                          (Formula.subst (subst_params tpr pm.args) region)
                      in
                      let go_all () =
                        let reach =
                          Common.PhaseTime.with_phase "uchc-fm-reach" reach
                        in
                        let here =
                          if Ident.pvar_equal p target then
                            Formula.mk_and reach region
                          else reach
                        in
                        (* the question's sort environment as the union
                           of its conjuncts' ([Formula.sort_env_of]
                           distributes over a conjunction, and [and_of]
                           drops only [true], whose set is empty, or
                           returns [false], which has no model): [here]'s
                           is read once for the up to [n] questions, each
                           lemma's once *)
                        let here_senv = lazy (Formula.sort_env_of here) in
                        (* the selections below are all in [reach], at
                           different models *)
                        let share = ModelBased.Select.share () in
                        let rec go k taken acc =
                          if k <= 0 then acc
                          else
                            match
                              sat ~timeout_ms:1000 ~print:(fun _ -> ())
                                ~senv:
                                  (lazy
                                    (Set.Poly.union_list
                                       (Lazy.force here_senv
                                       :: List.map taken ~f:(fun (_, s) ->
                                              Lazy.force s))))
                                (Formula.and_of
                                   (here
                                   :: List.map taken ~f:(fun (l, _) -> l.fkeep)
                                   ))
                            with
                            | None -> acc
                            | exception Undecided _ -> acc
                            | Some m -> (
                                match
                                  select ~share ~print:(fun _ -> ()) m cl.univ
                                    reach
                                with
                                | exception Undecided _ -> acc
                                | sub -> (
                                    match
                                      Common.PhaseTime.with_phase
                                        "uchc-fm-inst" (fun () -> inst sub)
                                    with
                                    | None -> acc
                                    | Some l ->
                                        go (k - 1)
                                          (( l,
                                             lazy (Formula.sort_env_of l.fkeep)
                                           )
                                          :: taken)
                                          (l :: acc)))
                        in
                        go n [] []
                      in
                      match sel_cache with
                      | None -> []
                      | Some cache ->
                          let k =
                            ( Ident.name_of_pvar p,
                              ci,
                              pi,
                              Ident.name_of_pvar target )
                          in
                          let subs =
                            match Hashtbl.find cache k with
                            | Some subs -> subs
                            | None ->
                                let m, s =
                                  Option.value ~default:(0, 0)
                                    (Hashtbl.find st.family_model_misses k)
                                in
                                let subs =
                                  if s > 0 then (
                                    Common.PhaseTime.event_here
                                      "uchc-family-model-skip";
                                    Hashtbl.set st.family_model_misses ~key:k
                                      ~data:(m, s - 1);
                                    [])
                                  else
                                    let subs =
                                      List.rev_map (go_all ()) ~f:(fun l ->
                                          (l.fguard, l.fargs))
                                    in
                                    print
                                    @@ lazy
                                         (sprintf
                                            "[uchc] family selections at \
                                             clause %d of %s, premise %d over \
                                             %s: %s"
                                            ci (Ident.name_of_pvar p) pi
                                            (Ident.name_of_pvar target)
                                            (String.concat ~sep:" | "
                                               (List.map subs
                                                  ~f:(fun (g, ts) ->
                                                    Formula.str_of g ^ " ; "
                                                    ^ String.concat ~sep:", "
                                                        (List.map ts
                                                           ~f:Term.str_of)))));
                                    (if List.is_empty subs then
                                       let m = m + 1 in
                                       Hashtbl.set st.family_model_misses
                                         ~key:k
                                         ~data:
                                           ( m,
                                             if m < 3 then 0
                                             else 1 lsl min 5 (m - 3) )
                                     else
                                       Hashtbl.remove st.family_model_misses k);
                                    subs
                                in
                                let subs =
                                  List.map subs ~f:(fun (g, ts) ->
                                      (g, ts, PhysFormulaTbl.create 16))
                                in
                                Hashtbl.set cache ~key:k ~data:subs;
                                subs
                          in
                          (* timed apart over a derived region, which
                             a deletion step builds anew from the same
                             atoms *)
                          Common.PhaseTime.with_phase
                            (if Ident.pvar_equal target q then
                               "uchc-fm-rebuild"
                             else "uchc-fm-rebuild-derived")
                            (fun () ->
                              List.map subs ~f:(fun (g, ts, memo) ->
                                  of_parts ~memo (g, ts)))
                  in
                  (* the instances read off the guard alone (the empty
                     selection, else [guard_selections]): with
                     [static_cache] (one generalisation), read once per
                     premise and rebuilt with a table of kept images at
                     every later region, like the model selections.  Exact
                     where the guard and the arguments are [binder_free]:
                     the guard's alternatives and the instances are then
                     functions of the premise alone (no fresh name is
                     drawn), so the cached guards and arguments are the
                     values a new reading returns; elsewhere they are read
                     anew as before *)
                  let static () =
                    match inst_parts Map.Poly.empty with
                    | Some gts -> `Direct gts
                    | None ->
                        `Selected
                          (List.filter_map
                             (guard_selections cl.univ pm.guard)
                             ~f:inst_parts)
                  in
                  let cacheable () =
                    binder_free pm.guard
                    && List.for_all pm.args ~f:(fun t ->
                        binder_free (Formula.eq t t))
                  in
                  let static_cached =
                    match static_cache with
                    | None -> None
                    | Some cache -> (
                        let k =
                          ( Ident.name_of_pvar p,
                            ci,
                            pi,
                            Ident.name_of_pvar target )
                        in
                        match Hashtbl.find cache k with
                        | Some v -> v
                        | None ->
                            let v =
                              if cacheable () then
                                let with_memo gts =
                                  (gts, PhysFormulaTbl.create 16)
                                in
                                Some
                                  (match static () with
                                  | `Direct gts -> `Direct (with_memo gts)
                                  | `Selected l ->
                                      `Selected (List.map l ~f:with_memo))
                              else None
                            in
                            Hashtbl.set cache ~key:k ~data:v;
                            v)
                  in
                  match static_cached with
                  | Some (`Direct (gts, memo)) -> of_parts ~memo gts :: acc
                  | Some (`Selected l) ->
                      List.map l ~f:(fun (gts, memo) -> of_parts ~memo gts)
                      @ by_model () @ acc
                  | None -> (
                      match inst Map.Poly.empty with
                      | Some l -> l :: acc
                      | None ->
                          List.filter_map
                            (guard_selections cl.univ pm.guard)
                            ~f:inst
                          @ by_model ()
                          @ acc))))
  in
  let first = lemmas_for q r in
  let derived =
    Map.Poly.fold st.preds ~init:[] ~f:(fun ~key:p ~data:pr acc ->
        if
          Ident.pvar_equal p q || Array.is_empty pr.clauses
          || Array.exists pr.clauses ~f:(fun cl -> not (List.is_empty cl.ex))
        then acc
        else
          let per_clause =
            List.init (Array.length pr.clauses) ~f:(fun ci ->
                List.filter_map first ~f:(fun l ->
                    if Ident.pvar_equal l.fp p && l.fci = ci then
                      Some (Formula.mk_neg l.fkeep)
                    else None)
                @
                (* [with_constraints]: a state at which the clause's own
                   constraint is false is not in the clause's part either
                   (the clause has no witness, so the constraint is over the
                   parameters), so a clause without a premise over [q] (a
                   fact such as a game's target) does not keep [p] out of
                   the family *)
                let extra () =
                  let cl = pr.clauses.(ci) in
                  let c = Evaluator.simplify cl.constr in
                  if
                    with_constraints
                    && (not (Formula.is_true c))
                    && List.for_all cl.univ ~f:(fun (z, _) ->
                        not (Set.mem (Formula.tvs_of c) z))
                  then [ Evaluator.simplify (Formula.mk_neg c) ]
                  else if with_restating && restates pr cl then
                    [ Formula.mk_true () ]
                  else []
                in
                (* with [extra_cache] (one generalisation, so the same
                   flags), read once per clause: a function of the clause
                   alone, and the same values keep a derived region's
                   atoms the same at every step ([subst_connectives]) *)
                match extra_cache with
                | None -> extra ()
                | Some cache ->
                    Hashtbl.find_or_add cache (Ident.name_of_pvar p, ci)
                      ~default:extra)
          in
          if List.exists per_clause ~f:List.is_empty then acc
          else (p, Formula.and_of (List.map per_clause ~f:Formula.or_of)) :: acc)
  in
  ( first @ List.concat_map derived ~f:(fun (p, r') -> lemmas_for p r'),
    (q, r) :: derived )

(* [free_parts st fam p]: for each clause [ci] of [p], [(ci, ren, phi)] with
   [exists. phi] its frame reduced to the lemmas valid at every level, with
   the lemmas [fam] of the clause conjoined, over [p]'s parameters and the
   clause's witnesses renamed by [ren] to fresh variables.  Every frame of
   every level holds those lemmas, so [\/_ci exists. phi] contains [Over(p,
   i)] with [fam] at level [i], for every [i]. *)
let free_parts st fam p =
  let pr = Map.Poly.find_exn st.preds p in
  List.init (Array.length pr.clauses) ~f:(fun ci ->
      let cl = pr.clauses.(ci) in
      let _, ren = freshen cl.ex in
      ( ci,
        ren,
        subst_ren ren
          (Formula.and_of
             (List.map
                (Hashtbl.find_multi st.level_free (Ident.name_of_pvar p, ci))
                ~f:(fun l -> l.keep)
             @ List.filter_map fam ~f:(fun l ->
                 if Ident.pvar_equal l.fp p && l.fci = ci then Some l.fkeep
                 else None))) ))

(* [inductive_region ~config ~print st q v]: a region [r] over [q]'s
   parameters with [r(v)], and the lemmas [fam] it induces ([family]), such
   that every region [(p, r_p)] of the family is disjoint from every clause
   part of [free_parts st fam p]; or [None].  Then every lemma of [fam] is
   valid at every level, present and future (induction on the level: a
   lemma at level [i] needs its region disjoint from [Over(p, i-1)], which
   holds every lemma valid at every level, [fam]'s included, and so lies
   inside the parts), and the caller adds them as lemmas of every level.

   [r] is a template [/\_d d <= t_d] over the directions of
   [real_directions], with constants [t] of its own, so its faces need not
   be faces of any level.  The constants are found by an upward iteration
   (abstract interpretation over template polyhedra: Sankaranarayanan, Sipma
   and Manna, VMCAI 2005), with each constant widened to the next of
   [thresholds]: [t] starts at [d(v)]; while a part meets its region at a
   model [m], the part is not blocked there, and the lemmas of the clause
   would block it if [r] held at their premise's arguments at [m] (for a
   lemma over a derived region, at the arguments of a lemma of [p'] that
   [m] makes applicable); the cheapest such point is added, every constant
   it exceeds raised to the next threshold.  Each constant then takes
   values in [d(v)] and the thresholds only, increasing, so the iteration
   ends; it fails when no point is offered or a constant passes the largest
   threshold.  A deletion pass drops each face whose removal keeps every
   intersection empty. *)
let inductive_region ~config ~print st q v =
  Common.PhaseTime.with_phase "uchc-inductive-region" @@ fun () ->
  let dirs = real_directions ~config st q in
  if List.is_empty dirs then None
  else
    let qpr = Map.Poly.find_exn st.preds q in
    let ts = List.map dirs ~f:(fun d -> (Ident.mk_fresh_tvar (), d)) in
    let face (t, d) = Formula.leq d (Term.mk_var t T_real.SReal) in
    let rat_of t =
      match Evaluator.simplify_term t with
      | Term.FunApp (T_real.Real r, [], _) -> Some r
      | _ -> None
    in
    let at pr u t = rat_of (value_of (subst_params pr u) t) in
    let thetas =
      thresholds ~halves:config.Config.uchc_threshold_halves st
    in
    let widen z = List.find thetas ~f:(fun c -> Q.(c >= z)) in
    let parts_of faces =
      (* under [uchc_lose_generalise], derived regions also exclude the
         states where a clause's own constraint is false (see [family]) *)
      let fam, regions =
        family
          ~with_constraints:
            (config.Config.uchc_lose_generalise
            || config.Config.uchc_derived_region_facts)
          ~with_restating:config.Config.uchc_derived_region_facts st q
          (Formula.and_of faces)
      in
      ( fam,
        List.concat_map regions ~f:(fun (p, rp) ->
            List.map (free_parts st fam p) ~f:(fun (ci, ren, phi) ->
                (p, ci, ren, Formula.mk_and rp phi))) )
    in
    let fam0, _ = parts_of (List.map ts ~f:face) in
    (* without a lemma in a clause of [q] itself the family does not reach
       back to [q], so [r] could only be disjoint from the clauses' own
       constraints: not worth the search *)
    if not (List.exists fam0 ~f:(fun l -> Ident.pvar_equal l.fp q)) then None
    else
      (* a constant [None] is a face dropped *)
      let instantiate tq =
        List.filter_map ts ~f:(fun (t, d) ->
            Option.map (List.Assoc.find_exn tq ~equal:Ident.tvar_equal t)
              ~f:(fun c -> Formula.leq d (T_real.mk_real c)))
      in
      (* the points of [q] whose membership in [r] would block the part
         [(p, ci)] at the model [m], one list per way *)
      let offers fam (p, ci, ren, _) m =
        let holds_at sub g =
          match holds ~print m (Formula.subst sub g) with
          | b -> b
          | exception Undecided _ -> false
        in
        List.concat_map fam ~f:(fun l ->
            if not (Ident.pvar_equal l.fp p && l.fci = ci) then []
            else if not (holds_at ren l.fguard) then []
            else
              let u =
                List.map l.fargs ~f:(fun a -> value_of m (Term.subst ren a))
              in
              if Ident.pvar_equal l.ftarget q then [ [ u ] ]
              else
                (* a derived region over [l.ftarget]: one point in each of
                   its clauses, from any lemma over [q] there that applies
                   at [u] (every combination, up to a bound) *)
                let tpr = Map.Poly.find_exn st.preds l.ftarget in
                let sub = subst_params tpr u in
                let per_clause =
                  List.init (Array.length tpr.clauses) ~f:(fun ci' ->
                      (* with [uchc_derived_region_facts], a clause the
                         derived region excludes without a lemma over [q]
                         (its constraint false at [u], or a clause that
                         restates the predicate) needs no point *)
                      let cl' = tpr.clauses.(ci') in
                      let c' = Evaluator.simplify cl'.constr in
                      if
                        config.Config.uchc_derived_region_facts
                        && (restates tpr cl'
                           || List.for_all cl'.univ ~f:(fun (z, _) ->
                                  not (Set.mem (Formula.tvs_of c') z))
                              && (not (Formula.is_true c'))
                              && not (holds_at sub c'))
                      then None
                      else
                      Option.some @@ List.filter_map fam ~f:(fun l' ->
                          if
                            Ident.pvar_equal l'.fp l.ftarget
                            && l'.fci = ci'
                            && Ident.pvar_equal l'.ftarget q
                            && holds_at sub l'.fguard
                          then
                            Some
                              (List.map l'.fargs ~f:(fun a -> value_of sub a))
                          else None))
                  |> List.filter_opt
                in
                List.fold per_clause ~init:[ [] ] ~f:(fun combos opts ->
                    List.take
                      (List.concat_map combos ~f:(fun c ->
                           List.map opts ~f:(fun o -> o :: c)))
                      64))
      in
      let support t =
        let d = List.Assoc.find_exn ts ~equal:Ident.tvar_equal t in
        List.count qpr.params ~f:(fun (x, _) -> Set.mem (Term.tvs_of d) x)
      in
      (* a face over one parameter that must move is dropped rather than
         raised: its constant at [v] is where that parameter has not moved
         yet, and a bound on one parameter is what the cubes of [refine]
         find anyway; a face over several (a sum) is raised to the next
         threshold *)
      let grow ?(raise_single = false) tq points =
        Option.all
          (List.map tq ~f:(fun (t, c) ->
               match c with
               | None -> Some (t, None)
               | Some c -> (
                   let d = List.Assoc.find_exn ts ~equal:Ident.tvar_equal t in
                   let need =
                     List.fold points ~init:(Some c) ~f:(fun acc u ->
                         match (acc, at qpr u d) with
                         | Some a, Some b -> Some (Q.max a b)
                         | _ -> None)
                   in
                   match need with
                   | None -> None
                   | Some n when Q.(n <= c) -> Some (t, Some c)
                   | Some _ when support t <= 1 && not raise_single ->
                       Some (t, None)
                   | Some n -> Option.map (widen n) ~f:(fun w -> (t, Some w)))))
      in
      (* the increase of the constants, each weighted by the number of
         parameters its direction mentions: a face over many parameters (a
         sum) is the one a choice of point is to keep low, since raising it
         admits every way of distributing the sum; a dropped face (over one
         parameter) counts one *)
      let cost tq tq' =
        List.fold2_exn tq tq' ~init:Q.zero ~f:(fun acc (t, a) (_, b) ->
            let w = Q.of_int (max 1 (support t)) in
            match (a, b) with
            | Some a, Some b -> Q.(acc + (w * (b - a)))
            | Some _, None -> Q.(acc + w)
            | None, _ -> acc)
      in
      (* [uchc_constant_search_memo]: from a vector a failed search of [q]
         passed through, under the same level-free lemmas, the iteration
         repeats up to the solver's models (the parts, the offers and the
         thresholds depend on nothing else; [v] fixes the start only), so the
         search stops there.  A heuristic and not an equivalence; sound since
         a search only adds lemmas it has validated *)
      let memo = config.Config.uchc_constant_search_memo in
      let cap = config.Config.uchc_constant_search_fail_cap in
      let lf_count =
        if (not memo) && cap <= 0 then 0
        else
          Hashtbl.fold st.level_free ~init:0 ~f:(fun ~key:_ ~data acc ->
              acc + List.length data)
      in
      let vkey tq =
        ( Ident.name_of_pvar q,
          String.concat_map_list ~sep:", " ts ~f:(fun (t, d) ->
              Term.str_of d ^ " <= "
              ^ Option.value_map ~default:"_" ~f:Q.to_string
                  (List.Assoc.find_exn tq ~equal:Ident.tvar_equal t)) )
      in
      let visited = (* global-ok: local to one call *) ref [] in
      let seen_failing tq =
        memo
        &&
        match Hashtbl.find st.failed_consts (vkey tq) with
        | Some c when c = lf_count -> true
        | _ -> false
      in
      (* [uchc_constant_search_won_prune]: a recorded won state of [q]
         inside the region of the current constants.  The regions of one
         search only grow (constants rise or their faces are dropped, and
         the deletion pass drops faces), and a region the search returns
         holds no state of any level, so from such a round the search cannot
         succeed.  Decided by evaluating the faces' directions at the
         recorded states, each value computed once per state and direction;
         a value that is not a rational number counts as outside *)
      let won_prune = config.Config.uchc_constant_search_won_prune in
      let won =
        if won_prune then
          Hashtbl.find_multi st.won_states (Ident.name_of_pvar q)
        else []
      in
      let dir_keys = List.map ts ~f:(fun (t, d) -> (t, (d, Term.str_of d))) in
      let holds_won tq =
        List.exists won ~f:(fun (u, memo) ->
            List.for_all tq ~f:(fun (t, c) ->
                match c with
                | None -> true
                | Some c -> (
                    let d, dk =
                      List.Assoc.find_exn dir_keys ~equal:Ident.tvar_equal t
                    in
                    let du =
                      Hashtbl.find_or_add memo dk ~default:(fun () ->
                          match at qpr u d with
                          | x -> x
                          | exception e when not (Common.Timer.is_async e) ->
                              None)
                    in
                    match du with Some x -> Q.(x <= c) | None -> false)))
      in
      let rec search n tq =
        if n > 64 then None
        else if won_prune && holds_won tq then (
          Common.PhaseTime.event_here "uchc-fire-search-won-prune";
          print
          @@ lazy
               (sprintf
                  "[uchc] region search stops at round %d: the region holds \
                   a state won earlier"
                  n);
          None)
        else if seen_failing tq then (
          Common.PhaseTime.event_here "uchc-skip-constant-search";
          print
          @@ lazy
               (sprintf
                  "[uchc] region search stops at round %d: a failed search \
                   passed through these constants"
                  n);
          None)
        else (
          if memo then visited := vkey tq :: !visited;
          print
          @@ lazy
               (sprintf "[uchc] region constants, round %d: %s" n
                  (String.concat_map_list ~sep:", " ts ~f:(fun (t, d) ->
                       Term.str_of d ^ " <= "
                       ^ Option.value_map ~default:"(dropped)" ~f:Q.to_string
                           (List.Assoc.find_exn tq ~equal:Ident.tvar_equal t))));
          let fam, parts = parts_of (instantiate tq) in
          match
            sat ~print
              (Formula.or_of (List.map parts ~f:(fun (_, _, _, phi) -> phi)))
          with
          | None -> Some tq
          | Some m -> (
              match
                List.find parts ~f:(fun (_, _, _, phi) ->
                    match holds ~print m phi with
                    | b -> b
                    | exception Undecided _ -> false)
              with
              | None ->
                  print
                  @@ lazy "[uchc] region search stops: no part holds at the model";
                  None
              | Some part -> (
                  (* with [uchc_raise_single_faces], a face over one
                     parameter may also be raised to a threshold, as a face
                     over several is, beside being dropped: a bound such as
                     [b >= 0] is then kept when a point needs it lowered to
                     [0] *)
                  let grows =
                    if config.Config.uchc_raise_single_faces then
                      [
                        (fun tq points -> grow tq points);
                        (fun tq points -> grow ~raise_single:true tq points);
                      ]
                    else [ (fun tq points -> grow tq points) ]
                  in
                  let offered = offers fam part m in
                  print
                  @@ lazy
                       (let p, ci, _, _ = part in
                        sprintf
                          "[uchc] region search, part %s/%d: %d offers%s"
                          (Ident.name_of_pvar p) ci (List.length offered)
                          (String.concat_map_list offered ~f:(fun pts ->
                               sprintf " [%s]"
                                 (String.concat_map_list ~sep:"; " pts
                                    ~f:(fun u ->
                                      String.concat_map_list ~sep:"," u
                                        ~f:Term.str_of)))));
                  let candidates =
                    List.concat_map offered ~f:(fun points ->
                        List.filter_map grows ~f:(fun grow ->
                            match grow tq points with
                            | Some tq' when Q.(cost tq tq' > zero) ->
                                Some (tq', cost tq tq')
                            | _ -> None))
                  in
                  match
                    List.min_elt candidates ~compare:(fun (_, a) (_, b) ->
                        Q.compare a b)
                  with
                  | None -> None
                  | Some (tq', _) -> search (n + 1) tq')))
      in
      let start =
        Option.all
          (List.map ts ~f:(fun (t, d) ->
               Option.map (at qpr v d) ~f:(fun c -> (t, Some c))))
      in
      (* [uchc_constant_search_fail_cap]: the searches of [q] that failed
         under the present level-free lemmas *)
      let qname = Ident.name_of_pvar q in
      let failed_here () =
        match Hashtbl.find st.failed_searches qname with
        | Some (c, n) when c = lf_count -> n
        | _ -> 0
      in
      if cap > 0 && failed_here () >= cap then (
        Common.PhaseTime.event_here "uchc-skip-constant-search-capped";
        None)
      else (
      Common.PhaseTime.event_here "uchc-reach-constant-search-start";
      match Option.bind start ~f:(search 0) with
      | exception Undecided _ -> None
      | None ->
          List.iter !visited ~f:(fun k ->
              Hashtbl.set st.failed_consts ~key:k ~data:lf_count);
          if cap > 0 then
            Hashtbl.set st.failed_searches ~key:qname
              ~data:(lf_count, failed_here () + 1);
          None
      | Some tq -> (
          let empty faces =
            match
              is_sat ~print
                (Formula.or_of
                   (List.map
                      (snd (parts_of faces))
                      ~f:(fun (_, _, _, phi) -> phi)))
            with
            | false -> true
            | true -> false
            | exception Undecided _ -> false
          in
          let rec shrink kept = function
            | [] -> List.rev kept
            | f :: rest ->
                if empty (List.rev_append kept rest) then shrink kept rest
                else shrink (f :: kept) rest
          in
          match shrink [] (instantiate tq) with
          | [] -> None
          | faces ->
              let r = Formula.and_of faces in
              let fam, _ = parts_of faces in
              Common.PhaseTime.event_here "uchc-reach-constant-search-found";
              print
              @@ lazy
                   (sprintf "[uchc] inductive region over %s (%d lemmas): %s"
                      (Ident.name_of_pvar q) (List.length fam)
                      (Formula.str_of r));
              Some (r, fam)))

(* [clause_faces ~print st q v]: literals over [q]'s parameters that hold at
   the state [v], read off the clauses rather than off a level: each atom of
   a constraint of [q]'s own clauses that mentions only [q]'s parameters (or
   its negation, whichever holds at [v]), and, for every premise over [q]
   under each of its guard's selections, [x_k = c] for an argument that is a
   ground term [c] equal to [v]'s [k]-th value (a move that clears a
   coordinate gives [x_k = 0]).  Any literal true at [v] may start a lose
   region (the cube clause asks only [r(v)] and disjointness), so these only
   offer the deletion other faces than the level's. *)
let clause_faces ~print st q v =
  let pr = Map.Poly.find_exn st.preds q in
  let params = Set.Poly.of_list (List.map pr.params ~f:fst) in
  let vmodel =
    Map.Poly.of_alist_exn (List.map2_exn pr.params v ~f:(fun (x, _) t -> (x, t)))
  in
  let true_at phi =
    match holds ~print vmodel phi with
    | b -> b
    | exception e when not (Common.Timer.is_async e) -> false
  in
  let own =
    Array.to_list pr.clauses
    |> List.concat_map ~f:(fun cl ->
        Formula.conjuncts_list_of (Formula.nnf_of cl.constr)
        |> List.concat_map ~f:(fun c ->
            match c with
            | Formula.BinaryOp (Formula.Or, _, _, _) ->
                Formula.disjuncts_list_of c
            | _ -> [ c ]))
    |> List.filter ~f:(fun a ->
        Formula.is_atom a && Set.is_subset (Formula.tvs_of a) ~of_:params)
    |> List.filter_map ~f:(fun a ->
        if true_at a then Some a
        else
          let n = Evaluator.simplify (Formula.mk_neg a) in
          if true_at n then Some n else None)
  in
  let cleared =
    Map.Poly.fold st.preds ~init:[] ~f:(fun ~key:_ ~data:pr' acc ->
        Array.fold pr'.clauses ~init:acc ~f:(fun acc cl ->
            List.fold cl.prems ~init:acc ~f:(fun acc pm ->
                if not (Ident.pvar_equal pm.pvar q) then acc
                else
                  let sels =
                    Map.Poly.empty :: guard_selections cl.univ pm.guard
                  in
                  List.fold sels ~init:acc ~f:(fun acc sub ->
                      List.fold2_exn pr.params pm.args ~init:acc
                        ~f:(fun acc (x, srt) t ->
                          let t = Evaluator.simplify_term (Term.subst sub t) in
                          if Set.is_empty (Term.tvs_of t) then
                            let l = Formula.eq (Term.mk_var x srt) t in
                            if true_at l then l :: acc else acc
                          else acc)))))
  in
  List.dedup_and_sort (own @ cleared) ~compare:(fun a b ->
      String.compare (Formula.str_of a) (Formula.str_of b))

(* [clause_atom_terms st q]: the integer terms [a - b] of the comparisons
   [a op b] among the atoms of [q]'s own clauses' constraints that mention
   only [q]'s parameters and at least two of them (a single parameter's
   bounds are offered anyway), simplified and without duplicates.  Offered
   to [cube_avoiding] as coordinates: a region bounded on them is a cube in
   the sense of the cube clause, its literals chosen true at the state. *)
let clause_atom_terms st q =
  let pr = Map.Poly.find_exn st.preds q in
  let params = Set.Poly.of_list (List.map pr.params ~f:fst) in
  Array.to_list pr.clauses
  |> List.concat_map ~f:(fun cl ->
      Formula.conjuncts_list_of (Formula.nnf_of cl.constr)
      |> List.concat_map ~f:Formula.disjuncts_list_of)
  |> List.filter_map ~f:(function
    | Formula.Atom (Atom.App (Predicate.Psym _, [ a; b ], _), _)
      when Term.is_int_sort (Term.sort_of a) ->
        let t = Evaluator.simplify_term (T_int.mk_sub a b) in
        let vs = Term.tvs_of t in
        if Set.length vs >= 2 && Set.is_subset vs ~of_:params then Some t
        else None
    | _ -> None)
  |> List.dedup_and_sort ~compare:(fun a b ->
      String.compare (Term.str_of a) (Term.str_of b))

(* [generalise_lose_region ~print st q r0]: a sub-conjunction [r] of the
   literals of [r0] (a region over [q]'s parameters) and the lemmas [fam] it
   induces ([family]), such that every region of the family is disjoint from
   its predicate's clause parts under the level-free lemmas and [fam]
   ([free_parts]), as [inductive_region] requires of its result; or [None].
   The literals are dropped greedily, one at a time, each drop kept when the
   test holds of what remains (inductive generalisation, Bradley, VMCAI 2011,
   with relative induction taken over the level-free lemmas).
   Post: as [inductive_region]'s, so the caller adds [fam] as lemmas of every
   level; since [r]'s literals are [r0]'s, [r] holds wherever [r0] does. *)
let generalise_lose_region ?level ~print st q r0 =
  Common.PhaseTime.with_phase "uchc-lose-generalise" @@ fun () ->
  (* the questions below repeat whole lemmas and region literals: their Z3
     terms are kept for the generalisation ([Z3interface.with_formula_memo],
     the same terms handed to the solver) *)
  Z3Smt.Z3interface.with_formula_memo @@ fun () ->
  (* with [level = i]: the clause parts of [p] at level [i] (its lemmas
     there, which include the level-free ones) with [fam]'s added, in place
     of the level-free parts alone *)
  let frame_parts fam p i =
    let pr = Map.Poly.find_exn st.preds p in
    List.init (Array.length pr.clauses) ~f:(fun ci ->
        let o = get_over st p i ci in
        let _, ren = freshen (pr.clauses.(ci).ex @ o.owit) in
        subst_ren ren
          (Formula.and_of
             (o.ofml
             :: List.filter_map fam ~f:(fun l ->
                 if Ident.pvar_equal l.fp p && l.fci = ci then Some l.fkeep
                 else None))))
  in
  (* the family's model selections, read once per generalisation *)
  let sel_cache = Hashtbl.Poly.create () in
  (* the guard-read instances and the clause constraints' parts, read once
     per generalisation *)
  let static_cache = Hashtbl.Poly.create () in
  let extra_cache = Hashtbl.Poly.create () in
  let parts_of r =
    let fam, regions =
      Common.PhaseTime.with_phase "uchc-lg-family" (fun () ->
          family ~with_constraints:true ~sel_cache ~static_cache ~extra_cache
            ~print st q r)
    in
    ( fam,
      Common.PhaseTime.with_phase "uchc-lg-parts" @@ fun () ->
      List.concat_map regions ~f:(fun (p, rp) ->
          match level with
          | None ->
              List.map (free_parts st fam p) ~f:(fun (_, _, phi) ->
                  Formula.mk_and rp phi)
          | Some i ->
              List.map (frame_parts fam p i) ~f:(fun phi ->
                  Formula.mk_and rp phi)) )
  in
  let ok lits =
    (not (List.is_empty lits))
    &&
    let fam, parts = parts_of (Formula.and_of lits) in
    List.exists fam ~f:(fun l -> Ident.pvar_equal l.fp q)
    &&
    (* only whether the parts meet is read, so [is_sat]: the same question
       and the same calls into the solver as [sat], without restricting the
       model to this large question and turning it into a substitution
       (about 40 ms a question on a termination input, a sixth of the
       generalisation's own questions' time) *)
    match is_sat ~print (Formula.or_of parts) with
    | false -> true
    | true -> false
    | exception Undecided _ -> false
  in
  let rec drop kept = function
    | [] -> List.rev kept
    | l :: rest ->
        if ok (List.rev_append kept rest) then drop kept rest
        else drop (l :: kept) rest
  in
  let lits = drop [] (Formula.conjuncts_list_of r0) in
  if not (ok lits) then None
  else
    let r = Formula.and_of lits in
    let fam, _ = parts_of r in
    print
    @@ lazy
         (sprintf "[uchc] lose region generalised over %s (%d lemmas): %s"
            (Ident.name_of_pvar q) (List.length fam) (Formula.str_of r));
    Some (r, fam)

(* [add_family st fam]: each lemma of [fam] as a lemma of every level of its
   clause, present and future (once each) *)
let add_family st fam =
  let fam =
    List.remove_consecutive_duplicates ~which_to_keep:`First
      (List.sort fam ~compare:(fun a b ->
           Stdlib.compare
             (Ident.name_of_pvar a.fp, a.fci, Formula.str_of a.fkeep)
             (Ident.name_of_pvar b.fp, b.fci, Formula.str_of b.fkeep)))
      ~equal:(fun a b ->
        Ident.pvar_equal a.fp b.fp && a.fci = b.fci
        && String.equal (Formula.str_of a.fkeep) (Formula.str_of b.fkeep))
  in
  List.iter fam ~f:(fun l -> block st l.fp 0 l.fci [] l.fkeep Level_free)

(* [joint_push ~print st k]: the lemmas with reason [Outside (q, r)] and no
   witness of their own at levels [k-1] and [k] of every predicate, reduced
   to the largest subset [C] such that every region [r] of [C] is disjoint
   from [q]'s clause parts under the level-free lemmas and [C]
   ([free_parts]), and then added as lemmas of every level (Houdini, Flanagan
   and Leino, FME 2001: drop what fails, repeat until nothing is dropped).
   Post: each added lemma is valid at every level, present and future, by
   induction on the level, every frame holding the level-free lemmas and [C]
   (joint inductiveness); local consistency is untouched.  Returns the number
   added.
   [~isolated:true]: the same candidates and the same fixpoint, but no frame
   is created (a missing frame holds only level-free lemmas, which are no
   candidates), every question goes to the test's own pooled context
   ([sat ~isolated]),
   and the clause parts' fresh names are drawn in the replay [scope]
   ([Ident.with_replayed_fresh_names]); the lemmas are added outside it, so
   no replayed name enters the state.  When nothing is added the call then
   leaves the pooled context, the name counter and the frames as they were.
   [~commit:false]: [C] is computed as above and returned without being
   added; it is still valid at every level (its proof reads only [C] and the
   level-free lemmas), so a caller may conjoin it to the level-free frames in
   a test and add it later ([add_family]).  Returns [C] (added when
   [commit]). *)
let joint_push ?isolated ?(commit = true) ~print st k =
  Common.PhaseTime.with_phase "uchc-joint-push" @@ fun () ->
  let lemmas_at p j ci =
    match isolated with
    | None -> (get_over st p j ci).lemmas
    | Some _ -> (
        match Hashtbl.find st.over (key p j ci) with
        | None -> []
        | Some o -> o.lemmas)
  in
  let cands =
    Map.Poly.fold st.preds ~init:[] ~f:(fun ~key:p ~data:pr acc ->
        List.fold [ k - 1; k ] ~init:acc ~f:(fun acc j ->
            if j < 0 then acc
            else
              Array.foldi pr.clauses ~init:acc ~f:(fun ci acc _ ->
                  List.fold (lemmas_at p j ci) ~init:acc
                    ~f:(fun acc l ->
                      match l.reason with
                      | Outside (q, _) when List.is_empty l.wvars ->
                          {
                            fp = p;
                            fci = ci;
                            fkeep = l.keep;
                            freason = l.reason;
                            ftarget = q;
                            fguard = Formula.mk_true ();
                            fargs = [];
                          }
                          :: acc
                      | _ -> acc))))
  in
  let level_free_keeps p ci =
    List.map
      (Hashtbl.find_multi st.level_free (Ident.name_of_pvar p, ci))
      ~f:(fun l -> Formula.str_of l.keep)
  in
  let cands =
    List.dedup_and_sort cands ~compare:(fun a b ->
        Stdlib.compare
          (Ident.name_of_pvar a.fp, a.fci, Formula.str_of a.fkeep)
          (Ident.name_of_pvar b.fp, b.fci, Formula.str_of b.fkeep))
    |> List.filter ~f:(fun l ->
        not
          (List.mem (level_free_keeps l.fp l.fci) (Formula.str_of l.fkeep)
             ~equal:String.equal))
  in
  let region l =
    match l.freason with Outside (_, r) -> r | _ -> Formula.mk_false ()
  in
  let passes c l =
    List.for_all (free_parts st c l.ftarget) ~f:(fun (_, _, phi) ->
        match
          sat ~isolated:(Option.is_some isolated) ~print
            (Formula.mk_and (region l) phi)
        with
        | None -> true
        | Some _ -> false
        | exception Undecided _ -> false)
  in
  let rec fix c =
    let c' = List.filter c ~f:(passes c) in
    if List.length c' = List.length c then c else fix c'
  in
  let c =
    match isolated with
    | None -> fix cands
    | Some scope ->
        Ident.with_replayed_fresh_names ~scope (fun () -> fix cands)
  in
  if commit && not (List.is_empty c) then add_family st c;
  print
  @@ lazy
       (sprintf
          "[uchc] joint push at depth %d: %d of %d candidates %s" k
          (List.length c) (List.length cands)
          (if commit then "added at every level" else "held for the test"));
  c

type result = Win of int * TermSubst.t | Lose

let restrict sub vars = restrict_to sub vars

(* [refine st q j c]: decides whether [q^j(c)] holds, refining the frames of
   level [j] and below while preserving local consistency.
   [Win (ci, t)]: [forall z. U(q,j,ci)(c, t(c), z)] holds, hence [q^j(c)] by
   the sandwich lemma, with [t] the witness terms of clause [ci] over [q]'s
   parameters.  [Lose]: [Over(q,j)(c)] is false, hence so is [q^j(c)].
   Pre: [c] are ground terms, one per parameter of [q]. *)
(* [dig] ([Some since], from [uchc_blame_alternatives] only): the clauses'
   frames are read with only their level-free lemmas and the lemmas added
   since the lemma id [since], so a state an earlier lemma already excludes
   is refined again and the reasons it loses for are found anew.  Each
   lemma added is a block of the published loop, valid whatever frame
   chose the pair, and holds at the pair, so the loop still makes progress
   in the frame it reads; a [Win] is answered from the under-approximation
   as always. *)
(* [under_alternative st f]: runs [f], the work of one alternative (its
   universal choice, or the premises met under it), counting its processor
   time into [st.alt_time] unless an enclosing alternative already counts
   it.  Pre: [st.alt_nest] counts the alternatives open on the stack.
   Preserves it whether [f] returns or raises *)
let under_alternative st f =
  if st.alt_nest > 0 then (
    st.alt_nest <- st.alt_nest + 1;
    Common.Timer.protect ~finally:(fun () -> st.alt_nest <- st.alt_nest - 1) f)
  else (
    st.alt_open <- Stdlib.Sys.time ();
    st.alt_nest <- 1;
    Common.Timer.protect
      ~finally:(fun () ->
        st.alt_nest <- 0;
        st.alt_time <- st.alt_time +. (Stdlib.Sys.time () -. st.alt_open))
      (fun () -> Common.PhaseTime.with_phase "uchc-alternative" f))

(* [alternative_time st]: the processor seconds spent under alternatives so
   far, the open one included, and those spent outside them since [st] was
   made *)
let alternative_time st =
  let now = Stdlib.Sys.time () in
  let alt =
    st.alt_time +. (if st.alt_nest > 0 then now -. st.alt_open else 0.)
  in
  (alt, now -. st.alt_clock0 -. alt)

(* [with_hidden_alt st on f]: runs [f] with [st.hide_alt] set to [on] (and
   to its old value afterwards, whether [f] returns or raises).  With
   [uchc_blame_alternative_private], the region of a premise lost outside every
   alternative is searched against the frames without the alternatives' blocks:
   those blocks sit at the low levels, and a region found relative to them took
   their threshold shape, which the level bounds, so the block that the search
   outside the alternatives added cut its own chain one level above the region
   that generalises.  A region disjoint from a weaker frame is disjoint from the
   full one, so each block added is valid as before; only which regions are
   found changes, never an answer *)
let with_hidden_alt st on f =
  let old = st.hide_alt in
  st.hide_alt <- on;
  Common.Timer.protect ~finally:(fun () -> st.hide_alt <- old) f

let rec refine ~config ~print ?dig st q j c =
  if j < 0 then Lose
  else
    let pr = Map.Poly.find_exn st.preds q in
    let xsub = subst_params pr c in
    print
    @@ lazy
         (sprintf "[uchc] refine %s^%d(%s)%s" (Ident.name_of_pvar q) j
            (String.concat_map_list ~sep:"," c ~f:Term.str_of)
            (if Option.is_some dig then " (dig)" else ""));
    let dig =
      match dig with
      | Some since when config.Config.uchc_blame_dig_reuse -> (
          let k =
            ( Ident.name_of_pvar q,
              j,
              String.concat_map_list ~sep:"," c ~f:Term.str_of )
          in
          match Hashtbl.find st.dig_since k with
          | Some s0 ->
              Common.PhaseTime.event_here "uchc-fire-blame-dig-reuse";
              Some s0
          | None ->
              Hashtbl.set st.dig_since ~key:k ~data:since;
              Some since)
      | d -> d
    in
    (* [uchc_blame_alternative_private]: outside every alternative the
       frames are also read without the lemmas an alternative added (other
       than level-free ones).  Such blocks are valid, but they sit at the low
       levels where the search outside the alternatives later digs for the
       region that generalises to every level, and there they cut its chain
       one level above that region: a termination input whose diagonal
       region generalised at depth 34 found only threshold regions, which
       the level bounds, until depth 39.  Reading a subset of the valid
       lemmas is what a dig does (above): every lemma still added is valid
       whatever frame chose the pair, so no answer changes, only which
       blocks are found and when *)
    let private_read =
      config.Config.uchc_blame_alternative_private && st.alt_nest = 0
      && Hashtbl.length st.alt_lemmas > 0
    in
    let frame ci =
      let o = get_over st q j ci in
      let keep_lemma l =
        (match dig with
        | None -> true
        | Some since ->
            l.id >= since
            || match l.reason with Level_free -> true | _ -> false)
        && ((not private_read) || not (Hashtbl.mem st.alt_lemmas l.id))
      in
      match dig with
      | None when (not private_read) || List.for_all o.lemmas ~f:keep_lemma ->
          o
      | _ ->
          let lemmas = List.filter o.lemmas ~f:keep_lemma in
          {
            owit = List.concat_map lemmas ~f:(fun l -> l.wvars);
            ofml = Formula.and_of (List.map lemmas ~f:(fun l -> l.keep));
            lemmas;
            ids = Core.Int.Set.of_list (List.map lemmas ~f:(fun l -> l.id));
            nlem = List.length lemmas;
          }
    in
    (* [uchc_win_first_choice]: the clauses the screen below has chosen at
       this call; each is chosen at most once, so a choice that does not win
       after all (its premise's own call answered otherwise) falls back to
       the choice by the model *)
    let screened = ref [] in
    let rec outer () =
      match
        if
          config.Config.uchc_win_first_choice
          && ((not config.Config.uchc_win_first_moves_only) || pr.move)
        then win_first ()
        else None
      with
      | Some ci ->
          Common.PhaseTime.event_here "uchc-fire-win-first";
          print
          @@ lazy
               (sprintf "[uchc] win-first choice of clause %d of %s^%d" ci
                  (Ident.name_of_pvar q) j);
          screened := ci :: !screened;
          inner ci pr.clauses.(ci) Map.Poly.empty Map.Poly.empty
      | None -> outer_by_model ()
    (* [win_first ()]: a clause without existential witnesses at which the
       state is known to win: first one whose [U(q, j, ci)] holds at the
       state (its inner loop then answers [Win] at once), then one without
       universal variables whose constraint holds at the state and each of
       whose active premises' states satisfies some [U(p, j-1, ci')] of a
       clause [ci'] of [p] without witnesses (so the premise's own call
       answers [Win] at once by the first test, and the inner loop here then
       wins).  Either is a choice the procedure may make, since a clause at
       which the state wins is one whose over-approximation holds there (the
       sandwich lemma).  [None] when there is none.  Its questions are
       quantifier-free (the universal variables of [U] are free in [~U]) *)
    and win_first () =
      Common.PhaseTime.with_phase "uchc-win-first" @@ fun () ->
      let under_holds p jj ci' v =
        jj >= 0
        &&
        let ppr = Map.Poly.find_exn st.preds p in
        List.is_empty ppr.clauses.(ci').ex
        &&
        let cl' = ppr.clauses.(ci') in
        let vsub = subst_params ppr v in
        if
          List.is_empty cl'.univ
          && not (Hashtbl.mem st.under (key p jj ci'))
        then
          (* the initial [U], a constraint with every premise inactive:
             decided at the state by evaluation *)
          holds_or_false ~print vsub (get_under st p jj ci').ufml
        else
        let u = get_under st p jj ci' in
        let k =
          ( Ident.name_of_pvar p,
            jj,
            ci',
            String.concat_map_list ~sep:"," v ~f:Term.str_of )
        in
        match Hashtbl.find st.win_memo k with
        | Some (_, true) -> true
        | Some (f, false) when phys_equal f u.ufml -> false
        | _ ->
            let b =
              match
                is_sat ~print (Formula.subst vsub (Formula.mk_neg u.ufml))
              with
              | b -> not b
              | exception Undecided _ -> false
            in
            Hashtbl.set st.win_memo ~key:k ~data:(u.ufml, b);
            b
      in
      let open_ci =
        List.filter
          (List.init (Array.length pr.clauses) ~f:Fn.id)
          ~f:(fun ci ->
            (not (List.mem !screened ci ~equal:Int.equal))
            && List.is_empty pr.clauses.(ci).ex)
      in
      match List.find open_ci ~f:(fun ci -> under_holds q j ci c) with
      | Some ci -> Some ci
      | None ->
          List.find open_ci ~f:(fun ci ->
              let cl = pr.clauses.(ci) in
              List.is_empty cl.univ
              && holds_or_false ~print xsub cl.constr
              && List.for_all cl.prems ~f:(fun p ->
                  (not (holds_or_false ~print xsub p.guard))
                  || (let v = List.map p.args ~f:(value_of xsub) in
                      let ppr = Map.Poly.find_exn st.preds p.pvar in
                      List.existsi (Array.to_list ppr.clauses) ~f:(fun ci' _ ->
                          under_holds p.pvar (j - 1) ci' v))))
    and outer_by_model () =
      let cands =
        List.init (Array.length pr.clauses) ~f:(fun ci ->
            Formula.subst xsub (frame ci).ofml)
      in
      match sat ~print (Formula.or_of cands) with
      | None ->
          (* a diagnostic, off unless [COAR_UCHC_FRAME_WHY] names a substring
             of [q]'s name: the lemmas without witnesses that are false at
             [c], per clause, with their id, reason and whether an
             alternative added them; evaluation only, no solver question
             beyond [holds_or_false]'s *)
          (match Sys.getenv "COAR_UCHC_FRAME_WHY" with
          | Some pat
            when String.is_substring (Ident.name_of_pvar q) ~substring:pat ->
              List.iter (List.init (Array.length pr.clauses) ~f:Fn.id)
                ~f:(fun ci ->
                  let o = frame ci in
                  List.iter o.lemmas ~f:(fun l ->
                      if
                        List.is_empty l.wvars
                        && not (holds_or_false ~print xsub l.keep)
                      then
                        eprintf
                          "[frame-why] %s^%d(%s) clause %d: lemma %d %s%s: %s\n%!"
                          (Ident.name_of_pvar q) j
                          (String.concat_map_list ~sep:"," c ~f:Term.str_of)
                          ci l.id
                          (match l.reason with
                          | Level_free -> "level-free"
                          | Outside _ -> "outside"
                          | Opaque -> "opaque")
                          (if Hashtbl.mem st.alt_lemmas l.id then " (alt)"
                           else "")
                          (let s = Formula.str_of l.keep in
                           if String.length s > 300 then String.prefix s 300
                           else s)))
          | _ -> ());
          Lose
      | Some m ->
          (* the model values only the variables of the disjunction as built,
             and [or_of] drops every disjunct beside a [true] one, so a
             candidate's own variables may be missing.  [holds] then decides
             such a candidate symbolically (valid or unsatisfiable), which is
             kept: the clause chosen then holds at every completion of the
             model.  A candidate it cannot decide is passed over, and only
             when none is decided true is the model completed with default
             values (they keep the disjunction true: a variable the built
             formula lacks does not decide it).  Raising there, as before,
             ended the solve in [unknown]; completing first chose clauses true
             only at the default values and lost a refutation found in a
             second otherwise. *)
          let decided m phi =
            match holds ~print m phi with
            | b -> b
            | exception Undecided _ -> false
          in
          let ci, m =
            match List.findi cands ~f:(fun _ phi -> decided m phi) with
            | Some (ci, _) -> (ci, m)
            | None ->
                let m =
                  List.fold
                    (List.concat_map cands ~f:(fun phi ->
                         Set.to_list (Formula.sort_env_of phi)))
                    ~init:m
                    ~f:(fun m (x, s) ->
                      if Map.Poly.mem m x then m
                      else Map.Poly.set m ~key:x ~data:(Term.mk_dummy s))
                in
                ( fst (List.findi_exn cands ~f:(fun _ phi -> holds ~print m phi)),
                  m )
          in
          let cl = pr.clauses.(ci) in
          let o = frame ci in
          let model =
            Map.Poly.merge_skewed xsub m ~combine:(fun ~key:_ a _ -> a)
          in
          let t =
            restrict
              (select ~implicant:config.Config.uchc_select_implicant
                 ~implicant_min:config.Config.uchc_select_implicant_min_atoms ~print
                 model (cl.ex @ o.owit) o.ofml)
              cl.ex
          in
          let a = Map.Poly.map t ~f:(fun t -> value_of model t) in
          inner ci cl t a
    and inner ci cl t a = inner_avoiding [] ci cl t a
    (* [alternative_pays ci] ([uchc_blame_alternative_backoff]): whether an
       alternative may be asked at clause [ci] of [q] now; an opportunity
       is a miss when no region was generalised to every level since the
       clause's previous one, and after 3 consecutive misses the next
       [2^(m-3)] opportunities (at most 32) are skipped, unless a region has
       been generalised since.  Always [true] without the field *)
    (* [blamed_below ci p] ([uchc_blame_alternative_recurrent]): whether a
       premise over [p] of clause [ci] of [q] was blamed, in a region not
       generalised to every level, at the level below this one; such a
       blame recurring from level to level is the shape the alternatives
       are for (a counter the level bounds).  Always [true] without the
       field *)
    and blamed_below ci p =
      (not config.Config.uchc_blame_alternative_recurrent)
      || (j > 0
         && Hashtbl.mem st.blamed
              (Ident.name_of_pvar q, ci, Ident.name_of_pvar p, j - 1))
      ||
      (Common.PhaseTime.event_here "uchc-skip-blame-alternative-unrecurrent";
       false)
    (* [alternative_affordable ()] ([uchc_blame_alternative_cost_share]
       [rho > 0]): whether the processor time spent under alternatives so
       far is at most the grace ([uchc_blame_alternative_cost_grace]) plus
       [rho] times the time spent outside them.  Past the grace the
       alternatives take at most a share [rho / (1 + rho)] of the run, up
       to the cost of the last one admitted, whatever their count: on
       the termination inputs they lose they took 80-97 % of a 300 s run
       (each costing a generalisation of seconds, or thousands of them: one
       predicate with 64 clauses asked its alternatives clause by clause,
       the same region blamed in each), while the inputs they gain answer
       within seconds to a minute of them.  Always [true] without the
       field *)
    and alternative_affordable () =
      let rho = config.Config.uchc_blame_alternative_cost_share in
      Float.(rho <= 0.)
      ||
      let alt, base = alternative_time st in
      Float.(
        alt <= config.Config.uchc_blame_alternative_cost_grace +. (rho *. base))
      ||
      (Common.PhaseTime.event_here "uchc-skip-blame-alternative-costly";
       false)
    (* [first_alternative ci] ([uchc_blame_alternative_once]): whether no
       alternative has been asked yet, within this depth, at this state of
       [q] at this level and clause [ci]; it is then recorded as asked.  An
       alternative's blocks stay in the frames, so asking again at the same
       state and clause (after [outer] chose another witness there) only
       met the same blames again.  Always [true] without the field *)
    and first_alternative ci =
      (not config.Config.uchc_blame_alternative_once)
      ||
      let k =
        ( Ident.name_of_pvar q,
          j,
          ci,
          String.concat_map_list ~sep:"," c ~f:Term.str_of )
      in
      if Hashtbl.mem st.alt_asked k then (
        Common.PhaseTime.event_here "uchc-skip-blame-alternative-asked";
        false)
      else (
        Hashtbl.set st.alt_asked ~key:k ~data:();
        true)
    (* [region_first p r] ([uchc_blame_alternative_sibling_once]): whether
       no alternative has been asked yet, within this depth, at this state
       of [q] at this level for a premise over [p] lost in the region [r]
       (over [p]'s parameters, so the same at every clause), at any clause
       of [q]; it is then recorded as asked.  The clauses of one predicate
       each blamed the same region at the same state and asked the same
       alternative one after another.  Always [true] without the field.
       Called last in the condition that admits an alternative, so only an
       alternative that is asked is recorded *)
    and region_first p r =
      (not config.Config.uchc_blame_alternative_sibling_once)
      ||
      let k =
        ( Ident.name_of_pvar q,
          j,
          String.concat_map_list ~sep:"," c ~f:Term.str_of,
          Ident.name_of_pvar p,
          Formula.str_of r )
      in
      if Hashtbl.mem st.alt_region_asked k then (
        Common.PhaseTime.event_here "uchc-skip-blame-alternative-sibling";
        false)
      else (
        Hashtbl.set st.alt_region_asked ~key:k ~data:();
        true)
    and alternative_pays ci =
      (not config.Config.uchc_blame_alternative_backoff)
      ||
      let k = (Ident.name_of_pvar q, ci) in
      let now = st.lf_regions in
      match Hashtbl.find st.alt_backoff k with
      | None ->
          Hashtbl.set st.alt_backoff ~key:k ~data:(now, 0, 0);
          true
      | Some (last, misses, skip) when skip > 0 && last = now ->
          Common.PhaseTime.event_here "uchc-skip-blame-alternative";
          Hashtbl.set st.alt_backoff ~key:k ~data:(last, misses, skip - 1);
          false
      | Some (last, misses, _) ->
          let misses = if last = now then misses + 1 else 0 in
          if misses >= 3 then (
            Common.PhaseTime.event_here "uchc-skip-blame-alternative";
            Hashtbl.set st.alt_backoff ~key:k
              ~data:(now, misses, min 32 (1 lsl (misses - 3)) - 1);
            false)
          else (
            Hashtbl.set st.alt_backoff ~key:k ~data:(now, misses, 0);
            true)
    (* [inner_avoiding avoid ci cl t a]: the inner loop at the pair [(c, a)],
       its universal choices restricted to those where every formula of
       [avoid] holds.  [avoid] is empty in the published loop; it is not
       empty only after a premise lost at this pair and was blocked
       ([uchc_blame_alternatives]), each member then [~(g /\ r(args))] for a
       premise that lost in the region [r].  So with [avoid] non-empty the
       pair is already blocked, no [Win] may be answered (the choices left
       out were not shown to win), and when no choice is left the loop goes
       back to [outer]. *)
    and inner_avoiding avoid ci cl t a =
      let u = get_under st q j ci in
      let xysub = Map.Poly.merge_skewed xsub a ~combine:(fun ~key:_ v _ -> v) in
      let neg_u = Formula.mk_neg u.ufml in
      let neg_u_av = Formula.and_of (neg_u :: avoid) in
      (* the work of an alternative (with [avoid] non-empty) is timed into
         [st.alt_time]; the published loop's is not *)
      let alt_work f =
        if List.is_empty avoid then f () else under_alternative st f
      in
      (* [uchc_blame_preference]: the choice is first asked outside the
         regions recently blamed at this clause without generalising, then
         anywhere.  Any model of [~U] is a choice the published loop may
         make, so the preference only selects among valid blocks; a [Win]
         still needs [~U] itself unsatisfiable *)
      let prefs =
        if config.Config.uchc_blame_preference && List.is_empty avoid then
          Hashtbl.find_multi st.blame_prefs (Ident.name_of_pvar q, ci)
        else []
      in
      let chosen =
        let preferred =
          if List.is_empty prefs then None
          else
            let () =
              Common.PhaseTime.event_here "uchc-reach-blame-preference"
            in
            let phi = Formula.and_of (neg_u_av :: prefs) in
            Option.map (sat ~print (Formula.subst xysub phi)) ~f:(fun m ->
                (m, phi, true))
        in
        match preferred with
        | Some _ ->
            Common.PhaseTime.event_here "uchc-fire-blame-preference";
            preferred
        | None ->
            Option.map
              (alt_work (fun () -> sat ~print (Formula.subst xysub neg_u_av)))
              ~f:(fun m -> (m, neg_u_av, false))
      in
      match chosen with
      | None ->
          if List.is_empty avoid then (
            (* [uchc_constant_search_won_prune]: [c] lies in [q]'s level [j]
               (the sandwich lemma), so no inductive region of [q] contains
               it *)
            if config.Config.uchc_constant_search_won_prune then (
              let k =
                ( Ident.name_of_pvar q,
                  String.concat_map_list ~sep:"," c ~f:Term.str_of )
              in
              if not (Hashtbl.mem st.won_seen k) then (
                Hashtbl.set st.won_seen ~key:k ~data:();
                Common.PhaseTime.event_here "uchc-reach-won-state-recorded";
                Hashtbl.add_multi st.won_states ~key:(fst k)
                  ~data:(c, Hashtbl.Poly.create ())));
            Win (ci, t))
          else outer ()
      | Some (m, neg_u_av, from_preference) -> (
          let model0 =
            Map.Poly.merge_skewed xysub m ~combine:(fun ~key:_ v _ -> v)
          in
          let s =
            restrict
              (select ~implicant:config.Config.uchc_select_implicant
                 ~implicant_min:config.Config.uchc_select_implicant_min_atoms ~print
                 model0 (cl.univ @ u.uvars) neg_u_av)
              cl.univ
          in
          let b = Map.Poly.map s ~f:(fun t -> value_of model0 t) in
          let model =
            Map.Poly.merge_skewed xysub b ~combine:(fun ~key:_ v _ -> v)
          in
          if not (holds ~print model cl.constr) then (
            (* block [a]: [exists z. ~tau] holds of every pair in [g] *)
            let g =
              project ~config ~print model cl.univ (Formula.mk_neg cl.constr)
            in
            print @@ lazy ("[uchc] constraint fails; block " ^ Formula.str_of g);
            block st q j ci [] (Formula.mk_neg g) Level_free;
            outer ())
          else
            let active, inactive =
              List.partition_tf cl.prems ~f:(fun p ->
                  holds ~print model p.guard)
            in
            (* [retry]: set by a premise that lost here, outside a region not
               generalised to every level, to the formula that keeps the next
               universal choice out of that region *)
            let retry = ref None in
            let rec premises acc = function
              | [] -> Some (List.rev acc)
              | p :: rest -> (
                  let v = List.map p.args ~f:(value_of model) in
                  (* a premise met under an alternative choice is refined
                     digging ([dig]): the lemmas that made it lose before
                     are the ones whose blame the alternative looks past *)
                  (* [uchc_blame_no_dig_at_zero]: level 0 is not dug.
                     Its level below is empty, so every lemma of a frame at
                     level 0 is a block relative to the empty level (each
                     premise lost in the whole space), the same blocks a dig
                     would find again; what refine answers does not depend
                     on the frame it reads, and a dig there only re-adds
                     those blocks one choice at a time *)
                  let dig =
                    if
                      List.is_empty avoid
                      || (config.Config.uchc_blame_no_dig_at_zero && j - 1 <= 0)
                    then None
                    else Some st.next_id
                  in
                  match refine ~config ~print ?dig st p.pvar (j - 1) v with
                  | Lose -> with_hidden_alt st
                      (config.Config.uchc_blame_alternative_private
                      && st.alt_nest = 0 && Hashtbl.length st.alt_lemmas > 0)
                      (fun () -> (
                      (* block [a]: the premise [p] fails at [z := s(x, y)] *)
                      let args = List.map p.args ~f:(Term.subst s) in
                      (* outside [Over(Q, j-1)]: a cube around the child's
                         state where one is found, else the level itself *)
                      let qpr = Map.Poly.find_exn st.preds p.pvar in
                      (* Relative induction (IC3's [F_(i-1) /\ ~s /\ T =>
                         ~s'], Bradley VMCAI 2011), for a premise over [q]
                         itself.  Whatever region [r] is found, the lemma
                         [~(g /\ r(args))] holds for every premise over [q] in
                         every clause of [q] (at the selection [s] for this
                         premise, and for the others where guard and arguments
                         mention no universal variable): these lemmas are all
                         added, at every level up to [j], so they are part of
                         [Over(q, j-1)] themselves, and [r] need only be
                         disjoint from [Over(q, j-1)] with them in it.  Sound
                         with monotone frames: after the addition, [Over(q,
                         i-1)] is below [Over(q, j-1)] for every level [i <= j]
                         they enter, so [r] is disjoint from each, which is
                         their local consistency at [i].  Without it a region
                         the loop never leaves (a recurrence set) is blocked
                         one level at a time, each level's cube pinned to the
                         states the level below had blocked, and no lemma
                         pushed.  Every clause of [q] that receives a lemma
                         must: the conjunctive form of a transition gives one
                         clause per combination of its cases, so the same
                         successor appears in several clauses, and a lemma in
                         one of them left the others to be covered by the
                         pinned cubes.  The query holds each such clause's
                         part under a fresh flag [b] and its lemmas as [b =>
                         lemmas], so that one formula serves every cube the
                         shrink tries. *)
                      (* A region with constants of its own (see
                         [inductive_region]), tried first over a real
                         parameter when the clause's predicate has no
                         witness (so that the family can carry the region
                         back through it) or is [p]'s own, and no region
                         found before covers the child's state.  Over the
                         reals a level's faces move with the level, and a
                         game's attractor can need infinitely many levels,
                         so the cube and projection below, whose faces are
                         those of the level, block one level at a time
                         without reaching an inductive set. *)
                      (* An extension of the published procedure, which
                         blocks the state by the cube below or, without
                         [uchc_lose_cubes], by the exact complement of the
                         level below: off with [uchc_constant_search] (or
                         [COAR_UCHC_NO_CONST_SEARCH]) and with the cubes. *)
                      let const_search =
                        extension_on config.Config.uchc_constant_search
                          "COAR_UCHC_NO_CONST_SEARCH"
                      in
                      let family_found =
                        if
                          ((not const_search)
                          && not config.Config.uchc_lose_generalise)
                          || (not
                                (extension_on config.Config.uchc_lose_cubes
                                   "COAR_UCHC_NO_LOSE_CUBE"))
                          || (not
                                (List.exists qpr.params ~f:(fun (_, s) ->
                                     Term.is_real_sort s)))
                          || not
                               (Ident.pvar_equal p.pvar q
                               || Array.for_all pr.clauses ~f:(fun cl ->
                                   List.is_empty cl.ex))
                        then None
                        else
                          let inside r =
                            match
                              Evaluator.eval
                                (Formula.subst (subst_params qpr v) r)
                            with
                            | b -> b
                            | exception e when not (Common.Timer.is_async e) ->
                                false
                          in
                          if
                            List.exists
                              (Hashtbl.find_multi st.outside
                                 (Ident.name_of_pvar p.pvar, j - 1))
                              ~f:inside
                          then None
                          else if const_search then
                            Option.map
                              (inductive_region ~config ~print st p.pvar v)
                              ~f:(fun (r, fam) -> (r, fam, true))
                          else
                            (* inductive generalisation of the lose region
                               the projection of the level below gives *)
                            let xs = Term.of_sort_env qpr.params in
                            let _, over_below = over_at st p.pvar (j - 1) xs in
                            match
                              region_by_projection ~config ~print qpr.params v
                                over_below
                            with
                            | Some r0 -> (
                                match
                                  generalise_lose_region ~print st p.pvar r0
                                with
                                | Some (r, fam) -> Some (r, fam, true)
                                | None
                                  when j >= 1
                                       && Map.Poly.for_alli st.preds
                                            ~f:(fun ~key ~data:_ ->
                                              is_monotone st key) -> (
                                    (* relative to the level below (IC3's
                                       relative induction): the family is
                                       then a set of lemmas of level [j] and,
                                       the frames being monotone, of every
                                       level below it *)
                                    match
                                      generalise_lose_region ~level:(j - 1)
                                        ~print st p.pvar r0
                                    with
                                    | Some (r, fam) -> Some (r, fam, false)
                                    | None -> None)
                                | None -> None)
                            | None -> None
                      in
                      match family_found with
                      | Some (r, fam, level_free) ->
                          (* the lemma at this pair, in case its selection
                             was ground and so not recorded *)
                          let here =
                            {
                              fp = q;
                              fci = ci;
                              fkeep =
                                Formula.mk_neg
                                  (Formula.mk_and (Formula.subst s p.guard)
                                     (Formula.subst (subst_params qpr args) r));
                              freason = Outside (p.pvar, r);
                              ftarget = p.pvar;
                              fguard = Formula.subst s p.guard;
                              fargs = args;
                            }
                          in
                          (* a family found relative to the level below
                             ([level_free] false) is a set of lemmas of
                             level [j], and of every level below it since
                             the frames are monotone ([block]) *)
                          if level_free then (
                            st.lf_regions <- st.lf_regions + 1;
                            add_family st (fam @ [ here ]))
                          else
                            List.iter (fam @ [ here ]) ~f:(fun l ->
                                block st l.fp j l.fci [] l.fkeep l.freason);
                          for i = 0 to j - 1 do
                            Hashtbl.add_multi st.outside
                              ~key:(Ident.name_of_pvar p.pvar, i)
                              ~data:r
                          done;
                          None
                      | None ->
                          (* relative induction is an extension of the
                             published procedure, whose blocking region is
                             disjoint from the level below as it stands:
                             off with [uchc_relative_induction] (or
                             [COAR_UCHC_NO_RELIND]) and with monotone
                             frames *)
                          let self_rel =
                            Ident.pvar_equal p.pvar q && j >= 1
                            && is_monotone st q
                            && extension_on
                                 config.Config.uchc_relative_induction
                                 "COAR_UCHC_NO_RELIND"
                          in
                          (* [(ci', [(g, ts); ...])]: the premises over [q] that a
                         region [r] over [q]'s parameters blocks in clause
                         [ci'], by guard and arguments over the clause's
                         parameters and witnesses; this premise first *)
                          let targets =
                            if not self_rel then []
                            else
                              List.filter_opt
                              @@ List.init (Array.length qpr.clauses)
                                   ~f:(fun ci' ->
                                     let cl' = qpr.clauses.(ci') in
                                     let univ =
                                       Set.Poly.of_list
                                         (List.map cl'.univ ~f:fst)
                                     in
                                     let free_of_univ vs =
                                       Set.is_empty (Set.inter vs univ)
                                     in
                                     let gs =
                                       List.filter_map cl'.prems ~f:(fun pr' ->
                                           if not (Ident.pvar_equal pr'.pvar q)
                                           then None
                                           else if ci' = ci && phys_equal pr' p
                                           then None
                                           else if
                                             free_of_univ
                                               (Formula.tvs_of pr'.guard)
                                             && List.for_all pr'.args
                                                  ~f:(fun t ->
                                                    free_of_univ (Term.tvs_of t))
                                           then Some (pr'.guard, pr'.args)
                                           else None)
                                     in
                                     let gs =
                                       if ci' = ci then
                                         (Formula.subst s p.guard, args) :: gs
                                       else gs
                                     in
                                     if List.is_empty gs then None
                                     else Some (ci', gs))
                          in
                          let keep_of gs r =
                            List.map gs ~f:(fun (g, ts) ->
                                Formula.mk_neg
                                  (Formula.mk_and g
                                     (Formula.subst (subst_params qpr ts) r)))
                          in
                          let over, relative, over_qf =
                            if self_rel then
                              let parts =
                                over_parts st q (j - 1)
                                  (Term.of_sort_env qpr.params)
                              in
                              let flagged =
                                List.map targets ~f:(fun (ci', gs) ->
                                    let _, sub, _ = List.nth_exn parts ci' in
                                    ( ci',
                                      Formula.of_bool_var
                                        (Ident.mk_fresh_tvar ()),
                                      List.map gs ~f:(fun (g, ts) ->
                                          ( Formula.subst sub g,
                                            List.map ts ~f:(Term.subst sub) ))
                                    ))
                              in
                              ( Formula.or_of
                                  (List.mapi parts ~f:(fun ci' (_, _, phi) ->
                                       match
                                         List.find flagged ~f:(fun (c, _, _) ->
                                             c = ci')
                                       with
                                       | Some (_, b, _) -> Formula.mk_and phi b
                                       | None -> phi)),
                                Some
                                  (fun r ->
                                    Formula.and_of
                                      (List.map flagged ~f:(fun (_, b, gs) ->
                                           Formula.mk_imply b
                                             (Formula.and_of (keep_of gs r))))),
                                None )
                            else
                              let wvars, over =
                                over_at st p.pvar (j - 1)
                                  (Term.of_sort_env qpr.params)
                              in
                              (* [over_qf]: [over] when no witness variable
                                 is free in it, so that its negation is a
                                 quantifier-free region over the parameters *)
                              let fv = Formula.tvs_of over in
                              ( over,
                                None,
                                if
                                  List.exists wvars ~f:(fun (x, _) ->
                                      Set.mem fv x)
                                then None
                                else Some over )
                          in
                          (* the cube (or region) outside the level below is
                             an extension of the published procedure, which
                             blocks the state by the exact complement of the
                             level below, the fallback when [found] is
                             [None]: off with [uchc_lose_cubes] (or
                             [COAR_UCHC_NO_LOSE_CUBE]) *)
                          let generalised = ref false in
                          let found =
                            if
                              not
                                (extension_on config.Config.uchc_lose_cubes
                                   "COAR_UCHC_NO_LOSE_CUBE")
                            then None
                            else
                              let k = (Ident.name_of_pvar p.pvar, j - 1) in
                              let inside r =
                                match
                                  Evaluator.eval
                                    (Formula.subst (subst_params qpr v) r)
                                with
                                | b -> b
                                | exception e when not (Common.Timer.is_async e)
                                  ->
                                    false
                              in
                              match
                                List.find
                                  (Hashtbl.find_multi st.outside k)
                                  ~f:inside
                              with
                              | Some r ->
                                  Common.PhaseTime.with_phase "uchc-cube-reused"
                                    (fun () -> Some (r, false))
                              | None ->
                                  let r =
                                    match
                                      cube_avoiding ~session:st.cube_session
                                        ~pair_one_side:
                                          config.Config.uchc_pair_one_side
                                        ~widen_exact:
                                          config.Config.uchc_widen_exact
                                        ~pair_sums:
                                          config.Config.uchc_pair_sums
                                        ?relative
                                        ~extra_terms:
                                          (if
                                             config.Config.uchc_clause_atom_terms
                                           then clause_atom_terms st p.pvar
                                           else [])
                                        ~print qpr.params v over
                                    with
                                    | Some r -> (
                                        (* A cube that pins every coordinate
                                           it names to a value of a sort with
                                           no order (a float, an array, a
                                           datatype: the cube's only literal
                                           for such a coordinate is its
                                           equality) excludes that one point,
                                           and the search then met the next
                                           point of the same region, one per
                                           round, until the budget ran out.
                                           When [over] is quantifier-free over
                                           the parameters, its complement is
                                           the largest region outside it, and
                                           it contains [v], which [r] holds of
                                           and [over] does not: it is taken
                                           instead.  Disjoint from [over] by
                                           construction, so a lemma it gives
                                           is as valid as one from [r]; and it
                                           stays disjoint as the frame only
                                           shrinks. *)
                                        match over_qf with
                                        | Some o
                                          when Option.is_none
                                                 (Sys.getenv
                                                    "COAR_UCHC_NO_COMPLEMENT")
                                               && point_region r ->
                                            let c =
                                              Evaluator.simplify
                                                (Formula.nnf_of
                                                   (Formula.mk_neg o))
                                            in
                                            print
                                            @@ lazy
                                                 (sprintf
                                                    "[uchc] point %s replaced \
                                                     by the complement of \
                                                     the frame"
                                                    (Formula.str_of r));
                                            Some c
                                        | None
                                          when (not self_rel)
                                               && Option.is_none
                                                    (Sys.getenv
                                                       "COAR_UCHC_NO_OBLIGATION_REGION")
                                               && point_region r -> (
                                            match
                                              obligation_region ~config ~print
                                                ~st ~pvar:p.pvar
                                                ~params:qpr.params ~v ~over
                                                ~model ~xsub ~s ~ex:cl.ex
                                                (Formula.mk_and cl.constr
                                                   p.guard)
                                                p.args
                                            with
                                            | Some (o, inductive) ->
                                                print
                                                @@ lazy
                                                     (sprintf
                                                        "[uchc] point %s \
                                                         replaced by the \
                                                         obligation's region%s"
                                                        (Formula.str_of r)
                                                        (if inductive then
                                                           " (inductive)"
                                                         else ""));
                                                Common.PhaseTime.event_here
                                                  (if inductive then
                                                     "uchc-fire-obligation-inductive"
                                                   else
                                                     "uchc-fire-obligation-disjoint");
                                                if inductive then (
                                                  st.lf_regions <-
                                                    st.lf_regions + 1;
                                                  block_everywhere st p.pvar o);
                                                Some o
                                            | None -> Some r)
                                        | _ -> Some r)
                                    | None
                                      when List.exists qpr.params
                                             ~f:(fun (_, s) ->
                                               Term.is_real_sort s)
                                           && extension_on
                                                config.Config
                                                  .uchc_lose_real_regions
                                                "COAR_UCHC_NO_REAL_REGION"
                                      ->
                                        (* over a real parameter, the region's
                                       own faces in place of bounds at the
                                       state (see [region_by_projection]) *)
                                        (* counterexamples to generalisation:
                                           a point of the level below that
                                           stops a deletion is refined at that
                                           level; if it loses, the refinement
                                           has excluded it from the level by
                                           valid lemmas, and the deletion is
                                           asked again against the level as
                                           it now is.  Off with [uchc_ctg] *)
                                        let ctg =
                                          if
                                            config.Config.uchc_ctg
                                            && not st.in_ctg
                                          then
                                            Some
                                              (fun w ->
                                                st.in_ctg <- true;
                                                let r =
                                                  Common.Timer.protect
                                                    ~finally:(fun () ->
                                                      st.in_ctg <- false)
                                                    (fun () ->
                                                      refine ~config ~print st
                                                        p.pvar (j - 1) w)
                                                in
                                                match r with
                                                | Lose ->
                                                    Some
                                                      (snd
                                                         (over_at st p.pvar
                                                            (j - 1)
                                                            (Term.of_sort_env
                                                               qpr.params)))
                                                | Win _ -> None)
                                          else None
                                        in
                                        region_by_projection
                                          ~session:st.cube_session ?relative
                                          ?ctg ~init:
                                            (if
                                               config.Config
                                                 .uchc_clause_atom_faces
                                             then
                                               clause_faces ~print st p.pvar v
                                             else [])
                                          ~config
                                          ~print qpr.params v over
                                    | None -> None
                                  in
                                  (* [uchc_lose_generalise_ints]: the cube of
                                     a predicate without a real parameter,
                                     generalised to a region whose family of
                                     lemmas is inductive relative to the
                                     level-free lemmas; the lemmas are then
                                     valid at every level, present and future
                                     (as for [inductive_region]), and are
                                     added there.  The region keeps [v] (the
                                     deletion only drops literals of a cube
                                     true at [v]), so the block at this pair
                                     still makes progress. *)
                                  let r =
                                    match r with
                                    | Some r0
                                      when config.Config
                                             .uchc_lose_generalise_ints
                                           && not
                                                (List.exists qpr.params
                                                   ~f:(fun (_, s) ->
                                                     Term.is_real_sort s)) -> (
                                        match
                                          generalise_lose_region ~print st
                                            p.pvar r0
                                        with
                                        | Some (r', fam) ->
                                            Common.PhaseTime.event_here
                                              "uchc-fire-lose-generalise-ints";
                                            generalised := true;
                                            st.lf_regions <- st.lf_regions + 1;
                                            add_family st fam;
                                            for i = 0 to j - 2 do
                                              Hashtbl.add_multi st.outside
                                                ~key:
                                                  (Ident.name_of_pvar p.pvar, i)
                                                ~data:r'
                                            done;
                                            Some r'
                                        | None -> Some r0)
                                    | r -> r
                                  in
                                  Option.iter r ~f:(fun r ->
                                      print
                                      @@ lazy
                                           (sprintf
                                              "[uchc] region outside %s^%d%s: \
                                               %s"
                                              (Ident.name_of_pvar p.pvar)
                                              (j - 1)
                                              (if self_rel then " (relative)"
                                               else "")
                                              (Formula.str_of r));
                                      Hashtbl.add_multi st.outside ~key:k
                                        ~data:r);
                                  Option.map r ~f:(fun r -> (r, self_rel))
                          in
                          let wvars, outside, reason =
                            match found with
                            | Some (r, _) ->
                                ( [],
                                  Formula.mk_neg
                                    (Formula.subst (subst_params qpr args) r),
                                  Outside (p.pvar, r) )
                            | None ->
                                let wvars, over =
                                  over_at st p.pvar (j - 1) args
                                in
                                (wvars, over, Opaque)
                          in
                          let not_g =
                            Formula.mk_or
                              (Formula.mk_neg (Formula.subst s p.guard))
                              outside
                          in
                          print
                          @@ lazy
                               (sprintf "[uchc] premise %s fails; keep %s"
                                  (Ident.name_of_pvar p.pvar)
                                  (Formula.str_of not_g));
                          (* [uchc_blame_alternative_new_only]: under an
                             alternative the pair is already blocked, so a
                             block equal to a lemma the clause's frame at
                             this level already holds adds nothing, and the
                             alternative has found no new blame: it is not
                             added, and no further alternative is asked from
                             it.  Without this the same block was added
                             thousands of times at one pair (a termination
                             input: 23,263 blocks, 37 distinct), each copy a
                             conjunct every later query of the frame read *)
                          let dup =
                            config.Config.uchc_blame_alternative_new_only
                            && (not (List.is_empty avoid))
                            && List.is_empty wvars
                            &&
                            let txt = Formula.str_of not_g in
                            List.exists (get_over st q j ci).lemmas
                              ~f:(fun l ->
                                List.is_empty l.wvars
                                && String.equal (Formula.str_of l.keep) txt)
                          in
                          if dup then
                            Common.PhaseTime.event_here
                              "uchc-skip-blame-alternative-duplicate"
                          else block st q j ci wvars not_g reason;
                          (* [uchc_blame_alternatives]: a region that did not
                             generalise to every level may be one the level
                             bounds (a counter some choice of the universal
                             sets to any value, its successors terminating
                             after as many steps), blamed again at every level
                             while a premise reached by another choice never
                             terminates; the pair is asked again with this
                             premise kept out of the region, so that such a
                             premise, or a state of this premise's predicate
                             outside the region, is found and blocked too.  At
                             most two alternatives per pair *)
                          (* [uchc_blame_preference]: the same region is
                             kept for this clause, newest first, at most
                             two, and later choices are first asked
                             outside them *)
                          (match found with
                          | Some (r, _)
                            when config.Config.uchc_blame_preference
                                 && not !generalised ->
                              let lit =
                                Formula.mk_neg
                                  (Formula.mk_and p.guard
                                     (Formula.subst (subst_params qpr p.args) r))
                              in
                              let k = (Ident.name_of_pvar q, ci) in
                              let old =
                                List.filter
                                  (Hashtbl.find_multi st.blame_prefs k)
                                  ~f:(fun l ->
                                    not
                                      (String.equal (Formula.str_of l)
                                         (Formula.str_of lit)))
                              in
                              Hashtbl.set st.blame_prefs ~key:k
                                ~data:(List.take (lit :: old) 2)
                          | _ -> ());
                          (* [uchc_blame_alternative_recurrent]: this blame is
                             recorded, by clause, premise and level *)
                          (match found with
                          | Some _
                            when config.Config.uchc_blame_alternative_recurrent
                                 && not !generalised ->
                              Hashtbl.set st.blamed
                                ~key:
                                  ( Ident.name_of_pvar q,
                                    ci,
                                    Ident.name_of_pvar p.pvar,
                                    j )
                                ~data:()
                          | _ -> ());
                          (match found with
                          | Some (r, _)
                            when config.Config.uchc_blame_alternatives
                                 && (not !generalised)
                                 && List.length avoid < 2
                                 && (not dup)
                                 && blamed_below ci p.pvar
                                 && alternative_affordable ()
                                 && first_alternative ci
                                 && alternative_pays ci
                                 && region_first p.pvar r ->
                              retry :=
                                Some
                                  (Formula.mk_neg
                                     (Formula.mk_and p.guard
                                        (Formula.subst
                                           (subst_params qpr p.args) r)))
                          | _ -> ());
                          (* the other lemmas the region was found relative to;
                         a reused region was found disjoint from a level that
                         has only shrunk since, and needs none *)
                          (match found with
                          | Some (r, true) ->
                              List.iter targets ~f:(fun (ci', gs) ->
                                  let gs =
                                    if ci' = ci then List.tl_exn gs else gs
                                  in
                                  List.iter (keep_of gs r) ~f:(fun keep ->
                                      block st q j ci' [] keep (Outside (q, r))))
                          | _ -> ());
                          None))
                  | Win (ci', t') -> premises ((p, ci', t', v) :: acc) rest)
            in
            match alt_work (fun () -> premises [] active) with
            | None -> (
                match !retry with
                | Some lit ->
                    Common.PhaseTime.event_here "uchc-fire-blame-alternative";
                    print
                    @@ lazy
                         (sprintf "[uchc] alternative at clause %d of %s^%d (%d)"
                            ci (Ident.name_of_pvar q) j (List.length avoid));
                    inner_avoiding (lit :: avoid) ci cl t a
                | None -> outer ())
            | Some wins ->
                let uvars, conj =
                  List.unzip
                  @@ List.map wins ~f:(fun (p, ci', t', v) ->
                      (* inside the child's winning condition: a cube
                            around the child's state where one is found, else
                            the condition itself *)
                      let qpr = Map.Poly.find_exn st.preds p.pvar in
                      let vars, w =
                        let wvars, w =
                          win_at st p.pvar (j - 1) ci' t'
                            (Term.of_sort_env qpr.params)
                        in
                        (* Over a real parameter the cube is not taken (its
                           bounds sit at the state's rationals, and a winning
                           region with an open face or a face that is not a
                           box was covered one point per round, each model
                           nearer the face); the region of [w]'s own faces
                           ([region_inside]) is taken instead, and the exact
                           condition where none is found.
                           [COAR_UCHC_WIN_REAL_CUBE] (an experiment switch)
                           restores the cube over reals, and
                           [COAR_UCHC_NO_WIN_REGION] (another) takes the exact
                           condition directly.  The cube and the region are an
                           extension of the published procedure, which adds
                           the exact winning condition: off with
                           [uchc_win_cubes] (or [COAR_UCHC_NO_WIN_CUBE]). *)
                        let over_reals =
                          List.exists qpr.params ~f:(fun (_, s) ->
                              Term.is_real_sort s)
                        in
                        match
                          if
                            not
                              (extension_on config.Config.uchc_win_cubes
                                 "COAR_UCHC_NO_WIN_CUBE")
                          then None
                          else if
                            over_reals
                            && Option.is_none
                                 (Sys.getenv "COAR_UCHC_WIN_REAL_CUBE")
                          then
                            if
                              Option.is_some
                                (Sys.getenv "COAR_UCHC_NO_WIN_REGION")
                            then None
                            else
                              region_inside ~config ~print qpr.params v wvars w
                          else
                            cube_avoiding ~over_reals:true
                              ~bounds_first:
                                (Option.is_none
                                   (Sys.getenv "COAR_UCHC_WIN_DIFFS"))
                              ~session:st.cube_session ~print qpr.params v
                              (Formula.mk_neg w)
                        with
                        | Some r ->
                            print
                            @@ lazy
                                 (sprintf "[uchc] region inside %s^%d: %s"
                                    (Ident.name_of_pvar p.pvar)
                                    (j - 1) (Formula.str_of r));
                            ([], Formula.subst (subst_params qpr p.args) r)
                        | None -> win_at st p.pvar (j - 1) ci' t' p.args
                      in
                      (vars, Formula.mk_imply p.guard w))
                in
                let disj =
                  Formula.and_of
                    ((cl.constr :: conj)
                    @ List.map inactive ~f:(fun p -> Formula.mk_neg p.guard))
                in
                Hashtbl.set st.under ~key:(key q j ci)
                  ~data:
                    {
                      uvars = u.uvars @ List.concat uvars;
                      ufml = Evaluator.simplify (Formula.mk_or u.ufml disj);
                    };
                (* [uchc_blame_preference_drop_on_win]: the preferred choice
                   won, so the regions it was kept out of are not where this
                   clause's losing choices are; later choices are asked
                   anywhere until a premise loses again *)
                if
                  from_preference
                  && config.Config.uchc_blame_preference_drop_on_win
                then (
                  Common.PhaseTime.event_here "uchc-fire-blame-preference-drop";
                  Hashtbl.remove st.blame_prefs (Ident.name_of_pvar q, ci));
                (* under an alternative the pair is already blocked: a
                   choice at which every premise wins ends the search for
                   another blame (its winning region is kept).  Going on
                   enumerated the winning choices one cube at a time, without
                   end where the choices left are infinitely many *)
                if List.is_empty avoid then inner ci cl t a else outer ())
    in
    outer ()

(** {6 The driver} *)

(* [exists_forall ~config ~print outer inner phi]: whether
   [exists outer. forall inner. phi] holds, [phi] quantifier-free over
   [outer @ inner]; [None] when undecided.  Decided by MuCyc's QSAT solver
   where the prefix's theory has a projection module, else by Z3 when the
   shape is one whose budget Z3 keeps. *)
let exists_forall ~config ~print outer inner phi =
  Common.PhaseTime.with_phase "uchc-closure" @@ fun () ->
  if List.is_empty inner then
    match is_sat ~print phi with
    | b -> Some b
    | exception Undecided _ -> None
  else
    let quantifiers = [ (Formula.Exists, outer); (Formula.Forall, inner) ] in
    let by_qsat () =
      let answer = function
        | Qsat.SAT -> Some true
        | Qsat.UNSAT -> Some false
      in
      match Qsat.decide_theory quantifiers with
      | Qsat.LIA ->
          let open Qsat.QSAT (Mbp.LIA) in
          answer (solve ~collect:true ~print ~config quantifiers phi)
      | Qsat.LRA ->
          let open Qsat.QSAT (Mbp.LRA) in
          answer (solve ~collect:true ~print ~config quantifiers phi)
      | Qsat.QBF ->
          let open Qsat.QSAT (Mbp.Boolean) in
          answer (solve ~collect:true ~print ~config quantifiers phi)
      | Qsat.BV ->
          let open Qsat.QSAT (Mbp.BV) in
          answer (solve ~collect:true ~print ~config quantifiers phi)
      | Qsat.PLRA | Qsat.PLIA -> None
    in
    let by_z3 () =
      let q = Formula.mk_exists outer (Formula.mk_forall inner phi) in
      (* only the answer is read: the model is not restricted
         ([with_model_unrestricted]; Z3's calls are those of a reading
         caller) *)
      match
        Z3Smt.Z3interface.with_model_unrestricted (fun () ->
            Query.check_raw ~guard:true ~fenv:(fenv ()) q)
      with
      | `Sat _ -> Some true
      | `Unsat -> Some false
      | `Unknown _ | `Timeout -> None
    in
    (* QSAT's arithmetic projections are model-based projections for linear
       atoms; an atom with a product of two non-constant terms (or a division
       or power with a non-constant second operand) is projected by its model
       value, so each round excludes one point and the loop need not end: on
       an initial state [y = x * x] the closure query enumerated the squares
       for the whole budget, while Z3 answered the same question at once.
       Such a query goes to Z3 alone. *)
    let nonlinear =
      let ground t = Set.is_empty (Term.fvs_of t) in
      not
      @@ Set.is_empty
      @@ Formula.filtered_terms_of phi ~f:(function
           | Term.FunApp ((T_int.Mul | T_real.RMul), [ t1; t2 ], _) ->
               (not (ground t1)) && not (ground t2)
           | Term.FunApp
               ((T_int.Div _ | T_int.Rem _ | T_int.Power | T_real.RDiv), [ _; t2 ], _)
             ->
               not (ground t2)
           | _ -> false)
    in
    if nonlinear then
      Common.PhaseTime.event_here "uchc-fire-nonlinear-closure";
    match if nonlinear then None else by_qsat () with
    | Some b -> Some b
    | None -> by_z3 ()
    | exception e when not (Common.Timer.is_async e) ->
        print
        @@ lazy ("[uchc] QSAT declined the closure query: " ^ Exn.to_string e);
        by_z3 ()

(* [propagate ~print st k]: moves each lemma of level [j - 1] to level [j]
   ([1 <= j <= k]) where its reason still holds there (IC3's propagation:
   Een, Mishchenko and Brayton, "Efficient Implementation of Property Directed
   Reachability", FMCAD 2011).  A moved [Outside (q, r)] lemma is valid at [j]
   because [r] is checked disjoint from [Over(q, j-1)]. *)
(* the version of [Over(q, j)]: the number of its lemmas, which grows with
   every change (a frame only gains lemmas) *)
let over_version st q j =
  let pr = Map.Poly.find_exn st.preds q in
  Array.foldi pr.clauses ~init:0 ~f:(fun ci n _ ->
      n + (get_over st q j ci).nlem)

let propagate ~print st others k =
  Common.PhaseTime.with_phase "uchc-propagate" @@ fun () ->
  (* one solver session per [(q, j-1)] holds [Over(q, j-1)], and each push
     adds only its cube: the conversion of the level, repeated per push, was
     most of the time (15 of 19 s in 4,300 pushes).  As elsewhere, a session's
     [unsat] is Z3's own, so no session is used for a level that mentions
     sequences of sequences *)
  let disjoint q j r =
    let qpr = Map.Poly.find_exn st.preds q in
    (* the session lives in the state across calls and is set again only
       when it last held another level or the level has gained a lemma
       since: a context created per call and level, 76 on a termination
       problem, cost 0.7 s to create and 2.9 s of full major collections *)
    (* one session per predicate and parity of the level, the level being
       part of the version: a propagation round asks against every [(q,
       j-1)] for [j] ascending, so two sessions per predicate are set once
       per level per round, as before.  Kept per [(q, j)], a solve held one
       solver context per predicate and level reached, and on a C program
       with tens of locations the contexts filled a 6 GB cap within a minute
       of propagation, where the copies of the levels were a few megabytes. *)
    let version = (over_version st q j * 65536) + j in
    let key = (Ident.name_of_pvar q, j land 1) in
    let session =
      Query.Kept.get st.prop_sessions ~key ~version ~fenv:(fenv ())
        ~make:(fun () ->
          let _, over = over_at st q j (Term.of_sort_env qpr.params) in
          ( over,
            if Z3Smt.Z3interface.mentions_nested_sequence [ over ] then None
            else Some [ over ] ))
    in
    let plain over =
      match is_sat ~print (Formula.mk_and r over) with
      | b -> not b
      | exception Undecided _ -> false
    in
    match session with
    | Some s, over -> (
        match
          Query.Session.check ~read_model:false s ~timeout:None ~fenv:(fenv ())
            r
        with
        | `Unsat -> true
        | `Sat _ -> false
        | `Unknown -> plain over)
    | None, over -> plain over
  in
  (* per predicate and level: the lemmas of the level below not yet at the
     level, how many were pushed and how many failed; printed under
     [verbose], to see why a level does not close *)
  let tally = Hashtbl.Poly.create () in
  let count p j f =
    Hashtbl.update tally (Ident.name_of_pvar p, j) ~f:(fun o ->
        f (Option.value o ~default:(0, 0, 0)))
  in
  for j = 1 to k do
    List.iter others ~f:(fun p ->
        let pr = Map.Poly.find_exn st.preds p in
        Array.iteri pr.clauses ~f:(fun ci _ ->
            let below = (get_over st p (j - 1) ci).lemmas in
            List.iter below ~f:(fun l ->
                if not (Set.mem (get_over st p j ci).ids l.id) then
                  match l.reason with
                  | Level_free -> add_lemma st p j ci l
                  | Opaque -> ()
                  | Outside (q, r) -> (
                      (* a failed push is retried only once [Over(q, j-1)]
                         has changed (its version is its lemma count, which
                         only grows); retried every round, the failures took
                         19 of 30 s on a C program's LTS *)
                      let version = over_version st q (j - 1) in
                      match Hashtbl.find st.push_failed (l.id, j) with
                      | Some v when v = version ->
                          count p j (fun (a, b, c) -> (a + 1, b, c + 1))
                      | _ ->
                          if disjoint q (j - 1) r then (
                            add_lemma st p j ci l;
                            count p j (fun (a, b, c) -> (a + 1, b + 1, c)))
                          else (
                            count p j (fun (a, b, c) -> (a + 1, b, c + 1));
                            Hashtbl.set st.push_failed ~key:(l.id, j)
                              ~data:version)))))
  done;
  print
  @@ lazy
       (sprintf "[uchc] propagate to depth %d: %s" k
          (String.concat ~sep:"; "
             (List.map
                (List.sort (Hashtbl.to_alist tally) ~compare:(fun (a, _) (b, _) ->
                     Stdlib.compare a b))
                ~f:(fun ((n, j), (a, b, c)) ->
                  sprintf "%s^%d %d/%d pushed (%d failed)" n j b a c))))

(* [syntactically_included st p ~upper ~lower]: every lemma of level [lower]
   of [p] is also at level [upper], so [Over(p, upper) => Over(p, lower)] *)
let syntactically_included st p ~upper ~lower =
  let pr = Map.Poly.find_exn st.preds p in
  Array.for_alli pr.clauses ~f:(fun ci _ ->
      Set.is_subset (get_over st p lower ci).ids
        ~of_:(get_over st p upper ci).ids)

(* [included_clausewise ~config ~print st p j]: for every clause [c] of [p],
   [forall x y. O(p, j, c)(x, y) => O(p, j-1, c)(x, y)] is valid, the clause's
   witnesses [y] shared by the two levels (each frame's own existential
   variables kept existential on its side); [false] also when undecided.
   Sound for the closure: it gives [exists y. O(p, j, c) => exists y. O(p,
   j-1, c)] for each [c], hence [Over(p, j) => Over(p, j-1)], and [Q_j(p)]
   implies [Over(p, j)].  Not complete: a state of level [j] by one clause may
   lie in level [j-1] by another clause only, or by another witness.  It is
   exact per clause when both frames imply equations that define [y] from
   [x], as they do when the clause's constraint does (the constraint's
   conjuncts free of universal variables are lemmas of every level).  Why:
   with the witnesses quantified on each side, the inclusion is an
   exists-forall query with the lower level's witnesses universal, which
   QSAT's projection decided slowly (on a Nim game with 27-36 witnesses per
   clause, 296 of 300 s in 12 such queries); with them shared and no frame
   variables, each query is quantifier-free.  The answer is kept with the two
   levels' versions, as frames only gain lemmas. *)
let included_clausewise ~config ~print st p j =
  Common.PhaseTime.with_phase "uchc-closure-shared" @@ fun () ->
  let pr = Map.Poly.find_exn st.preds p in
  let memo_key = (Ident.name_of_pvar p, j) in
  let versions = (over_version st p (j - 1), over_version st p j) in
  match Hashtbl.find st.closure_shared_memo memo_key with
  | Some ((vl, vj), b) when vl = fst versions && vj = snd versions -> b
  | _ ->
      let b =
        Array.for_alli pr.clauses ~f:(fun ci cl ->
            let up = get_over st p j ci and lo = get_over st p (j - 1) ci in
            let vu, renu = freshen up.owit and vl, renl = freshen lo.owit in
            match
              exists_forall ~config ~print
                (pr.params @ cl.ex @ vu)
                vl
                (Formula.mk_and
                   (Formula.subst renu up.ofml)
                   (Formula.mk_neg (Formula.subst renl lo.ofml)))
            with
            | Some false -> true
            | Some true | None -> false)
      in
      if b then Common.PhaseTime.event_here "uchc-fire-closure-shared";
      Hashtbl.set st.closure_shared_memo ~key:memo_key ~data:(versions, b);
      b

(* [included ?semantic ~config ~print st p j k] (without [semantic], only the
   checks on the frames' syntax): [Q_j(p) => Over(p, j-1)] is valid,
   where [Q_j(p)] is the conjunction of [Over(p, j')] over [j <= j' <= k-1]
   (the cumulative conjunction of the draft's closure test, after Tsukada and
   Unno's PLDI 2024 procedure); [false] also when undecided.  Asked in three
   steps, cheapest first: level [j-1] still initial; some level of [Q_j]
   holding every lemma of level [j-1]; the alternating query. *)
let included ?(semantic = true) ~config ~print st p j k =
  let pr = Map.Poly.find_exn st.preds p in
  let initial j ci =
    match Hashtbl.find st.over (key p j ci) with
    | None -> true
    | Some o -> Formula.is_true o.ofml
  in
  let levels = List.init (k - j) ~f:(fun i -> j + i) in
  if
    Array.length pr.clauses > 0
    && List.for_all
         (List.init (Array.length pr.clauses) ~f:Fn.id)
         ~f:(initial (j - 1))
  then true
  else if
    List.exists levels ~f:(fun upper ->
        syntactically_included st p ~upper ~lower:(j - 1))
  then true
  else if not semantic then false
  else if
    config.Config.uchc_closure_shared_witness
    && included_clausewise ~config ~print st p j
  then true
  else
    (* a level [j'] whose every lemma is also at level [j] adds nothing to
       [Q_j] ([Over(p, j) => Over(p, j')] syntactically), and is left out of
       the query: with monotone frames that is every level above [j], so the
       query is [Over(p, j) => Over(p, j-1)] whatever the depth.  Such a query
       depends on levels [j-1] and [j] only, so its answer is kept with their
       versions and not asked again until one of them gains a lemma: asked
       anew at every depth, and over every level of [Q_j], the closure took
       60 to 80 s of 120 on termination problems whose frames grow at most
       levels each round. *)
    (* level [j]'s frames are all read (and so made, as [get_over] does)
       before any upper level's, as when this was a set of [(ci, id)] pairs *)
    let ids_j =
      Array.init (Array.length pr.clauses) ~f:(fun ci -> (get_over st p j ci).ids)
    in
    let implied_by_j j' =
      j' <> j
      && Array.for_alli pr.clauses ~f:(fun ci _ ->
          Set.is_subset (get_over st p j' ci).ids ~of_:ids_j.(ci))
    in
    let levels = List.filter levels ~f:(fun j' -> not (implied_by_j j')) in
    (* The memo is keyed by the upper levels the query keeps and holds the
       versions of every level it reads, not only for [levels = [j]]: the
       query is a function of [Over(p, j-1)] and of [Over(p, j')] for [j'] in
       [levels], up to the names of their existential variables (which a
       decided answer does not depend on), and a frame at a version is the
       same frame (a frame only gains lemmas, so its lemma count names its
       content).  Hence an answer kept at equal versions is the answer the
       query would get again. *)
    let memo_key = (Ident.name_of_pvar p, j, levels) in
    let versions =
      over_version st p (j - 1) :: List.map levels ~f:(over_version st p)
    in
    let memoised =
      match Hashtbl.find st.closure_memo memo_key with
      | Some (vs, b) when List.equal Int.equal vs versions ->
          (* with COAR_MUCYC_PHASE_TIME, the hits by kind; observation only *)
          Common.PhaseTime.event
            (if List.equal Int.equal levels [ j ] then "uchc-closure-memo-hit"
             else "uchc-closure-memo-hit-levels");
          Some b
      | _ -> None
    in
    match memoised with
    | Some b -> b
    | None -> (
        let xs = Term.of_sort_env pr.params in
        let uppers = List.map levels ~f:(fun j' -> over_at st p j' xs) in
        let vars_k, over_k = over_at st p (j - 1) xs in
        match
          exists_forall ~config ~print
            (pr.params @ List.concat_map uppers ~f:fst)
            vars_k
            (Formula.and_of (Formula.mk_neg over_k :: List.map uppers ~f:snd))
        with
        | Some sat ->
            Hashtbl.set st.closure_memo ~key:memo_key ~data:(versions, not sat);
            not sat
        | None -> false)

(** {6 Refutation certified by a ranking function} *)

(* [fvar_names_of_system preds]: the defined functions the clauses of [preds]
   apply, in a constraint, a guard or an argument of a premise *)
let fvar_names_of_system preds =
  Map.Poly.fold preds ~init:Set.Poly.empty ~f:(fun ~key:_ ~data:pr acc ->
      Array.fold pr.clauses ~init:acc ~f:(fun acc cl ->
          Set.Poly.union_list
            (acc
            :: fvar_names_of_formulas
                 (cl.constr :: List.map cl.prems ~f:(fun pm -> pm.guard))
            :: List.concat_map cl.prems ~f:(fun pm ->
                List.map pm.args ~f:fvar_names_of_term))))

(* The refinement refutes the goal only by a derivation of finite height: a
   goal whose premise states need derivations of unbounded height (a
   reachability game won from every start, the number of moves unbounded over
   the starts, or an environment input that sets the remaining distance) is
   lost at every depth, and the deepening never ends.  [rank_refute] is a
   different method for those, off by default ([uchc_rank_refute]): it looks
   for a region of each recursive predicate together with a ranking function
   that decreases along every premise the safety player can make active, and
   when the certificate checks, the goal is derivable in the least solution.

   The certificate.  [F] is a set of predicates that meets every cycle of the
   premise graph (the clauses with witnesses left out; see below), so the
   predicates outside [F] form an acyclic part.  For each [P] in [F]: a region
   [R_P(x)], a conjunction of affine inequalities over [P]'s numeric
   parameters, and for each rank component [e = 1..d] a list of affine lower
   bounds [l_{e,i}(x)].  Write [W_P(x, n)] for [R_P(x) /\ /\_e (n_e >= 0 /\
   /\_i n_e >= l_{e,i}(x))]: the states of [R_P] at rank vector [n] or above.
   A premise state [t] of [Q] in [F] is ranked below [n] ([dec]) when
   [W_Q(t, (n_1, .., n_{k-1}, n_k - 1, _))] for some [k], the components after
   [k] free: they are bounded only from below, so some value meets them, and
   an environment input may reset them.  A premise over a predicate outside
   [F] is unfolded into that predicate's clauses, which terminates since that
   part is acyclic.  The conditions:
   (C1) for every [P] in [F]: [W_P(x, n)] implies that some clause of [P]
        holds at [x] for every value of its universals, each active premise
        over [F] ranked below [n] and each over a predicate outside [F]
        unfolded in the same way;
   (C2) some clause of the goal holds for every value of its universals, each
        active premise over [F] in its region and each other one unfolded.
   Soundness: by induction on [(floor n_1, .., floor n_d)] in the
   lexicographic order of [N^d], which is well-founded, [W_P(x, n)] puts [x]
   in the least solution (the unfolded part by a further induction on its
   height); every state of [R_P] has some rank vector, since the bounds are
   finitely many and bounded below; so (C2) puts the goal in the least
   solution and the system is unsatisfiable.  The induction is over the
   standard integers: a certificate is sound for the standard structure, which
   the integer and real theories of SMT-LIB have as their only model, and
   says nothing for a non-standard model, where a decreasing chain from a
   non-standard rank never ends.
   Deciding the conditions.  A clause with a witness ([ex] not empty) is left
   out, which only strengthens what is asked (its disjunct is dropped); for
   the rest, [(C1)] is [forall x n. W => \/_c forall z. B_c], whose negation
   [W /\ /\_c ~B_c(z_c)], each clause with its own copy of its universals, is
   quantifier-free: one satisfiability question per predicate ([None] =
   valid).  The same holds of [(C2)].  The unknown coefficients are found by
   counterexample-guided search: a candidate's counterexample (a state, rank
   vector and universal choices satisfying a negated condition) becomes the
   constraint that the condition's negation fail at that point, linear in the
   coefficients once the point is substituted.  Only the final check carries
   the answer: it is asked again in a context of its own before the goal is
   declared refuted.
   Templates: [d] rank components, [m] lower bounds per component, [r]
   region inequalities and [e] region equations, tried in [rank_templates]'
   order or the configured one; coefficients in
   [-rank_coeff_bound, rank_coeff_bound] (integers over an integer system,
   rationals over a real one).  An equation is two inequalities sharing one
   coefficient vector: a region that pins a coordinate the run never writes
   to its start value, or ties a coordinate to another (a prophecy of its
   final value), needs two inequalities per equation, and the convex hull of
   any single inequality's complement contains the pinned point, so no
   template with [r <= 1] and [e = 0] expresses it. *)
let rank_coeff_bound = 16
let rank_max_rounds = 128
let rank_attempt_seconds = 60.
let rank_max_atoms = 20_000

let rank_templates =
  [
    (1, 1, 0, 0);
    (1, 2, 0, 0);
    (2, 1, 0, 0);
    (1, 1, 1, 0);
    (2, 2, 0, 0);
    (2, 1, 1, 0);
    (3, 1, 0, 0);
    (1, 4, 0, 0);
    (3, 1, 1, 0);
    (2, 2, 1, 0);
  ]

(* [rank_templates_of l]: the configured templates ([[d; m; r]] or
   [[d; m; r; e]], [d >= 1], the others [>= 0]), the built-in list when [l]
   is empty; [Error] names an entry of another shape *)
let rank_templates_of l =
  if List.is_empty l then Ok rank_templates
  else
    List.map l ~f:(function
      | [ d; m; r ] when d >= 1 && m >= 0 && r >= 0 -> Ok (d, m, r, 0)
      | [ d; m; r; e ] when d >= 1 && m >= 0 && r >= 0 && e >= 0 ->
          Ok (d, m, r, e)
      | t ->
          Error
            (sprintf "template [%s] is not [d; m; r] or [d; m; r; e]"
               (String.concat ~sep:"; " (List.map t ~f:string_of_int))))
    |> Result.all

type rank_num = Rank_int | Rank_real

let rank_sort = function Rank_int -> T_int.SInt | Rank_real -> T_real.SReal

let rank_const num k =
  match num with
  | Rank_int -> T_int.from_int k
  | Rank_real -> T_real.mk_real (Q.of_int k)

let rank_add num a b =
  match num with
  | Rank_int -> T_int.mk_add a b
  | Rank_real -> T_real.mk_radd a b

let rank_mul num a b =
  match num with
  | Rank_int -> T_int.mk_mul a b
  | Rank_real -> T_real.mk_rmul a b

let rank_sub num a b =
  match num with
  | Rank_int -> T_int.mk_sub a b
  | Rank_real -> T_real.mk_rsub a b

(* [rank_has_cycle verts succ]: the graph over [verts] with successors [succ]
   has a cycle *)
let rank_has_cycle verts succ =
  let state = (* global-ok: local to one call *) Hashtbl.create (module String) in
  let rec visit v =
    match Hashtbl.find state v with
    | Some true -> true
    | Some false -> false
    | None ->
        Hashtbl.set state ~key:v ~data:true;
        let c = List.exists (succ v) ~f:visit in
        Hashtbl.set state ~key:v ~data:false;
        c
  in
  List.exists verts ~f:visit

(* [rank_feedback_set verts succ arity]: a set [F] of [verts] such that the
   edges into vertices outside [F] form no cycle (so every cycle passes through
   [F]), minimal: from all of [verts], each vertex is dropped when the rest
   still has the property, those of larger [arity] first (a predicate the
   translation named for a disjunction under a universal carries the
   universal's variables too, and is better unfolded than ranked) *)
let rank_feedback_set verts succ arity =
  let order =
    List.stable_sort verts ~compare:(fun a b -> compare (arity b) (arity a))
  in
  List.fold order ~init:(Set.Poly.of_list verts) ~f:(fun f v ->
      let f' = Set.remove f v in
      if
        rank_has_cycle verts (fun u ->
            List.filter (succ u) ~f:(fun w -> not (Set.mem f' w)))
      then f
      else f')

(* [rank_certificate_check ~num ~d preds goal cert]: an independent check of a
   ranked certificate (Definition of the ranked certificate above, conditions
   (C1) and (C2)), built from the certificate alone: [cert] gives, for each
   ranked predicate [P] (the set [F]), its region [R_P] as a formula over
   [P]'s parameters and, for each of the [d] components, its list of lower
   bounds as terms over the same parameters.  Nothing of the search is used:
   no template, no learned constraint, no least-rank instantiation and no
   quantifier elimination by renaming.  Each condition is stated as written,
   [forall x, n. W_P(x, n) => Unf_Dec(n)(P, x)] and [Unf_Mem(goal, ())], the
   unfolding's [forall z] kept as a quantifier, and its negation is asked of
   a solver context of its own (a fresh one), so that no state of the
   search's contexts enters the answer.  Guarantees: [`Valid] only when the
   solver answered unsat for the negated condition; [`Invalid] only when it
   answered sat; [`Unknown] otherwise, including a predicate outside [F] met
   twice on one unfolding path (then [F] does not meet every cycle, and the
   unfolding would not be finite) and a ranked predicate the system does not
   define.  Pre: [cert]'s formulas and terms mention only their predicate's
   parameters.  With [COAR_UCHC_RANK_CERT_DIR=dir] each question is also
   written to [dir/cert_<pid>_<k>_<condition>.smt2] with its answer, for a
   replay under another solver. *)
let rank_certificate_check ~num ~d preds goal cert =
  let name = Ident.name_of_pvar in
  let sort = rank_sort num in
  let zero = rank_const num 0 and one = rank_const num 1 in
  let find_cert q = List.Assoc.find cert q ~equal:Ident.pvar_equal in
  let exception Not_finite of string in
  (* [R_Q(t)] and the lower bounds of [Q] at [t] *)
  let at q ts =
    match (find_cert q, Map.Poly.find preds q) with
    | Some (reg, bnds), Some pr ->
        let sub = subst_params pr ts in
        (Formula.subst sub reg, List.map bnds ~f:(List.map ~f:(Term.subst sub)))
    | _ -> raise (Not_finite ("no certificate entry for " ^ name q))
  in
  let geq_all n ls = List.map ls ~f:(fun l -> Formula.geq n l) in
  (* [Unf_T(q, ts)], [path] the predicates being unfolded above *)
  let rec unf ~target ~path q ts =
    match Map.Poly.find preds q with
    | None -> raise (Not_finite ("undefined predicate " ^ name q))
    | Some pr ->
        let sub = subst_params pr ts in
        Formula.or_of
          (Array.to_list pr.clauses
          |> List.filter ~f:(fun cl -> List.is_empty cl.ex)
          |> List.map ~f:(fun cl ->
              (* the clause's [z] renamed apart, so that no variable of
                 [ts] is captured by its quantifier *)
              let univ', ren = freshen cl.univ in
              let s =
                Map.Poly.merge_skewed ren sub ~combine:(fun ~key:_ a _ -> a)
              in
              Formula.mk_forall_if_bounded univ'
                (Formula.and_of
                   (Formula.subst s cl.constr
                   :: List.map cl.prems ~f:(fun pm ->
                       Formula.mk_imply (Formula.subst s pm.guard)
                         (prem ~target ~path:(q :: path) pm.pvar
                            (List.map pm.args ~f:(Term.subst s))))))))
  and prem ~target ~path q ts =
    if Option.is_some (find_cert q) then target q ts
    else if List.mem path q ~equal:Ident.pvar_equal then
      raise (Not_finite ("a cycle outside the ranked set through " ^ name q))
    else unf ~target ~path q ts
  in
  let ask label phi =
    let check () =
      Query.check_raw ~fresh_solver:true ~guard:false ~timeout_ms:30_000
        ~fenv:(fenv ()) phi
    in
    let answer =
      match Sys.getenv "COAR_UCHC_RANK_CERT_DIR" with
      | None -> check ()
      | Some dir ->
          Z3Smt.Z3interface.with_query_dump
            (sprintf "%s/cert_%d_%s" dir
               (Pid.to_int (Core_unix.getpid ()))
               (String.map label ~f:(fun c ->
                    if Char.is_alphanum c then c else '_')))
            check
    in
    match answer with
    | `Unsat -> (label, `Valid)
    | `Sat _ -> (label, `Invalid)
    | `Unknown msg -> (label, `Unknown msg)
    | `Timeout -> (label, `Unknown "timeout")
  in
  let guarded label f =
    match f () with
    | phi -> ask label phi
    | exception Not_finite msg -> (label, `Unknown msg)
  in
  let c1 =
    List.map cert ~f:(fun (p, _) ->
        guarded (name p ^ " (C1)") (fun () ->
            let pr = Map.Poly.find_exn preds p in
            let xs = Term.of_sort_env pr.params in
            let ns =
              List.init d ~f:(fun _ -> Term.mk_var (Ident.mk_fresh_tvar ()) sort)
            in
            let reg, bnds = at p xs in
            let w =
              Formula.and_of
                (reg
                :: List.concat
                     (List.mapi ns ~f:(fun e n ->
                          Formula.geq n zero :: geq_all n (List.nth_exn bnds e))))
            in
            let dec q ts =
              let reg, bnds = at q ts in
              Formula.mk_and reg
                (Formula.or_of
                   (List.init d ~f:(fun k ->
                        let nk = rank_sub num (List.nth_exn ns k) one in
                        Formula.and_of
                          (List.concat
                             (List.init k ~f:(fun e ->
                                  geq_all (List.nth_exn ns e) (List.nth_exn bnds e)))
                          @ (Formula.geq nk zero :: geq_all nk (List.nth_exn bnds k))))))
            in
            (* the negation of (C1): a state and rank vector in [W_P] at which
               [P]'s unfolding fails *)
            Formula.mk_and w (Formula.mk_neg (unf ~target:dec ~path:[] p xs))))
  in
  let c2 =
    guarded "goal (C2)" (fun () ->
        Formula.mk_neg
          (unf ~target:(fun q ts -> fst (at q ts)) ~path:[] goal []))
  in
  c2 :: c1

(* [rank_refute ~print ~templates preds goal]: [true] when a ranked certificate (above)
   is found and checked for the system [preds] with goal [goal]; then the goal
   is in the least solution over the standard structure.  [false] when the
   system is outside what the certificate covers (a defined function, integer
   and real parameters mixed among the ranked predicates, no cycle), when no
   template yields a certificate within the rounds and the time, or when a
   question is undecided.  Reads [preds] only.  [templates] as
   [rank_templates_of] reads them.  [ladder]: the coefficient boxes
   [-b, b] searched in turn, each with its own round cap and the learned
   constraints carried over; empty means the one box [rank_coeff_bound]
   (the search without a ladder); a non-positive [b] declines.
   [check_certificate]: a certificate is also put to
   [rank_certificate_check], and one it finds invalid is not taken. *)
let rank_refute ~print ~templates ?(ladder = []) ?(check_certificate = false)
    preds goal =
  Common.PhaseTime.with_phase "uchc-rank-refute" @@ fun () ->
  Common.PhaseTime.event_here "uchc-reach-rank-refute";
  let name = Ident.name_of_pvar in
  let by_name =
    Map.Poly.of_alist_reduce ~f:(fun a _ -> a)
      (List.map (Map.Poly.data preds) ~f:(fun pr -> (name pr.name, pr)))
  in
  let succ v =
    match Map.Poly.find by_name v with
    | None -> []
    | Some pr ->
        Array.fold pr.clauses ~init:[] ~f:(fun acc cl ->
            if List.is_empty cl.ex then
              List.map cl.prems ~f:(fun pm -> name pm.pvar) @ acc
            else acc)
        |> List.dedup_and_sort ~compare:String.compare
  in
  let reachable =
    let rec go seen = function
      | [] -> seen
      | v :: rest when Set.mem seen v -> go seen rest
      | v :: rest -> go (Set.add seen v) (succ v @ rest)
    in
    go Set.Poly.empty [ name goal ]
  in
  let verts =
    Set.to_list reachable
    |> List.filter ~f:(fun v -> not (String.equal v (name goal)))
  in
  let arity v =
    match Map.Poly.find by_name v with
    | Some pr -> List.length pr.params
    | None -> 0
  in
  let skipped =
    List.sum
      (module Int)
      (name goal :: verts)
      ~f:(fun v ->
        match Map.Poly.find by_name v with
        | Some pr ->
            Array.count pr.clauses ~f:(fun cl -> not (List.is_empty cl.ex))
        | None -> 0)
  in
  let fset = rank_feedback_set verts succ arity in
  let fpreds =
    List.filter_map verts ~f:(fun v ->
        if Set.mem fset v then Map.Poly.find by_name v else None)
  in
  let numeric pr =
    List.filter pr.params ~f:(fun (_, s) ->
        Stdlib.( = ) s T_int.SInt || Stdlib.( = ) s T_real.SReal)
  in
  let sorts =
    List.concat_map fpreds ~f:(fun pr -> List.map (numeric pr) ~f:snd)
  in
  let num =
    if List.for_all sorts ~f:(Stdlib.( = ) T_int.SInt) then Some Rank_int
    else if List.for_all sorts ~f:(Stdlib.( = ) T_real.SReal) then
      Some Rank_real
    else None
  in
  let declined why =
    print @@ lazy ("[uchc] rank refutation declined: " ^ why);
    false
  in
  let ladder = if List.is_empty ladder then [ rank_coeff_bound ] else ladder in
  match rank_templates_of templates with
  | Error why -> declined why
  | Ok templates ->
  if List.exists ladder ~f:(fun b -> b <= 0) then
    declined "a coefficient box of the ladder is not positive"
  else if List.is_empty fpreds then declined "no recursive predicate"
  else if not (Set.is_empty (fvar_names_of_system preds)) then
    declined "the clauses apply a defined function"
  else
    match num with
    | None -> declined "integer and real parameters mixed"
    | Some num ->
        print
        @@ lazy
             (sprintf
                "[uchc] rank refutation: ranked %s; unfolded %s; %d clause(s) \
                 with witnesses left out"
                (String.concat ~sep:"," (List.map fpreds ~f:(fun pr -> name pr.name)))
                (String.concat ~sep:","
                   (List.filter verts ~f:(fun v -> not (Set.mem fset v))))
                skipped);
        (* the goal's clauses, grouped by the predicates reachable from their
           premises: (C2) is a disjunction over the goal's clauses, and the
           conditions of a predicate mention only predicates reachable from
           it, so a certificate exists for the whole system iff one exists
           for some group with only the predicates its clauses reach ranked
           (the feedback set intersected with them, which still meets every
           cycle among them).  A group is searched on its own: its
           predicates' coefficients alone are unknown, and a counterexample
           of a predicate another group needs no longer steers the search.
           A goal clause with witnesses is left out, as in (C2). *)
        let groups =
          match Map.Poly.find preds goal with
          | None -> []
          | Some gp ->
              Array.to_list gp.clauses
              |> List.filter ~f:(fun cl -> List.is_empty cl.ex)
              |> List.map ~f:(fun cl ->
                  let rec go seen = function
                    | [] -> seen
                    | v :: rest when Set.mem seen v -> go seen rest
                    | v :: rest -> go (Set.add seen v) (succ v @ rest)
                  in
                  let reach =
                    go Set.Poly.empty
                      (List.map cl.prems ~f:(fun pm -> name pm.pvar))
                  in
                  ( List.filter verts ~f:(Set.mem reach),
                    cl ))
              |> List.fold ~init:[] ~f:(fun acc (key, cl) ->
                  match
                    List.Assoc.find acc key ~equal:(List.equal String.equal)
                  with
                  | Some _ ->
                      List.map acc ~f:(fun (k, cls) ->
                          if List.equal String.equal k key then (k, cl :: cls)
                          else (k, cls))
                  | None -> (key, [ cl ]) :: acc)
              |> List.rev_map ~f:(fun (key, cls) ->
                  let fpreds_g =
                    List.filter fpreds ~f:(fun pr ->
                        List.mem key (name pr.name) ~equal:String.equal)
                  in
                  ( fpreds_g,
                    Map.Poly.set preds ~key:goal
                      ~data:{ gp with clauses = Array.of_list (List.rev cls) },
                    List.length cls ))
        in
        if List.length groups > 1 then
          List.iteri groups ~f:(fun i (fpreds_g, _, ncls) ->
              print
              @@ lazy
                   (sprintf
                      "[uchc] rank refutation: goal group %d: %d clause(s), \
                       ranked %s"
                      i ncls
                      (String.concat ~sep:","
                         (List.map fpreds_g ~f:(fun pr -> name pr.name)))));
        let sort = rank_sort num in
        (* the search's questions are asked in a solver session of the
           attempt's own, so that a failed attempt leaves the shared context,
           from which the refinement's later questions get their models, as it
           was: asked in the shared context, a termination input the
           refinement answers 3/3 in 5-21 s was answered 0/3 or 1/3 after a
           failed attempt.  (The isolated pool keyed by a solver id is no
           substitute: its models did not name the unknowns, and the search
           made no progress.) *)
        let session =
          lazy
            (let s = Query.Session.create () in
             if Query.Session.set s ~fenv:(fenv ()) [ Formula.mk_true () ] then
               Some s
             else None)
        in
        let deadline =
          Time_float.add (Time_float.now ())
            (Time_float.Span.of_sec rank_attempt_seconds)
        in
        (* [left_ms ()]: the attempt's time left, in ms, for one question.
           Every question of the attempt is bounded by the attempt's own end,
           not only by the run's budget: the end is otherwise checked only
           between rounds, and one candidate or counterexample question asked
           with the run's budget held a 60 s attempt for 294 s (289 s in the
           solver) and the run lost the answer the refinement would have
           given after it.  A question cut at the end is undecided, which ends
           the template as the end of the time does between rounds; an
           attempt that finishes within its time asks and decides the same
           questions as without the bound. *)
        let left_ms () =
          let s =
            Time_float.Span.to_sec
              (Time_float.diff deadline (Time_float.now ()))
          in
          if Float.( <= ) s 0. then
            raise (Undecided "rank refutation: the attempt's time")
          else Int.max 1 (Float.iround_up_exn (s *. 1000.))
        in
        let rsat ~kind ~print phi =
          Common.PhaseTime.with_phase ("uchc-rank-" ^ kind) @@ fun () ->
          match Lazy.force session with
          | None -> sat ~timeout_ms:(left_ms ()) ~print phi
          | Some s -> (
              let timeout =
                let left = left_ms () in
                match Z3Smt.Z3interface.armed_budget_ms () with
                | Some b -> Some (Int.min b left)
                | None -> Some left
              in
              match
                Query.Session.check ~read_model:true s ~timeout
                  ~fenv:(fenv ()) phi
              with
              | `Unsat -> None
              | `Sat model ->
                  Some
                    (Query.subst_of_model
                       (Set.to_list (Formula.sort_env_of phi))
                       model)
              | `Unknown ->
                  print
                  @@ lazy
                       (sprintf
                          "[uchc] rank refutation: %s question undecided \
                           (%s atoms)"
                          kind
                          (if atoms_exceed 1000 phi then "over 1000"
                           else "at most 1000"));
                  raise (Undecided "rank refutation session"))
        in
        let expired () = Time_float.( > ) (Time_float.now ()) deadline in
        (* each try (a template on a goal group) gets an equal share of the
           time left, so that one whose search is slow (a maximum of bounds
           makes every candidate question disjunctive) does not use up the
           attempt before a later template, which may need only a few rounds,
           is tried *)
        let slice_end = (* global-ok: local to one call *) ref deadline in
        let slice_expired () =
          Time_float.( > ) (Time_float.now ()) !slice_end
        in
        let try_template (fpreds, preds, _) (d, m, r, e) =
          let unknowns = (* global-ok: local to one call *) ref [] in
          (* each unknown's place in the template, for a seed read from
             [COAR_UCHC_RANK_SEED] (below): [<predicate>/<vector>/<coeff>],
             vector [r<i>] (region inequality), [e<i>] (region equation) or
             [b<k>.<i>] (the [i]-th lower bound of rank component [k]),
             coefficient [c] (the constant) or [p<j>] (the [j]-th numeric
             parameter); recording it draws no name and asks nothing *)
          let labels = (* global-ok: local to one call *) ref [] in
          let fresh lbl =
            let v = Ident.mk_fresh_tvar () in
            unknowns := v :: !unknowns;
            labels := (lbl, v) :: !labels;
            Term.mk_var v sort
          in
          (* per ranked predicate: coefficient vectors (constant first, then
             one per numeric parameter, by position among the parameters) *)
          let affine_tmpl pr vec =
            let numeric = numeric pr in
            let lbl c = sprintf "%s/%s/%s" (name pr.name) vec c in
            ( fresh (lbl "c"),
              List.mapi numeric ~f:(fun j (x, _) ->
                  (x, fresh (lbl (sprintf "p%d" j)))) )
          in
          let tmpls =
            Map.Poly.of_alist_exn
              (List.map fpreds ~f:(fun pr ->
                   ( name pr.name,
                     ( pr,
                       ( List.init r ~f:(fun i ->
                             affine_tmpl pr (sprintf "r%d" i)),
                         List.init e ~f:(fun i ->
                             affine_tmpl pr (sprintf "e%d" i)) ),
                       List.init d ~f:(fun k ->
                           List.init m ~f:(fun i ->
                               affine_tmpl pr (sprintf "b%d.%d" k i))) ) )))
          in
          let apply pr (c0, cs) ts =
            let sub = subst_params pr ts in
            List.fold cs ~init:c0 ~f:(fun acc (x, c) ->
                rank_add num acc
                  (rank_mul num c (Map.Poly.find_exn sub x)))
          in
          let zero = rank_const num 0 and one = rank_const num 1 in
          let region q ts =
            let pr, (reg, eqs), _ = Map.Poly.find_exn tmpls (name q) in
            Formula.and_of
              (List.map reg ~f:(fun a -> Formula.geq (apply pr a ts) zero)
              @ List.map eqs ~f:(fun a -> Formula.eq (apply pr a ts) zero))
          in
          let above q ts e n =
            let pr, _, bnds = Map.Poly.find_exn tmpls (name q) in
            Formula.and_of
              (List.map (List.nth_exn bnds e) ~f:(fun a ->
                   Formula.geq n (apply pr a ts)))
          in
          let bounds_at q ts e =
            let pr, _, bnds = Map.Poly.find_exn tmpls (name q) in
            List.map (List.nth_exn bnds e) ~f:(fun a -> apply pr a ts)
          in
          let nvars = List.init d ~f:(fun _ -> Ident.mk_fresh_tvar ()) in
          let ns = List.map nvars ~f:(fun v -> Term.mk_var v sort) in
          let pre q ts =
            Formula.and_of
              (region q ts
              :: List.concat_mapi ns ~f:(fun e n ->
                  [ Formula.geq n zero; above q ts e n ]))
          in
          let dec q ts =
            Formula.mk_and (region q ts)
              (Formula.or_of
                 (List.init d ~f:(fun k ->
                      let nk = rank_sub num (List.nth_exn ns k) one in
                      Formula.and_of
                        (List.init k ~f:(fun e -> above q ts e (List.nth_exn ns e))
                        @ [ Formula.geq nk zero; above q ts k nk ]))))
          in
          let rec neg_unf ~target q ts =
            let pr = Map.Poly.find_exn preds q in
            let xsub = subst_params pr ts in
            Formula.and_of
            @@ Array.to_list
            @@ Array.filter_map pr.clauses ~f:(fun cl ->
                if not (List.is_empty cl.ex) then None
                else
                  let _, ren = freshen cl.univ in
                  let sub =
                    Map.Poly.merge_skewed ren xsub ~combine:(fun ~key:_ a _ -> a)
                  in
                  Some
                    (Formula.or_of
                       (Formula.mk_neg (Formula.subst sub cl.constr)
                       :: List.map cl.prems ~f:(fun pm ->
                           Formula.mk_and
                             (Formula.subst sub pm.guard)
                             (neg_target ~target pm.pvar
                                (List.map pm.args ~f:(Term.subst sub)))))))
          and neg_target ~target q ts =
            if Set.mem fset (name q) then Formula.mk_neg (target q ts)
            else neg_unf ~target q ts
          in
          let negs =
            (None, neg_unf ~target:region goal [])
            :: List.map fpreds ~f:(fun pr ->
                let xs = Term.of_sort_env pr.params in
                ( Some pr,
                  Formula.mk_and (pre pr.name xs) (neg_unf ~target:dec pr.name xs)
                ))
          in
          let unknown_set = Set.Poly.of_list !unknowns in
          if List.exists negs ~f:(fun (_, phi) -> atoms_exceed rank_max_atoms phi)
          then (
            print @@ lazy "[uchc] rank refutation: the conditions are too large";
            None)
          else
            (* the coefficient box of each rung of [ladder], in order *)
            let rungs =
              List.map ladder ~f:(fun b ->
                  let k = rank_const num b in
                  ( b,
                    Formula.and_of
                      (List.concat_map !unknowns ~f:(fun u ->
                           let u = Term.mk_var u sort in
                           [ Formula.geq u (rank_sub num zero k); Formula.geq k u ]))
                  ))
            in
            let complete phi model =
              List.fold
                (Set.to_list (Formula.sort_env_of phi))
                ~init:model
                ~f:(fun m (x, s) ->
                  if Set.mem unknown_set x || Map.Poly.mem m x then m
                  else Map.Poly.set m ~key:x ~data:(Term.mk_dummy s))
            in
            let trace_prev = (* global-ok: local to one try *) ref None in
            let trace_tmpl = sprintf "(%d,%d,%d,%d)" d m r e in
            (* the layout of a candidate, for the trace: per ranked predicate,
               its numeric parameters, which order every coefficient vector
               (the constant first); vectors per predicate: [r] region
               inequalities, [e] region equations, then [d] times [m] bounds *)
            if Option.is_some (Sys.getenv "COAR_UCHC_RANK_TRACE") then
              eprintf "[rank-trace] (%d,%d,%d,%d) layout %s\n%!" d m r e
                (String.concat ~sep:"; "
                   (List.map fpreds ~f:(fun pr ->
                        sprintf "%s(%s)" (name pr.name)
                          (String.concat ~sep:","
                             (List.map (numeric pr) ~f:(fun (x, _) ->
                                  Ident.name_of_tvar x))))));
            (* a diagnostic seed, off unless [COAR_UCHC_RANK_SEED] names a
               file of lines [<template> <label> <integer>] (template as
               [(d,m,r,e)], label as in [fresh]; [#] starts a comment): when
               some line names this template and every label it names is one
               of this try's unknowns, round 0 takes that candidate (unnamed
               unknowns 0) instead of asking for one, and the round's
               counterexample, if any, is printed with its point.  It answers
               whether a certificate written by hand fits the conditions as
               this code states them (no counterexample: the template is
               certified after the same re-check as any candidate), apart
               from how the search would reach it.  Without the variable no
               line is read and every question is as before. *)
            let seed =
              match Sys.getenv "COAR_UCHC_RANK_SEED" with
              | None -> None
              | Some file -> (
                  let lines =
                    try In_channel.read_lines file
                    with exn_ when not (Common.Timer.is_async exn_) -> []
                  in
                  let entries =
                    List.filter_map lines ~f:(fun l ->
                        let l =
                          match String.index l '#' with
                          | Some i -> String.prefix l i
                          | None -> l
                        in
                        match
                          String.split l ~on:' '
                          |> List.filter ~f:(Fn.non String.is_empty)
                        with
                        | [ t; lbl; v ] when String.equal t trace_tmpl ->
                            Option.map (Int.of_string_opt v) ~f:(fun v ->
                                (lbl, v))
                        | _ -> None)
                  in
                  if List.is_empty entries then None
                  else if
                    List.for_all entries ~f:(fun (lbl, _) ->
                        List.Assoc.mem !labels lbl ~equal:String.equal)
                  then (
                    eprintf "[rank-seed] %s seeded: %d of %d coefficients\n%!"
                      trace_tmpl (List.length entries) (List.length !labels);
                    Some
                      (Map.Poly.of_alist_exn
                         (List.map !labels ~f:(fun (lbl, v) ->
                              ( v,
                                rank_const num
                                  (Option.value ~default:0
                                     (List.Assoc.find entries lbl
                                        ~equal:String.equal)) )))))
                  else (
                    eprintf
                      "[rank-seed] %s not seeded: a label is not of this try \
                       (first: %s)\n%!"
                      trace_tmpl
                      (fst
                         (List.find_exn entries ~f:(fun (lbl, _) ->
                              not (List.Assoc.mem !labels lbl ~equal:String.equal))));
                    None))
            in
            (* [loop rungs rr round learned]: [rungs] the boxes still to try,
               the first the current one; [rr] the rounds in the current box
               (capped at [rank_max_rounds] per box), [round] the rounds of
               the try; [learned] is kept from one box to the next, since each
               of its constraints holds of every certificate whatever its
               box.  A box whose question has no candidate, or whose rounds
               are spent, passes to the next; the last box's end is the try's.
               With one box (the default) this is the single search *)
            let rec loop rungs rr round learned =
              let b, bounds = List.hd_exn rungs in
              let next why =
                match List.tl_exn rungs with
                | [] -> Error why
                | rest ->
                    let b' = fst (List.hd_exn rest) in
                    print
                    @@ lazy
                         (sprintf
                            "[uchc] rank refutation: template (d=%d, m=%d, \
                             r=%d, e=%d): box [-%d, %d] ended (%s); next box \
                             [-%d, %d]"
                            d m r e b b why b' b');
                    loop rest 0 round learned
              in
              if rr >= rank_max_rounds then next (sprintf "%d rounds" round)
              else if slice_expired () then
                Error (sprintf "time, after %d rounds" round)
              else
                match
                  match seed with
                  | Some a when round = 0 -> Some a
                  | _ ->
                  rsat ~kind:"candidate" ~print
                    (Formula.and_of (bounds :: learned))
                with
                | None -> next (sprintf "no candidate after %d rounds" round)
                | Some m -> (
                    let a0 = Map.Poly.filter_keys m ~f:(Set.mem unknown_set) in
                    (* with COAR_UCHC_RANK_TRACE, one stderr line per candidate:
                       the template, the round, how many coefficients differ
                       from the previous round's candidate and the candidate
                       itself, in the unknowns' order; observation only (no
                       solver call, no fresh name) *)
                    if Option.is_some (Sys.getenv "COAR_UCHC_RANK_TRACE") then (
                      let vals =
                        List.rev_map !unknowns ~f:(fun u ->
                            match Map.Poly.find a0 u with
                            | Some t -> Term.str_of t
                            | None -> "_")
                      in
                      let changed =
                        match !trace_prev with
                        | None -> -1
                        | Some p ->
                            List.count (List.zip_exn p vals) ~f:(fun (a, b) ->
                                not (String.equal a b))
                      in
                      trace_prev := Some vals;
                      eprintf "[rank-trace] %s round=%d changed=%d/%d %s\n%!"
                        trace_tmpl round changed (List.length vals)
                        (String.concat ~sep:" " vals));
                    (* the seeded round: every condition asked, and each
                       failing one printed with its point (the ranked
                       predicate's parameters by position, the rank vector) *)
                    if round = 0 && Option.is_some seed then
                      List.iter negs ~f:(fun (owner, neg) ->
                          let who =
                            match owner with
                            | None -> "goal (C2)"
                            | Some pr -> name pr.name ^ " (C1)"
                          in
                          match
                            rsat ~kind:"cex" ~print
                              (Evaluator.simplify (Formula.subst a0 neg))
                          with
                          | None -> eprintf "[rank-seed] %s holds\n%!" who
                          | Some cm ->
                              let point =
                                match owner with
                                | Some pr ->
                                    List.mapi (numeric pr) ~f:(fun j (x, _) ->
                                        sprintf "p%d=%s" j
                                          (match Map.Poly.find cm x with
                                          | Some t -> Term.str_of t
                                          | None -> "_"))
                                    @ List.mapi nvars ~f:(fun k v ->
                                        sprintf "n%d=%s" k
                                          (match Map.Poly.find cm v with
                                          | Some t -> Term.str_of t
                                          | None -> "_"))
                                | None ->
                                    List.filter_map (Map.Poly.to_alist cm)
                                      ~f:(fun (x, t) ->
                                        if Set.mem unknown_set x then None
                                        else
                                          Some
                                            (sprintf "%s=%s"
                                               (Ident.name_of_tvar x)
                                               (Term.str_of t)))
                              in
                              let s = String.concat ~sep:" " point in
                              eprintf "[rank-seed] %s FAILS at %s\n%!" who
                                (if String.length s > 3000 then
                                   String.prefix s 3000 ^ " ..."
                                 else s));
                    let cex =
                      List.find_map negs ~f:(fun (owner, neg) ->
                          let inst = Evaluator.simplify (Formula.subst a0 neg) in
                          Option.map (rsat ~kind:"cex" ~print inst)
                            ~f:(fun cm ->
                              let cm =
                                Map.Poly.filter_keys cm ~f:(fun x ->
                                    not (Set.mem unknown_set x))
                              in
                              (owner, neg, complete neg cm)))
                    in
                    if Option.is_some (Sys.getenv "COAR_UCHC_RANK_TRACE") then
                      eprintf "[rank-trace] round=%d cex=%s\n%!" round
                        (match cex with
                        | None -> "none"
                        | Some (None, _, _) -> "goal"
                        | Some (Some pr, _, _) -> name pr.name);
                    match cex with
                    | None -> Ok (a0, round)
                    | Some (owner, neg, cm) ->
                        (* the condition must hold at every rank vector the
                           state's bounds allow, so in particular at the least
                           one, where every decrease is hardest: the
                           counterexample's rank vector is replaced by fresh
                           variables pinned to [max(0, max_i l_{e,i}(x0))],
                           linear in the coefficients once [x0] is
                           substituted; a counterexample at a large rank then
                           still excludes every candidate that fails at the
                           least one *)
                        let tight =
                          match owner with
                          | None -> []
                          | Some pr ->
                              let x0 =
                                List.map pr.params ~f:(fun (x, s) ->
                                    match Map.Poly.find cm x with
                                    | Some t -> t
                                    | None -> Term.mk_dummy s)
                              in
                              List.mapi nvars ~f:(fun e v ->
                                  let n' = Ident.mk_fresh_tvar () in
                                  let t' = Term.mk_var n' sort in
                                  let ls = bounds_at pr.name x0 e in
                                  ( (v, t'),
                                    Formula.and_of
                                      (Formula.geq t' zero
                                      :: Formula.or_of
                                           (Formula.eq t' zero
                                           :: List.map ls ~f:(Formula.eq t'))
                                      :: List.map ls ~f:(Formula.geq t')) ))
                        in
                        let cm =
                          List.fold tight ~init:cm ~f:(fun m ((v, t'), _) ->
                              Map.Poly.set m ~key:v ~data:t')
                        in
                        loop rungs (rr + 1) (round + 1)
                          (Evaluator.simplify
                             (Formula.and_of
                                (Formula.mk_neg (Formula.subst cm neg)
                                :: List.map tight ~f:snd))
                          :: learned))
            in
            match loop rungs 0 0 [] with
            | Error why ->
                print
                @@ lazy
                     (sprintf "[uchc] rank refutation: template (d=%d, m=%d, \
                               r=%d, e=%d): %s" d m r e why);
                None
            | Ok (a0, rounds) ->
                (* the answer rests on this check alone: every negated
                   condition, instantiated, asked again in a context of its
                   own *)
                (* with [check_certificate], the certificate read off the
                   candidate (each region and lower bound with the
                   coefficients substituted) is checked again by
                   [rank_certificate_check], which builds the conditions from
                   it alone; a condition it finds invalid refuses the
                   certificate, one it cannot decide is reported unchecked
                   and refuses nothing *)
                let independent () =
                  if not check_certificate then true
                  else
                    let cert =
                      List.map fpreds ~f:(fun pr ->
                          let xs = Term.of_sort_env pr.params in
                          ( pr.name,
                            ( Evaluator.simplify
                                (Formula.subst a0 (region pr.name xs)),
                              List.init d ~f:(fun e ->
                                  List.map (bounds_at pr.name xs e) ~f:(fun t ->
                                      Evaluator.simplify_term (Term.subst a0 t)))
                            ) ))
                    in
                    let results =
                      Common.PhaseTime.with_phase "uchc-rank-cert-check"
                        (fun () -> rank_certificate_check ~num ~d preds goal cert)
                    in
                    List.iter results ~f:(fun (who, res) ->
                        eprintf "[rank-cert-check] %s %s: %s\n%!" trace_tmpl who
                          (match res with
                          | `Valid -> "valid"
                          | `Invalid -> "INVALID"
                          | `Unknown msg -> "unchecked (" ^ msg ^ ")"));
                    let count p = List.count results ~f:(fun (_, r) -> p r) in
                    let nvalid =
                      count (function `Valid -> true | _ -> false)
                    and ninvalid =
                      count (function `Invalid -> true | _ -> false)
                    in
                    eprintf
                      "[rank-cert-check] %s %s: %d valid, %d invalid, %d \
                       unchecked of %d conditions\n%!"
                      trace_tmpl
                      (if ninvalid > 0 then "FAILED"
                       else if nvalid = List.length results then "PASS"
                       else "UNCHECKED")
                      nvalid ninvalid
                      (List.length results - nvalid - ninvalid)
                      (List.length results);
                    ninvalid = 0
                in
                if
                  List.for_all negs ~f:(fun (_, neg) ->
                      Option.is_none
                        (Common.PhaseTime.with_phase "uchc-rank-recheck"
                           (fun () ->
                             sat ~isolated:true ~timeout_ms:(left_ms ())
                               ~print
                               (Evaluator.simplify (Formula.subst a0 neg)))))
                  && independent ()
                then (
                  print
                  @@ lazy
                       (sprintf
                          "[uchc] rank refutation: certificate (d=%d, m=%d, \
                           r=%d, e=%d) after %d round(s):"
                          d m r e rounds);
                  List.iter fpreds ~f:(fun pr ->
                      let xs = Term.of_sort_env pr.params in
                      let show phi = Formula.str_of (Evaluator.simplify (Formula.subst a0 phi)) in
                      print
                      @@ lazy
                           (sprintf "  %s(%s): region %s; rank lower bounds %s"
                              (name pr.name)
                              (str_of_sort_env_list Term.str_of_sort pr.params)
                              (show (region pr.name xs))
                              (String.concat ~sep:" | "
                                 (List.init d ~f:(fun e ->
                                      show (above pr.name xs e (List.nth_exn ns e)))))));
                  Some ())
                else (
                  print
                  @@ lazy
                       "[uchc] rank refutation: the certificate failed its \
                        re-check";
                  None)
        in
        (* one try per template and goal group, templates first; each gets
           an equal share of the time left *)
        let tries =
          List.concat_map templates ~f:(fun tmpl ->
              List.map groups ~f:(fun g -> (g, tmpl)))
        in
        let found =
          List.existsi tries ~f:(fun i (g, tmpl) ->
              (not (expired ()))
              &&
              let left = List.length tries - i in
              let span = Time_float.diff deadline (Time_float.now ()) in
              slice_end :=
                Time_float.add (Time_float.now ())
                  (Time_float.Span.scale span (1. /. Float.of_int left));
              match try_template g tmpl with
              | Some () -> true
              | None -> false
              | exception Undecided msg ->
                  print @@ lazy ("[uchc] rank refutation: undecided: " ^ msg);
                  false)
        in
        if found then Common.PhaseTime.event_here "uchc-fire-rank-refute"
        else print @@ lazy "[uchc] rank refutation: no certificate found";
        found

exception Refuted

(* [drop_self_instances ~print preds]: [preds] with every clause of a
   predicate [P] that has a premise [g => P(t)] over [P] itself given the
   constraint conjunct [~(g /\ t = x)] ([x] the parameters, under the
   clause's universal like the rest of its constraint), when that instance
   is possible at all ([tau /\ g /\ t = x] satisfiable; otherwise the
   conjunct is implied and nothing is added).  Every level [P^j] is
   unchanged: an instance of a clause whose premise is the head state itself
   derives [x] at level [j] only when [x] is in [P^(j-1)], which is below
   [P^j] by another clause (induction on [j]); so only instances that never
   add a state are removed, and the least solution, every level and every
   answer of the procedure's theorems are those of the input.  Why: such an
   instance is a self-loop at the state (a clause [P(x, v) <= P(0, v)], which
   forgets an argument, at [x = 0]), and the refinement asked it as a premise
   at every level below, one level at a time down the same state, and blocked
   the state by a cube at each level on the way back; on a two-counter game a
   quarter of the refinement's calls were such steps.  An undecided check
   leaves the clause as it is.  A predicate with a real parameter is left as
   it is: there the conjunct is a disequality of real vectors, which enters
   every level as a disjunction, and the closure test's alternating query
   over the reals then took 282 of 300 s where it had taken 26 s without it
   (a real-valued game that the procedure answered in 37-51 s answered once
   in three runs). *)
let drop_self_instances ~print preds =
  Map.Poly.map preds ~f:(fun pr ->
      if List.exists pr.params ~f:(fun (_, s) -> Term.is_real_sort s) then pr
      else
      let x = Term.of_sort_env pr.params in
      let clauses =
        Array.map pr.clauses ~f:(fun cl ->
            let extra =
              List.filter_map cl.prems ~f:(fun p ->
                  if not (Ident.pvar_equal p.pvar pr.name) then None
                  else
                    let inst =
                      Formula.and_of
                        (p.guard :: List.map2_exn p.args x ~f:Formula.eq)
                    in
                    match sat ~print (Formula.mk_and cl.constr inst) with
                    | None -> None
                    | Some _ -> Some (Formula.mk_neg inst)
                    | exception Undecided _ -> None)
            in
            if List.is_empty extra then cl
            else (
              print
              @@ lazy
                   (sprintf "[uchc] a self instance of a clause of %s dropped: %s"
                      (Ident.name_of_pvar pr.name)
                      (Formula.str_of (Formula.and_of extra)));
              {
                cl with
                constr =
                  Evaluator.simplify (Formula.and_of (cl.constr :: extra));
              }))
      in
      { pr with clauses })

(* [drop_empty_premises ~print preds]: [preds] with every clause that has an
   unguarded premise (guard [true]) over a predicate empty in the least
   solution replaced by the clause [false] (no premise).  The empty
   predicates are those outside the least set [N] of predicates with a
   clause whose unguarded premises are all over [N] (a guarded premise may
   hold vacuously, so it is not asked): a predicate outside [N] has, in
   every clause, an unguarded premise over a predicate outside [N], so by
   induction on the stage every stage of it is empty (the premise's state
   must belong to an empty stage below, for every value of the clause's
   universal variables, whose sorts are non-empty), and the body of each
   replaced clause is false at every stage.  So every level of every
   predicate and the least solution are unchanged, and a solution of the
   result is one of the input.  Why: a reachability game printed with an
   unreachable sink ([P(x) <= P(0)], a predicate with no other clause) keeps
   every clause through the sink, and while the sink is blocked only level by
   level, the inductive-region search found such a clause's part non-empty
   at each region and had no point to offer for it, so every search ended
   there. *)
let drop_empty_premises ~print preds =
  Common.PhaseTime.event_here "uchc-reach-empty-premise-drop";
  let unguarded p = Formula.is_true (Evaluator.simplify p.guard) in
  let rec grow nonempty =
    let next =
      Map.Poly.fold preds ~init:nonempty ~f:(fun ~key ~data acc ->
          if Set.mem acc key then acc
          else if
            Array.exists data.clauses ~f:(fun cl ->
                List.for_all cl.prems ~f:(fun p ->
                    (not (unguarded p))
                    || Set.mem nonempty p.pvar
                    || not (Map.Poly.mem preds p.pvar)))
          then Set.add acc key
          else acc)
    in
    if Set.length next = Set.length nonempty then nonempty else grow next
  in
  let nonempty = grow Set.Poly.empty in
  let empty_pred q = Map.Poly.mem preds q && not (Set.mem nonempty q) in
  Map.Poly.map preds ~f:(fun pr ->
      let clauses =
        Array.map pr.clauses ~f:(fun cl ->
            match
              List.find cl.prems ~f:(fun p -> unguarded p && empty_pred p.pvar)
            with
            | None -> cl
            | Some p ->
                Common.PhaseTime.event_here "uchc-fire-empty-premise-drop";
                print
                @@ lazy
                     (sprintf
                        "[uchc] a clause of %s dropped: its premise over %s, \
                         which no clause makes non-empty"
                        (Ident.name_of_pvar pr.name)
                        (Ident.name_of_pvar p.pvar));
                { cl with constr = Formula.mk_false (); prems = [] })
      in
      { pr with clauses })

(* [solve ~config ~print phis envs]: [Valid] when the assertions [phis] (read
   with environments [envs]) are satisfiable, [Invalid] when they are not,
   [Unknown] when a query the answer would rest on is undecided.  Does not
   return otherwise; the caller's timer bounds it.  Every query is asked under
   the function environment [fenv ()] in force when it is called. *)
let solve_system_in ~config ~print preds goal =
  let preds =
    if config.Config.uchc_drop_empty_premises then
      drop_empty_premises ~print preds
    else preds
  in
  let preds =
    if config.Config.uchc_drop_self_instances then
      drop_self_instances ~print preds
    else preds
  in
  let st =
    {
      preds;
      goal;
      over = Hashtbl.Poly.create ();
      under = Hashtbl.Poly.create ();
      level_free = Hashtbl.Poly.create ();
      next_id = 0;
      outside = Hashtbl.Poly.create ();
      push_failed = Hashtbl.Poly.create ();
      prop_sessions = Query.Kept.create ();
      monotone =
        (if
           extension_on config.Config.uchc_monotone_frames
             "COAR_UCHC_NO_MONOTONE"
         then monotone_preds ~reals:config.Config.uchc_lose_generalise preds
         else Hashtbl.create (module String));
      cube_session = lazy (Query.Session.create ~memo:true ());
      directions = Hashtbl.Poly.create ();
      closure_memo = Hashtbl.Poly.create ();
      closure_shared_memo = Hashtbl.Poly.create ();
      in_ctg = false;
      dig_since = Hashtbl.Poly.create ();
      alt_backoff = Hashtbl.Poly.create ();
      alt_asked = Hashtbl.Poly.create ();
      alt_region_asked = Hashtbl.Poly.create ();
      alt_lemmas = Hashtbl.Poly.create ();
      hide_alt = false;
      blamed = Hashtbl.Poly.create ();
      lf_regions = 0;
      alt_time = 0.;
      alt_nest = 0;
      alt_open = 0.;
      alt_clock0 = Stdlib.Sys.time ();
      blame_prefs = Hashtbl.Poly.create ();
      failed_searches = Hashtbl.Poly.create ();
      failed_consts = Hashtbl.Poly.create ();
      won_states = Hashtbl.Poly.create ();
      won_seen = Hashtbl.Poly.create ();
      win_memo = Hashtbl.Poly.create ();
      family_model_selections =
        max 0 config.Config.uchc_family_model_selections;
      family_model_misses = Hashtbl.Poly.create ();
    }
  in
  add_seed_lemmas ~print st;
  (* the conjuncts of a clause's constraint that mention no universal
     variable hold of every witness that establishes the body ([forall z.
     tau] implies each of them), so they start every level's
     over-approximation; a witness the constraint pins is then selected as a
     term rather than found by blocking *)
  Map.Poly.iteri preds ~f:(fun ~key:p ~data:pr ->
      Array.iteri pr.clauses ~f:(fun ci cl ->
          let zfree =
            Set.to_list (Formula.conjuncts_of cl.constr)
            |> List.filter ~f:(fun c ->
                List.for_all cl.univ ~f:(fun (z, _) ->
                    not (Set.mem (Formula.tvs_of c) z)))
          in
          if not (List.is_empty zfree) then
            block st p 0 ci [] (Formula.and_of zfree) Level_free));
  Hashtbl.clear st.over;
  let others =
    List.filter (Map.Poly.keys preds) ~f:(fun p ->
        not (Ident.pvar_equal p goal))
  in
  (* [closed j k], after round [k] refuted the goal: [Q_j(p) => Over(p, j-1)]
     for every predicate.  Then [Q_j] is a solution: local consistency gives
     [T(Over(_, i-1)) => Over(_, i)], so [T(Q_j) => Q_j] by the inclusion and
     monotonicity; and a goal body over [Q_j] lies in [Over(goal, k)], which
     the round emptied, since [Q_j => Over(_, k-1)]. *)
  (* cheapest first: every level by the frames alone, then by the
     alternating query; the query took more than half of the time of a small
     solve when it was asked level by level beside the syntactic test *)
  let closed ~semantic k j =
    List.for_all others ~f:(fun p -> included ~semantic ~config ~print st p j k)
  in
  (* [level_free_closed k] ([uchc_level_free_closure]), after round [k]
     refuted nothing: the frontier lemmas are pushed jointly to every level
     ([joint_push]), and then whether every clause of the goal has an empty
     part by the level-free lemmas alone.  If so, write [I] for the
     level-free frames ([free_parts]).  Every level-free lemma [~G] of a
     clause [(p, c)] excludes only pairs that cannot be in the clause's body
     over [I /\ mu]: a constraint block because [G] makes the constraint
     false; a family lemma because its region was found disjoint from the
     level-free frames of its time, which hold every later one, so from [I];
     a lemma from an inductive obligation ([block_everywhere]) because its
     region is disjoint from the least solution itself.  By induction over
     the least solution's approximants, [mu => I]; and the goal's body over
     [I] lies in its empty level-free part, so the goal is not in [mu]: the
     system is satisfiable, with [I] a solution.  Not asked when claims
     handed to the solver ([COAR_UCHC_SEED_LEMMAS]) sit among the level-free
     lemmas, since nothing checked them, unless [COAR_UCHC_SEED_LFC] is also
     set (an experiment switch: whether the test closes once given a claim,
     whose answer then means nothing unless the claim holds). *)
  let lf_closed = ref false in
  (* [uchc_level_free_closure_isolated]: the replay scope of the test's fresh
     names, drawn once per solve (one step of the global counter, before any
     question), so that the tests themselves move no counter *)
  let isolated =
    if
      config.Config.uchc_level_free_closure
      && config.Config.uchc_level_free_closure_isolated
    then Some (Ident.fresh_replay_scope ())
    else None
  in
  let level_free_closed k =
    config.Config.uchc_level_free_closure
    && (Option.is_none (Sys.getenv "COAR_UCHC_SEED_LEMMAS")
       || Option.is_some (Sys.getenv "COAR_UCHC_SEED_LFC"))
    && begin
         (* [uchc_level_free_closure_test_only]: the joint push's survivors
            [held] are conjoined in the test and added only when it answers *)
         let test_only = config.Config.uchc_level_free_closure_test_only in
         let held =
           if not config.Config.uchc_lose_generalise then
             joint_push ?isolated ~commit:(not test_only) ~print st (k - 1)
           else []
         in
         let held = if test_only then held else [] in
         let test () =
           List.for_all (free_parts st held goal) ~f:(fun (_, _, phi) ->
               match sat ~isolated:(Option.is_some isolated) ~print phi with
               | None -> true
               | Some _ -> false
               | exception Undecided _ -> false)
         in
         let empty =
           match isolated with
           | None -> test ()
           | Some scope -> Ident.with_replayed_fresh_names ~scope test
         in
         if empty then (
           (* the solution printed is the level-free frames, which must then
              hold the lemmas the test read *)
           if not (List.is_empty held) then add_family st held;
           Common.PhaseTime.event_here "uchc-fire-level-free-closure";
           lf_closed := true);
         empty
       end
  in
  (* The depth loop is [Interpolation.Unwinding.search], the frame search's
     own, over the depth last tried ([-1] before the first): [prepare]
     deepens it to [k], [refine_at k] refutes the goal at depth [k] or not,
     [covered k] propagates the frames and looks for a closed level, and
     [accept j k] reports the solution.  The calls are those of the loop over
     [k = 0, 1, ...] this replaced, in its order: refinement at [k]; when it
     did not refute, propagation at [k - 1], the lemma counts, the closure
     (every level by the frames alone, then by the query), the solution; else
     depth [k + 1].  [Refuted] and [Undecided], raised by any step, end the
     loop and are answered below. *)
  (* [uchc_rank_refute]: the attempt's fresh names come from a replay scope
     drawn here, before any question, so that a failed attempt leaves the
     refinement's later names as they were (its questions go to a solver
     session of its own, see [rank_refute]) *)
  let rank_scope =
    if config.Config.uchc_rank_refute then Some (Ident.fresh_replay_scope ())
    else None
  in
  let prepare k = k + 1 in
  let refine_at k : int Interpolation.Unwinding.step =
    print @@ lazy (sprintf "[uchc] depth %d" k);
    Hashtbl.clear st.dig_since;
    Hashtbl.clear st.alt_asked;
    Hashtbl.clear st.alt_region_asked;
    match refine ~config ~print st goal k [] with
    | Win _ -> Interpolation.Unwinding.Refuted
    | Lose ->
        (* [uchc_rank_refute]: once, after the round at the configured depth
           lost; the certificate reads the clauses only, never the frames *)
        if
          config.Config.uchc_rank_refute
          && k = config.Config.uchc_rank_refute_depth
          &&
          match rank_scope with
          | Some scope ->
              Ident.with_replayed_fresh_names ~scope (fun () ->
                  rank_refute ~print
                    ~templates:config.Config.uchc_rank_templates
                    ~ladder:config.Config.uchc_rank_coeff_ladder
                    ~check_certificate:config.Config.uchc_rank_check_certificate
                    st.preds goal)
          | None -> false
        then raise Refuted;
        Interpolation.Unwinding.Refined k
  in
  (* Pre: round [k] did not refute the goal.  [Some j]: [closed k j] holds,
     by the frames alone if at any level, else by the query *)
  let covered k =
    (* propagation is an extension of the published procedure, whose closure
       test reads the frames as refinement left them; the test is sound
       either way (a closed level is a solution by local consistency alone),
       and propagation only makes a level close sooner *)
    if config.Config.uchc_propagation then
      propagate ~print st others (k - 1);
      if config.Config.uchc_lose_generalise then
        ignore (joint_push ~print st (k - 1) : flemma list);
    (* with [verbose]: each predicate's lemma count per level, and how
       many are [Opaque] (never propagated), for reading why no level
       closes *)
    print
    @@ lazy
         (String.concat ~sep:"; "
            (List.map others ~f:(fun p ->
                 let pr = Map.Poly.find_exn preds p in
                 let count j f =
                   Array.foldi pr.clauses ~init:0 ~f:(fun ci n _ ->
                       (* read only: [get_over] would create the
                          frame, and a print must not change the state *)
                       match Hashtbl.find st.over (key p j ci) with
                       | None -> n
                       | Some o -> n + List.count o.lemmas ~f)
                 in
                 sprintf "%s: %s" (Ident.name_of_pvar p)
                   (String.concat ~sep:"/"
                      (List.init k ~f:(fun j ->
                           sprintf "%d(%d)"
                             (count j (fun _ -> true))
                             (count j (fun l ->
                                  match l.reason with
                                  | Opaque -> true
                                  | _ -> false))))))));
    let levels = List.init (max 0 (k - 1)) ~f:(fun i -> i + 1) in
    if level_free_closed k then Some 0
    else
      match List.find levels ~f:(closed ~semantic:false k) with
      | Some j -> Some j
      | None -> List.find levels ~f:(closed ~semantic:true k)
  in
  (* [accept j k]: level [j] closed after depth [k]; prints [Q_j], the
     conjunction of levels [j .. k-1], as the solution (with [verbose]) *)
  let accept j k =
    if !lf_closed then (
      print
      @@ lazy
           (sprintf
              "[uchc] the goal's level-free frame is empty after depth %d; \
               solution:"
              k);
      List.iter others ~f:(fun p ->
          let pr = Map.Poly.find_exn preds p in
          print
          @@ lazy
               (sprintf "  %s(%s) := %s" (Ident.name_of_pvar p)
                  (str_of_sort_env_list Term.str_of_sort pr.params)
                  (String.concat ~sep:" \\/ "
                     (List.map (free_parts st [] p) ~f:(fun (_, _, phi) ->
                          "exists. " ^ Formula.str_of phi)))));
      Common.Verdict.Valid)
    else (
    print
    @@ lazy (sprintf "[uchc] closed at level %d of depth %d; solution:" j k);
    List.iter others ~f:(fun p ->
        let pr = Map.Poly.find_exn preds p in
        let parts =
          List.init (k - j) ~f:(fun i ->
              over_at st p (j + i) (Term.of_sort_env pr.params))
        in
        let vars = List.concat_map parts ~f:fst in
        let phi = Formula.and_of (List.map parts ~f:snd) in
        print
        @@ lazy
             (sprintf "  %s(%s) := exists %s. %s" (Ident.name_of_pvar p)
                (str_of_sort_env_list Term.str_of_sort pr.params)
                (str_of_sort_env_list Term.str_of_sort vars)
                (Formula.str_of phi)));
    Common.Verdict.Valid)
  in
  try
    Interpolation.Unwinding.search ~prepare ~refine:refine_at ~covered ~accept
      (-1)
  with
  | Refuted -> Common.Verdict.Invalid
  | Undecided msg ->
      print @@ lazy ("[uchc] undecided: " ^ msg);
      Common.Verdict.Unknown

(* [solve_system ~config ~print preds goal]: [solve_system_in] with its
   queries asked under the definitions the system reaches ([reachable_defs]
   of the functions its clauses apply), when that leaves some out.
   Why: a definition no clause reaches still entered every query's context,
   and the certificate check on a native answer then had to vouch for it --
   a generated datatype size function, or an unused [define-fun-rec] whose
   recursion no measure proves total, made a satisfiable query about the
   clauses alone undecided, and an array [lambda] in a query made a
   refutation undecided, so the procedure stopped at its first question.
   What each answer means.  Write [T] for the background theory, [D] for the
   definitions and [D_r] for the reached ones, which no definition outside
   [D_r] is applied by (they are closed under [reachable_defs]).  The system
   mentions only symbols of [T + D_r].
   - [Valid] (a solution in every model of [T + D_r]) carries over: the reduct
     of a model of [T + D] to the symbols of [T + D_r] is a model of
     [T + D_r], and the system's truth reads only that reduct.
   - [Invalid] (some model of [T + D_r] has no solution) carries over when that
     model expands to one of [T + D]; it does when the dropped definitions,
     closed under what they apply, are certified total
     ([has_total_defining_context]: in every model of [T] their equations
     have a solution).  Otherwise the run is repeated with every definition,
     which is the procedure without the scope, so no answer it gave is lost
     for this reason (only time).
   - [Unknown] stays [Unknown]. *)
let solve_system_inner ~config ~print preds goal =
  let full = get_fenv () in
  let reached = reachable_defs full (fvar_names_of_system preds) in
  let scoped = Map.Poly.filter_keys full ~f:(Set.mem reached) in
  if Map.Poly.length scoped = Map.Poly.length full then
    solve_system_in ~config ~print preds goal
  else (
    let dropped =
      List.filter (Map.Poly.keys full) ~f:(fun v -> not (Set.mem reached v))
    in
    print
    @@ lazy
         (sprintf
            "[uchc] queries asked without the %d definition(s) no clause              reaches: %s"
            (List.length dropped)
            (String.concat ~sep:", " (List.map dropped ~f:Ident.name_of_tvar)));
    match
      with_fenv_scope scoped (fun () ->
          solve_system_in ~config ~print preds goal)
    with
    | Common.Verdict.Invalid ->
        let closure = reachable_defs full (Set.Poly.of_list dropped) in
        let dropped_env = Map.Poly.filter_keys full ~f:(Set.mem closure) in
        if
          try
            Z3Smt.Z3interface.has_total_defining_context ~id:None dropped_env
          with exn when not (Common.Timer.is_async exn) -> false
        then Common.Verdict.Invalid
        else (
          print
          @@ lazy
               "[uchc] refuted without definitions that are not certified                 total: solving again with every definition";
          solve_system_in ~config ~print preds goal)
    | v -> v)

let solve_system ~config ~print preds goal =
  Z3Smt.Z3interface.with_direct_context_collect
    config.Config.uchc_collect_direct_contexts (fun () ->
      solve_system_inner ~config ~print preds goal)

(* [ground_determined ~print pvars phis]: [phis] with each application [t]
   that [map_open] reaches replaced by the same operation at ground
   arguments [g], when the conjunction [C] of the negations of the assertion's
   predicate-free disjuncts without such applications implies that [t]'s
   arguments equal [g] (a model of [C] gives [g], and [C /\ args <> g] is
   unsatisfiable).  Exact: where [C] fails, one of those disjuncts holds and
   the assertion with it, whatever [t] is; where [C] holds, [t] is the
   application at [g].  The ground application is then one that
   [lift_underspecified] makes a parameter of the system, read for every
   model at once, where a variable per assertion would read it per instance:
   [len s = 0 /\ nth s 0 = 0 => P] and [P /\ len s = 0 /\ nth s 0 = 1 =>
   false] are satisfiable, since one model gives [nth empty 0] one value, but
   with the read a variable per assertion a refutation gives it the two.
   Each assertion comes paired with whether it changed. *)
let ground_determined ~print pvars phis =
  List.map phis ~f:(fun phi ->
      let phi = Formula.aconv_tvar (Formula.elim_let phi) in
      let senv, matrix = strip_forall phi in
      let has_open psi =
        let found = (* global-ok: local to one call *) ref false in
        ignore
          (map_open senv psi ~f:(fun t _ _ ->
               found := true;
               t));
        !found
      in
      let _, disjuncts = top_disjuncts (Formula.nnf_of matrix) in
      let c =
        Formula.and_of
          (List.filter_map disjuncts ~f:(fun d ->
               if has_pred pvars d || has_open d then None
               else Some (Formula.nnf_of (Formula.mk_neg d))))
      in
      (* decided by shape before any query: with a recursive definition in
         [C] the solver can spend the whole budget on one of these optional
         questions (a list length [len l = 1] did) *)
      let recursive =
        not
          (Set.is_empty
             (Formula.filtered_terms_of c ~f:(function
               | Term.FunApp ((FunCall _ | FVar _), _, _) -> true
               | _ -> false)))
      in
      let determined a =
        if Set.is_empty (Term.tvs_of a) then Some a
        else if recursive then None
        else
          match sat ~print c with
          | None | (exception Undecided _) -> None
          | Some m -> (
              let m =
                List.fold
                  (Set.to_list (Term.sort_env_of a))
                  ~init:m
                  ~f:(fun m (x, s) ->
                    if Map.Poly.mem m x then m
                    else Map.Poly.set m ~key:x ~data:(Term.mk_dummy s))
              in
              let g = value_of m a in
              if not (Set.is_empty (Term.tvs_of g)) then None
              else
                match sat ~print (Formula.mk_and c (Formula.neq a g)) with
                | None -> Some g
                | Some _ | (exception Undecided _) -> None)
      in
      if not (has_open matrix) then (phi, false)
      else
        let changed = (* global-ok: local to one call *) ref false in
        let phi' =
          Formula.mk_forall_if_bounded senv
            (map_open senv matrix ~f:(fun t _ _ ->
                 match t with
                 | Term.FunApp (fsym, args, info) -> (
                     match Option.all (List.map args ~f:determined) with
                     | Some gs ->
                         let t' =
                           Evaluator.simplify_term
                             (Term.mk_fsym_app ~info fsym gs)
                         in
                         print
                         @@ lazy
                              (sprintf "[uchc] %s is %s where it matters"
                                 (Term.str_of t) (Term.str_of t'));
                         changed := true;
                         t'
                     | None -> t)
                 | _ -> t))
        in
        (phi', !changed))

(* [solve_assertions ~config ~print phis exi_senv]: the procedure on the system
   of [phis]; when it ends undecided and [phis] apply an operation whose value
   SMT-LIB leaves open to non-ground arguments, once more on the system with
   those applications made variables ([purify_open]).  A satisfiable answer of
   the second system is one of [phis]; an unsatisfiable one only when a
   derivation of a goal uses at most one instance of an assertion that had such
   an application ([open_instances]) and none is left elsewhere
   ([purify_open]), and [unknown] otherwise.  Before it, an application whose
   arguments the assertion's guards fix is made ground ([ground_determined]).
   The second run happens only where the first ended undecided, on the time
   that remains.  Why: a ground state of
   the refinement fixes the arguments of such an application but not its value,
   which the model of the theory fixes, so a formula about it holds in some
   models and not in others, and the first run stops there; with a variable in
   its place the value becomes part of the state.
   With [decide], the system is given to [decide] instead, once and without
   the second run (another procedure decides the same system).
   With [collapse], the system is first given to [collapse], a decision of
   the same system by another sound procedure (the unfolding of a bounded
   universal premise into plain Horn clauses); its [Valid] or [Invalid] is
   the answer, and any other answer (outside the bounded fragment, or
   undecided) leaves the refinement below to run on the system unchanged.
   Pre: [collapse]'s answers are sound for the system's satisfiability. *)
let solve_assertions ?decide ?collapse ~config ~print phis
    (exi_senv : sort_env_map) =
  let flat = config.Config.uchc_flat_disjunction_naming in
  let ite_defs = config.Config.uchc_ite_witness_defs in
  let preds, goal, _ = system_of ~flat ~ite_defs ~print phis exi_senv in
  match decide with
  | Some decide -> decide preds goal
  | None -> (
  let collapsed =
    match collapse with
    | None -> None
    | Some collapse -> (
        match collapse preds goal with
        | (Common.Verdict.Valid | Common.Verdict.Invalid) as v ->
            print
            @@ lazy "[uchc] decided by the collapse to plain Horn clauses";
            Some v
        | _ -> None)
  in
  match collapsed with
  | Some v -> v
  | None -> (
  match solve_system ~config ~print preds goal with
  | Common.Verdict.Unknown
    when Option.is_none (Sys.getenv "COAR_UCHC_NO_PURIFY") -> (
      let pvars =
        Set.Poly.map
          ~f:(fun (Ident.Tvar n) -> Ident.Pvar n)
          (Map.key_set exi_senv)
      in
      let determined = ground_determined ~print pvars phis in
      let changed = List.exists determined ~f:snd in
      match
        system_of ~purify:true ~flat ~ite_defs ~print
          (List.map determined ~f:fst)
          exi_senv
      with
      | exception Common.Refusal.Refused msg ->
          print @@ lazy ("[uchc] purified system refused: " ^ msg);
          Common.Verdict.Unknown
      | _, _, None when not changed -> Common.Verdict.Unknown
      | preds, goal, bound -> (
          let bound = Option.value bound ~default:0 in
          print
          @@ lazy
               (sprintf
                  "[uchc] solving again with open applications purified (an \
                   unsatisfiable answer %s)"
                  (if bound >= 2 then "would not be the input's"
                   else "is the input's"));
          match solve_system ~config ~print preds goal with
          | Common.Verdict.Invalid when bound >= 2 ->
              print
              @@ lazy
                   "[uchc] the purified system is unsatisfiable, but its \
                    refutation may give one open application two values";
              Common.Verdict.Unknown
          | v -> v))
  | v -> v))

let solve ?decide ?collapse ~config ~print phis (envs : SMT.Problem.envs) =
  solve_assertions ?decide ?collapse ~config ~print phis envs.exi_senv

(* [solve_muclp ~config ~print muclp]: the validity of [muclp]'s query under
   its fixpoints, decided by the procedure when [muclp] is a universally
   quantified Horn system in disguise, and refused otherwise.
   - Least fixpoints only (a [MuOrNu] predicate counts as either): each
     equation [P(x) =mu body] is the clause [body => P(x)], whose body may
     quantify universally over predicate occurrences.
   - Greatest fixpoints only: dualised first.  [nu P. body[P]] is the
     complement of [mu Q. ~body[~Q/P]] (the two operators are conjugate under
     complement, which swaps least and greatest fixpoints), so with every
     occurrence of a predicate negated, every body negated and the query's
     occurrences negated, the problem is a least-fixpoint one with the same
     query truth; an existential in a greatest fixpoint's body (a safety or
     non-termination witness) becomes a universal, which the procedure takes.
   - The query: when its predicates occur only negatively it is a goal clause,
     and the system with it is satisfiable iff the query holds; when they occur
     only positively, the query is the body of the goal, derivable iff it holds.
   Mixed fixpoint kinds, or a query with both polarities, are refused. *)
let solve_muclp ?decide ?collapse ~config ~print (muclp : MuCLP.Problem.t) =
  let kinds = List.map muclp.preds ~f:(fun (p : MuCLP.Pred.t) -> p.kind) in
  let all_mu =
    List.for_all kinds ~f:(function
      | Predicate.Mu | Predicate.MuOrNu -> true
      | Predicate.Nu -> false)
  in
  let all_nu =
    List.for_all kinds ~f:(function
      | Predicate.Nu | Predicate.MuOrNu -> true
      | Predicate.Mu -> false)
  in
  let pvars =
    Set.Poly.of_list
      (List.map muclp.preds ~f:(fun (p : MuCLP.Pred.t) -> p.name))
  in
  let negate_preds phi =
    Formula.map_atom phi ~f:(function
      | Atom.App (Predicate.Var (p, _), _, _) as a when Set.mem pvars p ->
          Formula.mk_neg (Formula.mk_atom a)
      | a -> Formula.mk_atom a)
  in
  let defs, query =
    if all_mu then (muclp.preds, muclp.query)
    else if all_nu then (
      print @@ lazy "[uchc] greatest fixpoints only: solving the dual";
      ( List.map muclp.preds ~f:(fun (p : MuCLP.Pred.t) ->
            {
              p with
              kind = Predicate.Mu;
              body = Formula.nnf_of (Formula.mk_neg (negate_preds p.body));
            }),
        Formula.nnf_of (negate_preds muclp.query) ))
    else
      refuse
        "a fixpoint-logic problem with both least and greatest fixpoints (not \
         a universally quantified Horn system)"
  in
  let pos, neg =
    let nnf = Formula.nnf_of query in
    let occ = ref (false, false) in
    let rec go pol = function
      | Formula.Atom (Atom.App (Predicate.Var (p, _), _, _), _)
        when Set.mem pvars p ->
          let a, b = !occ in
          occ := if pol then (true, b) else (a, true)
      | Formula.UnaryOp (Not, phi, _) -> go (not pol) phi
      | Formula.BinaryOp (_, phi1, phi2, _) ->
          go pol phi1;
          go pol phi2
      | Formula.Bind (_, _, phi, _) -> go pol phi
      | _ -> ()
    in
    go true nnf;
    !occ
  in
  let clauses =
    List.map defs ~f:(fun (p : MuCLP.Pred.t) ->
        Formula.mk_forall_if_bounded p.args
          (Formula.mk_imply p.body
             (Formula.mk_atom
                (Atom.mk_pvar_app p.name (List.map p.args ~f:snd)
                   (Term.of_sort_env p.args)))))
  in
  let exi_senv =
    Term.pred_to_sort_env_map @@ Map.Poly.of_alist_exn
    @@ List.map defs ~f:(fun (p : MuCLP.Pred.t) ->
        (p.name, List.map p.args ~f:snd))
  in
  match (pos, neg) with
  | false, _ ->
      (* a goal clause: satisfiable iff the query holds *)
      solve_assertions ?decide ?collapse ~config ~print (clauses @ [ query ])
        exi_senv
  | true, false -> (
      (* the query is the goal's body: unsatisfiable iff it holds *)
      match
        solve_assertions ?decide ?collapse ~config ~print
          (clauses @ [ Formula.mk_neg query ])
          exi_senv
      with
      | Common.Verdict.Valid -> Common.Verdict.Invalid
      | Common.Verdict.Invalid -> Common.Verdict.Valid
      | v -> v)
  | true, true ->
      refuse
        "a query with predicate occurrences of both polarities (not one goal \
         of a Horn system)"
