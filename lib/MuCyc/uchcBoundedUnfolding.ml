(* The bounded fragment of universally quantified Horn clauses, unfolded into
   plain Horn clauses.

   The reduction is Faella and Parlato's ("Reachability Games Modulo Theories
   with a Bounded Safety Player", AAAI 2023): when the player whose moves a
   clause body quantifies universally has boundedly many moves per position,
   the universal premise is a finite conjunction and the system is plain CHC.
   It is stated here for the clause class of [UchcRefine]:
     [P(x) <= exists y. forall z. tau(x, y, z) /\ /\_k (g_k(x, y, z) => Q_k(t_k(x, y, z)))]

   The theorem this module relies on.  Let [B(x, y, z)] be [false] or an atom
   [Q(t(x, y, z))], and [g(x, y, z)] a quantifier-free constraint that is
   equivalent in the structure to a finite disjunction
   [\/_{i=1..n} (z = f_i(x, y) /\ dom_i(x, y))] of graphs of partial functions
   whose domains [dom_i] are constraints (the bounded hypothesis).  Then
     (1) [forall z. g => B]  is equivalent to  [/\_i (dom_i => B[f_i/z])];
     (2) a clause [H <= C /\ (dom => Q(u)) /\ R] has the same solutions,
         restricted to the original predicates, as the pair of clauses
         [H <= C /\ Z(v) /\ R], [Z(v) <= ~dom], [Z(v) <= dom /\ Q(u)]
         with [Z] fresh and [v] the free variables of [dom] and [u].
     (2') a clause [H <= C /\ /\_j (d_j => Q_j(u_j)) /\ R] whose guards
         [d_j] take k distinct values [e_1 .. e_k] has the same solutions as
         the [2^k] clauses [H <= C /\ /\_{l in S} e_l /\ /\_{l notin S} ~e_l
         /\ /\_{j : d_j in S} Q_j(u_j) /\ R], one per subset [S].
   (1): on the branch [i], [z] is determined, so the universal and the
   existential over [z] coincide (the one-point rule).  (2): a solution of the
   pair satisfies the clause, since [Z] contains [~dom \/ Q(u)]; a solution of
   the clause extends to the pair with [Z := ~dom \/ Q(u)].  (2'): exactly one
   subset [S] holds of each assignment, under which [d_j => Q_j(u_j)] is
   [Q_j(u_j)] or true; a clause with a disjunctive body is the conjunction of
   the clauses of its disjuncts.  So the plain system
   built below is satisfiable over the structure iff the clause system is
   (the draft's corollary "collapse under a bounded Safe player"; proof
   elementary).  [forall z] distributes over the conjunction of the premises,
   so the corollary applies premise by premise, and to the constraint [tau] as
   the premises [~c => false] for the clauses [c] of its conjunctive form.

   What is recognised as bounded is a syntactic sufficient condition, never a
   guess: a premise's guard is put in disjunctive form, and in every disjunct
   each universal variable the premise mentions is solved by an equation of
   the disjunct ([z = t], or a linear equation with coefficient +-1 over the
   integers and any nonzero coefficient over the reals), or, for a Boolean
   variable, split into its two values.  The literals left are [dom_i].  A
   universal variable no equation defines (a nondeterministic assignment, an
   adversary's unconstrained choice) is outside the fragment, and the module
   raises a refusal saying which variable and which guard; so does a guard
   whose disjunctive form is larger than [max_disjuncts].  The hypothesis is
   semantic in the paper and undecidable in general, so a refusal says only
   that this check did not find the decomposition.

   The plain system is handed whole to a CHC solver (Spacer by default); its
   answer is the input's by the theorem.  An application whose value SMT-LIB
   leaves unspecified (a division by a non-numeral, an out-of-range [seq.nth])
   in the plain system is refused: the solver would answer for one model of
   the theory, where satisfiability asks every model. *)

open Core
open Common.Ext
open Ast
open Ast.LogicOld
open UchcRefine
include UchcBranches

type item =
  | Constr of Formula.t
  | App of Ident.pvar * Term.t list
  | Guarded of Formula.t * Ident.pvar * Term.t list
      (** [dom => q(u)] with [dom] free of universals and neither true nor
          false; replaced before a clause is built (by a fresh predicate, or
          by the case split of [split_domains]) *)

(* [unfold cl]: the body of the clause [cl] as a conjunction of
   constraints, atoms and guarded atoms [Guarded (dom, q, u)] over the
   clause's variables (its parameters and existentials).
   Post: by (1) of the header, the clause with this body (a guarded atom read
   as the implication [dom => q(u)]) has the same solutions as [cl]. *)
let unfold cl =
  let univ_names = List.map cl.univ ~f:fst in
  let mentions_univ phi =
    List.exists univ_names ~f:(fun z -> Set.mem (Formula.tvs_of phi) z)
  in
  let pending_of vars = List.filter cl.univ ~f:(fun (z, _) -> Set.mem vars z) in
  (* [guarded dom q u]: the item for the premise [dom => q(u)], [dom] free
     of universals *)
  let guarded dom q u =
    let dom = Evaluator.simplify dom in
    if Formula.is_true dom then [ App (q, u) ]
    else if Formula.is_false dom then []
    else [ Guarded (dom, q, u) ]
  in
  let constr_items =
    let free, bound =
      List.partition_tf (Formula.conjuncts_list_of cl.constr) ~f:(fun c ->
          not (mentions_univ c))
    in
    List.map free ~f:(fun c -> Constr c)
    @
    match bound with
    | [] -> []
    | _ ->
        let what = "the constraint " ^ Formula.str_of (Formula.and_of bound) in
        let neg = Formula.nnf_of (Formula.mk_neg (Formula.and_of bound)) in
        List.concat_map (dnf ~what neg) ~f:(fun d ->
            let pending = pending_of (Formula.tvs_of (Formula.and_of d)) in
            List.map (branches ~what pending d) ~f:(fun (_, dom) ->
                Constr
                  (Evaluator.simplify (Formula.mk_neg (Formula.and_of dom)))))
  in
  let prem_items =
    List.concat_map cl.prems ~f:(fun p ->
        let vars =
          Set.union (Formula.tvs_of p.guard)
            (Set.Poly.union_list (List.map p.args ~f:Term.tvs_of))
        in
        let pending = pending_of vars in
        if List.is_empty pending then guarded p.guard p.pvar p.args
        else
          let what =
            sprintf "the premise %s => %s(%s)" (Formula.str_of p.guard)
              (Ident.name_of_pvar p.pvar)
              (String.concat_map_list ~sep:"," p.args ~f:Term.str_of)
          in
          List.concat_map
            (dnf ~what (Formula.nnf_of p.guard))
            ~f:(fun d ->
              List.concat_map (branches ~what pending d) ~f:(fun (sub, dom) ->
                  guarded (Formula.and_of dom) p.pvar
                    (List.map p.args ~f:(fun t ->
                         Evaluator.simplify_term (Term.subst sub t))))))
  in
  constr_items @ prem_items

(* [with_fresh ~fresh ~pvars items]: [items] with every guarded atom
   [dom => q(u)] replaced by an atom [Z(v)] of a fresh predicate defined by
   [Z(v) <= ~dom] and [Z(v) <= dom /\ q(u)] ((2) of the header), the
   definitions handed to [fresh].
   Post: the clause with the result has the same solutions as with [items],
   restricted to the original predicates. *)
let with_fresh ~fresh ~pvars items =
  List.map items ~f:(function
    | Guarded (dom, q, u) ->
        let fv =
          Set.to_list
            (Set.union (Formula.sort_env_of dom)
               (Set.Poly.union_list (List.map u ~f:Term.sort_env_of)))
          |> List.filter ~f:(fun (x, _) ->
              not (Set.mem pvars (Ident.tvar_to_pvar x)))
          |> List.sort ~compare:(fun (a, _) (b, _) -> Ident.tvar_compare a b)
        in
        let z = Ident.mk_fresh_pvar () in
        let vs = Term.of_sort_env fv in
        fresh z (List.map fv ~f:snd)
          [
            ([ Constr (Evaluator.simplify (Formula.mk_neg dom)) ], z, vs);
            ([ Constr dom; App (q, u) ], z, vs);
          ];
        App (z, vs)
    | item -> item)

(* [split_domains ~max items]: when the guarded atoms of [items] have at most
   [max] distinct domains [e_1 .. e_k] (compared as printed), the bodies
   obtained by a case split on them, one per subset [S] of [1..k]: the items
   that are not guarded, [e_l] for [l] in [S], [~e_l] for the others, and the
   atom of every guarded atom whose domain is in [S]; [None] when there are
   more than [max] (or none).
   Post: the clause [H <= body] for [body] = [items] has the same solutions
   as the [2^k] clauses [H <= b] together (the case split of the theorem in
   the header's (2'): under each assignment of truth values to the domains,
   a guarded atom is its atom or true, and a clause whose body is a
   disjunction is the conjunction of the clauses of its disjuncts). *)
let split_domains ~max items =
  let doms =
    List.filter_map items ~f:(function
      | Guarded (dom, _, _) -> Some dom
      | _ -> None)
    |> List.dedup_and_sort ~compare:(fun a b ->
        String.compare (Formula.str_of a) (Formula.str_of b))
  in
  let k = List.length doms in
  if k = 0 || k > max then None
  else
    let key d = Formula.str_of d in
    let rec subsets = function
      | [] -> [ [] ]
      | d :: ds ->
          let rest = subsets ds in
          List.map rest ~f:(fun r -> (d, true) :: r)
          @ List.map rest ~f:(fun r -> (d, false) :: r)
    in
    Some
      (List.map (subsets doms) ~f:(fun assign ->
           let holds d =
             List.exists assign ~f:(fun (d', b) ->
                 b && String.equal (key d) (key d'))
           in
           List.map assign ~f:(fun (d, b) ->
               Constr
                 (if b then d else Evaluator.simplify (Formula.mk_neg d)))
           @ List.filter_map items ~f:(function
               | Guarded (dom, q, u) ->
                   if holds dom then Some (App (q, u)) else None
               | item -> Some item)))

(* [plain_system ~print preds goal]: the clause system [preds] (with the goal
   predicate [goal], whose clauses are the goal clauses' bodies) as plain
   Horn clauses, each an implication [body => head] with [head] an atom or
   [false] paired with the sorts of its variables (all universally
   quantified), and the sort of every predicate they use.
   Raises a refusal outside the bounded fragment. *)
let plain_system ?(split = 0) ~print (preds : (Ident.pvar, pred) Map.Poly.t)
    goal =
  let pvars = Set.Poly.of_list (Map.Poly.keys preds) in
  let sorts =
    ref (Map.Poly.map preds ~f:(fun pr -> List.map pr.params ~f:snd))
  in
  let out = ref [] in
  let to_formula (items, head, head_args) =
    let body =
      Formula.and_of
        (List.map items ~f:(function
          | Constr c -> c
          | App (q, u) ->
              Formula.mk_atom
                (Atom.mk_pvar_app q (Map.Poly.find_exn !sorts q) u)
          | Guarded (dom, q, u) ->
              (* not produced (every guarded atom is replaced first); read
                 as the implication it stands for *)
              Formula.mk_imply dom
                (Formula.mk_atom
                   (Atom.mk_pvar_app q (Map.Poly.find_exn !sorts q) u))))
    in
    let head =
      match head with
      | None -> Formula.mk_false ()
      | Some h ->
          Formula.mk_atom
            (Atom.mk_pvar_app h (Map.Poly.find_exn !sorts h) head_args)
    in
    let vars =
      Set.to_list (Formula.sort_env_of (Formula.mk_imply body head))
      |> List.filter ~f:(fun (x, _) ->
          not (Map.Poly.mem !sorts (Ident.tvar_to_pvar x)))
    in
    (Map.Poly.of_alist_exn vars, Formula.mk_imply body head)
  in
  let fresh z zsorts defs =
    sorts := Map.Poly.set !sorts ~key:z ~data:zsorts;
    print
    @@ lazy
         (sprintf "[uchc-unfold] fresh %s/%d for a guarded premise"
            (Ident.name_of_pvar z) (List.length zsorts));
    List.iter defs ~f:(fun (items, z, vs) -> out := (items, Some z, vs) :: !out)
  in
  Map.Poly.iteri preds ~f:(fun ~key:p ~data:pr ->
      Array.iter pr.clauses ~f:(fun cl ->
          let items = unfold cl in
          let bodies =
            match split_domains ~max:split items with
            | Some bodies ->
                print
                @@ lazy
                     (sprintf
                        "[uchc-unfold] a clause of %s split into %d on its \
                         guards' domains"
                        (Ident.name_of_pvar p) (List.length bodies));
                bodies
            | None -> [ with_fresh ~fresh ~pvars items ]
          in
          List.iter bodies ~f:(fun items ->
              if Ident.pvar_equal p goal then out := (items, None, []) :: !out
              else out := (items, Some p, Term.of_sort_env pr.params) :: !out)));
  let clauses = List.rev_map !out ~f:to_formula in
  let phis = List.map clauses ~f:snd in
  List.iter phis ~f:(fun phi ->
      print @@ lazy ("[uchc-unfold] " ^ Formula.str_of phi));
  if List.exists phis ~f:has_open_left || fenv_has_open phis then
    Common.Refusal.refuse
      "the unfolding to plain Horn clauses does not take this input: it \
       applies an operation SMT-LIB leaves unspecified at non-ground \
       arguments, where a CHC solver answers for one model of the theory";
  (clauses, Map.Poly.remove !sorts goal)

(* [decide ~print ~solve_chc preds goal]: the satisfiability of the clause
   system, by the unfolding and [solve_chc], which takes the plain clauses and
   the predicates' sorts and answers [`Sat], [`Unsat], [`Timeout] or
   [`Unknown].  [Valid] is satisfiable, [Invalid] unsatisfiable, as
   [UchcRefine]'s answers.  Outside the bounded fragment the answer is
   [Unknown], with one line on stderr giving the reason (always, not only
   when tracing), so that a harness tells a declined input from an undecided
   one. *)
let decide ?split ~print ~solve_chc preds goal =
  match plain_system ?split ~print preds goal with
  | exception Common.Refusal.Refused msg ->
      Out_channel.eprintf "[uchc-unfold] declined: %s\n%!" msg;
      Common.Verdict.Unknown
  | clauses, sorts -> (
      print
      @@ lazy
           (sprintf "[uchc-unfold] %d plain Horn clauses over %d predicates"
              (List.length clauses) (Map.Poly.length sorts));
      match solve_chc clauses sorts with
      | `Sat -> Common.Verdict.Valid
      | `Unsat -> Common.Verdict.Invalid
      | `Timeout -> Common.Verdict.Timeout
      | `Unknown -> Common.Verdict.Unknown)
