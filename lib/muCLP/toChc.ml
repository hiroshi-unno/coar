(* A muCLP query whose equations are all greatest fixpoints, or all least
   fixpoints, written as a system of constrained Horn clauses: as an ECHC
   system (one unknown in each clause's premise, existential conclusions) or
   as a UCHC system (definite clauses whose premises may quantify universally).

   The constructions.  Let the equations be [P_i(x_i) = F_i(x_i)] with every
   unknown positive in every [F_i] and in the query [Q] (the format has no
   negation of an unknown).
   - Greatest fixpoints, ECHC: the clauses [P_i(x_i) => F_i(x_i)] and the fact
     [Q].  An interpretation satisfies the first clauses exactly when it is a
     post-fixed point of the equations' operator, every post-fixed point lies
     below the greatest fixpoint (Knaster-Tarski), and [Q] is monotone, so the
     system has a solution over arbitrary relations iff the query holds under
     the greatest fixpoint: [sat] iff [valid].
   - Least fixpoints, UCHC: the clauses [F_i(x_i) => P_i(x_i)] and the goal
     [Q => false].  A solution is a pre-fixed point, the least fixpoint lies
     below every one, and the goal holds of some solution iff it holds of the
     least one: [sat] iff [invalid].
   - The other two directions go through the dual query (each fixpoint
     flipped, each body and the query negated with every unknown complemented,
     [MuCLP.Util.get_dual]), which is valid iff the query is invalid: the ECHC
     of a least-fixpoint query is that of its dual ([sat] iff [invalid]), the
     UCHC of a greatest-fixpoint query that of its dual ([sat] iff [valid]).
   This is the converse reading of the correspondence between a linear
   positive system and a greatest-fixpoint query (Kobayashi, Nishikawa,
   Igarashi, Unno, "Temporal Verification of Programs via First-Order Fixpoint
   Logic", SAS 2019, Sec. 2.3, there without existential conclusions or
   universal premises), extended to existential conclusions and universal
   premises; the proof is the least-model argument above, and the equations'
   order does not matter for a block of one fixpoint kind (Bekic).

   What is refused, with its reason ([Refused]): a query that mixes least and
   greatest fixpoints (one fixpoint cannot state an alternation), and a
   clause outside the syntax the two formats' readers take.  The constructions
   above are sound for every positive body; the restriction is the target's
   syntax.  An ECHC conclusion, after its top-level conjunctions and universal
   quantifiers are split into clauses and its unknown-free disjuncts moved into
   the premise, must be an existential conjunction with no universal
   quantifier above an unknown, and a disjunction inside it may hold unknowns
   only when every disjunct is [exists z. rho /\ P(t)] for one and the same
   [P], which is folded into [exists u. (\/ exists z. rho /\ u = t) /\ P(u)]
   (an equivalence).  A UCHC premise, after its top-level disjunctions are
   split into clauses and its existential quantifiers outside every universal
   one are made clause variables, may not hold an existential quantifier
   above an unknown under a universal one.  Before either, four equivalences
   bring a game's encoding into that syntax ([prepare]): an equation whose
   body has no unknown is unfolded into the others, an argument that a
   predicate's body never reads except to pass it on to other such arguments
   is instantiated by a constant at every application
   ([instantiate_dead_args]: the least and the greatest solutions are
   constant in it), an existential is
   distributed over a disjunction of unknown-free updates, each disjunct
   keeping only the binders it mentions ([exists_used]; an integer
   existential confined by linear bounds to a few values is enumerated, and a
   pair of guarded updates [(g \/ x = e1) /\ (not g \/ x = e2)] is read as
   [x = ite(g, e2, e1)], so that each move's successor is fixed by equations
   instead of multiplying the cases), and the one-point
   rule ([OnePoint], over the integers and, for a literal equation [x = e],
   the reals) removes an existential fixed by an equation (the result
   simplified, which drops a binder its body no longer mentions); what is
   left above an unknown is a genuine alternation and is refused. *)

open Core
open Common.Ext
open Ast
open Ast.LogicOld

exception Refused of string

type clause = {
  vars : sort_env_list;
  premise : Formula.t;
  conclusion : Formula.t;
}
(** [forall vars. premise => conclusion] *)

type target = ECHC | UCHC

type t = {
  clauses : clause list;
  unknowns : (Ident.pvar * Sort.t list) list;
  sat_iff_valid : bool;
      (** [true]: the system is satisfiable iff the query is valid; [false]: iff
          it is invalid *)
}

let refuse fmt = Printf.ksprintf (fun s -> raise (Refused s)) fmt

let has_unknown pvs phi =
  not (Set.is_empty (Set.inter pvs (Formula.pvs_of phi)))

(* the binders [params] renamed apart from every name met so far, and the body
   renamed with them *)
let fresh_bound params body =
  let params' =
    List.map params ~f:(fun (_, s) -> (Ident.mk_fresh_tvar (), s))
  in
  let ren =
    Map.Poly.of_alist_exn
    @@ List.map2_exn params params' ~f:(fun (x, _) (y, _) -> (x, y))
  in
  (params', Formula.rename ren body)

let rec conjuncts phi =
  match phi with
  | Formula.BinaryOp (And, a, b, _) -> conjuncts a @ conjuncts b
  | _ -> [ phi ]

let rec disjuncts phi =
  match phi with
  | Formula.BinaryOp (Or, a, b, _) -> disjuncts a @ disjuncts b
  | _ -> [ phi ]

let pvar_of_atom = function
  | Formula.Atom (Atom.App (Predicate.Var (p, sorts), args, _), _) ->
      Some (p, sorts, args)
  | _ -> None

(* An existential conjunction: bound variables, an unknown-free constraint and
   the unknown atoms, meaning [exists bound. rho /\ atoms]. *)
type core = { bound : sort_env_list; rho : Formula.t; atoms : Formula.t list }

let rec core_of pvs phi =
  if not (has_unknown pvs phi) then { bound = []; rho = phi; atoms = [] }
  else
    match phi with
    | Formula.Atom _ when Option.is_some (pvar_of_atom phi) ->
        { bound = []; rho = Formula.mk_true (); atoms = [ phi ] }
    | Formula.BinaryOp (And, _, _, _) ->
        List.fold (conjuncts phi)
          ~init:{ bound = []; rho = Formula.mk_true (); atoms = [] }
          ~f:(fun acc c ->
            let k = core_of pvs c in
            {
              bound = acc.bound @ k.bound;
              rho = Formula.and_of [ acc.rho; k.rho ];
              atoms = acc.atoms @ k.atoms;
            })
    | Formula.Bind (Exists, params, body, _) ->
        let params, body = fresh_bound params body in
        let k = core_of pvs body in
        { k with bound = params @ k.bound }
    | Formula.BinaryOp (Or, _, _, _) -> fold_disjunction pvs (disjuncts phi)
    | Formula.Bind (Forall, _, _, _) ->
        refuse
          "an ECHC conclusion would hold a universal quantifier above an \
           unknown: %s"
          (Formula.str_of phi)
    | _ -> refuse "an unexpected ECHC conclusion: %s" (Formula.str_of phi)

(* [\/_j exists z_j. rho_j /\ P(t_j)] as [exists u. (\/_j exists z_j. rho_j /\
   u = t_j) /\ P(u)]; refused unless every disjunct has exactly one unknown
   atom, all of one unknown *)
and fold_disjunction pvs ds =
  let ks = List.map ds ~f:(core_of pvs) in
  let preds =
    List.map ks ~f:(fun k ->
        match k.atoms with
        | [ a ] -> Option.value_exn (pvar_of_atom a)
        | _ ->
            refuse
              "an ECHC conclusion would be a disjunction whose disjunct holds \
               %d unknowns"
              (List.length k.atoms))
  in
  let p, sorts, _ = List.hd_exn preds in
  if
    not
      (List.for_all preds ~f:(fun (q, _, _) ->
           String.equal (Ident.name_of_pvar p) (Ident.name_of_pvar q)))
  then
    refuse
      "an ECHC conclusion would be a disjunction of different unknowns (%s)"
      (String.concat ~sep:", "
      @@ List.map preds ~f:(fun (q, _, _) -> Ident.name_of_pvar q));
  let us = List.map sorts ~f:(fun s -> (Ident.mk_fresh_tvar (), s)) in
  let alts =
    List.map2_exn ks preds ~f:(fun k (_, _, args) ->
        Formula.exists k.bound
        @@ Formula.and_of
             (k.rho
             :: List.map2_exn us args ~f:(fun (u, s) t ->
                 Formula.eq (Term.mk_var u s) t)))
  in
  {
    bound = us;
    rho = Formula.or_of alts;
    atoms =
      [ Formula.mk_atom @@ Atom.mk_pvar_app p sorts (Term.of_sort_env us) ];
  }

(* the ECHC clauses whose conclusion is [phi] (in negation normal form) under
   [vars] and [premise] *)
let rec echc_clauses pvs vars premise phi =
  if not (has_unknown pvs phi) then
    [
      {
        vars;
        premise =
          Formula.and_of [ premise; Formula.nnf_of (Formula.mk_neg phi) ];
        conclusion = Formula.mk_false ();
      };
    ]
  else
    match phi with
    | Formula.BinaryOp (And, _, _, _) ->
        List.concat_map (conjuncts phi) ~f:(echc_clauses pvs vars premise)
    | Formula.Bind (Forall, params, body, _) ->
        let params, body = fresh_bound params body in
        echc_clauses pvs (vars @ params) premise body
    | Formula.BinaryOp (Or, _, _, _) -> (
        let ds = disjuncts phi in
        let free, held = List.partition_tf ds ~f:(Fn.non (has_unknown pvs)) in
        let premise =
          Formula.and_of
            (premise
            :: List.map free ~f:(fun d -> Formula.nnf_of (Formula.mk_neg d)))
        in
        match held with
        | [ h ] -> echc_clauses pvs vars premise h
        | _ -> [ core_clause pvs vars premise (Formula.or_of held) ])
    | _ -> [ core_clause pvs vars premise phi ]

and core_clause pvs vars premise phi =
  let k = core_of pvs phi in
  {
    vars;
    premise;
    conclusion = Formula.exists k.bound (Formula.and_of (k.rho :: k.atoms));
  }

(* [phi] (a premise in negation normal form) with every existential that is
   not under a universal made a variable of the clause (renamed apart; an
   existential in a positive premise position is one), as (variables,
   formula).  Disjunctions stay where they are: splitting a disjunction nested
   under a conjunction into clauses multiplies them, and a game with many
   independent choices made millions (8 GB exhausted). *)
let rec pull_exists pvs phi =
  if not (has_unknown pvs phi) then ([], phi)
  else
    match phi with
    | Formula.Bind (Exists, params, body, _) ->
        let params, body = fresh_bound params body in
        let vs, body = pull_exists pvs body in
        (params @ vs, body)
    | Formula.BinaryOp (And, a, b, _) ->
        let va, a = pull_exists pvs a and vb, b = pull_exists pvs b in
        (va @ vb, Formula.mk_and a b)
    | Formula.BinaryOp (Or, a, b, _) ->
        let va, a = pull_exists pvs a and vb, b = pull_exists pvs b in
        (va @ vb, Formula.mk_or a b)
    | _ -> ([], phi)

(* the premises [phi] gives: its top-level disjuncts, each a clause of its
   own, with its existentials pulled out ([pull_exists]) *)
let premise_splits pvs phi =
  List.map (disjuncts phi) ~f:(fun d ->
      let vs, d = pull_exists pvs d in
      (vs, [ d ]))

let rec check_universal pvs ~under_forall phi =
  match phi with
  | Formula.Bind (Exists, _, body, _) when under_forall && has_unknown pvs body
    ->
      refuse
        "a UCHC premise would hold an existential quantifier above an unknown \
         under a universal one: %s"
        (Formula.str_of phi)
  | Formula.Bind (Forall, _, body, _) ->
      check_universal pvs ~under_forall:true body
  | Formula.Bind (_, _, body, _) -> check_universal pvs ~under_forall body
  | Formula.BinaryOp (_, a, b, _) ->
      check_universal pvs ~under_forall a;
      check_universal pvs ~under_forall b
  | _ -> ()

(* the UCHC clauses whose premise is [phi] (in negation normal form) and whose
   conclusion is [conclusion] *)
(* a bound on the size of a printed premise, past which the system is
   refused rather than written (a reader would put the premise in clausal
   form, which multiplies its nested disjunctions) *)
let max_premise_size = 100_000

let uchc_clauses pvs vars conclusion phi =
  List.map (premise_splits pvs phi) ~f:(fun (vs, cs) ->
      List.iter cs ~f:(check_universal pvs ~under_forall:false);
      List.iter cs ~f:(fun c ->
          let n = Formula.ast_size c in
          if n > max_premise_size then
            refuse "a UCHC premise of %d nodes, more than %d" n max_premise_size);
      { vars = vars @ vs; premise = Formula.and_of cs; conclusion })

let kinds (muclp : Problem.t) =
  List.dedup_and_sort ~compare:Stdlib.compare
  @@ List.map muclp.preds ~f:(fun p ->
      match p.Pred.kind with
      | Predicate.Mu -> `Mu
      | Predicate.Nu -> `Nu
      | Predicate.MuOrNu -> `Either)

(* the fixpoint kind of a one-kind query: [`Nu] or [`Mu]; an equation of kind
   [MuOrNu] (either reading gives the same solution) takes the other
   equations' kind *)
let block_kind muclp =
  match List.filter (kinds muclp) ~f:(Poly.( <> ) `Either) with
  | [] | [ `Nu ] -> `Nu
  | [ `Mu ] -> `Mu
  | _ ->
      refuse
        "the query mixes least and greatest fixpoints, which no system of one \
         fixpoint states"

(* the query in negation normal form, its binders renamed apart, and with the
   one-point rule applied to its quantifiers ([OnePoint]: [exists x. x = e /\
   phi] is [phi[e/x]], and dually; an equivalence): a transition written as an
   existential successor fixed by an equation would otherwise put an [exists]
   above an unknown under a [forall], which no UCHC premise may hold *)
(* [exists xs. a \/ b] as [(exists xs. a) \/ (exists xs. b)], and
   [exists xs. rho_1 \/ ... \/ rho_n /\ phi] as [\/_i exists xs. rho_i /\ phi]
   (an equivalence) when the [rho_i] are free of unknowns, so that each
   [exists] meets its own equations and the one-point rule can apply: a
   game's transition written as a disjunction of updates, each fixing the
   successor by equations, under one existential over the successor *)
(* an atom bounding integer terms linearly: [t1 op t2], op one of = <= >= < >,
   over affine terms *)
let is_linear_bound phi =
  match phi with
  | Formula.Atom
      ( Atom.App
          ( Predicate.Psym (T_bool.Eq | T_int.(Leq | Geq | Lt | Gt)),
            [ t1; t2 ],
            _ ),
        _ ) ->
      AffineTerm.is_affine t1 && AffineTerm.is_affine t2
  | _ -> false

(* how many values a bounded existential may be enumerated over *)
let max_enumerated = 64

(* [Some (x, vs)]: a variable [x] of [xs], of sort Int, whose conjuncts among
   [cs] that mention [x] alone are linear bounds holding exactly at the values
   [vs] (at most [max_enumerated]).  A conjunction of linear bounds on one
   variable holds on an interval; it is checked false at -1000 and 1000 and
   decided (true or false) at every value between, so [vs] is all of it.  A
   game's choice among finitely many moves (a direction 0..10) is so bounded,
   and enumerating it lets each move's updates be fixed by equations. *)
let bounded_var xs cs =
  List.find_map xs ~f:(fun (x, s) ->
      if not (Term.is_int_sort s) then None
      else
        let own =
          List.filter cs ~f:(fun c ->
              Set.equal (Formula.fvs_of c) (Set.Poly.singleton x))
        in
        if List.is_empty own || not (List.for_all own ~f:is_linear_bound) then
          None
        else
          let at v =
            Evaluator.simplify
            @@ Formula.subst
                 (Map.Poly.singleton x (T_int.mk_int (Z.of_int v)))
                 (Formula.and_of own)
          in
          if not (Formula.is_false (at (-1000)) && Formula.is_false (at 1000))
          then None
          else
            let decided =
              List.map (List.range (-999) 1000) ~f:(fun v -> (v, at v))
            in
            if
              not
                (List.for_all decided ~f:(fun (_, f) ->
                     Formula.is_true f || Formula.is_false f))
            then None
            else
              let vs =
                List.filter_map decided ~f:(fun (v, f) ->
                    if Formula.is_true f then Some v else None)
              in
              if List.is_empty vs || List.length vs > max_enumerated then None
              else Some (x, vs))

(* a conjunct [g \/ x = e] of a transition: [Some (g, x, e)] when [g] is free
   of unknowns and of [xs], [x] is one of [xs] and [e] does not mention it *)
let guarded_update xs c =
  match disjuncts c with
  | [ a; b ] ->
      let bound = Set.Poly.of_list (List.map xs ~f:fst) in
      let upd phi =
        if not (Formula.is_eq phi) then None
        else
          let t1, t2, _ = Formula.let_eq phi in
          let as_var t =
            match t with
            | Term.Var (x, _, _) when Set.mem bound x -> Some x
            | _ -> None
          in
          match (as_var t1, as_var t2) with
          | Some x, _ when not (Set.mem (Term.fvs_of t2) x) -> Some (x, t2)
          | _, Some x when not (Set.mem (Term.fvs_of t1) x) -> Some (x, t1)
          | _ -> None
      in
      let guard g =
        Set.is_empty (Formula.pvs_of g)
        && Set.is_empty (Set.inter (Formula.fvs_of g) bound)
      in
      List.find_map
        [ (a, b); (b, a) ]
        ~f:(fun (g, u) ->
          if guard g then Option.map (upd u) ~f:(fun (x, e) -> (g, x, e))
          else None)
  | _ -> None

(* [(g \/ x = e1) /\ (not g \/ x = e2)] read as [x = ite(g, e2, e1)] (an
   equivalence): a counter's update guarded by the state, which would
   otherwise double the cases of every counter when distributed.  Returns the
   updates so found, as [(x, ite)], and the other conjuncts; the caller
   substitutes them (the one-point rule: [x] is bound and fixed by its
   equation), since the simplifier would turn [x = ite(...)] into an [ite]
   of equations, which no one-point rule reads *)
let pair_guarded_updates xs cs =
  let ups = List.map cs ~f:(guarded_update xs) in
  let key g = Formula.str_of (Evaluator.simplify g) in
  let used = Hash_set.Poly.create () in
  (* one pair per variable: a second pair for the same [x] stays among the
     conjuncts, as a constraint on the value the first fixes *)
  let fixed = Hash_set.Poly.create () in
  let paired =
    List.filter_mapi ups ~f:(fun i u ->
        match u with
        | Some (g, x, e1)
          when (not (Hash_set.mem used i)) && not (Hash_set.mem fixed x) ->
            List.find_mapi ups ~f:(fun j u' ->
                match u' with
                | Some (g', x', e2)
                  when j > i
                       && (not (Hash_set.mem used j))
                       && Ident.tvar_equal x x'
                       && String.equal (key (Formula.mk_neg g)) (key g') ->
                    Hash_set.add used i;
                    Hash_set.add used j;
                    Hash_set.add fixed x;
                    Some (x, T_bool.mk_if_then_else (T_bool.of_formula g) e2 e1)
                | _ -> None)
        | _ -> None)
  in
  (paired, List.filteri cs ~f:(fun i _ -> not (Hash_set.mem used i)))

(* The two bounds of this converter, each a refusal rather than a cut:
   - [max_distributed] (10,000): the update combinations [distribute_exists]
     multiplies out under one existential.  A game with many independent
     choices (one counter game: ten counters, each with its own update
     disjunction) made gigabytes of formulas and exhausted 8 GB; past the bound
     the existential is left as it is, and is refused later if it stands above
     an unknown under a universal.  The enumeration and the update pairing
     above come first, and bring that game within the bound.
   - [max_premise_size] (100,000 nodes): the size of one printed premise, past
     which the system is refused; a reader puts a premise in clausal form,
     which multiplies its nested disjunctions again.
   Every file of the infinite-state game corpus that printed before the bounds
   prints within them. *)
let max_distributed = 10_000

(* [exists xs. phi] with the binders [phi] does not mention dropped, and no
   quantifier at all when none is left ([Formula.exists]).  Used at every
   existential [distribute_exists] meets, and where one has just been
   distributed over a disjunction: [exists xs. a \/ b] is [(exists xs. a) \/
   (exists xs. b)], and each disjunct keeps only the binders it reads, since
   [exists x. phi] is [phi] when [x] is not free in [phi] (every sort is
   non-empty).  An equivalence of first-order logic at every interpretation of
   the unknowns, so every fixpoint is unchanged.  A game's move that leaves a
   successor variable unconstrained (it is read only in another move's
   disjunct, or nowhere once [instantiate_dead_args] has replaced the argument
   it was passed as) would otherwise keep an existential over it above the
   unknown of the move that ignores it. *)
let exists_used xs phi = Formula.exists xs phi

let rec distribute_exists phi =
  match phi with
  | Formula.Bind (Exists, xs, Formula.Bind (Exists, ys, body, _), _)
    when List.for_all ys ~f:(fun (y, _) ->
             not (List.exists xs ~f:(fun (x, _) -> Ident.tvar_equal x y))) ->
      (* nested existentials as one block, so that a bound on an outer
         variable is seen among the inner body's conjuncts (only when no inner
         variable shadows an outer one) *)
      distribute_exists (Formula.mk_bind Exists (xs @ ys) body)
  | Formula.Bind (Exists, xs, body, _)
    when let fvs = Formula.fvs_of body in
         List.exists xs ~f:(fun (x, _) -> not (Set.mem fvs x)) ->
      (* the binders the body does not mention dropped first ([exists_used]);
         each round removes one at least, so this terminates *)
      distribute_exists (exists_used xs body)
  | Formula.Bind (Exists, xs, body, _) -> (
      let body = distribute_exists body in
      match bounded_var xs (conjuncts body) with
      | Some (x, vs) ->
          (* [exists x. phi] over the values [x] can take *)
          let rest =
            List.filter xs ~f:(fun (y, _) -> not (Ident.tvar_equal x y))
          in
          Formula.or_of
          @@ List.map vs ~f:(fun v ->
              distribute_exists
                (Formula.exists rest
                   (Evaluator.simplify
                      (Formula.subst
                         (Map.Poly.singleton x (T_int.mk_int (Z.of_int v)))
                         body))))
      | None -> (
          let updates, cs' = pair_guarded_updates xs (conjuncts body) in
          let fixed = Set.Poly.of_list (List.map updates ~f:fst) in
          let sub = Map.Poly.of_alist_exn updates in
          (* an update may read another's variable: substitute until no fixed
         variable is left (the updates of a transition read only the current
         state, so one round suffices; one round per update covers a chain).
         A cyclic set of updates leaves a fixed variable behind, and is not
         used: dropping its binder would free it *)
          let rec close phi n =
            if Set.is_empty (Set.inter (Formula.fvs_of phi) fixed) then Some phi
            else if n = 0 then None
            else close (Formula.subst sub phi) (n - 1)
          in
          let closed =
            if List.is_empty updates then None
            else close (Formula.and_of cs') (List.length updates + 1)
          in
          match closed with
          | Some phi ->
              distribute_exists
                (Formula.exists
                   (List.filter xs ~f:(fun (y, _) -> not (Set.mem fixed y)))
                   phi)
          | None -> (
              let cs = conjuncts body in
              let body = Formula.and_of cs in
              if List.length (disjuncts body) > 1 then
                (* [exists xs. a \/ b] is [(exists xs. a) \/ (exists xs. b)] *)
                Formula.or_of
                @@ List.map (disjuncts body) ~f:(fun d ->
                    distribute_exists (exists_used xs d))
              else if
                (* the product of the update choices; past the bound the existential
           is left as it is (and is refused later, if it stands above an
           unknown under a universal), instead of multiplying out: one game's
           encoding made gigabytes of formulas here *)
                List.fold cs ~init:1 ~f:(fun n c ->
                    match c with
                    | Formula.BinaryOp (Or, _, _, _)
                      when Set.is_empty (Formula.pvs_of c) ->
                        Int.min (max_distributed + 1)
                          (n * List.length (disjuncts c))
                    | _ -> n)
                > max_distributed
              then Formula.mk_bind Exists xs body
              else
                match
                  List.findi cs ~f:(fun _ c ->
                      match c with
                      | Formula.BinaryOp (Or, _, _, _) ->
                          Set.is_empty (Formula.pvs_of c)
                      | _ -> false)
                with
                | None -> Formula.mk_bind Exists xs body
                | Some (i, d) ->
                    let rest = List.filteri cs ~f:(fun j _ -> j <> i) in
                    Formula.or_of
                    @@ List.map (disjuncts d) ~f:(fun di ->
                        distribute_exists
                          (exists_used xs (Formula.and_of (di :: rest)))))))
  | Formula.Bind (b, xs, body, _) ->
      Formula.mk_bind b xs (distribute_exists body)
  | Formula.BinaryOp (And, a, b, _) ->
      Formula.mk_and (distribute_exists a) (distribute_exists b)
  | Formula.BinaryOp (Or, a, b, _) ->
      Formula.mk_or (distribute_exists a) (distribute_exists b)
  | _ -> phi

(* every equation whose body mentions no unknown substituted into the others
   and dropped (unfolding a definition that is not recursive: an equivalence,
   whatever its fixpoint kind); a game's terminal state is written so, and an
   existential over its arguments would otherwise stand above an unknown *)
let inline_constant_preds (muclp : Problem.t) =
  let pvs = Set.Poly.of_list (List.map muclp.preds ~f:(fun p -> p.Pred.name)) in
  let consts, rest =
    List.partition_tf muclp.preds ~f:(fun p ->
        not (has_unknown pvs p.Pred.body))
  in
  if List.is_empty consts then muclp
  else
    let psub =
      Map.Poly.of_alist_exn
      @@ List.map consts ~f:(fun p -> (p.Pred.name, (p.Pred.args, p.Pred.body)))
    in
    Problem.make
      (List.map rest ~f:(fun p ->
           { p with Pred.body = Formula.subst_preds psub p.Pred.body }))
      (Formula.subst_preds psub muclp.query)

(* A constant of sort [s], for the arguments [instantiate_dead_args] fixes;
   [None] for a sort it leaves alone. *)
let constant_of_sort s =
  if Term.is_int_sort s then Some (T_int.zero ())
  else if Term.is_real_sort s then Some (T_real.rzero ())
  else if Term.is_bool_sort s then
    Some (T_bool.of_formula (Formula.mk_false ()))
  else None

(* [phi] with the argument at every position [(p, i)] of [dead] of every
   application of an unknown [p] replaced by the constant of its sort *)
let instantiate_at dead phi =
  Formula.map_atom phi ~f:(function
    | Atom.App (Predicate.Var (p, sorts), args, info) ->
        let args =
          List.mapi (List.zip_exn args sorts) ~f:(fun i (t, s) ->
              if Set.mem dead (Ident.name_of_pvar p, i) then
                Option.value_exn (constant_of_sort s)
              else t)
        in
        Formula.mk_atom (Atom.mk_app ~info (Predicate.Var (p, sorts)) args)
    | atm -> Formula.mk_atom atm)

(* The dead arguments: the largest set [D] of argument positions [(P, i)]
   (of a sort [constant_of_sort] has a constant for) such that, once every
   application's arguments at the positions of [D] are replaced by constants,
   the body of [P] no longer mentions its [i]-th parameter [x_i].  So [x_i] is
   read only to be passed on at a position of [D]: a game state's variable
   that some locations never look at and only carry along.  Computed from all
   positions down, removing a position whose parameter is still mentioned
   until none is.

   CLAIM (exactness).  For every relation [rho] that is constant in the
   positions of [D] (whether [P(.., v, ..)] holds does not depend on [v] at a
   position of [D]), each body's value under [rho] equals that of its
   instantiated body, which does not read [x_i] for [(P, i)] in [D]; so the
   equations' operator maps such interpretations to such interpretations.  The
   empty and the full relations are constant in [D], and so is any union or
   intersection of relations constant in [D]; the least and the greatest fixpoints are
   the limits of the operator's iteration from those (Kleene / Knaster-Tarski,
   transfinitely), hence constant in [D], and so is every fixpoint of a nested
   block taken the same way.  At that solution each application [P(.., t, ..)]
   equals [P(.., c, ..)] for [(P, i)] in [D], so replacing the arguments in
   every body and in the query changes neither the solution nor the query's
   value: an equivalence, for least and greatest fixpoints alike.

   Why it is wanted.  A game whose moves leave a variable unconstrained (the
   successor [d'] of a move to a location that ignores [d]) quantifies the
   successor existentially above the unknown under the opponent's universal;
   the instantiated application no longer reads it, and the existential is
   then dropped ([exists_used]) instead of being refused. *)
let instantiate_dead_args (muclp : Problem.t) =
  let positions =
    Set.Poly.of_list
    @@ List.concat_map muclp.preds ~f:(fun p ->
        List.filter_mapi p.Pred.args ~f:(fun i (_, s) ->
            Option.map (constant_of_sort s) ~f:(fun _ ->
                (Ident.name_of_pvar p.Pred.name, i))))
  in
  let rec fix dead =
    let live =
      Set.filter dead ~f:(fun (name, i) ->
          match
            List.find muclp.preds ~f:(fun p ->
                String.equal (Ident.name_of_pvar p.Pred.name) name)
          with
          | None -> true
          | Some p ->
              let x, _ = List.nth_exn p.Pred.args i in
              Set.mem (Formula.fvs_of (instantiate_at dead p.Pred.body)) x)
    in
    if Set.is_empty live then dead else fix (Set.diff dead live)
  in
  let dead = fix positions in
  if Set.is_empty dead then muclp
  else
    Problem.make
      (List.map muclp.preds ~f:(fun p ->
           { p with Pred.body = instantiate_at dead p.Pred.body }))
      (instantiate_at dead muclp.query)

let prepare (muclp : Problem.t) =
  let nnf (m : Problem.t) =
    Problem.make
      (List.map m.preds ~f:(fun p ->
           { p with Pred.body = Formula.nnf_of p.Pred.body }))
      (Formula.nnf_of m.query)
  in
  nnf @@ Problem.simplify @@ OnePoint.problem_with_real
  @@ Problem.map_formula distribute_exists
  @@ nnf @@ instantiate_dead_args @@ inline_constant_preds
  @@ Problem.aconv_tvar muclp

let unknowns_of (muclp : Problem.t) =
  List.map muclp.preds ~f:(fun p -> (p.Pred.name, List.map ~f:snd p.Pred.args))

let echc_of_nu (muclp : Problem.t) =
  let pvs = Set.Poly.of_list (List.map muclp.preds ~f:(fun p -> p.Pred.name)) in
  let rules =
    List.concat_map muclp.preds ~f:(fun p ->
        echc_clauses pvs p.Pred.args
          (Formula.mk_atom @@ Atom.pvar_app_of_senv p.Pred.name p.Pred.args)
          p.Pred.body)
  in
  let facts = echc_clauses pvs [] (Formula.mk_true ()) muclp.query in
  (rules @ facts, unknowns_of muclp)

let uchc_of_mu (muclp : Problem.t) =
  let pvs = Set.Poly.of_list (List.map muclp.preds ~f:(fun p -> p.Pred.name)) in
  let rules =
    List.concat_map muclp.preds ~f:(fun p ->
        uchc_clauses pvs p.Pred.args
          (Formula.mk_atom @@ Atom.pvar_app_of_senv p.Pred.name p.Pred.args)
          p.Pred.body)
  in
  let goals = uchc_clauses pvs [] (Formula.mk_false ()) muclp.query in
  (rules @ goals, unknowns_of muclp)

(* [of_muclp target muclp]: the system, or [Refused reason] *)
let of_muclp target (muclp : Problem.t) =
  let kind = block_kind muclp in
  let direct =
    match (target, kind) with ECHC, `Nu | UCHC, `Mu -> true | _ -> false
  in
  let muclp = prepare (if direct then muclp else Util.get_dual muclp) in
  let clauses, unknowns =
    match target with ECHC -> echc_of_nu muclp | UCHC -> uchc_of_mu muclp
  in
  (* direct ECHC of nu: sat iff valid; direct UCHC of mu: sat iff invalid; a
     dual flips the query's verdict *)
  let sat_iff_valid = match target with ECHC -> direct | UCHC -> not direct in
  { clauses; unknowns; sat_iff_valid }
