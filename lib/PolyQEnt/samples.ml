(* Refuting a system of polynomial quantified entailments by finitely many
   of its instances (counterexample-guided instantiation).

   The system is [S = exists c. /\_k phi_k(c) /\ /\_j forall x_j. Phi_j(c, x_j)]
   over unknowns [c] (template coefficients) and, per entailment [j], its
   universals [x_j] of sort Int or Real.  For a finite set [X_j] of values of
   [x_j] per entailment, the instantiation
   [S[X] = /\_k phi_k(c) /\ /\_j /\_{a in X_j} Phi_j(c, a)] is quantifier-free
   over [c].

   Fact used (finite refutation): if [S[X]] has no model over the declared
   sorts of [c], neither has [S], since every solution of [S] satisfies each
   instance at a point of the universals' declared domain.  So no
   certificate of any degree, by any back end, can answer [S]: an encoding by
   positivity certificates is then unsatisfiable too (each of its models
   gives values of [c] valid over the reals, hence over the integers, at
   every point).  This holds whatever the entailments' shape (integer
   universals, unknowns in premises, no boundedness), but it refutes the
   system, which is one choice of templates; it says nothing of the question
   the templates were built for.

   The loop ([refute]): solve [S[X]] (starting from [X] empty); on [unsat],
   confirm the refutation (below) and stop; on [sat], take the model's
   values [c_i] of the unknowns and check every entailment at [c_i] for
   validity; each one refuted gives a point [a] of its universals where
   [Phi_j(c_i, a)] is false, which joins [X_j]; repeat.  Progress: [c_i]
   satisfies every instance in [S[X]] and violates the new one, so it is
   never proposed again.  Termination is not guaranteed over infinite
   domains (the loop is the exchange method of semi-infinite programming), so
   the loop is bounded as part of the procedure, not by the clock:
   - at most [max_rounds] solutions of [S[X]];
   - at most [max_conjuncts] conjuncts in [S[X]] (instances plus the
     unknown-only constraints).  Each round adds up to one point per
     refuted entailment, so on a system of a few hundred entailments the
     instantiation grows by hundreds of conjuncts a round; such systems
     were measured to stay satisfiable for many rounds and then not to be
     decided at all, while the refutations found took tens of points, so a
     size bound ends the hopeless case after its first round and keeps the
     refutable ones;
   - only questions of linear arithmetic are asked: [S[X]] when every
     conjunct is a Boolean combination of linear comparisons, and an
     entailment's check at [c_i] only when it is linear in its universals.
     Decided from the formulas' shape before any call, since a non-linear
     [S[X]] (an unknown in a premise multiplying another) took minutes or
     did not return.  An entailment left unchecked contributes no point;
     that loses refutations, never soundness.

   Contract of [refute].  [Refuted] only when Z3 found [S[X]] unsatisfiable
   and, asked again in a different solver entry on the core alone (the
   instances the first answer named), found that subsystem unsatisfiable
   too; the core is a subsystem of [S[X]], so its unsatisfiability refutes
   [S] as above.  Every point is a value of its entailment's universals of
   the declared sort (an integer for Int, a rational for Real; a model value
   of any other form is not used).  [Open] in every other case, with the
   reason; an [Open] says nothing about [S].  Asks Z3 only; changes no
   global state. *)
open Core
open Ast
open Ast.LogicOld

type entailment = {
  universals : (Ident.tvar * Sort.t) list;
  body : Formula.t;  (** over the unknowns and [universals] *)
}

type outcome =
  | Refuted of {
      rounds : int;
      points : int;  (** [|X|] when refuted *)
      core : Formula.t list;  (** the confirmed unsatisfiable subsystem *)
    }
  | Open of { rounds : int; points : int; reason : string }

(* [v] if it is an integer or rational constant, the only values a point or
   an unknown's value is taken from *)
let rational_value (t : Term.t) =
  if T_int.is_int t || T_real.is_real t then Some t else None

let zero_of_sort (s : Sort.t) =
  if Stdlib.( = ) s T_int.SInt then Some (T_int.zero ())
  else if Stdlib.( = ) s T_real.SReal then Some (T_real.rzero ())
  else None

(* the value [model] gives [x] of sort [s]: a value the model leaves out is
   0 (every value satisfies the question then, so 0 does); [None] when the
   value is not an integer or rational constant *)
let value_in (model : model) (x, s) =
  match List.find model ~f:(fun ((y, _), _) -> Ident.tvar_equal x y) with
  | Some (_, Some t) -> rational_value t
  | Some (_, None) | None -> zero_of_sort s

(* [convex_in unknowns ~pos phi]: [phi] (when [pos], its negation when not),
   with every variable other than [unknowns] fixed to any number, defines a
   convex set of values of [unknowns] by its syntax: a comparison, a
   conjunction of such sets, or a disjunction (or implication) of which at
   most one side mentions an unknown, the others being then constant.  A
   disequality [a <> b] of unknowns is not convex; a negated [a = b] is one.
   [false] for any other connective that mentions an unknown (a binder, a
   let, [Iff], [Xor]): conservative, so [false] never claims convexity *)
let rec convex_in unknowns ~pos (phi : Formula.t) =
  let mentions phi =
    not (Set.is_empty (Set.inter (Formula.tvs_of phi) unknowns))
  in
  if not (mentions phi) then true
  else
    let disj phis =
      match List.filter phis ~f:(fun (p, _) -> mentions p) with
      | [] -> true
      | [ (p, pos) ] -> convex_in unknowns ~pos p
      | _ -> false
    in
    match phi with
    | Formula.Atom (Atom.(True _ | False _), _) -> true
    | Formula.Atom (Atom.App (Predicate.Psym T_bool.Eq, _, _), _) -> pos
    | Formula.Atom (Atom.App (Predicate.Psym T_bool.Neq, _, _), _) -> not pos
    | Formula.Atom
        ( Atom.App
            ( Predicate.Psym
                (T_int.(Leq | Geq | Lt | Gt) | T_real.(RLeq | RGeq | RLt | RGt)),
              _,
              _ ),
          _ ) ->
        true
    | Formula.UnaryOp (Formula.Not, p, _) -> convex_in unknowns ~pos:(not pos) p
    | Formula.BinaryOp (Formula.And, p1, p2, _) ->
        if pos then convex_in unknowns ~pos p1 && convex_in unknowns ~pos p2
        else disj [ (p1, false); (p2, false) ]
    | Formula.BinaryOp (Formula.Or, p1, p2, _) ->
        if pos then disj [ (p1, true); (p2, true) ]
        else convex_in unknowns ~pos p1 && convex_in unknowns ~pos p2
    | Formula.BinaryOp (Formula.Imply, p1, p2, _) ->
        if pos then disj [ (p1, false); (p2, true) ]
        else convex_in unknowns ~pos:true p1 && convex_in unknowns ~pos:false p2
    | _ -> false

(* [gate ~unknowns ents]: whether [refute] is asked on this system, decided
   from its shape before any solver call, with the reason.  Asked when every
   entailment's body is convex in the unknowns ([convex_in]), so that every
   instance is a convex set of values of the unknowns, or when every
   entailment has at most one universal.  Declined otherwise: an entailment
   whose premise mentions an unknown (a template used as a hypothesis) has
   instances [not premise(c, a) \/ conclusion(c, a)], which a model escapes
   by moving the premise off each new point.  Over two or more universals
   such systems were measured to stay satisfiable for tens of rounds and to
   end on the round, size or solver bound in most calls, after seconds to a
   minute each, where the encoding then answered [sat] within a second; the
   refutations the refuter does find on them are few.  The gate only
   chooses whether the refuter is asked: a declined call runs exactly as
   without the refuter.  The unknown-only constraints are not read: their
   shape did not separate the refuted calls from the open ones.

   What convexity buys, by Helly's theorem (E. Helly, "Ueber Mengen
   konvexer Koerper mit gemeinschaftlichen Punkten", Jahresbericht der DMV
   32, 175-176, 1923): for finitely many convex sets in [R^d], if every
   [d + 1] of them have a common point, all of them do.  With [d = |c|] and
   real unknowns:
   - an unsatisfiable [S[X]] (finitely many instances) has an unsatisfiable
     subsystem of at most [|c| + 1] instances, with no further condition;
   - an unsatisfiable [S] (one instance per point of the universals'
     domain, infinitely many over an infinite domain) is refuted by finitely
     many instances under a compactness condition, and need not be
     otherwise.  Helly's theorem holds for an infinite family of COMPACT
     convex sets, so it suffices that every instance and every unknown-only
     constraint is a closed convex set of values of the unknowns (no strict
     comparison of them) and that finitely many of them bound the unknowns:
     intersected with the compact set those few define, the instances have
     an empty intersection only if some [|c| + 1] of them do, and those
     with the bounding ones are a finite refutation of [S].  Without the
     condition no finite [X] need exist: the instances [c >= a] for every
     integer [a] (closed, unbounded), or [0 < c < 1/a] for every positive
     integer [a] (bounded, not closed), have no common point, while every
     finitely many of them have one.
   For integer unknowns the [d + 1] becomes [2^d] (J.-P. Doignon,
   "Convexity in cristallographical lattices", Journal of Geometry 3,
   71-85, 1973), under the same compactness condition for infinitely many
   instances (a compact set holds finitely many integer points).  The
   compactness condition is not checked here: the gate reads convexity
   only, and the loop's round and size bounds end a system that has no
   finite refutation, or one the loop does not reach. *)
let gate ~(unknowns : Ident.tvar Set.Poly.t) (ents : entailment list) =
  let n = List.length ents in
  let nonconvex =
    List.count ents ~f:(fun e -> not (convex_in unknowns ~pos:true e.body))
  in
  let widest =
    List.fold ents ~init:0 ~f:(fun m e -> max m (List.length e.universals))
  in
  if nonconvex = 0 then
    `Ask (sprintf "every entailment (%d) is convex in the unknowns" n)
  else if widest <= 1 then
    `Ask
      (sprintf
         "%d of %d entailment(s) not convex in the unknowns, each over at most \
          one universal"
         nonconvex n)
  else
    `Decline
      (sprintf
         "%d of %d entailment(s) not convex in the unknowns, and an entailment \
          has %d universals"
         nonconvex n widest)

let refute ~max_rounds ~max_conjuncts ~check_timeout_ms ~print ~fenv
    ~(unknowns : (Ident.tvar * Sort.t) list) ~(plain : Formula.t list)
    (ents : entailment list) =
  let ents = Array.of_list ents in
  (* [points.(j)]: the points of entailment [j], newest first *)
  let points = Array.map ents ~f:(fun _ -> []) in
  let total () =
    Array.fold points ~init:0 ~f:(fun n ps -> n + List.length ps)
  in
  let instance j (a : Term.t list) =
    let e = ents.(j) in
    Formula.subst
      (Map.Poly.of_alist_exn
         (List.map2_exn e.universals a ~f:(fun (x, _) v -> (x, v))))
      e.body
  in
  (* [S[X]], each conjunct with its label *)
  let system () =
    List.mapi plain ~f:(fun k phi -> (sprintf "c%d" k, phi))
    @ List.concat
        (Array.to_list
           (Array.mapi points ~f:(fun j ps ->
                List.mapi (List.rev ps) ~f:(fun i a ->
                    (sprintf "e%d_%d" j i, instance j a)))))
  in
  let timeout = Some check_timeout_ms in
  let rec round r =
    let open_ reason =
      print
        (lazy
          (sprintf "PQE samples: open after %d round(s), %d point(s): %s" r
             (total ()) reason));
      Open { rounds = r; points = total (); reason }
    in
    if r >= max_rounds then open_ "round bound"
    else
      let labelled = system () in
      if List.length labelled > max_conjuncts then open_ "size bound"
      else if
        not (List.for_all labelled ~f:(fun (_, phi) -> Native.linear_goal phi))
      then open_ "non-linear instantiation"
      else
        match
          Z3Smt.Z3interface.check_sat_unsat_core ~id:None ~timeout fenv
            (Map.Poly.of_alist_exn labelled)
        with
        | exception exn_ when not (Common.Timer.is_async exn_) ->
            open_ ("solver error: " ^ Exn.to_string exn_)
        | `Unsat core -> (
            let named =
              List.filter_map core
                ~f:(List.Assoc.find labelled ~equal:String.equal)
            in
            (* an empty or unreadable core: confirm on the whole system *)
            let core =
              if List.is_empty named then List.map labelled ~f:snd else named
            in
            match
              Z3Smt.Z3interface.check_sat ~timeout:(Some check_timeout_ms)
                ~id:None fenv core
            with
            | `Unsat ->
                print
                  (lazy
                    (sprintf
                       "PQE samples: refuted in %d round(s) by %d point(s); \
                        core of %d conjunct(s)"
                       (r + 1) (total ()) (List.length core)));
                Refuted { rounds = r + 1; points = total (); core }
            | _ -> open_ "core not confirmed"
            | exception exn_ when not (Common.Timer.is_async exn_) ->
                open_ "core not confirmed")
        | `Sat model -> (
            match
              Option.all
                (List.map unknowns ~f:(fun ((x, _) as xs) ->
                     Option.map (value_in model xs) ~f:(fun v -> (x, v))))
            with
            | None -> open_ "a model value that is not rational"
            | Some values ->
                let sub = Map.Poly.of_alist_exn values in
                let added = ref 0 in
                let full = ref false in
                Array.iteri ents ~f:(fun j e ->
                    if not !full then
                      let phi = Formula.subst sub e.body in
                      if Native.linear_goal phi then
                        match
                          Z3Smt.Z3interface.check_valid ~timeout ~id:None fenv
                            phi
                        with
                        | `Invalid m -> (
                            match
                              Option.all (List.map e.universals ~f:(value_in m))
                            with
                            | Some a ->
                                points.(j) <- a :: points.(j);
                                incr added;
                                if List.length plain + total () > max_conjuncts
                                then full := true
                            | None -> ())
                        | _ -> ()
                        | exception exn_ when not (Common.Timer.is_async exn_)
                          ->
                            ());
                if !added = 0 then open_ "no new point" else round (r + 1))
        | _ -> open_ "undecided"
  in
  round 0
