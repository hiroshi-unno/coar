(* Acceleration of the convex translation self-loops of a system of Horn
   clauses, for the strategy check of [Solver].

   A clause [P(xs) <= g(xs) /\ P(xs + d)] is a convex translation self-loop
   when [xs] are pairwise distinct integer variables (all the arguments of
   [P]), [d] is a vector of integer constants other than zero, and [g] is a
   conjunction of linear equations and (strict or non-strict) linear
   inequalities over [xs] -- up to conjuncts that the linear ones imply,
   which are dropped (the guard stays equivalent).  Its acceleration is the
   clause, with [k] a fresh
   integer variable,

     acc(c) := P(xs) <= k >= 1 /\ g(xs) /\ g(xs + (k-1)*d) /\ P(xs + k*d).

   Every interpretation that satisfies the loop satisfies its acceleration:
   [xs + i*d] for [0 <= i <= k-1] is a convex combination of the two ends at
   which [g] is asked, an affine function takes between them a value between
   its two end values, so every conjunct of [g] holds at each of the [k]
   points, and [k] instances of the loop then derive [P(xs)] from
   [P(xs + k*d)].  Conversely every chain of [k] loop steps is one instance of
   [acc(c)] (the guard holds at its first and last head), so [acc(c)] is the
   transitive closure of the loop.  This is the case of conditional
   acceleration in which the update is a translation, the "increase" and
   "decrease" accelerations of Frohn and Giesl, "Proving Non-Termination and
   Lower Runtime Bounds with LoAT (System Description)", IJCAR 2022, LNCS
   13385, Definitions 1-2.

   So a system with the accelerations added has exactly the models of the
   system without them, and a solver's satisfiability answer on one is an
   answer on the other.  What changes is the length of a refutation: a
   derivation in which the loop runs [m] times in a row needs one
   acceleration step instead, which is what lets a solver refute a check
   whose every refutation runs a loop [2^31] times.

   A refutation that uses an acceleration step with [k >= 2] is not a
   derivation of the original system (expanding the step means writing out
   [k] instances), so a caller that reads derivations as plays of the
   original clauses must not read it; [jumps] tells such a derivation from
   one whose every step is a step of the original system. *)

open Core
open Common.Ext
open Ast

(* An accelerated loop: the predicate (by name, as derivations name it), its
   translation vector, and whether an acceleration step with [k = 1] is an
   instance of a clause of the system ([exact]: the loop is one clause of
   the system, up to splitting its guard and substituting equations).  A
   loop composed by unfolding a cycle through other predicates, or by
   resolving away a second premise, is not exact: even its [k = 1] step
   skips nodes a derivation of the system would hold.  [extended]: found by
   [accelerate_extended] rather than read off one clause.  [source]: for an
   [exact] loop, the one clause one loop step instantiates, as [expand]
   writes an acceleration step out; [None] for a loop that is not exact.
   [free]: one flag per argument of [pred], [true] where the loop does not
   translate the argument but resets it to an affine function of the
   translated and unchanged arguments or replaces it by a fresh value (a
   translation-reset loop, [ext_accelerate] under [~nonconstant]); [step]
   is zero there, and nothing may read a step's change of a free argument
   as [k] times anything.  All [false] for a translation loop.  A loop with
   a free argument has [source = None] (writing one of its steps out needs
   the intermediate values of the free arguments, which the step does not
   record), and its acceleration takes [k >= 2], so with [exact] a [k = 1]
   step of its predicate is a step of the system's own clause. *)
type loop = {
  pred : string;
  step : Z.t list;
  exact : bool;
  extended : bool;
  source : source option;
  free : bool list;
}

(* The clause of the system one step of an exact loop instantiates.
   [stated] is the clause universally closed, in the form a derivation
   states a clause: [forall senv. B1 /\ ... /\ Bn /\ phi => P(heads)], with
   no unknown in [phi]; [premises] the predicates of [B1 ... Bn] by name, in
   that order, the loop's own premise at position [self] and no other premise
   of the loop's predicate or two of one predicate; [heads] the head's
   variables, one per argument of [P], distinct; [guard] a formula implied by
   the clause's constraint that holds at the first state of every instance of
   the loop's acceleration and also at its last state, read only to tell
   apart loops of one predicate whose steps are parallel. *)
and source = {
  stated : LogicOld.Formula.t;
  premises : string list;
  self : int;
  heads : Ident.tvar list;
  guard : LogicOld.Formula.t;
}

(* [affine t]: [t] as [(coefficients, constant)] when [t] is built from
   integer literals, integer variables, [+], [-], negation and multiplication
   in which one side has no variable; [None] otherwise.  Zero coefficients
   are dropped, so a term with no variable has an empty map. *)
let rec affine (t : LogicOld.Term.t) =
  let open LogicOld in
  let norm m = Map.Poly.filter m ~f:(fun c -> not (Z.equal c Z.zero)) in
  let add (m1, c1) (m2, c2) =
    ( norm
        (Map.Poly.merge m1 m2 ~f:(fun ~key:_ -> function
           | `Left c | `Right c -> Some c
           | `Both (a, b) -> Some Z.(a + b))),
      Z.(c1 + c2) )
  in
  let scale n (m, c) = (norm (Map.Poly.map m ~f:(fun a -> Z.(n * a))), Z.(n * c)) in
  match t with
  | Term.FunApp (T_int.Int n, [], _) -> Some (Map.Poly.empty, n)
  | Term.Var (x, T_int.SInt, _) -> Some (Map.Poly.singleton x Z.one, Z.zero)
  | Term.FunApp (T_int.Add, [ a; b ], _) ->
      Option.map2 (affine a) (affine b) ~f:add
  | Term.FunApp (T_int.Sub, [ a; b ], _) ->
      Option.map2 (affine a) (affine b) ~f:(fun a b -> add a (scale Z.minus_one b))
  | Term.FunApp (T_int.Neg, [ a ], _) -> Option.map (affine a) ~f:(scale Z.minus_one)
  | Term.FunApp (T_int.Mul, [ a; b ], _) -> (
      match (affine a, affine b) with
      | Some (ma, ca), Some b when Map.Poly.is_empty ma -> Some (scale ca b)
      | Some a, Some (mb, cb) when Map.Poly.is_empty mb -> Some (scale cb a)
      | _ -> None)
  | _ -> None

(* [convex_literal xs phi]: [phi] is a literal of a convex guard over the
   variables [xs]: [true], or an equation or a strict or non-strict
   inequality between linear integer terms over [xs], possibly negated, with
   a negated equation (a disequation) excluded. *)
let convex_literal xs phi =
  let open LogicOld in
  let linear_over t =
    match affine t with
    | Some (m, _) -> List.for_all (Map.Poly.keys m) ~f:(Set.mem xs)
    | None -> false
  in
  let ineq = function
    | T_int.(Leq | Geq | Lt | Gt) -> true
    | _ -> false
  in
  match phi with
  | Formula.Atom (Atom.True _, _) -> true
  | Formula.Atom (Atom.App (Predicate.Psym sym, [ a; b ], _), _)
    when ineq sym || Stdlib.(sym = T_bool.Eq) ->
      linear_over a && linear_over b
  | Formula.UnaryOp (Not, Formula.Atom (Atom.App (Predicate.Psym sym, [ a; b ], _), _), _)
    when ineq sym ->
      linear_over a && linear_over b
  | _ -> false

let k_var = Ident.Tvar "acc#k"

(* The budget of each implication asked to drop a non-convex conjunct of a
   loop's guard; the questions are small quantifier-free linear integer
   formulas over the loop's arguments. *)
let implied_timeout_ms = 2000

(* [accelerate_formula exi_senv (uni_senv, phi)]: [Some (loop, acc)] when the
   clause [phi] (universally closed over [uni_senv]) is a convex translation
   self-loop, [acc] its acceleration as a clause over [uni_senv] and [k]
   (canonical, as [Clause.of_old_clause] builds it);
   [None] otherwise, including on any shape this reader does not take apart.
   The fresh variable is the fixed name [acc#k], so an identical check gives
   an identical accelerated system; a clause that already binds that name is
   not accelerated.  [trace] is told why a clause whose head and premise
   apply one predicate is not accelerated. *)
let accelerate_formula ?(trace = fun _ -> ()) exi_senv (uni_senv, phi) =
  let open LogicOld in
  if Map.Poly.mem uni_senv k_var then None
  else
    try
      (* a [case] with a literal selector is its selected branch; the
         checks' ranking strategies carry such terms *)
      let old =
        Logic.ExtTerm.to_old_fml exi_senv uni_senv
          (Logic.select_constant_cases phi)
      in
      let disj = Formula.disjuncts_list_of (Formula.nnf_of old) in
      let pos, neg, pure =
        List.partition3_map disj ~f:(function
          | Formula.Atom (Atom.App (Predicate.Var (p, _), args, _), _) ->
              `Fst (p, args)
          | Formula.UnaryOp
              (Not, Formula.Atom (Atom.App (Predicate.Var (p, _), args, _), _), _)
            ->
              `Snd (p, args)
          | phi -> `Trd phi)
      in
      match (pos, neg) with
      | [ (p, hargs) ], [ (q, bargs) ]
        when String.equal (Ident.name_of_pvar p) (Ident.name_of_pvar q)
             && List.length hargs = List.length bargs -> (
          let xs =
            List.map hargs ~f:(function
              | Term.Var (x, T_int.SInt, _) -> Some x
              | _ -> None)
            |> Option.all
          in
          let no why =
            trace
              (Printf.sprintf "self-loop of %s not accelerated: %s"
                 (Ident.name_of_pvar p) why);
            None
          in
          match xs with
          | None -> no "an argument of the head is not an integer variable"
          | Some xs -> (
              let xset = Set.Poly.of_list xs in
              if Set.length xset <> List.length xs then no "repeated head variable"
              else
                (* each body argument is its head variable plus a constant *)
                let step =
                  List.map2_exn xs bargs ~f:(fun x t ->
                      match affine t with
                      | Some (m, c)
                        when Map.Poly.length m = 1
                             && Option.value_map (Map.Poly.find m x) ~default:false
                                  ~f:(Z.equal Z.one) ->
                          Some c
                      | _ -> None)
                  |> Option.all
                in
                match step with
                | None -> no "a body argument is not its head variable plus a constant"
                | Some step when List.for_all step ~f:(Z.equal Z.zero) -> no "zero step"
                | Some _ when not (List.for_all pure ~f:(fun phi -> Set.is_empty (Formula.pvs_of phi))) ->
                    (* a non-clausal formula (a named disjunction's
                       definition, a conjunction under a disjunction) leaves
                       an application of an unknown inside what this reader
                       takes as the pure part; it is not a clause of the
                       shape read here, and is decided from its shape before
                       any question to Z3 *)
                    no "an unknown inside the constraint (not a clause)"
                | Some step ->
                    (* The guard is the negated pure part.  Its conjuncts
                       that are not convex literals (a negated disjunction
                       of a strategy's violations leaves conjunctions and
                       disjunctions) are dropped when the convex ones imply
                       each of them, which leaves an equivalent guard; when
                       one is not shown implied the clause is not
                       accelerated.  Each implication is a quantifier-free
                       question to Z3 within [implied_timeout_ms]; a timeout
                       or unknown only declines the loop. *)
                    let convex, rest =
                      List.partition_tf
                        (Formula.conjuncts_list_of
                           (Formula.nnf_of
                              (Formula.mk_neg (Formula.or_of pure))))
                        ~f:(convex_literal xset)
                    in
                    let guard = Formula.and_of convex in
                    match
                      List.find rest ~f:(fun r ->
                          Result.is_error
                            (VerdictValidation.valid
                               ~timeout_ms:implied_timeout_ms
                               (Formula.mk_imply guard r)))
                    with
                    | Some r ->
                        no
                          (Printf.sprintf
                             "a guard conjunct not shown implied: %s"
                             (Formula.str_of r))
                    | None ->
                      let sorts = List.map xs ~f:(fun _ -> T_int.SInt) in
                      let app args = Atom.mk_pvar_app p sorts args in
                      let source =
                        {
                          stated =
                            Formula.mk_forall_if_bounded
                              (Map.Poly.to_alist
                                 (Map.Poly.map uni_senv
                                    ~f:Logic.ExtTerm.to_old_sort))
                              (Formula.mk_imply
                                 (Formula.and_of
                                    [
                                      Formula.mk_atom (app bargs);
                                      Formula.mk_neg (Formula.or_of pure);
                                    ])
                                 (Formula.mk_atom (app hargs)));
                          premises = [ Ident.name_of_pvar p ];
                          self = 0;
                          heads = xs;
                          guard;
                        }
                      in
                      let k = Term.mk_var k_var T_int.SInt in
                      let shifted by =
                        Map.Poly.of_alist_exn
                        @@ List.filter_map (List.zip_exn xs step) ~f:(fun (x, d) ->
                               if Z.equal d Z.zero then None
                               else
                                 Some
                                   ( x,
                                     T_int.mk_add
                                       (Term.mk_var x T_int.SInt)
                                       (T_int.mk_mul by (T_int.mk_int d)) ))
                      in
                      let last = shifted (T_int.mk_sub k (T_int.one ())) in
                      let body_args =
                        List.map2_exn xs step ~f:(fun x d ->
                            if Z.equal d Z.zero then Term.mk_var x T_int.SInt
                            else
                              T_int.mk_add
                                (Term.mk_var x T_int.SInt)
                                (T_int.mk_mul k (T_int.mk_int d)))
                      in
                      (* the clause P(xs) \/ ~P(xs + k*d) \/ k <= 0
                         \/ ~g(xs) \/ ~g(xs + (k-1)*d) *)
                      let pure =
                        Formula.or_of
                          [
                            Formula.mk_atom (T_int.mk_leq k (T_int.zero ()));
                            Formula.mk_neg guard;
                            Formula.mk_neg (Formula.subst last guard);
                          ]
                      in
                      Some
                        ( {
                            pred = Ident.name_of_pvar p;
                            step;
                            exact = true;
                            extended = false;
                            source = Some source;
                            free = List.map step ~f:(fun _ -> false);
                          },
                          Clause.of_old_clause
                            ( Map.Poly.set uni_senv ~key:k_var
                                ~data:Logic.IntTerm.SInt,
                              Set.Poly.singleton (app hargs),
                              Set.Poly.singleton (app body_args),
                              pure ) )))
      | _ -> None
    with exn when not (Common.Timer.is_async exn) ->
      trace ("a clause not read: " ^ Exn.to_string exn);
      None

(* ---- The extended acceleration: loops reached by unfolding and
   normalising clauses ----

   [accelerate_formula] takes a loop only when it is one clause of the
   system with variable head arguments, constant steps and a convex guard.
   A check also loops through cycles of several predicates (a named
   disjunction [Dsj] between a predicate and its own premise), with a step
   that is a frame variable which the guard fixes to a constant
   ([D = 1 \/ D = -1] and [A + D]), and with guard conjuncts over arguments
   the loop does not change that are not convex.  The procedure below turns
   such a cycle into translation self-loops by steps that each map a
   consequence of the system to a consequence of the system:

   (1) clausal form: each formula whose clausal form has at most
       [ext_max_formula_clauses] clauses is read as its Horn clauses (the
       clauses are equivalent to the formula; a formula with more is not
       read, which only loses loops);
   (2) unfolding: from a predicate [P], resolve the premise of [P]'s
       strongly connected component with each clause of its predicate,
       along at most [ext_max_cycle] clauses until [P] comes back (the
       resolvent of two clauses is a consequence of the pair, whichever of
       several clauses of the premise's predicate is used); a clause with
       several premises of the component keeps one and resolves each other
       with a clause of its predicate that has no premise of the component;
   (3) split and substitution: a disjunctive guard conjunct (and a
       disequation [a <> b] over the integers, read as [a < b \/ a > b])
       splits the clause into one clause per disjunct, which together have
       the clause's models; an equation [y = s] of the guard with [y] a
       variable not in the head, of coefficient 1 or -1, substitutes [s] for
       [y] everywhere and is dropped, which re-parametrises the clause; an
       equation fixing a head variable to a constant substitutes the
       constant into the premise's arguments, which denote the same fact
       wherever the guard holds;
   (4) the result [P(xs) <= g /\ f /\ F /\ P(xs + d)] is a translation
       self-loop when every [d_i] is a constant and [d <> 0]; [g] the guard
       conjuncts that are linear (in)equalities, [f] the other guard
       conjuncts and [F] the other premises, both of which may mention only
       the arguments with [d_i = 0] and the variables outside the head.
       Its acceleration

         P(xs) <= k >= 1 /\ g(xs) /\ g(xs + (k-1)*d) /\ f /\ F /\ P(xs + k*d)

       is satisfied by every model of the loop: with the variables outside
       the head held fixed, [g] is convex in [xs], so it holds at each of
       the [k] points [xs + i*d] between the two ends at which it is asked;
       [f] and [F] read nothing the loop changes, so they hold at each point
       as at the first; and [k] instances of the loop derive [P(xs)].

   So every clause added is a consequence of the system and the system with
   them has exactly the system's models.  The closure is the whole
   transitive closure of the loop only for a loop of one clause; an
   unfolded loop covers the derivations through the clauses it unfolded.
   Every step is decided from the formulas' shapes; no solver is asked.
   Unfolding and splitting are bounded ([ext_max_cycle],
   [ext_max_paths_per_pred], [ext_max_paths], [ext_max_cubes],
   [ext_max_loops]); a bound reached only leaves loops unaccelerated. *)

let ext_max_formula_clauses = 64
let ext_max_cycle = 3
let ext_max_paths_per_pred = 200
let ext_max_paths = 4000
let ext_max_cubes = 16
let ext_max_loops = 64
let ext_max_exits = 3
let ext_max_combos = 6

type ext_atom = {
  p : Ident.pvar;
  sorts : LogicOld.Sort.t list;
  args : LogicOld.Term.t list;
}

(* a definite Horn clause [head <= guard /\ body] over the variables of
   [senv]; [guard] a list of conjuncts *)
type ext_clause = {
  senv : (Ident.tvar, LogicOld.Sort.t) Map.Poly.t;
  head : ext_atom;
  body : ext_atom list;
  guard : LogicOld.Formula.t list;
}

(* [horn_clauses_of exi_senv chc]: the definite clauses of the clausal form
   of each formula of [chc] whose clausal form has at most
   [ext_max_formula_clauses] clauses; every clause returned is implied by
   the formula it comes from. *)
let horn_clauses_of exi_senv chc =
  let open LogicOld in
  let atom_of = function
    | Atom.App (Predicate.Var (p, sorts), args, _) -> Some { p; sorts; args }
    | _ -> None
  in
  Set.to_list (PCSP.Problem.formulas_of chc)
  |> List.concat_map ~f:(fun (uni_senv, phi) ->
      try
        let phi = Logic.BoolTerm.nnf_of (Logic.select_constant_cases phi) in
        if
          Logic.BoolTerm.cnf_clause_bound exi_senv uni_senv phi
          > ext_max_formula_clauses
        then []
        else
          Set.to_list (Logic.BoolTerm.cnf_of exi_senv uni_senv phi)
          |> List.filter_map ~f:(fun (ps, ns, pure) ->
              if Set.length ps <> 1 then None
              else
                let _, ps, ns, pure =
                  Clause.to_old_clause exi_senv (uni_senv, ps, ns, pure)
                in
                match
                  ( atom_of (Set.choose_exn ps),
                    Option.all (List.map (Set.to_list ns) ~f:atom_of) )
                with
                | Some head, Some body
                  when Set.is_empty (Formula.pvs_of pure) ->
                    Some
                      {
                        senv = Map.Poly.map uni_senv ~f:Logic.ExtTerm.to_old_sort;
                        head;
                        body;
                        guard =
                          Formula.conjuncts_list_of
                            (Formula.nnf_of (Formula.mk_neg pure));
                      }
                | _ -> None)
      with exn when not (Common.Timer.is_async exn) -> [])

(* [term_of_affine (m, c)]: the integer term [sum_x m(x)*x + c] *)
let term_of_affine (m, c) =
  let open LogicOld in
  let mono (x, a) =
    if Z.equal a Z.one then Term.mk_var x T_int.SInt
    else T_int.mk_mul (T_int.mk_int a) (Term.mk_var x T_int.SInt)
  in
  match Map.Poly.to_alist m with
  | [] -> T_int.mk_int c
  | m0 :: ms ->
      let t = List.fold ms ~init:(mono m0) ~f:(fun t mo -> T_int.mk_add t (mono mo)) in
      if Z.equal c Z.zero then t else T_int.mk_add t (T_int.mk_int c)

(* [eq_affine lit]: [Some (m, c)] when [lit] is an equation [a = b] between
   linear integer terms with [a - b] affine as [(m, c)] *)
let eq_affine lit =
  let open LogicOld in
  match lit with
  | Formula.Atom (Atom.App (Predicate.Psym T_bool.Eq, [ a; b ], _), _) ->
      affine (T_int.mk_sub a b)
  | _ -> None

(* [bool_value t]: [Some b] when [t] is the Boolean literal [b] *)
let bool_value t =
  let open LogicOld in
  if T_bool.is_true t then Some true
  else if T_bool.is_false t then Some false
  else None

(* [as_equation lit]: [lit] as an equation atom when it is equivalent to one
   by its shape alone, [lit] itself otherwise:
     [not (a != b)]                      becomes [a = b],
     [not (a = c)] and [a != c],
       for a Boolean literal [c]          become  [a = not c],
   and the same with the Boolean literal on the left.  Each rewrite is an
   equivalence over every model (a Boolean term has exactly two values), so
   a conjunction of literals keeps its models when every conjunct is
   rewritten.  The readings below that take only equation atoms (the
   elimination of a local's defining equation and the reading of a head
   argument the guard pins to a constant) then see the equations a guard
   states in these other forms. *)
let as_equation lit =
  let open LogicOld in
  let eq a b = Formula.mk_atom (T_bool.mk_eq a b) in
  let flip c = T_bool.make (not c) in
  match lit with
  | Formula.UnaryOp
      (Not, Formula.Atom (Atom.App (Predicate.Psym T_bool.Neq, [ a; b ], _), _), _)
    ->
      eq a b
  | Formula.UnaryOp
      (Not, Formula.Atom (Atom.App (Predicate.Psym T_bool.Eq, [ a; b ], _), _), _)
  | Formula.Atom (Atom.App (Predicate.Psym T_bool.Neq, [ a; b ], _), _) -> (
      match (bool_value a, bool_value b) with
      | _, Some c -> eq a (flip c)
      | Some c, None -> eq (flip c) b
      | None, None -> lit)
  | _ -> lit

(* [pinned_bool lit]: [Some (v, c)] when [lit] is an equation between a
   variable [v] and a Boolean literal [c], in either order *)
let pinned_bool lit =
  let open LogicOld in
  match lit with
  | Formula.Atom (Atom.App (Predicate.Psym T_bool.Eq, [ a; b ], _), _) -> (
      match (a, b) with
      | Term.Var (v, _, _), c when Option.is_some (bool_value c) -> Some (v, c)
      | c, Term.Var (v, _, _) when Option.is_some (bool_value c) -> Some (v, c)
      | _ -> None)
  | _ -> None

(* [step_of fixed (x, s) t]: [Some d] when the premise argument [t] at the
   position of the head variable [x] (of sort [s]) is [x] moved by the
   constant [d] once the head variables that [fixed] maps to constants are
   substituted on both sides ([d = 0] for a non-integer argument that is [x]
   itself, or the Boolean literal that [x] is fixed to).  Sound for a loop
   whose guard entails [v = fixed(v)] for every [v] in [fixed]: under the
   guard [t] and [x + d] denote the same value. *)
let step_of fixed (x, s) t =
  let open LogicOld in
  match s with
  | T_int.SInt -> (
      match
        affine (Term.subst fixed (T_int.mk_sub t (Term.mk_var x T_int.SInt)))
      with
      | Some (m, c) when Map.Poly.is_empty m -> Some c
      | _ -> None)
  | _ -> (
      match t with
      | Term.Var (y, _, _) when Ident.tvar_equal x y -> Some Z.zero
      | _ -> (
          match (Map.Poly.find fixed x, bool_value (Term.subst fixed t)) with
          | Some c, Some b
            when Option.equal Bool.equal (bool_value c) (Some b) ->
              Some Z.zero
          | _ -> None))

(* [cubes_of guard]: the guard's disjunctive form as a list of conjunct
   lists, splitting each disjunctive conjunct and each integer disequation;
   [None] beyond [ext_max_cubes] cubes.  The disjunction of the cubes is
   equivalent to the conjunction of [guard]. *)
let cubes_of guard =
  let open LogicOld in
  let int_lin t = Option.is_some (affine t) in
  let alternatives lit =
    let diseq a b =
      if int_lin a && int_lin b then
        Some
          [
            [ Formula.mk_atom (T_int.mk_lt a b) ];
            [ Formula.mk_atom (T_int.mk_gt a b) ];
          ]
      else None
    in
    match lit with
    | Formula.Atom (Atom.App (Predicate.Psym T_bool.Neq, [ a; b ], _), _)
    | Formula.UnaryOp
        (Not, Formula.Atom (Atom.App (Predicate.Psym T_bool.Eq, [ a; b ], _), _), _)
      -> (
        match diseq a b with Some alts -> alts | None -> [ [ lit ] ])
    | _ -> (
        match Formula.disjuncts_list_of lit with
        | [] -> [ [ lit ] ]
        | [ _ ] -> [ [ lit ] ]
        | ds -> List.map ds ~f:Formula.conjuncts_list_of)
  in
  List.fold guard ~init:(Some [ [] ]) ~f:(fun acc lit ->
      Option.bind acc ~f:(fun cubes ->
          let alts = alternatives lit in
          if List.length cubes * List.length alts > ext_max_cubes then None
          else
            Some
              (List.concat_map cubes ~f:(fun c ->
                   List.map alts ~f:(fun a -> c @ a)))))

(* The accelerations of translation-reset loops, read only under
   [~nonconstant].  A self-loop [P(xs) <= g /\ f /\ F /\ P(xs')] whose every
   argument is translated by a constant ([`Trans d], [d = 0] for an
   argument the loop leaves unchanged), reset to an affine function of the
   translated and unchanged arguments ([`Reset t]: it reads no reset or
   havocked argument), or replaced by a fresh value ([`Havoc w]: [w] occurs
   nowhere else in the clause), with [g] the guard's conjunction of linear
   literals and [f], [F] the conjuncts and premises that read only unchanged
   arguments and local variables.  Two closed forms, each satisfied by every
   model of the loop and, with the loop, its [k]-fold composition:

   - no havoc: with [s(0) = xs] and, for [i >= 1], [s(i)] the state whose
     translated arguments are [xs + i*d] and whose reset arguments are their
     terms at the translated arguments of [s(i-1)], [s(i)] is affine in [i]
     from [i = 1] on (the reset terms read no reset argument), so a linear
     literal that holds at [s(1)] and [s(k-1)] holds at every [s(i)]
     between, and
       [P(xs) <= k >= 2 /\ g(s(0)) /\ g(s(1)) /\ g(s(k-1)) /\ f /\ F /\ P(s(k))];
   - all non-translated arguments havocked: with [h] a conjunction of
     linear (in)equalities equivalent over the integers to [exists ys. g]
     ([ys] the havocked arguments), [h] holds at every translated state
     between two at which it holds, each such state then has values of
     [ys] that meet [g], and
       [P(xs) <= k >= 2 /\ g /\ h(xs + d) /\ h(xs + (k-1)*d) /\ f /\ F
                /\ P(xs + k*d with ys := ws)].

   [k = 1] is the loop itself, which the system already holds.  The locals
   (variables of the guard and premises that are no argument) take one
   value for every step, as in the translation case: the result is then
   the part of the composition whose steps share their locals, still a
   consequence.  A loop with some arguments reset and others havocked, a
   reset that reads a reset argument ([y |-> y + x]: its closure is not
   linear), and a havoc whose projection is not found exactly by the
   procedure below are declined.  These are the finite-monoid affine loops
   of Boigelot (TCS 309, 2003) and Finkel and Leroux (FSTTCS 2002) in the
   endpoint form a CHC solver is handed. *)

let ext_max_projection_literals = 64

(* [fm_literal phi]: a convex literal over integer terms as [`Lit (m, c,
   is_eq)], meaning [m.x + c = 0] when [is_eq] and [m.x + c <= 0]
   otherwise (a strict inequality between integer terms is a non-strict one
   with the constant moved by one); [`True] for [true]; [None] for any
   other shape. *)
let fm_literal phi =
  let open LogicOld in
  let d a b = affine (T_int.mk_sub a b) in
  let le a b = Option.map (d a b) ~f:(fun (m, c) -> `Lit (m, c, false)) in
  let lt a b = Option.map (d a b) ~f:(fun (m, c) -> `Lit (m, Z.(c + one), false)) in
  match phi with
  | Formula.Atom (Atom.True _, _) -> Some `True
  | Formula.Atom (Atom.App (Predicate.Psym sym, [ a; b ], _), _) -> (
      match sym with
      | T_bool.Eq -> Option.map (d a b) ~f:(fun (m, c) -> `Lit (m, c, true))
      | T_int.Leq -> le a b
      | T_int.Lt -> lt a b
      | T_int.Geq -> le b a
      | T_int.Gt -> lt b a
      | _ -> None)
  | Formula.UnaryOp (Not, Formula.Atom (Atom.App (Predicate.Psym sym, [ a; b ], _), _), _)
    -> (
      match sym with
      | T_int.Leq -> lt b a
      | T_int.Lt -> le b a
      | T_int.Geq -> lt a b
      | T_int.Gt -> le a b
      | _ -> None)
  | _ -> None

(* [project_out ys lits]: [Ok lits'] with [lits'] free of the integer
   variables [ys] and, over the integers, equivalent to [exists ys. lits]
   (literals as [fm_literal] reads them, all variables integer); [Error why]
   when the elimination below is not exact.  Each [y] is eliminated in
   turn: by an equation with coefficient [+-1] on [y], substituted into
   every other literal (exact: the equation fixes [y]); otherwise, when
   every literal with [y] is an inequality with coefficient [+-1] on it,
   by adding each upper bound [y + u <= 0] to each lower bound [-y + l <= 0]
   (exact over the integers: [l] and [-u] are integer-valued, so an integer
   [y] with [l <= y <= -u] exists iff [l + u <= 0]).  A coefficient of
   another size on [y] declines, as does a result past
   [ext_max_projection_literals] literals. *)
let project_out ys lits =
  let norm m = Map.Poly.filter m ~f:(fun c -> not (Z.equal c Z.zero)) in
  let comb (m1, c1, e1) a (m2, c2, _) =
    ( norm
        (Map.Poly.merge m1 m2 ~f:(fun ~key:_ -> function
           | `Left c -> Some c
           | `Right c -> Some Z.(a * c)
           | `Both (x, y) -> Some Z.(x + (a * y)))),
      Z.(c1 + (a * c2)),
      e1 )
  in
  let coef y (m, _, _) = Option.value (Map.Poly.find m y) ~default:Z.zero in
  let unit a = Z.equal a Z.one || Z.equal a Z.minus_one in
  List.fold ys ~init:(Ok lits) ~f:(fun acc y ->
      Result.bind acc ~f:(fun lits ->
          let with_y, without =
            List.partition_tf lits ~f:(fun l -> not (Z.equal (coef y l) Z.zero))
          in
          match
            List.find with_y ~f:(fun ((_, _, is_eq) as l) -> is_eq && unit (coef y l))
          with
          | Some l0 ->
              let a0 = coef y l0 in
              Ok
                (without
                @ List.filter_map with_y ~f:(fun l ->
                    if phys_equal l l0 then None
                    else Some (comb l Z.(neg (coef y l) * a0) l0)))
          | None ->
              if List.exists with_y ~f:(fun (_, _, is_eq) -> is_eq) then
                Error "an equation with a non-unit coefficient on a havocked argument"
              else if List.exists with_y ~f:(fun l -> not (unit (coef y l))) then
                Error "an inequality with a non-unit coefficient on a havocked argument"
              else
                let uppers, lowers =
                  List.partition_tf with_y ~f:(fun l -> Z.equal (coef y l) Z.one)
                in
                if
                  List.length without + (List.length uppers * List.length lowers)
                  > ext_max_projection_literals
                then Error "too many literals in the projection"
                else
                  Ok
                    (without
                    @ List.concat_map uppers ~f:(fun u ->
                        List.map lowers ~f:(fun l -> comb u Z.one l)))))

(* [nonconstant_kinds ~sort_of ~is_head xs targs fixed cube others]: how one
   step of the composed clause [p(xs) <= cube /\ others /\ p(targs)] changes
   each argument, for a clause the translation reading declined ([targs]
   after the equation elimination, with the head variables [fixed] that the
   cube equates with constants substituted): [`Trans d] when the argument
   moves by the constant [d] once those head variables are substituted on
   both sides (the cube keeps the equations, so they hold at every state
   the acceleration asks the guard at), [`Havoc w] and [`Reset t] as in the
   comment above.  [Error why] when some argument is none of these or the
   step both resets and havocs. *)
let nonconstant_kinds ~sort_of ~is_head xs targs fixed cube (others : ext_atom list)
    =
  let open LogicOld in
  let trans = List.map2_exn xs targs ~f:(step_of fixed) in
  let translated v =
    List.exists2_exn xs trans ~f:(fun (x, _) d ->
        Ident.tvar_equal x v && Option.is_some d)
  in
  let elsewhere =
    Set.Poly.union_list
      (List.map cube ~f:Formula.tvs_of
      @ List.concat_map others ~f:(fun a -> List.map a.args ~f:Term.tvs_of))
  in
  let occurrences v = List.count targs ~f:(fun t -> Set.mem (Term.tvs_of t) v) in
  let kinds =
    List.map3_exn xs targs trans ~f:(fun (_, s) t d ->
        match d with
        | Some d -> Ok (`Trans d)
        | None -> (
            match t with
            | Term.Var (w, _, _)
              when (not (is_head w))
                   && (not (Set.mem elsewhere w))
                   && occurrences w = 1
                   && (not (Ident.tvar_equal w k_var))
                   && Option.is_some (sort_of w) ->
                Ok (`Havoc w)
            | _ -> (
                match (s, affine t) with
                | T_int.SInt, Some (m, _)
                  when List.for_all (Map.Poly.keys m) ~f:translated ->
                    Ok (`Reset t)
                | _ -> Error "a step is not a constant, a reset or a havoc")))
  in
  match Result.all kinds with
  | Error _ as e -> e
  | Ok kinds ->
      if
        List.exists kinds ~f:(function `Reset _ -> true | _ -> false)
        && List.exists kinds ~f:(function `Havoc _ -> true | _ -> false)
      then Error "a step that both resets and havocs"
      else Ok kinds

(* [free_acceleration ~sort_of p psorts xs kinds cube others]: [Ok (step,
   free, acc)] with [acc] the closed form above of the loop [p(xs) <= cube
   /\ others /\ p(xs')] whose arguments change as [kinds] says (at least one
   [`Reset] or [`Havoc]); [Error why] when it is not one. *)
let free_acceleration ~sort_of p psorts xs kinds cube (others : ext_atom list) =
  let open LogicOld in
  let step = List.map kinds ~f:(function `Trans d -> d | `Reset _ | `Havoc _ -> Z.zero) in
  let free = List.map kinds ~f:(function `Trans _ -> false | `Reset _ | `Havoc _ -> true) in
  if List.for_all step ~f:(Z.equal Z.zero) then Error "zero step"
  else
    let heads = Set.Poly.of_list (List.map xs ~f:fst) in
    let vars =
      Set.Poly.union_list
        (List.map cube ~f:Formula.tvs_of
        @ List.concat_map others ~f:(fun a -> List.map a.args ~f:Term.tvs_of))
    in
    let locals = Set.diff vars heads in
    let unchanged =
      Set.union locals
        (Set.Poly.of_list
           (List.filter_map (List.zip_exn xs kinds) ~f:(fun ((x, _), kd) ->
                match kd with
                | `Trans d when Z.equal d Z.zero -> Some x
                | _ -> None)))
    in
    let convex, rest =
      List.partition_tf cube ~f:(convex_literal (Set.union heads locals))
    in
    let havocs = List.filter_map kinds ~f:(function `Havoc w -> Some w | _ -> None) in
    let var_sorts =
      (Set.to_list locals @ havocs)
      |> List.map ~f:(fun v -> Option.map (sort_of v) ~f:(fun s -> (v, s)))
      |> Option.all
    in
    if
      not
        (List.for_all rest ~f:(fun l -> Set.is_subset (Formula.tvs_of l) ~of_:unchanged))
    then Error "a non-convex guard conjunct reads a changed argument"
    else if
      not
        (List.for_all others ~f:(fun a ->
             List.for_all a.args ~f:(fun t -> Set.is_subset (Term.tvs_of t) ~of_:unchanged)))
    then Error "another premise reads a changed argument"
    else if Set.mem locals k_var then Error "the fresh variable is taken"
    else
      match var_sorts with
      | None -> Error "a variable of unknown sort"
      | Some var_sorts -> (
          let k = Term.mk_var k_var T_int.SInt in
          (* the translated arguments moved by [by] steps *)
          let shift by =
            Map.Poly.of_alist_exn
            @@ List.filter_map (List.zip_exn xs kinds) ~f:(fun ((x, _), kd) ->
                match kd with
                | `Trans d when not (Z.equal d Z.zero) ->
                    Some
                      ( x,
                        T_int.mk_add (Term.mk_var x T_int.SInt)
                          (T_int.mk_mul by (T_int.mk_int d)) )
                | _ -> None)
          in
          let guard = Formula.and_of convex in
          let k_minus n = T_int.mk_sub k (T_int.mk_int (Z.of_int n)) in
          let parts =
            if List.exists kinds ~f:(function `Reset _ -> true | _ -> false) then
              (* [s(i)], [i >= 1]: the translated arguments at [i], each
                 reset argument its term at the translated arguments of
                 [i - 1] *)
              let state prev i =
                Map.Poly.merge (shift i)
                  (Map.Poly.of_alist_exn
                  @@ List.filter_map (List.zip_exn xs kinds) ~f:(fun ((y, _), kd) ->
                      match kd with
                      | `Reset t -> Some (y, Term.subst (shift prev) t)
                      | _ -> None))
                  ~f:(fun ~key:_ -> function
                    | `Left t | `Right t -> Some t
                    | `Both (t, _) -> Some t)
              in
              Ok
                ( [
                    Formula.mk_neg
                      (Formula.subst (state (T_int.zero ()) (T_int.one ())) guard);
                    Formula.mk_neg (Formula.subst (state (k_minus 2) (k_minus 1)) guard);
                  ],
                  List.map2_exn xs kinds ~f:(fun (x, s) kd ->
                      match kd with
                      | `Trans d when Z.equal d Z.zero -> Term.mk_var x s
                      | `Trans d ->
                          T_int.mk_add (Term.mk_var x T_int.SInt)
                            (T_int.mk_mul k (T_int.mk_int d))
                      | `Reset t -> Term.subst (shift (k_minus 1)) t
                      | `Havoc w -> Term.mk_var w s) )
            else
              let ys =
                List.filter_map (List.zip_exn xs kinds) ~f:(fun ((x, _), kd) ->
                    match kd with `Havoc _ -> Some x | _ -> None)
              in
              match
                Option.all (List.map convex ~f:fm_literal)
                |> Option.map ~f:(List.filter_map ~f:(function `True -> None | `Lit l -> Some l))
              with
              | None -> Error "a guard literal not read as a linear integer literal"
              | Some lits -> (
                  match project_out ys lits with
                  | Error why -> Error why
                  | Ok h ->
                      let h =
                        Formula.and_of
                          (List.map h ~f:(fun (m, c, is_eq) ->
                               let t = term_of_affine (m, c) in
                               if is_eq then Formula.eq t (T_int.zero ())
                               else Formula.mk_atom (T_int.mk_leq t (T_int.zero ()))))
                      in
                      Ok
                        ( [
                            Formula.mk_neg (Formula.subst (shift (T_int.one ())) h);
                            Formula.mk_neg (Formula.subst (shift (k_minus 1)) h);
                          ],
                          List.map2_exn xs kinds ~f:(fun (x, s) kd ->
                              match kd with
                              | `Trans d when Z.equal d Z.zero -> Term.mk_var x s
                              | `Trans d ->
                                  T_int.mk_add (Term.mk_var x T_int.SInt)
                                    (T_int.mk_mul k (T_int.mk_int d))
                              | `Havoc w -> Term.mk_var w s
                              | `Reset t -> t) ))
          in
          match parts with
          | Error why -> Error why
          | Ok (asked, body_args) ->
              let app args = Atom.mk_pvar_app p psorts args in
              let pure =
                Formula.or_of
                  ([
                     Formula.mk_atom (T_int.mk_leq k (T_int.one ()));
                     Formula.mk_neg guard;
                     Formula.mk_neg (Formula.and_of rest);
                   ]
                  @ asked)
              in
              let uni_senv =
                Map.Poly.of_alist_reduce ~f:(fun a _ -> a)
                  (((k_var, Logic.IntTerm.SInt)
                   :: List.map xs ~f:(fun (x, s) -> (x, Logic.ExtTerm.of_old_sort s)))
                  @ List.map var_sorts ~f:(fun (v, s) -> (v, Logic.ExtTerm.of_old_sort s)))
              in
              Ok
                ( step,
                  free,
                  Clause.of_old_clause
                    ( uni_senv,
                      Set.Poly.singleton
                        (app (List.map xs ~f:(fun (x, s) -> Term.mk_var x s))),
                      Set.Poly.of_list
                        (app body_args
                        :: List.map others ~f:(fun a -> Atom.mk_pvar_app a.p a.sorts a.args)),
                      pure ) ))

(* [ext_accelerate ~trace ~sort_of ~nonconstant p xs guard targs others ~exact]: the
   accelerations of the composed clause [p(xs) <= guard /\ others /\
   p(targs)], one per cube of the guard that steps 3-4 of the procedure
   above take to a translation self-loop.  [xs] are distinct variables with
   their sorts; [sort_of] gives the sort of every other variable.  Each
   cube's conjuncts that state an equation in another form ([as_equation])
   are read as that equation first.  A head variable the cube fixes to a
   constant (an integer equation with coefficient one, or a Boolean literal)
   is substituted on both sides of its step: the translation reading takes
   it as unchanged when its premise argument then equals the constant.
   With [~nonconstant], a cube whose step is still not a constant
   translation is read again ([nonconstant_kinds]), and a loop that resets
   or havocs some arguments gets the closed form of a translation-reset
   loop ([free_acceleration]).  Without it the result is the translation
   reading's alone. *)
let ext_accelerate ~trace ~sort_of ~nonconstant p psorts xs guard targs
    (others : ext_atom list) ~exact =
  let open LogicOld in
  let is_head v = List.exists xs ~f:(fun (x, _) -> Ident.tvar_equal x v) in
  let no why =
    trace
      (Printf.sprintf "unfolded loop of %s not accelerated: %s"
         (Ident.name_of_pvar p) why);
    None
  in
  (* For an exact loop, the composed clause itself as a derivation states
     it, before the guard is split and equations substituted: it is one
     clause of the system with its head variables renamed to [xs] (a head
     argument that is not a variable equated with its [xs] in the guard),
     so an instance of it is an instance of that clause.  [None] when a
     variable's sort is unknown or two premises share a predicate (the
     premises of an instance are then not told apart by predicate). *)
  let stated_source =
    if not exact then None
    else
      let heads = Set.Poly.of_list (List.map xs ~f:fst) in
      let vars =
        Set.Poly.union_list
          (List.map guard ~f:Formula.tvs_of
          @ List.map targs ~f:Term.tvs_of
          @ List.concat_map others ~f:(fun a -> List.map a.args ~f:Term.tvs_of))
      in
      match
        Set.to_list (Set.diff vars heads)
        |> List.map ~f:(fun v -> Option.map (sort_of v) ~f:(fun s -> (v, s)))
        |> Option.all
      with
      | None -> None
      | Some local_sorts ->
          let names =
            Ident.name_of_pvar p
            :: List.map others ~f:(fun a -> Ident.name_of_pvar a.p)
          in
          if List.contains_dup names ~compare:String.compare then None
          else
            let atom (a : ext_atom) =
              Formula.mk_atom (Atom.mk_pvar_app a.p a.sorts a.args)
            in
            Some
              ( Formula.mk_forall_if_bounded (xs @ local_sorts)
                  (Formula.mk_imply
                     (Formula.and_of
                        ((atom { p; sorts = psorts; args = targs }
                         :: List.map others ~f:atom)
                        @ guard))
                     (Formula.mk_atom
                        (Atom.mk_pvar_app p psorts
                           (List.map xs ~f:(fun (x, s) -> Term.mk_var x s))))),
                names )
  in
  match cubes_of guard with
  | None ->
      ignore (no "too many disjuncts in the guard");
      []
  | Some cubes ->
      List.filter_map cubes ~f:(fun cube ->
          try
            if
              List.exists cube ~f:(function
                | Formula.Atom (Atom.False _, _) -> true
                | _ -> false)
            then None
            else
              (* read the conjuncts that state an equation in another form
                 as that equation (an equivalence, so the cube keeps its
                 models), before the readings that take equation atoms *)
              let normalised =
                List.count cube ~f:(fun lit -> not (phys_equal (as_equation lit) lit))
              in
              let cube = List.map cube ~f:as_equation in
              if normalised > 0 then
                trace
                  (Printf.sprintf "cube of %s normalised: %d literal(s) read as equations"
                     (Ident.name_of_pvar p) normalised);
              (* substitute away the equations defining a variable outside
                 the head *)
              let rec elim n cube targs others =
                if n <= 0 then (cube, targs, others)
                else
                  let pick =
                    List.find_mapi cube ~f:(fun i lit ->
                        match eq_affine lit with
                        | Some ((m, c) as _af) ->
                            Map.Poly.to_alist m
                            |> List.find_map ~f:(fun (v, coef) ->
                                if
                                  (not (is_head v))
                                  && (Z.equal coef Z.one
                                     || Z.equal coef Z.minus_one)
                                then
                                  let s = Z.neg coef in
                                  Some
                                    ( i,
                                      v,
                                      term_of_affine
                                        ( Map.Poly.map (Map.Poly.remove m v)
                                            ~f:(fun a -> Z.mul s a),
                                          Z.mul s c ) )
                                else None)
                        | None -> None)
                  in
                  match pick with
                  | None -> (cube, targs, others)
                  | Some (i, v, s) ->
                      let sub = Map.Poly.singleton v s in
                      elim (n - 1)
                        (List.filteri cube ~f:(fun j _ -> j <> i)
                        |> List.map ~f:(Formula.subst sub))
                        (List.map targs ~f:(Term.subst sub))
                        (List.map others ~f:(fun (a : ext_atom) ->
                             { a with args = List.map a.args ~f:(Term.subst sub) }))
              in
              let cube, targs, others = elim (List.length cube) cube targs others in
              (* a head variable the guard fixes to a constant *)
              let fixed =
                List.filter_map cube ~f:(fun lit ->
                    match eq_affine lit with
                    | Some (m, c) when Map.Poly.length m = 1 -> (
                        match Map.Poly.to_alist m with
                        | [ (v, coef) ]
                          when is_head v
                               && (Z.equal coef Z.one || Z.equal coef Z.minus_one) ->
                            Some (v, T_int.mk_int (Z.mul (Z.neg coef) c))
                        | _ -> None)
                    | None -> (
                        match pinned_bool lit with
                        | Some (v, c) when is_head v -> Some (v, c)
                        | _ -> None)
                    | _ -> None)
                |> Map.Poly.of_alist_reduce ~f:(fun a _ -> a)
              in
              let targs0 = targs in
              let targs = List.map targs ~f:(Term.subst fixed) in
              (* a fixed head reads as translated by [d] when its premise
                 argument is [fixed(x) + d] (both sides substituted, sound
                 because the cube keeps the equation); the translation
                 reading takes it only with [d = 0], since with [d <> 0] the
                 next step's guard asks the equation of a value it no longer
                 has, so the loop takes at most one step *)
              let pinned_kept = ref 0 in
              let step =
                List.map3_exn xs targs targs0 ~f:(fun (x, s) t t0 ->
                    match step_of fixed (x, s) t with
                    | Some d when Map.Poly.mem fixed x ->
                        if Z.equal d Z.zero then (
                          (* counted where the reading without the fixed
                             heads declined: an integer head (its premise
                             argument minus [x] read [x]), or a non-integer
                             head whose premise argument is not [x] *)
                          (match (s, t0) with
                          | T_int.SInt, _ -> incr pinned_kept
                          | _, Term.Var (y, _, _) when Ident.tvar_equal x y -> ()
                          | _ -> incr pinned_kept);
                          Some d)
                        else None
                    | r -> r)
                |> Option.all
              in
              if Option.is_some step && !pinned_kept > 0 then
                trace
                  (Printf.sprintf
                     "loop of %s read with %d fixed argument(s) unchanged"
                     (Ident.name_of_pvar p) !pinned_kept);
              let translation step =
                if List.for_all step ~f:(Z.equal Z.zero) then no "zero step"
                else (
                  let heads = Set.Poly.of_list (List.map xs ~f:fst) in
                  let vars =
                    Set.Poly.union_list
                      (List.map cube ~f:Formula.tvs_of
                      @ List.concat_map others ~f:(fun a ->
                          List.map a.args ~f:Term.tvs_of))
                  in
                  let locals = Set.diff vars heads in
                  let unchanged =
                    Set.union locals
                      (Set.Poly.of_list
                         (List.filter_map (List.zip_exn xs step)
                            ~f:(fun ((x, _), d) ->
                              if Z.equal d Z.zero then Some x else None)))
                  in
                  let convex, rest =
                    List.partition_tf cube ~f:(convex_literal (Set.union heads locals))
                  in
                  let local_sorts =
                    Set.to_list locals
                    |> List.map ~f:(fun v -> Option.map (sort_of v) ~f:(fun s -> (v, s)))
                    |> Option.all
                  in
                  if
                    not
                      (List.for_all rest ~f:(fun l ->
                           Set.is_subset (Formula.tvs_of l) ~of_:unchanged))
                  then no "a non-convex guard conjunct reads a changed argument"
                  else if
                    not
                      (List.for_all others ~f:(fun a ->
                           List.for_all a.args ~f:(fun t ->
                               Set.is_subset (Term.tvs_of t) ~of_:unchanged)))
                  then no "another premise reads a changed argument"
                  else if Set.mem locals k_var then no "the fresh variable is taken"
                  else
                    match local_sorts with
                    | None -> no "a variable of unknown sort"
                    | Some local_sorts ->
                        let k = Term.mk_var k_var T_int.SInt in
                        let shifted by =
                          Map.Poly.of_alist_exn
                          @@ List.filter_map (List.zip_exn xs step)
                               ~f:(fun ((x, _), d) ->
                                 if Z.equal d Z.zero then None
                                 else
                                   Some
                                     ( x,
                                       T_int.mk_add
                                         (Term.mk_var x T_int.SInt)
                                         (T_int.mk_mul by (T_int.mk_int d)) ))
                        in
                        let guard = Formula.and_of convex in
                        let last = shifted (T_int.mk_sub k (T_int.one ())) in
                        let body_args =
                          List.map (List.zip_exn xs step) ~f:(fun ((x, s), d) ->
                              if Z.equal d Z.zero then Term.mk_var x s
                              else
                                T_int.mk_add
                                  (Term.mk_var x T_int.SInt)
                                  (T_int.mk_mul k (T_int.mk_int d)))
                        in
                        let app args = Atom.mk_pvar_app p psorts args in
                        let pure =
                          Formula.or_of
                            [
                              Formula.mk_atom (T_int.mk_leq k (T_int.zero ()));
                              Formula.mk_neg guard;
                              Formula.mk_neg (Formula.subst last guard);
                              Formula.mk_neg (Formula.and_of rest);
                            ]
                        in
                        let uni_senv =
                          Map.Poly.of_alist_reduce ~f:(fun a _ -> a)
                            (((k_var, Logic.IntTerm.SInt)
                             :: List.map xs ~f:(fun (x, s) ->
                                    (x, Logic.ExtTerm.of_old_sort s)))
                            @ List.map local_sorts ~f:(fun (v, s) ->
                                  (v, Logic.ExtTerm.of_old_sort s)))
                        in
                        let source =
                          Option.map stated_source ~f:(fun (stated, premises) ->
                              {
                                stated;
                                premises;
                                self = 0;
                                heads = List.map xs ~f:fst;
                                guard = Formula.and_of (convex @ rest);
                              })
                        in
                        Some
                          ( {
                              pred = Ident.name_of_pvar p;
                              step;
                              exact;
                              extended = true;
                              source;
                              free = List.map step ~f:(fun _ -> false);
                            },
                            Clause.of_old_clause
                              ( uni_senv,
                                Set.Poly.singleton
                                  (app (List.map xs ~f:(fun (x, s) -> Term.mk_var x s))),
                                Set.Poly.of_list
                                  (app body_args
                                  :: List.map others ~f:(fun a ->
                                         Atom.mk_pvar_app a.p a.sorts a.args)),
                                pure ) ))
              in
              match step with
              | Some step -> translation step
              | None when not nonconstant -> no "a step is not a constant"
              | None -> (
                  match
                    nonconstant_kinds ~sort_of ~is_head xs targs fixed cube others
                  with
                  | Error why -> no why
                  | Ok kinds -> (
                      match
                        Option.all
                          (List.map kinds ~f:(function
                            | `Trans d -> Some d
                            | `Reset _ | `Havoc _ -> None))
                      with
                      | Some step -> translation step
                      | None -> (
                          match
                            free_acceleration ~sort_of p psorts xs kinds cube
                              others
                          with
                          | Error why -> no why
                          | Ok (step, free, clause) ->
                              Some
                                ( {
                                    pred = Ident.name_of_pvar p;
                                    step;
                                    exact;
                                    extended = true;
                                    source = None;
                                    free;
                                  },
                                  clause ))))
          with exn when not (Common.Timer.is_async exn) ->
            no ("not read: " ^ Exn.to_string exn))

(* [accelerate_extended ?trace exi_senv chc]: the loops of [chc] reached by
   steps 1-4 of the procedure above, each with its acceleration (a clause
   over fresh variables named [acc#x<i>], [acc#v<n>] and [acc#k], numbered
   in a fixed order, so an identical check gives identical clauses).
   Contract: every clause returned is satisfied by every model of [chc]
   (it is a consequence of clauses of [chc]); at most [ext_max_loops]. *)
let accelerate_extended ?(trace = fun _ -> ()) ?(nonconstant = false) exi_senv
    chc =
  let open LogicOld in
  let clauses =
    Common.PhaseTime.with_phase "horn-clauses" (fun () ->
        horn_clauses_of exi_senv chc)
  in
  let by_head = Hashtbl.Poly.create () in
  List.iter (List.rev clauses) ~f:(fun c ->
      Hashtbl.add_multi by_head ~key:(Ident.name_of_pvar c.head.p) ~data:c);
  let clauses_of q = Option.value (Hashtbl.find by_head q) ~default:[] in
  let succ v =
    List.concat_map (clauses_of v) ~f:(fun c ->
        List.map c.body ~f:(fun a -> Ident.name_of_pvar a.p))
    |> List.dedup_and_sort ~compare:String.compare
  in
  let nodes =
    List.dedup_and_sort ~compare:String.compare
      (List.concat_map clauses ~f:(fun c ->
           Ident.name_of_pvar c.head.p
           :: List.map c.body ~f:(fun a -> Ident.name_of_pvar a.p)))
  in
  (* Tarjan's strongly connected components *)
  let index = Hashtbl.Poly.create () and low = Hashtbl.Poly.create () in
  let on_stack = Hashtbl.Poly.create () and comp = Hashtbl.Poly.create () in
  let stack = ref [] and counter = ref 0 in
  let rec visit v =
    Hashtbl.set index ~key:v ~data:!counter;
    Hashtbl.set low ~key:v ~data:!counter;
    incr counter;
    stack := v :: !stack;
    Hashtbl.set on_stack ~key:v ~data:();
    List.iter (succ v) ~f:(fun w ->
        match Hashtbl.find index w with
        | None ->
            visit w;
            Hashtbl.set low ~key:v
              ~data:(min (Hashtbl.find_exn low v) (Hashtbl.find_exn low w))
        | Some iw ->
            if Hashtbl.mem on_stack w then
              Hashtbl.set low ~key:v ~data:(min (Hashtbl.find_exn low v) iw));
    if Hashtbl.find_exn low v = Hashtbl.find_exn index v then
      let id = Hashtbl.find_exn index v in
      let rec pop () =
        match !stack with
        | w :: rest ->
            stack := rest;
            Hashtbl.remove on_stack w;
            Hashtbl.set comp ~key:w ~data:id;
            if not (String.equal w v) then pop ()
        | [] -> ()
      in
      pop ()
  in
  List.iter nodes ~f:(fun v -> if not (Hashtbl.mem index v) then visit v);
  let comp_of v = Hashtbl.find comp v in
  let comp_size = Hashtbl.Poly.create () in
  List.iter nodes ~f:(fun v ->
      Option.iter (comp_of v) ~f:(fun c -> Hashtbl.update comp_size c ~f:(function None -> 1 | Some n -> n + 1)));
  let cyclic v =
    match comp_of v with
    | Some c ->
        Option.value (Hashtbl.find comp_size c) ~default:0 > 1
        || List.mem (succ v) v ~equal:String.equal
    | None -> false
  in
  let fresh_sorts = Hashtbl.Poly.create () in
  let fresh_n = ref 0 in
  let fresh sort =
    incr fresh_n;
    let v = Ident.Tvar (Printf.sprintf "acc#v%d" !fresh_n) in
    Hashtbl.set fresh_sorts ~key:v ~data:sort;
    v
  in
  let sort_of v = Hashtbl.find fresh_sorts v in
  (* [instantiate c args]: [c]'s guard and premises with its variables
     renamed apart and its head equated with [args] (a head variable is
     replaced by its argument, any other head argument becomes an equation) *)
  let instantiate (c : ext_clause) args =
    let bind, eqs =
      List.fold2_exn c.head.args args ~init:(Map.Poly.empty, [])
        ~f:(fun (bind, eqs) h a ->
          match h with
          | Term.Var (v, _, _) when not (Map.Poly.mem bind v) ->
              (Map.Poly.set bind ~key:v ~data:a, eqs)
          | _ -> (bind, (h, a) :: eqs))
    in
    let sub =
      Map.Poly.fold c.senv ~init:bind ~f:(fun ~key ~data acc ->
          if Map.Poly.mem acc key then acc
          else Map.Poly.set acc ~key ~data:(Term.mk_var (fresh data) data))
    in
    ( List.map c.guard ~f:(Formula.subst sub)
      @ List.rev_map eqs ~f:(fun (h, a) -> Formula.eq (Term.subst sub h) a),
      List.map c.body ~f:(fun (b : ext_atom) ->
          { b with args = List.map b.args ~f:(Term.subst sub) }) )
  in
  let found = ref [] and nfound = ref 0 and paths = ref 0 in
  List.iter nodes ~f:(fun pname ->
      if cyclic pname && !paths < ext_max_paths && !nfound < ext_max_loops then
        match clauses_of pname with
        | [] -> ()
        | c0 :: _ when List.is_empty c0.head.args -> ()
        | c0 :: _ ->
            let p = c0.head.p and psorts = c0.head.sorts in
            let xs =
              List.mapi psorts ~f:(fun i s ->
                  let x = Ident.Tvar (Printf.sprintf "acc#x%d" i) in
                  (x, s))
            in
            let pcomp = comp_of pname in
            let in_comp a =
              Option.equal Int.equal (comp_of (Ident.name_of_pvar a.p)) pcomp
            in
            let mine = ref 0 in
            let exits_of (b : ext_atom) =
              List.filter (clauses_of (Ident.name_of_pvar b.p))
                ~f:(fun e -> not (List.exists e.body ~f:in_comp))
              |> Fn.flip List.take ext_max_exits
            in
            (* Pruning, which changes nothing this function returns.  The
               unfolding of a clause at depth [len] can come back to [pname]
               only when one of its premises in the component is [pname],
               or, below [ext_max_cycle], is a predicate from which the
               unfolding comes back one step deeper ([returns]).  A clause
               that cannot come back is not instantiated: its unfolding
               finds no loop and moves neither [mine] nor [paths], so the
               loops found and the bounds' reading are unchanged.  The fresh
               variables its unfolding would have drawn are drawn by count
               ([clause_cost]), so every loop found carries the names it
               carried without the pruning, assuming, as a well-formed
               system gives, that every atom of a predicate has the
               predicate's arity (an instantiation with a mismatched arity
               raises before it draws).  Without the pruning every clause
               along every path of up to [ext_max_cycle] steps was
               instantiated whether or not the path could close, and the
               path bounds, which count closed paths only, did not limit
               that: the work grew with the number of clauses to the power
               [ext_max_cycle] on a check that has no loop to find. *)
            let returns_memo = Hashtbl.Poly.create () in
            let rec returns q len =
              match Hashtbl.find returns_memo (q, len) with
              | Some b -> b
              | None ->
                  let b =
                    List.exists (clauses_of q) ~f:(fun c -> clause_returns c len)
                  in
                  Hashtbl.set returns_memo ~key:(q, len) ~data:b;
                  b
            and clause_returns (c : ext_clause) len =
              List.exists c.body ~f:(fun a ->
                  in_comp a
                  && (String.equal (Ident.name_of_pvar a.p) pname
                     || (len + 1 < ext_max_cycle
                        && returns (Ident.name_of_pvar a.p) (len + 1))))
            in
            (* [clause_cost c len]: the number of fresh variables the
               unfolding of [c] at depth [len] draws below ([explore]'s
               branch for [c], step by step), when nothing in it comes
               back to [pname] *)
            let n_fresh (c : ext_clause) =
              let hvs =
                List.filter_map c.head.args ~f:(function
                  | Term.Var (v, _, _) -> Some v
                  | _ -> None)
              in
              Map.Poly.counti c.senv ~f:(fun ~key ~data:_ ->
                  not (List.mem hvs key ~equal:Ident.tvar_equal))
            in
            let cost_memo = Hashtbl.Poly.create () in
            let rec explore_cost q len =
              match Hashtbl.find cost_memo (q, len) with
              | Some n -> n
              | None ->
                  let n =
                    List.sum (module Int) (clauses_of q) ~f:(fun c -> clause_cost c len)
                  in
                  Hashtbl.set cost_memo ~key:(q, len) ~data:n;
                  n
            and next_cost (a : ext_atom) len =
              let len = len + 1 in
              if String.equal (Ident.name_of_pvar a.p) pname then 0
              else if len < ext_max_cycle then explore_cost (Ident.name_of_pvar a.p) len
              else 0
            and clause_cost (c : ext_clause) len =
              n_fresh c
              +
              match List.filter c.body ~f:in_comp with
              | [] -> 0
              | [ a ] -> next_cost a len
              | rec_ ->
                  List.sum (module Int) (List.mapi rec_ ~f:(fun i a -> (i, a)))
                    ~f:(fun (i, a) ->
                      let drawn, ncombos =
                        List.foldi rec_ ~init:(0, 1) ~f:(fun j (drawn, nc) b ->
                            if j = i then (drawn, nc)
                            else
                              let exits = exits_of b in
                              ( drawn + List.sum (module Int) exits ~f:n_fresh,
                                min ext_max_combos (nc * List.length exits) ))
                      in
                      drawn + (ncombos * next_cost a len))
            in
            let rec explore q args guard others len exact =
              List.iter (clauses_of q) ~f:(fun c ->
                  if !mine < ext_max_paths_per_pred && !paths < ext_max_paths then
                    if not (clause_returns c len) then
                      fresh_n := !fresh_n + clause_cost c len
                    else
                    try
                      let g, body = instantiate c args in
                      let rec_, oth = List.partition_tf body ~f:in_comp in
                      match rec_ with
                      | [] -> ()
                      | [ a ] -> next a (guard @ g) (others @ oth) len exact
                      | _ ->
                          List.iteri rec_ ~f:(fun i a ->
                              let combos =
                                List.foldi rec_ ~init:[ (guard @ g, others @ oth) ]
                                  ~f:(fun j combos b ->
                                    if j = i then combos
                                    else
                                      let exits =
                                        List.filter (clauses_of (Ident.name_of_pvar b.p))
                                          ~f:(fun e -> not (List.exists e.body ~f:in_comp))
                                        |> Fn.flip List.take ext_max_exits
                                        |> List.map ~f:(fun e -> instantiate e b.args)
                                      in
                                      List.take
                                        (List.concat_map combos ~f:(fun (g0, o0) ->
                                             List.map exits ~f:(fun (eg, eb) -> (g0 @ eg, o0 @ eb))))
                                        ext_max_combos)
                              in
                              List.iter combos ~f:(fun (g0, o0) -> next a g0 o0 len false))
                    with exn when not (Common.Timer.is_async exn) ->
                      trace ("an unfolding step not read: " ^ Exn.to_string exn))
            and next a guard others len exact =
              let len = len + 1 in
              if String.equal (Ident.name_of_pvar a.p) pname then (
                incr mine;
                incr paths;
                let exact = exact && len = 1 in
                List.iter
                  (ext_accelerate ~trace ~sort_of ~nonconstant p psorts xs guard a.args
                     others ~exact)
                  ~f:(fun r ->
                    if !nfound < ext_max_loops then (
                      incr nfound;
                      found := r :: !found)))
              else if len < ext_max_cycle then
                explore (Ident.name_of_pvar a.p) a.args guard others len exact
            in
            explore pname (List.map xs ~f:(fun (x, s) -> Term.mk_var x s)) [] [] 0 true);
  List.rev !found

(* [accelerate ?extended chc]: [chc] with the acceleration of each of its
   convex translation self-loops added, and the loops accelerated; with
   [~extended:true] also the accelerations of the loops reached by unfolding
   and normalising its clauses ([accelerate_extended]) -- except a
   one-clause loop of a predicate and step already accelerated; [(chc, [])]
   when it has none.
   Contract: the result has exactly the models of [chc] (every added clause
   is a consequence of clauses of [chc]), declares no new predicate and
   reads no value the theory leaves open beyond what [chc] reads.  A problem
   in clausal form stays in clausal form. *)
let accelerate ?trace ?(extended = false) ?(nonconstant = false) chc =
  let exi_senv = PCSP.Problem.senv_of chc in
  let found =
    Set.to_list (PCSP.Problem.formulas_of chc)
    |> List.filter_map ~f:(accelerate_formula ?trace exi_senv)
  in
  let found =
    if not extended then found
    else
      let ext =
        Common.PhaseTime.with_phase "accelerate-extended" (fun () ->
            accelerate_extended ?trace ~nonconstant exi_senv chc)
        |> List.filter ~f:(fun (l, _) ->
            not
              (l.exact
              && List.exists found ~f:(fun (l', _) ->
                  String.equal l.pred l'.pred
                  && List.equal Z.equal l.step l'.step
                  && List.equal Bool.equal l.free l'.free)))
      in
      found @ ext
  in
  if List.is_empty found then (chc, [])
  else
    let loops, accs = List.unzip found in
    let accs = Set.Poly.of_list accs in
    let chc' =
      if PCSP.Problem.is_cnf chc then PCSP.Problem.add_clauses accs chc
      else
        PCSP.Problem.add_formulas
          (Set.Poly.map accs ~f:(fun ((uni_senv, _, _, _) as cl) ->
               (uni_senv, Clause.to_formula cl)))
          chc
    in
    (chc', loops)

(* [jumps loops root]: whether the ground play [root] holds a step that
   derives [P(v)] from a premise [P(w)] with [w - v = k*d] for some loop
   [(P, d)] of [loops] and some integer [k >= 2] ([k >= 1] for a loop that
   is not [exact], whose every step skips nodes of the system's
   derivations; the arguments a loop resets or havocs, its [free] ones,
   are not compared, since such a step leaves them at any value) -- the
   shape only an acceleration step produces -- or a
   step of an accelerated predicate whose
   arguments are not integer literals (read as a jump: the answer errs
   towards not reading a derivation).  A [false] means every step between
   two atoms of an accelerated predicate moves by at most one loop step, so
   the play is one of the system without the accelerations.  A step of
   another clause of the system with such a shape also reads as a jump.
   Each distinct node (by physical identity) is visited once.  [skip]: the
   nodes whose own step is not tested (their premises still are). *)
let jumps ?(skip = fun (_ : ChainRegions.play_node) -> false) loops
    (root : ChainRegions.play_node) =
  let by_pred = Hashtbl.Poly.create () in
  List.iter loops ~f:(fun l ->
      Hashtbl.add_multi by_pred ~key:l.pred
        ~data:(l.step, (if l.exact then 2 else 1), l.free));
  let module T = Stdlib.Hashtbl.Make (struct
    type t = ChainRegions.play_node

    let equal = phys_equal
    let hash = ChainRegions.play_node_hash
  end) in
  let seen = T.create 64 in
  let value t =
    match affine t with Some (m, c) when Map.Poly.is_empty m -> Some c | _ -> None
  in
  let jump_step steps head prem =
    match (Option.all (List.map head ~f:value), Option.all (List.map prem ~f:value)) with
    | Some vs, Some ws when List.length vs = List.length ws ->
        let delta = List.map2_exn ws vs ~f:Z.( - ) in
        List.exists steps ~f:(fun (d, min_k, free) ->
            List.length d = List.length delta
            &&
            match List.find (List.zip_exn d delta) ~f:(fun (di, _) -> not (Z.equal di Z.zero)) with
            | None -> false
            | Some (di, ei) ->
                Z.(equal (rem ei di) zero)
                &&
                let k = Z.(ei / di) in
                Z.(geq k (of_int min_k))
                && List.for_all2_exn (List.zip_exn d free) delta
                     ~f:(fun (dj, fj) ej -> fj || Z.(equal (k * dj) ej)))
    | _ -> true
  in
  let rec go (n : ChainRegions.play_node) =
    if T.mem seen n then false
    else (
      T.replace seen n ();
      (match Hashtbl.find by_pred (Ident.name_of_pvar n.pvar) with
      | Some _ when skip n -> false
      | Some steps ->
          List.exists n.children ~f:(fun (c : ChainRegions.play_node) ->
              String.equal (Ident.name_of_pvar c.pvar) (Ident.name_of_pvar n.pvar)
              && jump_step steps n.args c.args)
      | None -> false)
      || List.exists n.children ~f:go)
  in
  go root

exception Not_expanded of string

(* [expand ~bound loops cex]: the refutation [cex] (an [mp]/[hyper-res]
   proof term of the system with the accelerations of [loops] added, as a
   CHC backend states one) with every acceleration step written out as the
   loop steps it stands for, and the number of steps written; [Error why]
   when one is not written out.

   An acceleration step is recognised two ways.  By name: its stated clause
   binds the variable [acc#k], the name every acceleration clause gives its
   step count (a clause that already binds it is never accelerated); such a
   step that is not written out declines.  By shape, for a backend that
   renames bound variables: a step that derives [P(a)] from the one premise
   [P(a + k*d)] of an exact loop whose guard holds at both ends of the
   segment ([by_shape] below says why writing such a step out is correct
   whichever clause it stated); a step of any other shape is kept, and a
   jump it hides is left for the caller's [jumps] to find.  A clause stated
   as a Boolean variable is a nullary predicate.  The step derives
   [P(a)] from [P(a + k*d)] and the loop's other premises for some loop
   [(P, d)] and [k >= 1]; it is written out as the chain of [k] instances of
   the loop's source clause in which instance [i] derives [P(a + i*d)] from
   [P(a + (i+1)*d)] and from the same other premises, the last taking the
   step's own premise.  Every other step is kept, and a step shared by
   several later ones is rewritten once, so the result shares what [cex]
   shares.

   Why the result is a derivation of the system without the accelerations.
   The step's constraint holds the loop's guard at the first and at the last
   state of the segment, with the loop's other variables at one value; the
   guard is a conjunction of linear (in)equalities in the moving arguments
   once those are fixed, so it holds at every state between the two ends,
   and the conjuncts and premises that read only arguments the loop does not
   move hold at every state as at the first.  So each instance's constraint
   holds, each instance is an instance of a clause of the system (an exact
   loop is one clause, up to splitting its guard and substituting
   equations, which an instance of the clause before the split admits), and
   the chain ends in the atom the step derived.  Every other step of [cex]
   was already a step of the system.  A refinement read from the result is
   therefore the refinement of a play of the system itself.

   Declines (an [Error]), so that the caller falls back to its reading
   without a derivation: a loop that is not exact (one step of it is several
   clause instances, whose intermediate atoms the step does not record), no
   single loop that matches the step (or several, not told apart by the
   ground guard), an argument that is not an integer literal where the loop
   moves, a premise not found among the step's premises, a step not of the
   [hyper-res] shape, and more than [bound] steps written in all (each step
   counts [k]).

   [expand_gen ~vertex] is that function with the ground clauses stated by
   its gap steps as a fourth component; [vertex] selects the vertex form
   below. *)
let vertex_min_k = 4

let expand_gen ~vertex ~bound loops cex =
  let open LogicOld in
  let decline why = raise (Not_expanded why) in
  let parts t =
    match t with
    | Term.FunApp (FVar (v, sargs, sret), ts, info) ->
        (Ident.name_of_tvar v, (v, sargs, sret, ts, info))
    | _ -> decline "a derivation step not of the hyper-res shape"
  in
  let fvar name ts =
    Term.mk_fvar_app (Ident.Tvar name)
      (List.map ts ~f:Term.sort_of)
      T_bool.SBool ts
  in
  let atom_of con =
    match T_bool.let_formula con with
    | Formula.Atom (Atom.App (Predicate.Var (p, sorts), args, _), _) ->
        (p, sorts, args)
    | _ -> decline "a conclusion that is not a predicate application"
    | exception exn when not (Common.Timer.is_async exn) ->
        decline "a conclusion that is not a formula"
  in
  let int_value t =
    match affine t with
    | Some (m, c) when Map.Poly.is_empty m -> Some c
    | _ -> None
  in
  let binds_k phi =
    let named v = String.is_substring (Ident.name_of_tvar v) ~substring:"acc#k" in
    Set.exists (Formula.tvs_of phi) ~f:named
    || Formula.is_forall phi
       &&
       let params, _, _ = Formula.let_forall phi in
       List.exists params ~f:(fun (v, _) -> named v)
  in
  let stated_of asserted =
    match parts asserted with
    | "asserted", (_, _, _, [ t ], _) when T_bool.is_formula t ->
        T_bool.let_formula t
    | "asserted", (_, _, _, [ t ], _) when Term.is_var t ->
        (* a clause stated as a Boolean variable is a nullary predicate, as
           the counter-play reading takes it; it binds nothing *)
        Formula.mk_atom
          (Atom.mk_pvar_app (Ident.tvar_to_pvar (Term.tvar_of t)) [] [])
    | _ -> decline "a step whose clause is not stated"
  in
  (* one [asserted] term per source, so the instances share it *)
  let asserted_memo = ref [] in
  let asserted_of (s : source) =
    match List.Assoc.find !asserted_memo s ~equal:phys_equal with
    | Some t -> t
    | None ->
        let t = fvar "asserted" [ T_bool.of_formula s.stated ] in
        asserted_memo := (s, t) :: !asserted_memo;
        t
  in
  let written = ref 0 and nodes = ref 0 and gaps = ref [] in
  (* [k_of l a b]: [`K k] when [b = a + k*d] on the moving arguments of the
     loop [l = (P, d)] for an integer [k >= 1] (the arguments [l] does not
     move are not compared: the acceleration and the source clause share
     them between head and premise by construction); [`Nonliteral] when a
     moving argument is not an integer literal; [`No] otherwise, including a
     loop of another predicate or arity. *)
  let k_of (l : loop) pname a b =
    if not (String.equal l.pred pname) then `No
    else if List.length l.step <> List.length a || List.length b <> List.length a
    then `No
    else
      let moved =
        List.map3_exn l.step a b ~f:(fun d x y -> (d, x, y))
        |> List.filter_map ~f:(fun (d, x, y) ->
            if Z.equal d Z.zero then None
            else Some (d, Option.map2 (int_value x) (int_value y) ~f:(fun x y -> Z.(y - x))))
      in
      if List.exists moved ~f:(fun (_, e) -> Option.is_none e) then `Nonliteral
      else
        match List.map moved ~f:(fun (d, e) -> (d, Option.value_exn e)) with
        | [] -> `No
        | (d0, e0) :: _ as moved ->
            if not Z.(equal (rem e0 d0) zero) then `No
            else
              let k = Z.(e0 / d0) in
              if
                Z.(geq k one)
                && List.for_all moved ~f:(fun (d, e) -> Z.(equal (k * d) e))
              then `K k
              else `No
  in
  (* [guard_holds l k a]: the loop's guard evaluated at the first state [a]
     and at the last state [a + (k-1)*d] of a segment of [k] steps ending in
     [P(a)], when the guard mentions only head variables and evaluates;
     [None] for a loop with no source or a guard that is not ground there *)
  let guard_holds (l : loop) k a =
    match l.source with
    | None -> None
    | Some s ->
        let at i =
          Map.Poly.of_alist_exn
            (List.map3_exn s.heads l.step a ~f:(fun x d t ->
                 if Z.equal d Z.zero then (x, t)
                 else
                   match int_value t with
                   | Some v -> (x, T_int.mk_int Z.(v + (i * d)))
                   | None -> (x, t)))
        in
        if
          not
            (Set.is_subset (Formula.tvs_of s.guard)
               ~of_:(Set.Poly.of_list s.heads))
        then None
        else (
          try
            Some
              (Evaluator.eval (Formula.subst (at Z.zero) s.guard)
              && Evaluator.eval (Formula.subst (at Z.(k - one)) s.guard))
          with exn when not (Common.Timer.is_async exn) -> None)
  in
  (* the loop of an acceleration step deriving [P(a)] from [children], with
     the self premise's position among the children and [k]; the step is
     known to be one (its clause binds [acc#k]), so every failure declines *)
  let loop_of p a children =
    let pname = Ident.name_of_pvar p in
    let selves =
      List.filter_mapi children ~f:(fun j (q, _, args) ->
          if String.equal (Ident.name_of_pvar q) pname then Some (j, args)
          else None)
    in
    let j, b =
      match selves with
      | [ s ] -> s
      | [] -> decline "no premise of the loop's predicate"
      | _ -> decline "several premises of the loop's predicate"
    in
    let fits (l : loop) =
      match k_of l pname a b with
      | `K k -> Some (l, k)
      | `No -> None
      | `Nonliteral -> decline "a moving argument that is not an integer literal"
    in
    let candidates = List.filter_map loops ~f:fits in
    (* [Some false] rules a candidate out *)
    let candidates =
      List.filter candidates ~f:(fun (l, k) ->
          not (Option.equal Bool.equal (guard_holds l k a) (Some false)))
    in
    let chosen =
      match candidates with
      | [ c ] -> c
      | [] -> decline "no accelerated loop matches an acceleration step"
      | cs -> (
          match
            List.filter cs ~f:(fun (l, k) ->
                Option.equal Bool.equal (guard_holds l k a) (Some true))
          with
          | [ c ] -> c
          | _ -> decline "several accelerated loops match an acceleration step")
    in
    (chosen, j)
  in
  (* [by_shape hress con]: the structural reading of a step whose clause does
     not name [acc#k] (a backend may rename a clause's bound variables, and
     Z3 does: an acceleration clause comes back binding fresh letters).

     [`Write (l, k)] when the step derives [P(a)] from exactly one premise,
     [P(a + k*d)] (equal to [a] where [d] is zero), for an exact loop
     [l = (P, d)] whose source clause has
     that one premise, an integer [k >= 1], integer literals at every moving
     argument, and the loop's guard true at [a] and at [a + (k-1)*d].  Such a
     step is written out as [k] instances of the source clause whatever
     clause it states, and the result is a derivation of the system:
     instance [i] derives [P(a + i*d)] from [P(a + (i+1)*d)], and its
     constraint is the source clause's pure part at [a + i*d], which is
     equivalent to the guard there (the guard is the pure part's convex
     conjuncts, and each other conjunct was shown implied by them), and the
     guard, a conjunction of linear (in)equalities over the head variables
     alone, holds at every integer point between two points where it holds
     on the line [a + t*d].  So no fact about which clause the step stated is
     needed, and a step of the system's own source clause ([k = 1]) is only
     restated as an instance of that clause.  The alternative, matching the
     stated clause up to renaming against the acceleration clauses, would
     rest on the backend stating a clause as it was given, which nothing
     here can check.

     [`Unfolded] when no exact loop reads it so but a loop that is not exact
     fits with [k >= 1] (and the same frame): such a step is not written out (the caller's [jumps]
     reads it as a jump all the same), and the decline says why.  [`Keep]
     otherwise: the step is left as it is, and a jump it hides is still
     found by [jumps] on the result. *)
  let by_shape hress con =
    let atom t =
      match parts t with
      | "hyper-res", (_, _, _, ts, _) when not (List.is_empty ts) -> (
          try Some (atom_of (List.last_exn ts))
          with Not_expanded _ -> None)
      | _ -> None
      | exception Not_expanded _ -> None
    in
    match ((try Some (atom_of con) with Not_expanded _ -> None), hress) with
    | Some (p, _, a), [ h ] -> (
        match atom h with
        | Some (q, _, b)
          when String.equal (Ident.name_of_pvar q) (Ident.name_of_pvar p) ->
            let pname = Ident.name_of_pvar p in
            let fits =
              List.filter_map loops ~f:(fun l ->
                  match k_of l pname a b with `K k -> Some (l, k) | _ -> None)
            in
            (* the arguments the loop does not move are one value at both
               ends, as the source clause's premise repeats its head there *)
            let same_frame (l : loop) =
              List.for_all (List.zip3_exn l.step a b) ~f:(fun (d, x, y) ->
                  (not (Z.equal d Z.zero))
                  ||
                  match (int_value x, int_value y) with
                  | Some u, Some v -> Z.equal u v
                  | _ -> (
                      try Stdlib.(x = y)
                      with exn when not (Common.Timer.is_async exn) -> false))
            in
            let writable (l, k) =
              l.exact && same_frame l
              && (match l.source with
                 | Some s -> List.length s.premises = 1
                 | None -> false)
              && Option.equal Bool.equal (guard_holds l k a) (Some true)
            in
            (match List.find fits ~f:writable with
            | Some (l, k) -> `Write (l, k)
            | None ->
                if List.exists fits ~f:(fun (l, _) -> (not l.exact) && same_frame l)
                then `Unfolded
                else `Keep)
        | _ -> `Keep)
    | _ -> `Keep
  in
  let module T = Stdlib.Hashtbl.Make (struct
    type t = Term.t

    let equal = phys_equal
    let hash t = Stdlib.Hashtbl.hash_param 100 1000 t
  end) in
  let memo = T.create 256 in
  let rec go hres =
    match T.find_opt memo hres with
    | Some t -> t
    | None ->
        let t =
          match parts hres with
          | "hyper-res", (v, sargs, sret, asserted :: rest, info)
            when not (List.is_empty rest) ->
              let hress, con = List.rest_last rest in
              let hress' = List.map hress ~f:go in
              let stated = stated_of asserted in
              if binds_k stated then write_out None hress' con
              else (
                match by_shape hress' con with
                | `Write lk -> write_out (Some lk) hress' con
                | `Unfolded ->
                    decline
                      "an acceleration of an unfolded loop (one step is \
                       several clause instances), read by its shape"
                | `Keep ->
                    if List.for_all2_exn hress hress' ~f:phys_equal then hres
                    else
                      Term.mk_fvar_app ~info v sargs sret
                        ((asserted :: hress') @ [ con ]))
          | _ -> decline "a derivation step not of the hyper-res shape"
        in
        T.replace memo hres t;
        t
  and write_out shape hress con =
    let p, sorts, a = atom_of con in
    let children =
      List.map hress ~f:(fun h ->
          match parts h with
          | "hyper-res", (_, _, _, ts, _) when not (List.is_empty ts) ->
              atom_of (List.last_exn ts)
          | _ -> decline "a premise not of the hyper-res shape")
    in
    let ((l : loop), k), j =
      match shape with
      | Some lk -> (lk, 0) (* [by_shape]: the one premise is the self one *)
      | None -> loop_of p a children
    in
    let s =
      match l.source with
      | Some s -> s
      | None ->
          decline
            "an acceleration of an unfolded loop (one step is several clause \
             instances)"
    in
    let left = bound - !written in
    (* under [vertex], a step of at least [vertex_min_k] is written as its
       two end instances (counted) and one gap step *)
    let gapped = vertex && Z.(geq k (of_int vertex_min_k)) in
    if Z.gt (if gapped then Z.of_int 2 else k) (Z.of_int left) then
      decline "past the bound";
    (* the step's premises by predicate, the self premise apart *)
    let self_hres = List.nth_exn hress j in
    let others =
      List.filteri (List.zip_exn hress children) ~f:(fun i _ -> i <> j)
    in
    let premise_hres i name =
      if i = s.self then None
      else
        match
          List.filter others ~f:(fun (_, (q, _, _)) ->
              String.equal (Ident.name_of_pvar q) name)
        with
        | [ (h, _) ] -> Some h
        | _ -> decline "a premise of the source clause not among the step's"
    in
    let frame = List.mapi s.premises ~f:premise_hres in
    if List.length others <> List.length s.premises - 1 then
      decline "the step's premises are not the source clause's";
    let asserted = asserted_of s in
    let conc_atom i =
      Formula.mk_atom
        (Atom.mk_pvar_app p sorts
           (List.map2_exn l.step a ~f:(fun d t ->
                if Z.equal d Z.zero then t
                else
                  match int_value t with
                  | Some v -> T_int.mk_int Z.(v + (i * d))
                  | None -> t)))
    in
    let conc i = if Z.equal i Z.zero then con else T_bool.of_formula (conc_atom i) in
    (* instance [i] of the source clause: derives [P(a + i*d)] from [below]
       (a derivation of [P(a + (i+1)*d)]) and the step's other premises *)
    let instance i below =
      let prems = List.map frame ~f:(function Some h -> h | None -> below) in
      fvar "hyper-res" ((asserted :: prems) @ [ conc i ])
    in
    let rec chain i below =
      if i < 0 then below else chain (i - 1) (instance (Z.of_int i) below)
    in
    incr nodes;
    if not gapped then (
      let k = Z.to_int k in
      written := !written + k;
      chain (k - 1) self_hres)
    else (
      (* The vertex form: instance [k - 1] (from the step's own premise),
         then one gap step deriving [P(a + d)] from [P(a + (k-1)*d)] and the
         step's other premises, stated as the ground clause
         [P(a + (k-1)*d) /\ others => P(a + d)], then instance [0].  The
         ground clause is a consequence of the system: the [k - 2] instances
         of the source clause between those two atoms are a derivation of it
         by the argument above (the guard holds at every state between the
         segment's ends), so the result is a derivation of the system with
         one of its consequences added, which has the system's models, and
         every atom it holds is an atom of the written-out derivation. *)
      let last = instance Z.(k - one) self_hres in
      let gap_premises =
        List.mapi hress ~f:(fun i h -> if i = j then last else h)
      in
      let gap_atoms =
        List.mapi children ~f:(fun i (q, qsorts, args) ->
            if i = j then conc_atom Z.(k - one)
            else Formula.mk_atom (Atom.mk_pvar_app q qsorts args))
      in
      let gap_clause =
        Formula.mk_imply (Formula.and_of gap_atoms) (conc_atom Z.one)
      in
      let gap =
        fvar "hyper-res"
          ((fvar "asserted" [ T_bool.of_formula gap_clause ] :: gap_premises)
          @ [ conc Z.one ])
      in
      written := !written + 2;
      gaps := gap_clause :: !gaps;
      instance Z.zero gap)
  in
  try
    let t, tt, _ = Formula.let_eq cex in
    match parts t with
    | "mp", (v, sargs, sret, [ hres; q; c ], minfo) ->
        let hres' = go hres in
        Ok
          ( Formula.eq (Term.mk_fvar_app ~info:minfo v sargs sret [ hres'; q; c ]) tt,
            !nodes,
            !written,
            !gaps )
    | _ -> Error "a refutation not of the mp shape"
  with
  | Not_expanded why -> Error why
  | exn when not (Common.Timer.is_async exn) -> Error ("not read: " ^ Exn.to_string exn)

let expand ~bound loops cex =
  Result.map (expand_gen ~vertex:false ~bound loops cex) ~f:(fun (c, n, w, _) ->
      (c, n, w))

(* [vertex_form ~bound loops cex]: the vertex reading of the refutation [cex]
   of the system with the accelerations of [loops] added: [Ok (cex', nodes,
   written, gaps)] ([gaps] the ground clauses its gap steps state, one per
   gap step) or [Error why], declining exactly where [expand] does (a
   loop that is not exact, a moving argument that is not an integer literal,
   a step matching no loop or several, a step not of the [hyper-res] shape),
   with [bound] counting the instances written, two per gapped step.

   Each acceleration step deriving [P(a)] from [P(a + k*d)] with [k] at
   least [vertex_min_k] is written as three steps: the source clause's
   instance [k - 1] (deriving [P(a + (k-1)*d)] from the step's own premise),
   a gap step deriving [P(a + d)] from it and the step's other premises,
   stated as that ground implication, and instance [0] (deriving [P(a)]).
   A step of smaller [k] is written out in full, as [expand] writes it.

   Assumes what [expand] assumes of [cex].  Guarantees: (1) every atom of
   [cex'] is an atom of the full write-out [expand] would give with no
   bound, so the visits of a predicate along a path of [cex'] are visits of
   that write-out in the same order, and a pair of two of them is a pair of
   two visits of one path of the write-out (an ancestor and a descendant
   there; not always adjacent visits, since the gap removes those between
   [a + d] and [a + (k-1)*d]); the visits at both ends of each segment and
   their neighbours in it ([a], [a + d], [a + (k-1)*d], [a + k*d]) are kept,
   which are the extreme points of the segment's pairs for a loop of one
   clause; (2) every step of [cex'] is an instance of a clause of the
   system or a gap step, whose ground clause is a consequence of the system
   (the [k - 2] instances between its two atoms derive it), so [cex'] is a
   refutation of the system with consequences added: it shows the system
   unsatisfiable, but a checker that asks each step to be one clause of the
   system refuses its gap steps; (3) [jumps] holds on [cex'] whenever
   [gaps] is not empty (a gap step moves [k - 2 >= 2] loop steps); a step
   [cex] holds that this reading keeps as it is may hide a jump as well (a
   loop step whose guard does not evaluate at the ends), so a caller reads
   [cex'] as a play only when [jumps ~skip:(is_gap gaps)] is false.  Preserves
   the sharing of [cex], as [expand] does. *)
let vertex_form ~bound loops cex = expand_gen ~vertex:true ~bound loops cex

(* [is_gap gaps node]: whether the play node [node] was derived by a gap step
   of [vertex_form], i.e. its stated clause is one of [gaps] (compared
   printed: the ground clauses are small, and a clause closed by a
   quantifier, as every other step's is unless it has no variable, is never
   one). *)
let is_gap gaps =
  let printed = Hash_set.of_list (module String) (List.map gaps ~f:LogicOld.Formula.str_of) in
  fun (n : ChainRegions.play_node) ->
    (not (LogicOld.Formula.is_forall n.clause))
    && Hash_set.mem printed (LogicOld.Formula.str_of n.clause)
