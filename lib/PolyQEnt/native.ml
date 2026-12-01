(* CoAR's own encoder of a system of polynomial quantified entailments into a
   quantifier-free real constraint, solved by Z3: the alternative to running
   the external PolyQEnt.  The input is what the PolyQEnt wrapper would print:
   constraints over the unknowns [c] alone (real constants) and entailments,
   each closed over its own universals [x] and split into its hypotheses and
   the disjuncts of its conclusion.

   Encoding (positivity certificates; Colon, Sankaranarayanan and Sipma,
   "Linear invariant generation using non-linear constraint solving", CAV
   2003, and Chatterjee, Fu, Goharshady and Goharshady, "Polynomial invariant
   generation for non-deterministic recursive programs", PLDI 2020, whose
   encoding PolyQEnt implements).  Each entailment is brought to cases
   [f_1 >< 0 /\ ... /\ f_n >< 0 => g >< 0], every [f_i] and [g] a polynomial
   in [x] whose coefficients are polynomials in [c] ([><] is [>=] or [>]):
   the hypotheses are put in disjunctive normal form, the conclusion in
   conjunctive normal form, all disjuncts of a conclusion clause but its first
   are negated onto the premise ([P => a \/ b] is [P /\ not b => a];
   PolyQEnt's choice), and an equation is split into two inequalities.  A
   case is replaced by the disjunction of
   - a certificate of the conclusion: [g = sum_a l_a m_a] as polynomials in
     [x], [m_a] ranging over the products of at most [d] premise polynomials
     (the empty product 1 included), every [l_a >= 0], and for a strict
     conclusion [sum of the l_a of the products of strict factors only (1
     among them) > 0];
   - when [infeasibility] is on, a certificate that the premise is empty:
     [0 = sum_a l_a m_a] over the products of degree at most 1, [l_a >= 0],
     with the same strict sum positive.  This one form is both of
     PolyQEnt's ([-1 = sum ...] is it with weight 1 moved onto the product 1,
     and [0 = sum ...] with a positive strict weight is it).
   Matching the coefficients of each monomial in [x] leaves a quantifier-free
   constraint over [c] and the multipliers [l], polynomial (bilinear where an
   unknown occurs in a premise), handed to Z3.

   Soundness, for every degree and every premise (no compactness needed): at
   a point [x] where a case's premise holds every product [m_a] is [>= 0],
   and [> 0] when all its factors are strict, so a certificate of the first
   kind gives [g(x) >= 0] ([> 0] when its strict sum is positive) and one of
   the second kind gives [0 > 0]: there is no such point.  So a model of the
   encoding makes every case valid over the reals, hence every entailment,
   and over the integers too for an integer universal (the integers are
   reals and every operation read is a ring operation).  The caller still
   substitutes the model into the original entailments and proves each valid
   before it answers.

   Completeness, for each fixed value of [c] (so, of the whole encoding when
   every case is affine in [x]): when a case's premise and conclusion are
   affine in [x], degree 1 is exact over the reals -- the affine form of
   Farkas' lemma when the premise is non-empty, Motzkin's transposition
   theorem when it is empty (Schrijver, "Theory of Linear and Integer
   Programming", Wiley, 1986) -- so such a case is encoded at degree 1
   whatever degree is configured.  Any other case gets degree
   [max d (degree of g in x)]: Handelman's representation ("Representing
   polynomials by positive linear functions on compact convex polyhedra",
   Pacific J. Math. 132(1), 1988), complete as the degree grows only for a
   strictly positive conclusion on a compact polytope.  Whether each such
   premise is a bounded polytope is decided (an unknown-free affine premise:
   its recession cone is {0}, one Z3 call) and counted, never assumed.
   Nothing here is complete over integer universals, so the caller never
   turns an unsatisfiable encoding into [Unsat].

   Exact simplifications: a case whose unknown-free atoms are unsatisfiable
   over the reals (Z3, 2 s, undecided kept) is dropped, since it holds
   vacuously; a case whose premise is unknown-free and satisfiable gets no
   emptiness certificate, since none exists.

   Linear emptiness (with [linear_emptiness]): when exactly one premise atom
   [f_1] mentions an unknown and the others are proved satisfiable, every
   emptiness certificate gives [f_1] a positive multiplier (with weight 0 on
   [f_1] it would refute the satisfiable others), so dividing by it fixes
   that multiplier to 1 without losing a certificate: [f_1 + n_0 + sum n_i
   f_i = 0], [n >= 0], strict when [f_1] is strict or some strict weight is
   positive.  That is linear in the unknowns and the multipliers wherever
   [f_1] is affine in the unknowns, where the general form multiplies the
   unknowns of [f_1] by a fresh multiplier.  An equation [p = 0] mentioning
   an unknown (the two atoms [p >= 0], [-p >= 0]) gives two such forms, one
   for [p] and one for [-p]: its two multipliers act only through their
   difference, which is again non-zero.  (Ke, Fu, Liu, Sun, Chen and Li,
   "Affine Disjunctive Invariant Generation with Farkas' Lemma", VMCAI 2025,
   Theorem 3, normalise a template's multiplier the same way in a
   refutation.)  With two or more such atoms no multiplier can be fixed, and
   the general form is kept; so it is when the others' satisfiability is
   undecided, where the normal form could miss a certificate.

   Fixed multipliers (with [fix_multipliers]): every multiplier of a product
   that mentions an unknown is restricted to 0 or 1 (the "local" and
   "incremental" consecution of Sankaranarayanan, Sipma and Manna,
   "Constraint-based linear-relations analysis", SAS 2004).  A model of the
   restriction is a model of the unrestricted encoding with those multipliers
   at the chosen values, so it is sound by the argument above; it is not
   complete, and the caller asks the unrestricted encoding when it fails.
   The product's contribution [l * m] is written without the product: one
   fresh variable [t_k] per monomial [x^k] of [m] in the universals, and the
   disjunction [(l = 1 /\ t_k = m_k for all k) \/ (l = 0 /\ t_k = 0 for all
   k)], [m_k] the coefficient of [x^k] in [m]; this is [l * m] exactly when [l]
   is 0 or 1, and it is linear wherever [m] is affine in the unknowns, which
   at degree 1 is wherever the premise atoms are.

   Integer universals (with [int_tighten]): a premise atom whose variables are
   all integer universals is replaced by its rounding ([tighten]), which has
   the same integer solutions, so the encoding still proves the case at every
   integer point and finds a certificate more often.  A universal [x] with a
   premise [is_int x] counts as an integer universal in its case whether or
   not [int_tighten] is on, since the premise itself states its integrality.

   Solving: Z3 ([solve]), Yices's MCSAT ([solve_yices]) or both at once
   ([solve_race]); whichever answers, the caller checks the values found. *)
open Core
open Common
open Ast
open Ast.LogicOld

(* ---------------------------------------------------------------- *)
(* polynomials with rational coefficients over named variables *)

module Mono = struct
  (* a monomial: its variables, each with a positive exponent, sorted by name *)
  type t = (string * int) list

  let one : t = []

  let rec mul (a : t) (b : t) : t =
    match (a, b) with
    | [], m | m, [] -> m
    | (x, i) :: a', (y, j) :: b' ->
        let c = String.compare x y in
        if c = 0 then (x, i + j) :: mul a' b'
        else if c < 0 then (x, i) :: mul a' b
        else (y, j) :: mul a b'

  let degree_in in_x (m : t) =
    List.fold m ~init:0 ~f:(fun acc (x, e) -> if in_x x then acc + e else acc)
end

module P = struct
  (* a polynomial: its monomials with non-zero coefficients *)
  type t = (Mono.t, Q.t) Map.Poly.t

  let zero : t = Map.Poly.empty

  let const q : t =
    if Q.equal q Q.zero then zero else Map.Poly.singleton Mono.one q

  let one = const Q.one
  let var x : t = Map.Poly.singleton [ (x, 1) ] Q.one

  (* the smaller summand's terms are added into the larger one, a logarithmic
     step each, rather than merging the two (which walks both): an
     accumulator that grows by one small polynomial at a time -- a
     certificate's sum over hundreds or thousands of products -- then costs
     its final size times a logarithm instead of its size squared *)
  let add (a : t) (b : t) : t =
    let small, large =
      if Map.Poly.length a <= Map.Poly.length b then (a, b) else (b, a)
    in
    Map.Poly.fold small ~init:large ~f:(fun ~key ~data:q acc ->
        Map.Poly.change acc key ~f:(function
          | None -> Some q
          | Some p ->
              let r = Q.add p q in
              if Q.equal r Q.zero then None else Some r))

  let scale q (a : t) : t =
    if Q.equal q Q.zero then zero else Map.Poly.map a ~f:(Q.mul q)

  let neg = scale Q.minus_one
  let sub a b = add a (neg b)

  (* each product of terms is added into the map by [update], a logarithmic
     step: the former [add acc (singleton ...)] was [Map.merge], which walks
     the whole accumulator, so a product of two polynomials of [n] and [m]
     terms cost about [n * m] times its own size *)
  let mul (a : t) (b : t) : t =
    Map.Poly.fold a ~init:zero ~f:(fun ~key:m1 ~data:q1 acc ->
        Map.Poly.fold b ~init:acc ~f:(fun ~key:m2 ~data:q2 acc ->
            let q = Q.mul q1 q2 in
            Map.Poly.change acc (Mono.mul m1 m2) ~f:(function
              | None -> Some q
              | Some p ->
                  let r = Q.add p q in
                  if Q.equal r Q.zero then None else Some r)))

  let degree_in in_x (a : t) =
    Map.Poly.fold a ~init:0 ~f:(fun ~key ~data:_ acc ->
        Int.max acc (Mono.degree_in in_x key))

  let mentions ~f (a : t) =
    Map.Poly.existsi a ~f:(fun ~key ~data:_ ->
        List.exists key ~f:(fun (x, _) -> f x))

  (* [by_x in_x a]: [a] as a polynomial in the variables [in_x] holds of,
     each coefficient a polynomial in the others *)
  let by_x in_x (a : t) : (Mono.t, t) Map.Poly.t =
    Map.Poly.fold a ~init:Map.Poly.empty ~f:(fun ~key ~data acc ->
        let mx, mc = List.partition_tf key ~f:(fun (x, _) -> in_x x) in
        Map.Poly.update acc mx ~f:(fun old ->
            add (Option.value old ~default:zero) (Map.Poly.singleton mc data)))

  (* the real term of [a], every variable read as a real *)
  let to_term (a : t) =
    let factors (m : Mono.t) =
      List.concat_map m ~f:(fun (x, e) ->
          List.init e ~f:(fun _ -> Term.mk_var (Ident.Tvar x) T_real.SReal))
    in
    match
      Map.Poly.fold a ~init:[] ~f:(fun ~key ~data acc ->
          (match factors key with
          | [] -> T_real.mk_real data
          | f :: fs ->
              let prod = if List.is_empty fs then f else T_real.mk_rprod f fs in
              if Q.equal data Q.one then prod
              else T_real.mk_rmul (T_real.mk_real data) prod)
          :: acc)
    with
    | [] -> T_real.rzero ()
    | [ t ] -> t
    | t :: ts -> T_real.mk_rsum t ts
end

(* ---------------------------------------------------------------- *)
(* reading formulas *)

exception Unreadable of string

let unreadable fmt = Printf.ksprintf (fun s -> raise (Unreadable s)) fmt

(* the polynomial [t] denotes.  Refused (raising [Unreadable]): an integer
   operation that is not a ring operation (division, remainder, absolute
   value), a real division by anything but a non-zero constant, and any
   other symbol. *)
let rec poly_of_term (t : Term.t) : P.t =
  match t with
  | Term.Var (Ident.Tvar x, _, _) -> P.var x
  | Term.FunApp (T_int.Int n, [], _) -> P.const (Q.of_bigint n)
  | Term.FunApp (T_real.Real q, [], _) -> P.const q
  | Term.FunApp ((T_int.Add | T_real.RAdd | T_num.NAdd _), [ a; b ], _) ->
      P.add (poly_of_term a) (poly_of_term b)
  | Term.FunApp ((T_int.Sub | T_real.RSub | T_num.NSub _), [ a; b ], _) ->
      P.sub (poly_of_term a) (poly_of_term b)
  | Term.FunApp ((T_int.Mul | T_real.RMul | T_num.NMul _), [ a; b ], _) ->
      P.mul (poly_of_term a) (poly_of_term b)
  | Term.FunApp ((T_int.Neg | T_real.RNeg | T_num.NNeg _), [ a ], _) ->
      P.neg (poly_of_term a)
  | Term.FunApp (T_irb.IntToReal, [ a ], _) -> poly_of_term a
  | Term.FunApp (T_real.RDiv, [ a; b ], _) -> (
      match Map.Poly.to_alist (poly_of_term b) with
      | [ ([], q) ] -> P.scale (Q.inv q) (poly_of_term a)
      | _ -> unreadable "a division by a non-constant: %s" (Term.str_of t))
  | _ -> unreadable "a term that is not a polynomial: %s" (Term.str_of t)

(* a literal: [p >= 0] ([Ge (p, false)]), [p > 0] ([Ge (p, true)]),
   [p = 0], a truth value, or whether a variable is an integer ([Int (x,
   true)] for [is_int x], [Int (x, false)] for its negation; [lits_of_atom]
   reads it only when asked, and [encode] always asks) *)
type lit = Ge of P.t * bool | Eq of P.t | Bool of bool | Int of string * bool

(* the negation of a literal, as a disjunction of literals *)
let negate_lit = function
  | Ge (p, s) -> [ Ge (P.neg p, not s) ]
  | Eq p -> [ Ge (p, true); Ge (P.neg p, true) ]
  | Bool b -> [ Bool (not b) ]
  | Int (x, b) -> [ Int (x, not b) ]

(* the literals of a comparison atom, as a disjunction; [None] for an atom
   that is not a comparison of numbers or a truth value *)
let lits_of_atom ?(read_is_int = false) (atom : Atom.t) =
  let diff a b = P.sub (poly_of_term a) (poly_of_term b) in
  match atom with
  | Atom.True _ -> Some [ Bool true ]
  | Atom.False _ -> Some [ Bool false ]
  | Atom.App (Predicate.Psym T_irb.IsInt, [ Term.Var (Ident.Tvar x, _, _) ], _)
    when read_is_int ->
      Some [ Int (x, true) ]
  | Atom.App (Predicate.Psym sym, [ a; b ], _) -> (
      match sym with
      | T_int.Geq | T_real.RGeq | T_num.NGeq _ -> Some [ Ge (diff a b, false) ]
      | T_int.Leq | T_real.RLeq | T_num.NLeq _ -> Some [ Ge (diff b a, false) ]
      | T_int.Gt | T_real.RGt | T_num.NGt _ -> Some [ Ge (diff a b, true) ]
      | T_int.Lt | T_real.RLt | T_num.NLt _ -> Some [ Ge (diff b a, true) ]
      | T_bool.Eq -> Some [ Eq (diff a b) ]
      | T_bool.Neq -> Some (negate_lit (Eq (diff a b)))
      | _ -> None)
  | _ -> None

(* [dnf ~max phi]: [phi], a Boolean combination of comparisons, as a
   disjunction of conjunctions of literals; raises [Unreadable] on anything
   else and past [max] conjunctions *)
let dnf ?read_is_int ~max phi =
  let check l =
    if List.length l > max then unreadable "more than %d cases" max else l
  in
  let conj da db =
    if List.length da * List.length db > max then
      unreadable "more than %d cases" max
    else List.concat_map da ~f:(fun x -> List.map db ~f:(fun y -> x @ y))
  in
  let rec go ~neg phi =
    match phi with
    | Formula.Atom (atom, _) -> (
        match lits_of_atom ?read_is_int atom with
        | Some lits ->
            if neg then
              (* the negation of a disjunction is the conjunction of the
                 negations, each itself a disjunction *)
              List.fold lits ~init:[ [] ] ~f:(fun acc l ->
                  List.concat_map acc ~f:(fun x ->
                      List.map (negate_lit l) ~f:(fun y -> y :: x)))
            else List.map lits ~f:(fun l -> [ l ])
        | None ->
            unreadable "an atom that is not a comparison: %s"
              (Formula.str_of phi))
    | Formula.UnaryOp (Not, phi, _) -> go ~neg:(not neg) phi
    | Formula.BinaryOp (And, a, b, _) ->
        if neg then check (go ~neg a @ go ~neg b)
        else conj (go ~neg a) (go ~neg b)
    | Formula.BinaryOp (Or, a, b, _) ->
        if neg then conj (go ~neg a) (go ~neg b)
        else check (go ~neg a @ go ~neg b)
    | Formula.BinaryOp (Imply, a, b, _) ->
        if neg then conj (go ~neg:false a) (go ~neg:true b)
        else check (go ~neg:true a @ go ~neg:false b)
    | _ ->
        unreadable
          "a formula that is not a Boolean combination of comparisons: %s"
          (Formula.str_of phi)
  in
  go ~neg:false phi

(* ---------------------------------------------------------------- *)
(* the encoding *)

(* a premise atom: [p >= 0], or [p > 0] when [strict] *)
type patom = { p : P.t; strict : bool }

type stats = {
  mutable entailments : int;  (** constraints with universals *)
  mutable cases : int;
      (** premise cases with their conclusion, encoded or dropped *)
  mutable dropped : int;
      (** cases whose unknown-free atoms are unsatisfiable *)
  mutable no_emptiness : int;
      (** cases with an unknown-free satisfiable premise: no emptiness
          certificate *)
  mutable affine : int;  (** cases affine in the universals: degree 1, exact *)
  mutable bounded : int;
      (** other cases on a bounded polytope (Handelman applies) *)
  mutable unbounded : int;
      (** other cases on an unbounded or non-polyhedral premise: sound only *)
  mutable raised : int;
      (** cases whose certificate degree the conclusion's degree raises above
          [degree] (with [raise_degree]: encoded at the raised degree;
          without: at [degree]) *)
  mutable parametric : int;
      (** other cases whose premise mentions an unknown: boundedness not decided
      *)
  mutable tightened : int;
      (** premise atoms over integer universals rounded ([tighten]) *)
  mutable int_premises : int;
      (** cases with a premise [is_int x]: the encoding is over the reals, so
          an unsatisfiable encoding says nothing about the integer points *)
  mutable multipliers : int;
  mutable products : int;  (** largest number of products in one certificate *)
  mutable undecided : int;
      (** distinct unknown-free premises whose satisfiability Z3 did not decide:
          each such case is kept without an emptiness certificate, so an empty
          one among them can make the encoding unsatisfiable although the
          entailments hold *)
  mutable linear_emptiness : int;
      (** emptiness certificates in the linear form (one premise atom with
          unknowns, the others proved satisfiable); counted whether or not
          [linear_emptiness] is on, so that a run without it says where it
          would act *)
  mutable bilinear_emptiness : int;
      (** the other emptiness certificates of cases with unknowns in the
          premise: two or more such atoms, or the others' satisfiability
          undecided *)
  mutable fixable : int;
      (** multipliers of products mentioning an unknown: the ones
          [fix_multipliers] restricts to 0 or 1, counted whether or not it is
          on *)
  mutable one_param : int;
      (** cases with exactly one premise inequality mentioning an unknown and
          a conclusion mentioning one: the cases [cav22_shape] classifies
          (count only; nothing reads it) *)
  mutable shape_other_unknowns : int;
      (** of those, the conclusion's unknowns differ from the premise atom's *)
  mutable shape_not_template : int;
      (** same unknowns, but one of the two is not affine in the universals
          with coefficients affine in the unknowns *)
  mutable shape_not_composition : int;
      (** same unknowns, both affine templates, and the conclusion is not the
          premise atom composed with one affine map of the universals *)
  mutable shape_composition : int;
      (** the conclusion is the premise atom composed with an affine map of
          the universals that is not the identity (the shape of a consecution
          condition with a deterministic affine update) *)
  mutable shape_renamed : int;
      (** of [shape_composition], those whose map reaches universals the
          premise atom does not mention (the update is then stated by other
          premise atoms rather than substituted) *)
  mutable shape_unguarded : int;
      (** of [shape_composition], those with no unknown-free premise atom *)
  mutable shape_identity : int;
      (** the conclusion is the premise atom itself, up to nothing *)
  mutable compositions : (string * string * bool) list;
      (** per case of [shape_composition], newest first: the multiplier of
          the premise template in the conclusion's certificate, the affine
          map of the universals ([str_of_map]), and whether the case is
          unguarded; for the trace and the copy of the system, read by
          nothing in the encoding *)
  mutable gram_ints : string list;
      (** with [putinar], the entries of every [L] of an [L D L^T] sum of
          squares ([gram]): variables an integer search may take integral
          beside the unknowns of sort Int *)
  mutable omitted : int;
      (** with [only_affine], the cases not affine in the universals, each
          encoded as [true] (left out of the system); 0 otherwise *)
  mutable atom_blocks : int;
      (** with [putinar] and [putinar_atoms], the cases whose certificate got
          a sum-of-squares multiplier on at least one premise atom; when it is
          0 the system is the one encoded without [putinar_atoms] *)
}

let new_stats () =
  {
    entailments = 0;
    cases = 0;
    dropped = 0;
    no_emptiness = 0;
    affine = 0;
    bounded = 0;
    unbounded = 0;
    raised = 0;
    parametric = 0;
    tightened = 0;
    int_premises = 0;
    multipliers = 0;
    products = 0;
    undecided = 0;
    linear_emptiness = 0;
    bilinear_emptiness = 0;
    fixable = 0;
    one_param = 0;
    shape_other_unknowns = 0;
    shape_not_template = 0;
    shape_not_composition = 0;
    shape_composition = 0;
    shape_renamed = 0;
    shape_unguarded = 0;
    shape_identity = 0;
    compositions = [];
    gram_ints = [];
    omitted = 0;
    atom_blocks = 0;
  }

let str_of_stats st =
  sprintf
    "%d entailments, %d cases (%d dropped as infeasible, %d without an \
     emptiness certificate), %d affine, %d on a bounded polytope, %d unbounded \
     or non-polyhedral, %d with unknowns in the premise; %d integer atoms \
     rounded; %d multipliers, at most %d products per certificate; %d premises \
     undecided; emptiness certificates with unknowns in the premise: %d \
     normalisable to the linear form, %d not; %d multipliers of products \
     with unknowns; one-template cases %d (other unknowns %d, not affine \
     templates %d, not a composition %d, compositions %d of which %d renamed \
     and %d unguarded, identity %d)"
    st.entailments st.cases st.dropped st.no_emptiness st.affine st.bounded
    st.unbounded st.parametric st.tightened st.multipliers st.products
    st.undecided st.linear_emptiness st.bilinear_emptiness st.fixable
    st.one_param st.shape_other_unknowns st.shape_not_template
    st.shape_not_composition st.shape_composition st.shape_renamed
    st.shape_unguarded st.shape_identity

(* every product of at most [d] of [atoms] (a multiset) whose degree in the
   universals ([xdeg]) is at most [d] unless it is a single atom, each with
   whether all its factors are strict; the empty product 1 first, counted
   strict.  For atoms of degree at most 1 in the universals the degree bound
   removes nothing (a product of at most [d] of them has degree at most [d]),
   so it acts only on a product of two or more factors one of which is
   nonlinear in the universals.  Why the bound: the number of factors alone
   lets such a product reach [d] times the atom's degree -- a premise holding
   a degree-10 template under a degree-10 conclusion gave products of ten
   copies of it, polynomials of degree 100 whose expansion did not finish in
   300 s -- while a certificate of a conclusion of degree [d] whose products
   all stay within degree [d] is the degree-[d] Handelman/Positivstellensatz
   form; a product above it can serve only through cancellation of its
   leading terms by others.  A single atom is always kept, so the Farkas
   (degree-1) certificate is never narrowed.  Sound for any choice of
   products: every product of premise atoms is non-negative on the premise. *)
(* the variables [in_x] holds of (the universals) occurring in [ps], sorted
   and without duplicates *)
let universals_in ~in_x (ps : P.t list) =
  List.dedup_and_sort ~compare:String.compare
  @@ List.concat_map ps ~f:(fun p ->
         List.concat_map (Map.Poly.keys p) ~f:(fun m ->
             List.filter_map m ~f:(fun (x, _) -> if in_x x then Some x else None)))

let products ~xdeg d (atoms : patom list) : (P.t * bool) list =
  let atoms = Array.of_list atoms in
  let degs = Array.map atoms ~f:(fun a -> xdeg a.p) in
  let n = Array.length atoms in
  let pruned = ref false in
  (* [k] factors taken so far, of degree [e] *)
  let rec go i r k e p s =
    if i = n || r = 0 then [ (p, s) ]
    else
      let e' = e + degs.(i) in
      go (i + 1) r k e p s
      @
      if k >= 1 && e' > d then (
        pruned := true;
        [])
      else go i (r - 1) (k + 1) e' (P.mul p atoms.(i).p) (s && atoms.(i).strict)
  in
  let prods = go 0 d 0 0 P.one true in
  if !pruned then ActCensus.note "pqe_native.products.degree_bounded";
  prods

(* [tighten ~is_int a]: a premise atom equivalent to [a] at every point whose
   variables [is_int] holds of take integer values, rounded so that its
   constant is integral and it is not strict; [a] itself when some variable of
   [a] is not such a variable (an unknown, a real universal) or [a] is
   constant.  How: [p = k (q + c)] with [k > 0] rational and [q] free of a
   constant term with coprime integer coefficients, so [q] is an integer at
   such points, and [q + c >= 0] iff [q >= ceil (-c)], [q + c > 0] iff [q >=
   floor (-c) + 1] (Chvatal-Gomory rounding of one inequality; Schrijver,
   "Theory of Linear and Integer Programming", Wiley, 1986, ch. 23).  The
   rounded atom holds at every integer point of the original one and at no
   other integer point, and it cuts real points away, so a certificate over
   the reals for the rounded premise exists more often (an affine premise
   [x > 0] gives [x >= 1], which with Farkas proves [x >= 1]) and still
   proves the case at every integer point. *)
let tighten ~is_int ({ p; strict } as a) =
  let c = Option.value (Map.Poly.find p Mono.one) ~default:Q.zero in
  let q = Map.Poly.remove p Mono.one in
  if
    Map.Poly.is_empty q
    || not
         (Map.Poly.for_alli q ~f:(fun ~key ~data:_ ->
              List.for_all key ~f:(fun (x, _) -> is_int x)))
  then a
  else
    let l =
      Map.Poly.fold q ~init:Z.one ~f:(fun ~key:_ ~data acc ->
          Z.lcm acc (Q.den data))
    in
    let g =
      Map.Poly.fold q ~init:Z.zero ~f:(fun ~key:_ ~data acc ->
          Z.gcd acc (Q.num (Q.mul data (Q.of_bigint l))))
    in
    let k = Q.make l g in
    let q = P.scale k q and c = Q.mul k c in
    let minus_c = Q.neg c in
    let bound =
      if strict then Z.succ (Z.fdiv (Q.num minus_c) (Q.den minus_c))
      else Z.cdiv (Q.num minus_c) (Q.den minus_c)
    in
    { p = P.add q (P.const (Q.of_bigint (Z.neg bound))); strict = false }

let z3_sat phi =
  try
    Z3Smt.Z3interface.check_sat ~id:None ~timeout:(Some 2000) (get_fenv ())
      [ phi ]
  with exn_ when not (Timer.is_async exn_) -> `Unknown (Exn.to_string exn_)

(* [cav22_classify ~in_x ~is_unknown f g]: how the conclusion [g] of a case
   relates to its one premise atom [f] mentioning an unknown, for counting
   and the trace only (nothing in the encoding reads it).  The shape asked for is that of
   the consecution condition of Ji, Fu, Fang and Chen, "Affine Loop Invariant
   Generation via Matrix Algebra", CAV 2022: an affine template [f(c, x) =
   sum_j c_j x_j + c_0] in the premise and the same template after a
   deterministic affine update in the conclusion, [g(c, x) = f(c, T x + b)],
   whose Farkas multiplier of [f] that paper solves for rather than guesses.
   [`Composition (identity, renamed, s)]: [f] and [g] mention the same unknowns,
   both are affine in the universals with every monomial carrying at most
   one unknown to the first power, and an affine map [s] of the universals
   with [g = f o s] as polynomials is found; [identity] when [s] maps every
   universal to itself, [renamed] when [s] reaches a universal [f] does not
   mention; [s] itself maps each universal it moves to its image (a universal
   absent from [s] is mapped to itself).  How [s] is found: an unknown whose coefficient in [f] is [q x_j +
   k] ([q <> 0], one universal) fixes [s(x_j) = (coefficient in g - k) / q];
   a universal no unknown fixes this way is mapped to itself; then every
   coefficient (the unknown-free part included) is compared under [s].  So
   [`Not_composition] may also be a composition the heuristic did not find
   (a template whose coefficients mix several universals). *)
let cav22_classify ~in_x ~is_unknown (f : P.t) (g : P.t) =
  let unknowns_of (a : P.t) =
    Map.Poly.fold a ~init:String.Set.empty ~f:(fun ~key ~data:_ acc ->
        List.fold key ~init:acc ~f:(fun acc (x, _) ->
            if is_unknown x then Set.add acc x else acc))
  in
  (* [a] by unknown ([None]: its unknown-free part), each coefficient a
     polynomial in the universals; [None] when [a] is not such a template *)
  let by_unknown (a : P.t) =
    Map.Poly.fold a ~init:(Some Map.Poly.empty) ~f:(fun ~key ~data acc ->
        match acc with
        | None -> None
        | Some acc -> (
            let mc, mx = List.partition_tf key ~f:(fun (x, _) -> is_unknown x) in
            if
              Mono.degree_in in_x mx > 1
              || not (List.for_all mx ~f:(fun (x, _) -> in_x x))
            then None
            else
              match mc with
              | [] | [ (_, 1) ] ->
                  let k = match mc with [ (c, _) ] -> Some c | _ -> None in
                  Some
                    (Map.Poly.update acc k ~f:(fun old ->
                         P.add
                           (Option.value old ~default:P.zero)
                           (Map.Poly.singleton mx data)))
              | _ -> None))
  in
  if not (String.Set.equal (unknowns_of f) (unknowns_of g)) then
    `Other_unknowns
  else
    match (by_unknown f, by_unknown g) with
    | Some cf, Some cg -> (
        let coef m k = Option.value (Map.Poly.find m k) ~default:P.zero in
        (* [s] from the coefficients of one universal *)
        let s =
          Map.Poly.fold cf ~init:(Some String.Map.empty)
            ~f:(fun ~key ~data acc ->
              match (acc, key) with
              | None, _ | _, None -> acc
              | Some s, Some _ -> (
                  let lin, const =
                    Map.Poly.partitioni_tf data ~f:(fun ~key ~data:_ ->
                        not (List.is_empty key))
                  in
                  match Map.Poly.to_alist lin with
                  | [ ([ (x, 1) ], q) ] -> (
                      let image =
                        P.scale (Q.inv q) (P.sub (coef cg key) const)
                      in
                      match Map.find s x with
                      | Some image' when not (Map.Poly.equal Q.equal image image')
                        ->
                          None
                      | _ -> Some (Map.set s ~key:x ~data:image))
                  | _ -> Some s))
        in
        match s with
        | None -> `Not_composition
        | Some s ->
            let apply (a : P.t) =
              Map.Poly.fold a ~init:P.zero ~f:(fun ~key ~data acc ->
                  P.add acc
                    (List.fold key ~init:(P.const data) ~f:(fun p (x, e) ->
                         let v =
                           Option.value (Map.find s x) ~default:(P.var x)
                         in
                         List.fold (List.init e ~f:Fn.id) ~init:p
                           ~f:(fun p _ -> P.mul p v))))
            in
            let keys =
              List.dedup_and_sort ~compare:Poly.compare
                (Map.Poly.keys cf @ Map.Poly.keys cg)
            in
            if
              List.for_all keys ~f:(fun k ->
                  Map.Poly.equal Q.equal (apply (coef cf k)) (coef cg k))
            then
              let identity =
                Map.for_alli s ~f:(fun ~key ~data ->
                    Map.Poly.equal Q.equal data (P.var key))
              in
              let mentioned =
                Map.Poly.fold f ~init:String.Set.empty ~f:(fun ~key ~data:_ acc ->
                    List.fold key ~init:acc ~f:(fun acc (x, _) ->
                        if in_x x then Set.add acc x else acc))
              in
              let renamed =
                Map.exists s ~f:(fun image ->
                    Map.Poly.existsi image ~f:(fun ~key ~data:_ ->
                        List.exists key ~f:(fun (x, _) ->
                            in_x x && not (Set.mem mentioned x))))
              in
              `Composition (identity, renamed, s)
            else `Not_composition)
    | _ -> `Not_template

(* [cav22_shape]: [cav22_classify] without the map *)
let cav22_shape ~in_x ~is_unknown f g =
  match cav22_classify ~in_x ~is_unknown f g with
  | `Composition (identity, renamed, _) -> `Composition (identity, renamed)
  | (`Other_unknowns | `Not_template | `Not_composition) as r -> r

(* [str_of_map s]: the affine map [s] of a composition, one [x := t] per
   universal it moves, for the trace *)
let str_of_map (s : P.t String.Map.t) =
  String.concat ~sep:", "
    (List.filter_map (Map.to_alist s) ~f:(fun (x, t) ->
         if Map.Poly.equal Q.equal t (P.var x) then None
         else Some (sprintf "%s := %s" x (Term.str_of (P.to_term t)))))

(* [encode ~degree ~infeasibility ~unknowns ents]: the constraint over the
   unknowns and fresh multipliers ([pqe_mult_<n>], none a name in
   [unknowns]) whose models give values of the unknowns under which every
   entailment of [ents] holds, as the header says; raises [Unreadable] on an
   entailment outside the polynomial fragment.  Each element of [ents] is
   [(xs, ints, ants, concs)], the entailment [forall xs. /\ ants => \/ concs]
   with [ints] the universals of sort Int among [xs] (pre: [ints] is a subset
   of [xs]; only [int_tighten] reads it; a premise [is_int x] is read always).  With [linear_emptiness] (read
   only with [infeasibility]) a case with one premise atom mentioning an
   unknown gets its emptiness certificate in the linear form of the header;
   the encoding has the same models in the unknowns either way.  With
   [fix_multipliers] every multiplier of a product mentioning an unknown is
   0 or 1 (header): the models in the unknowns are then a subset of those
   without it, so the result is a restriction, sound and not complete. *)
let encode ~degree ~infeasibility ?(int_tighten = false)
    ?(linear_emptiness = false) ?(fix_multipliers = false) ?(sos = false)
    ?(putinar = 0) ?(putinar_atoms = true) ?(univariate_skip = false)
    ?(raise_degree = true) ?(only_affine = false) ~unknowns
    (ents :
      (Ident.tvar Set.Poly.t
      * Ident.tvar Set.Poly.t
      * Formula.t list
      * Formula.t list)
      list) =
  let st = new_stats () in
  let counter = ref 0 in
  let rec fresh_mult () =
    incr counter;
    let name = sprintf "pqe_mult_%d" !counter in
    if Set.mem unknowns name then fresh_mult () else name
  in
  let is_unknown x = Set.mem unknowns x in
  let max_cases = 4096 in
  (* the satisfiability over the reals of a conjunction of atoms free of
     unknowns, asked once per distinct conjunction *)
  let memo = Hashtbl.create (module String) in
  let sat_status atoms =
    let phi =
      Formula.and_of
        (List.map atoms ~f:(fun { p; strict } ->
             (if strict then Formula.gt else Formula.geq)
               (P.to_term p) (T_real.rzero ())))
    in
    Hashtbl.find_or_add memo (Formula.str_of phi) ~default:(fun () ->
        match z3_sat phi with
        | `Unsat -> `Unsat
        | `Sat _ -> `Sat
        | _ ->
            st.undecided <- st.undecided + 1;
            `Undecided)
  in
  (* whether the polyhedron of the affine, unknown-free [atoms] is bounded:
     no direction [v <> 0] at which every atom's linear part is [>= 0] *)
  let bounded ~in_x atoms =
    let dir x = "pqe_dir_" ^ x in
    let lins =
      List.map atoms ~f:(fun { p; _ } ->
          Map.Poly.filter_keys p ~f:(function
            | [ (x, 1) ] -> in_x x
            | _ -> false))
    in
    let xs =
      List.dedup_and_sort ~compare:String.compare
        (List.concat_map lins ~f:(fun l ->
             List.concat_map (Map.Poly.keys l) ~f:(List.map ~f:fst)))
    in
    List.is_empty xs
    ||
    let rename l =
      Map.Poly.fold l ~init:P.zero ~f:(fun ~key ~data acc ->
          P.add acc
            (Map.Poly.singleton
               (List.map key ~f:(fun (x, e) -> (dir x, e)))
               data))
    in
    let phi =
      Formula.and_of
        (Formula.or_of
           (List.map xs ~f:(fun x ->
                Formula.neq (P.to_term (P.var (dir x))) (T_real.rzero ())))
        :: List.map lins ~f:(fun l ->
            Formula.geq (P.to_term (rename l)) (T_real.rzero ())))
    in
    match z3_sat phi with `Unsat -> true | _ -> false
  in
  (* the constraint that [target] -- or, for [None], [0 > 0] -- follows from
     [atoms] by the products of degree at most [d]; with [pivot], from
     [atoms] and the atom [pivot] taken with the fixed multiplier 1 (so a
     strict [pivot] makes the strict weight positive by itself); with
     [fix_multipliers], the multiplier of a product mentioning an unknown is
     0 or 1, written as the header says; with [farkas_exact], no Putinar
     multiplier (below), which the caller asserts changes no model in the
     unknowns; with [atoms_exact], no Putinar multiplier on a premise atom
     (the constant 1's is kept), which the caller asserts likewise *)
  let cert ?pivot ?watch ?(farkas_exact = false) ?(atoms_exact = false) ~in_x
      d atoms target =
    let prods = products ~xdeg:(P.degree_in in_x) d atoms in
    st.products <- Int.max st.products (List.length prods);
    let base, base_strict =
      match pivot with Some { p; strict } -> (p, strict) | None -> (P.zero, false)
    in
    let real x = Term.mk_var (Ident.Tvar x) T_real.SReal in
    let sum, stricts, nonneg =
      List.fold prods ~init:(base, [], []) ~f:(fun (sum, ss, nn) (m, s) ->
          let l = fresh_mult () in
          st.multipliers <- st.multipliers + 1;
          Option.iter watch ~f:(fun (w, r) ->
              if Map.Poly.equal Q.equal w m then r := Some l);
          let lt = real l in
          let ss = if s then lt :: ss else ss in
          if P.mentions ~f:is_unknown m then (
            st.fixable <- st.fixable + 1;
            ActCensus.note "pqe_native.fixmult.fixable");
          if fix_multipliers && P.mentions ~f:is_unknown m then
            (* [l * m] as [sum_k t_k x^k] with [t_k] the coefficient [m_k]
               when [l = 1] and 0 when [l = 0] *)
            let parts =
              List.map (Map.Poly.to_alist (P.by_x in_x m)) ~f:(fun (mx, mk) ->
                  (mx, mk, fresh_mult ()))
            in
            let contrib =
              List.fold parts ~init:P.zero ~f:(fun acc (mx, _, t) ->
                  P.add acc (P.mul (P.var t) (Map.Poly.singleton mx Q.one)))
            in
            let choice v f =
              Formula.and_of
                (Formula.eq lt (T_real.mk_real v)
                :: List.map parts ~f:(fun (_, mk, t) ->
                    Formula.eq (real t) (f mk)))
            in
            ( P.add sum contrib,
              ss,
              Formula.or_of
                [
                  choice Q.one P.to_term;
                  choice Q.zero (fun _ -> T_real.rzero ());
                ]
              :: nn )
          else
            ( P.add sum (P.mul (P.var l) m),
              ss,
              Formula.geq lt (T_real.rzero ()) :: nn ))
    in
    let goal, strict =
      match target with Some (g, s) -> (g, s) | None -> (P.zero, true)
    in
    (* the monomials over [vars] of degree at most [d] *)
    let rec monos vars d =
      match vars with
      | [] -> [ Mono.one ]
      | x :: rest ->
          List.concat_map (List.range 0 (d + 1)) ~f:(fun e ->
              List.map (monos rest (d - e)) ~f:(fun m ->
                  if e = 0 then m else Mono.mul [ (x, e) ] m))
    in
    (* the universals of [ps], sorted *)
    let universals_of = universals_in ~in_x in
    (* a fresh sum of squares over [basis] and its constraints.  Without
       [putinar], the Gram matrix [L L^T]: [sum_j (sum_{i >= j} L_ij m_i)^2],
       [L] lower triangular with [L_jj >= 0].  With [putinar >= 2], the form
       [L D L^T]: [sum_j D_j (sum_{i >= j} L_ij m_i)^2] with [D_j >= 0] and
       [L_jj >= 0], whose [L] entries are recorded in [st.gram_ints].  Over
       the reals both are exactly the positive semidefinite Gram matrices.
       The second is so with integral [L] too, up to scaling: a rational
       semidefinite matrix has a rational [L D L^T] factorisation (unit
       lower triangular [L], rational [D >= 0]), and multiplying column [j]
       of [L] by an integer [d] while dividing [D_j] by [d^2] makes [L]
       integral.  So a search over small integral [L] (beside integral
       unknowns: [bounded_ints]) reaches every rational certificate, and
       there the products [D_j L_ij L_kj] are linear in [D] once [L] is
       written in binary; an [L L^T] certificate as small as
       [s^2 + s + 1 = (s + 1/2)^2 + 3/4] has no integral [L]. *)
    let gram basis =
      let n = Array.length basis in
      List.fold (List.range 0 n) ~init:(P.zero, []) ~f:(fun (acc, cs) j ->
          let v, cs =
            List.fold (List.range j n) ~init:(P.zero, cs) ~f:(fun (v, cs) i ->
                let l = fresh_mult () in
                st.multipliers <- st.multipliers + 1;
                if putinar >= 2 then st.gram_ints <- l :: st.gram_ints;
                ( P.add v (P.mul (P.var l) (Map.Poly.singleton basis.(i) Q.one)),
                  if i = j then Formula.geq (real l) (T_real.rzero ()) :: cs
                  else cs ))
          in
          if putinar >= 2 then (
            let d = fresh_mult () in
            st.multipliers <- st.multipliers + 1;
            ( P.add acc (P.mul (P.var d) (P.mul v v)),
              Formula.geq (real d) (T_real.rzero ()) :: cs ))
          else (P.add acc (P.mul v v), cs))
    in
    (* with [sos], a conclusion of degree [2k >= 2] in the universals also
       gets a sum-of-squares addend [sum_j (sum_i L_ij m_i)^2] over the
       monomials [m] of degree at most [k] in its universals, [L] lower
       triangular with a non-negative diagonal (the Gram matrix [L L^T]:
       Putinar's multiplier of the constant 1, written as PolyQEnt writes it,
       after Chatterjee, Fu, Goharshady and Goharshady, PLDI 2020).  It is
       non-negative everywhere, so every model of the encoding still proves
       the case (soundness needs no premise); it is what certifies a
       conclusion such as [n^2 + a n + b >= 0] whose universal no premise
       bounds, which no product of premises can.  Left out above 12
       monomials (the Gram matrix grows quadratically). *)
    let sum, nonneg, has_addend =
      let gdeg = P.degree_in in_x goal in
      if (not sos) || gdeg < 2 then (sum, nonneg, false)
      else
        let basis = Array.of_list (monos (universals_of [ goal ]) (gdeg / 2)) in
        if Array.length basis > 12 then (sum, nonneg, false)
        else
          let g, cs = gram basis in
          (P.add sum g, cs @ nonneg, true)
    in
    (* with [putinar = 2k >= 2] and a conclusion (not an emptiness
       certificate), every premise atom [f_i] also gets a sum-of-squares
       multiplier [h_i] of degree [2k] in the case's universals, and the
       constant 1 one too unless [sos] gave it above: Putinar's form
       [g = h_0 + sum_i h_i f_i] (Putinar, "Positive polynomials on compact
       semi-algebraic sets", Indiana Univ. Math. J. 42(3), 1993), with each
       [h_i = m^T L_i L_i^T m] over the monomials [m] of degree at most [k],
       as PolyQEnt writes it.  [h_i] is written with a fresh coefficient
       [t_{i,u}] per monomial [u] of [m m^T], each tied to its entry sum of
       [L_i L_i^T] by an equation, so the product [h_i f_i] is bilinear (in
       the [t] and the unknowns of [f_i]) rather than cubic.  Sound with no
       premise on the case: [h_i >= 0] everywhere and [f_i >= 0] on the
       premise, so every model still proves the case; the degree of the
       certificate is not bounded, so the terms above the conclusion's
       degree must cancel, which the coefficient equations demand.  These
       multipliers do not count for strictness (a strict conclusion still
       needs a strict product with a positive multiplier), which only
       narrows the encoding.  Left out above 12 monomials, as above, and
       left out with [farkas_exact] (an affine case whose premise is
       nonempty or has an emptiness disjunct: see [encode_case]). *)
    let sum, nonneg =
      match target with
      | Some _ when putinar >= 2 && farkas_exact ->
          ActCensus.note "pqe_native.putinar.affine_case_skipped";
          (sum, nonneg)
      | Some _ when putinar >= 2 ->
          let basis =
            Array.of_list
              (monos
                 (universals_of (goal :: List.map atoms ~f:(fun a -> a.p)))
                 (putinar / 2))
          in
          let n = Array.length basis in
          if n > 12 then (sum, nonneg)
          else (
            ActCensus.note "pqe_native.putinar.multipliers";
            (* [h] with one coefficient variable per monomial of [m m^T] *)
            let sos_multiplier () =
              let g, cs = gram basis in
              let coeffs = P.by_x in_x g in
              Map.Poly.fold coeffs ~init:(P.zero, cs)
                ~f:(fun ~key:u ~data:c (h, cs) ->
                  let t = fresh_mult () in
                  st.multipliers <- st.multipliers + 1;
                  ( P.add h (P.mul (P.var t) (Map.Poly.singleton u Q.one)),
                    Formula.eq (real t) (P.to_term c) :: cs ))
            in
            let sum, nonneg =
              if has_addend then (sum, nonneg)
              else
                let h0, cs = sos_multiplier () in
                (P.add sum h0, cs @ nonneg)
            in
            (* without [putinar_atoms], the constant 1's multiplier only:
               the products of premises keep their constant multipliers;
               with [atoms_exact] likewise (a univariate case of degree 2
               whose premise atoms are affine and unknown-free: see
               [encode_case]) *)
            if not putinar_atoms then (sum, nonneg)
            else if atoms_exact then (
              ActCensus.note "pqe_native.putinar.univariate_case_skipped";
              (sum, nonneg))
            else (
              if not (List.is_empty atoms) then
                st.atom_blocks <- st.atom_blocks + 1;
              List.fold atoms ~init:(sum, nonneg) ~f:(fun (sum, nonneg) a ->
                  let h, cs = sos_multiplier () in
                  (P.add sum (P.mul h a.p), cs @ nonneg))))
      | _ -> (sum, nonneg)
    in
    let eqs =
      Map.Poly.fold
        (P.by_x in_x (P.sub goal sum))
        ~init:[]
        ~f:(fun ~key:_ ~data acc ->
          if Map.Poly.is_empty data then acc
          else Formula.eq (P.to_term data) (T_real.rzero ()) :: acc)
    in
    let strictness =
      if (not strict) || base_strict then []
      else
        match stricts with
        | [] -> [ Formula.mk_false () ]
        | [ t ] -> [ Formula.gt t (T_real.rzero ()) ]
        | t :: ts -> [ Formula.gt (T_real.mk_rsum t ts) (T_real.rzero ()) ]
    in
    Formula.and_of (eqs @ nonneg @ strictness)
  in
  (* one case: [lits] (a conjunction) implies [target] *)
  let encode_case ~in_x ~is_int lits target =
    st.cases <- st.cases + 1;
    if List.exists lits ~f:(function Bool false -> true | _ -> false) then (
      st.dropped <- st.dropped + 1;
      None)
    else
      let atoms =
        List.concat_map lits ~f:(function
          | Ge (p, strict) -> [ { p; strict } ]
          | Eq p -> [ { p; strict = false }; { p = P.neg p; strict = false } ]
          | Bool _ | Int _ -> [])
      in
      (* a premise [is_int x] makes [x] an integer in this case; a premise
         [not (is_int x)] is left out, which only weakens the premise.  The
         atoms over such variables are rounded ([tighten]) whether or not
         [int_tighten] is on: the premise states their integrality, so the
         rounded atom has the same points in the case and a certificate over
         the reals exists more often (with [x] an integer, [x < 1] is [x <=
         0]; over the reals the gap [0 < x < 1] can leave every affine
         certificate out).  [int_tighten] adds the universals of sort Int,
         which state no such premise. *)
      let premise_int x =
        List.exists lits ~f:(function
          | Int (y, true) -> in_x x && String.equal x y
          | _ -> false)
      in
      let is_int x = (int_tighten && is_int x) || premise_int x in
      let int_premise =
        List.exists lits ~f:(function Int (_, true) -> true | _ -> false)
      in
      if int_premise then st.int_premises <- st.int_premises + 1;
      let atoms =
        if not (int_tighten || int_premise) then atoms
        else
          List.map atoms ~f:(fun a ->
              let a' = tighten ~is_int a in
              if
                (not (Bool.equal a.strict a'.strict))
                || not (Map.Poly.equal Q.equal a.p a'.p)
              then (
                st.tightened <- st.tightened + 1;
                if not int_tighten then
                  ActCensus.note "pqe_native.is_int_premise_rounded");
              a')
      in
      let fixed, param =
        List.partition_tf atoms ~f:(fun a -> not (P.mentions ~f:is_unknown a.p))
      in
      let fixed_status =
        if List.is_empty fixed then `Sat else sat_status fixed
      in
      if Poly.equal fixed_status `Unsat then (
        st.dropped <- st.dropped + 1;
        None)
      else (
        (* the census of [cav22_shape] (counts and notes only) *)
        let composition =
        match (param, target) with
        | [ a ], Some (g, _) when P.mentions ~f:is_unknown g -> (
            st.one_param <- st.one_param + 1;
            ActCensus.note "pqe_native.cav22.one_template";
            match cav22_classify ~in_x ~is_unknown a.p g with
            | `Other_unknowns ->
                st.shape_other_unknowns <- st.shape_other_unknowns + 1;
                None
            | `Not_template ->
                st.shape_not_template <- st.shape_not_template + 1;
                None
            | `Not_composition ->
                st.shape_not_composition <- st.shape_not_composition + 1;
                ActCensus.note "pqe_native.cav22.same_unknowns";
                None
            | `Composition (true, _, _) ->
                st.shape_identity <- st.shape_identity + 1;
                ActCensus.note "pqe_native.cav22.same_unknowns";
                None
            | `Composition (false, renamed, s) ->
                st.shape_composition <- st.shape_composition + 1;
                if renamed then st.shape_renamed <- st.shape_renamed + 1;
                if List.is_empty fixed then
                  st.shape_unguarded <- st.shape_unguarded + 1;
                ActCensus.note "pqe_native.cav22.same_unknowns";
                ActCensus.note "pqe_native.cav22.composition";
                Some (a.p, s))
        | _ -> None
        in
        let affine_atoms =
          List.for_all atoms ~f:(fun a -> P.degree_in in_x a.p <= 1)
        in
        let affine_case =
          affine_atoms
          && Option.for_all target ~f:(fun (g, _) -> P.degree_in in_x g <= 1)
        in
        (* [only_affine]: a case not affine in the universals is left out
           (encoded as [true]), so the system is the conjunction of the
           affine cases' certificates alone.  Its models include every model
           of the whole system at the same unknowns' values projected, and it
           has none when no stage's system has one, provided every affine
           case kept without an emptiness certificate has a premise proved
           satisfiable (Farkas's lemma and Motzkin's transposition theorem
           at the fixed unknowns: an affine case that holds has a degree-1
           certificate, whatever certificate another stage gave it). *)
        if only_affine && not affine_case then (
          st.omitted <- st.omitted + 1;
          Some (Formula.mk_true ()))
        else
        let d =
          if affine_case then (
            st.affine <- st.affine + 1;
            1)
          else (
            if not affine_atoms then st.unbounded <- st.unbounded + 1
            else if not (List.is_empty param) then
              st.parametric <- st.parametric + 1
            else if bounded ~in_x atoms then st.bounded <- st.bounded + 1
            else st.unbounded <- st.unbounded + 1;
            let raised =
              Int.max degree
                (Option.value_map target ~default:1 ~f:(fun (g, _) ->
                     P.degree_in in_x g))
            in
            if raised > degree then st.raised <- st.raised + 1;
            if raise_degree then raised else degree)
        in
        (* the atoms whose multiplier the linear form of the emptiness
           certificate fixes to 1, one form each: the one premise atom with
           unknowns, or the two atoms [p >= 0] and [-p >= 0] of one equation
           with unknowns (pre: the unknown-free atoms are proved satisfiable,
           else an emptiness certificate giving the pivot weight 0 could be
           the only one) *)
        let pivots =
          match (param, fixed_status) with
          | [ a ], `Sat -> Some [ a ]
          | [ a; b ], `Sat
            when (not a.strict) && (not b.strict)
                 && Map.Poly.equal Q.equal b.p (P.neg a.p) ->
              Some [ a; b ]
          | _ -> None
        in
        let emptiness =
          if not infeasibility then []
          else if List.is_empty param then (
            st.no_emptiness <- st.no_emptiness + 1;
            [])
          else
            match pivots with
            | Some pivots ->
                st.linear_emptiness <- st.linear_emptiness + 1;
                ActCensus.note
                  (if List.length pivots = 1 then
                     "pqe_native.empty1.linear_one_atom"
                   else "pqe_native.empty1.linear_one_eq");
                if linear_emptiness then (
                  ActCensus.note "pqe_native.empty1.normalised";
                  List.map pivots ~f:(fun pivot ->
                      cert ~pivot ~in_x 1 fixed None))
                else [ cert ~in_x 1 atoms None ]
            | None ->
                st.bilinear_emptiness <- st.bilinear_emptiness + 1;
                ActCensus.note
                  (if Poly.equal fixed_status `Sat then
                     "pqe_native.empty1.bilinear_several_atoms"
                   else "pqe_native.empty1.bilinear_undecided");
                [ cert ~in_x 1 atoms None ]
        in
        (* [farkas_exact]: the case's Putinar multipliers can be left out
           without changing the models of the system in the unknowns.
           Contract: true only for an affine case (conclusion and every
           premise atom of degree at most 1 in the universals) without
           [fix_multipliers] whose premise either has no atom with an
           unknown and was proved satisfiable, or carries the emptiness
           disjunct ([infeasibility] with an atom with an unknown).  Why
           exact: fix the unknowns' values.  A Putinar certificate is sound,
           so the case then holds.  If its premise polyhedron is nonempty,
           the affine Farkas lemma (non-strict conclusion) or Motzkin's
           transposition theorem (strict conclusion: a positive multiplier
           on the constant 1 or on a strict atom) gives a certificate from
           the degree-1 products [cert] already offers, the constant 1
           included and strict; if it is empty, the same theorems give the
           emptiness disjunct's certificate of [0 > 0].  So every model of
           the case's constraint with the multipliers is, in the unknowns,
           a model of it without them.  The proviso matters: on an empty
           premise without the emptiness disjunct, sums of squares can
           certify a conclusion no Farkas combination reaches ([x >= 1],
           [-x >= 0] entail [y >= 0]; [y = (y + 1/2)^2 - (y^2 + 1/4)] with
           [y^2 + 1/4] times both premises, whose sum is [-1]); so can
           unrestricted multipliers where [fix_multipliers] restricts the
           Farkas ones to 0 or 1.  Over the affine cases the multipliers
           were only cost: on a QFL lower-bound system with 51 cases, 45 of
           them affine, the stage that gives every case the constant 1's
           sum of squares did not return within 600 s with them and was
           unsat within 20 s without them. *)
        let farkas_exact =
          affine_case && (not fix_multipliers)
          &&
          match param with
          | [] -> Poly.equal fixed_status `Sat
          | _ :: _ -> infeasibility
        in
        (* [atoms_exact] (with [univariate_skip]): the case's Putinar
           multipliers on premise atoms can be left out, the constant 1's
           kept, without changing the models of the system in the unknowns.
           Contract: true only for a case with exactly one universal [x]
           (over the conclusion and the premise atoms together), a
           conclusion of degree at most 2 in it, products of degree [d = 2],
           and premise atoms of degree at most 1 in [x] that mention no other
           variable and were proved satisfiable together.  Why exact: fix
           the unknowns' values; the conclusion is then a real polynomial
           [g] of degree at most 2 in [x].  A Putinar certificate is an
           identity in [x], so it shows [g >= 0] on the closed set [T] where
           every premise atom is [>= 0] (strictness relaxed), a non-empty
           interval: a point, a bounded interval [a, b], a half-line or the
           line.  On such a [T] a [g] of degree at most 2 that is [>= 0] is
           [s + l (x - a)(b - x) + u (x - a) + v (b - x)] with [s] a sum of
           squares of degree at most 2 and [l, u, v >= 0] (the S-lemma at
           degree 2 on [[a, b]]; on a half-line [s + u (x - a)]; on the line
           [s]; on a point, [u] or [v] stands for [g'(a)] and [l] for a
           negative leading coefficient), and [x - a], [b - x] are positive
           multiples of the premise atoms that bound [T], so [g] has a
           certificate from the constant 1's sum of squares and the
           products of degree at most 2 alone.  A strict conclusion: the
           same applied to [g] less the strict product the model weighted
           positively (degree at most [d = 2]), with that product added
           back.  Each proviso is needed: with an unknown-free atom of
           degree 0 that is negative (an empty premise), [-1 >= 0] entails
           [-x^2 >= 0] by [x^2 * (-1)] and by no product; with two
           universals a degree-2 conclusion non-negative on a box need not
           be a sum of squares plus products of degree 2; with products of
           degree 3, the strict product removed may leave a cubic.  The
           encoding of the system without these multipliers was unsat in
           1-5 s where with them it did not return in 300 s (QFL lower
           bounds over a premise [[99, 100]]). *)
        let atoms_exact =
          univariate_skip && d = 2 && Poly.equal fixed_status `Sat
          && List.for_all atoms ~f:(fun a ->
              P.degree_in in_x a.p <= 1
              && not (P.mentions ~f:(fun v -> not (in_x v)) a.p))
          &&
          match target with
          | Some (g, _) -> (
              P.degree_in in_x g <= 2
              &&
              match universals_in ~in_x (g :: List.map atoms ~f:(fun a -> a.p))
              with
              | [ _ ] -> true
              | _ -> false)
          | None -> false
        in
        let concl =
          match target with
          | None -> []
          | Some _ -> (
              match composition with
              | None -> [ cert ~farkas_exact ~atoms_exact ~in_x d atoms target ]
              | Some (f, s) ->
                  let r = ref None in
                  let c =
                    cert ~watch:(f, r) ~farkas_exact ~atoms_exact ~in_x d atoms
                      target
                  in
                  Option.iter !r ~f:(fun l ->
                      st.compositions <-
                        (l, str_of_map s, List.is_empty fixed)
                        :: st.compositions);
                  [ c ])
        in
        Some (Formula.or_of (concl @ emptiness)))
  in
  let encode_entailment (xs, ints, ants, concs) =
    st.entailments <- st.entailments + 1;
    let in_x x = Set.mem xs (Ident.Tvar x) in
    let is_int x = Set.mem ints (Ident.Tvar x) in
    let premise =
      List.fold ants ~init:[ [] ] ~f:(fun acc a ->
          let d = dnf ~read_is_int:true ~max:max_cases a in
          if List.length acc * List.length d > max_cases then
            unreadable "more than %d premise cases" max_cases
          else List.concat_map acc ~f:(fun x -> List.map d ~f:(fun y -> x @ y)))
    in
    (* the conclusion's clauses: each conjunction of the negation's
       disjunctive normal form, negated literal by literal *)
    let clauses =
      List.filter_map
        (dnf ~read_is_int:true ~max:max_cases
           (Formula.negate (Formula.or_of concs)))
        ~f:(fun negated ->
          let lits = List.concat_map negated ~f:negate_lit in
          (* an integrality literal is never the certified disjunct: it is
             put last, so that it is negated onto the premise *)
          let lits =
            let ints, others =
              List.partition_tf lits ~f:(function Int _ -> true | _ -> false)
            in
            others @ ints
          in
          if List.exists lits ~f:(function Bool true -> true | _ -> false)
          then None
          else
            Some
              (List.filter lits ~f:(function Bool false -> false | _ -> true)))
    in
    List.concat_map premise ~f:(fun case ->
        List.concat_map clauses ~f:(fun clause ->
            let target, rest =
              match clause with [] -> (None, []) | l :: rest -> (Some l, rest)
            in
            (* the other disjuncts, negated onto the premise: a conjunction of
               disjunctions, so a product of cases *)
            let extra =
              List.fold rest ~init:[ [] ] ~f:(fun acc l ->
                  let alts = negate_lit l in
                  List.concat_map acc ~f:(fun x ->
                      List.map alts ~f:(fun y -> y :: x)))
            in
            let targets =
              match target with
              | None -> [ None ]
              | Some (Ge (p, s)) -> [ Some (p, s) ]
              | Some (Eq p) -> [ Some (p, false); Some (P.neg p, false) ]
              | Some (Bool _) -> assert false (* filtered above *)
              | Some (Int _) ->
                  (* only integrality literals: the case must have an empty
                     premise, the stronger demand *)
                  [ None ]
            in
            List.concat_map extra ~f:(fun ex ->
                List.filter_map targets ~f:(fun t ->
                    encode_case ~in_x ~is_int (case @ ex) t))))
  in
  if infeasibility then ActCensus.note "pqe_native.empty1.stage_reached";
  let phis = List.concat_map ents ~f:encode_entailment in
  (Formula.and_of phis, st)

(* ---------------------------------------------------------------- *)
(* solving the encoding *)

(* [smtlib_of goal]: [goal] as an SMT-LIB script declaring each of its free
   variables a real constant, once.  Every variable of the encoding is real:
   the unknowns are read as real constants (an integer one is asked to take
   an integer value by the caller's [is_int] assertion) and the multipliers
   are made real.  A name can occur in [goal] at two sorts -- an integer
   unknown in a constraint over the unknowns alone and as a real variable in
   the encoded certificates -- so the declarations are by name, not by
   (name, sort): two declarations of one name are an error to Z3. *)
let smtlib_of goal =
  let decls =
    Set.to_list (Formula.term_sort_env_of goal)
    |> List.dedup_and_sort ~compare:(fun (x, _) (y, _) ->
        Ident.tvar_compare x y)
    |> List.map ~f:(fun (x, s) ->
        (* every variable is real but a bit of [bounded_ints] *)
        if Term.is_bool_sort s then
          sprintf "(declare-const %s Bool)\n"
            (SMT.Smtlib2.str_of_term (Term.mk_var x T_bool.SBool))
        else
          sprintf "(declare-const %s Real)\n"
            (SMT.Smtlib2.str_of_term (Term.mk_var x T_real.SReal)))
  in
  String.concat decls
  ^ sprintf "(assert %s)\n(check-sat)\n" (SMT.Smtlib2.str_of_formula goal)

(* ---------------------------------------------------------------- *)
(* exact presolve of a linear real system *)

(* [presolve goal]: for a goal that is a conjunction of linear real
   comparisons -- what the encoding is when no certificate multiplies an
   unknown by a multiplier, as in a raised Handelman system whose premises
   mention no unknown -- an equivalent smaller goal, with equalities used to
   eliminate variables by Gaussian elimination over the rationals, and the
   eliminated variables' definitions.  [None] when the goal is not of that
   shape or no variable is eliminated.

   Contract.  Pre: [goal] is quantifier-free.  Post: [reduced] mentions no
   variable of [back]; [back] = [(x_n, p_n); ...; (x_1, p_1)], latest
   elimination first, where [p_i] mentions no [x_j] with [j <= i]; for every
   assignment [v] of the other variables, [v] satisfies [reduced] iff [v]
   extended by [x_n := p_n(v)], then [x_{n-1} := p_{n-1}(...)], ... down to
   [x_1], satisfies [goal] (each step is the substitution of an equality's
   solution, an equivalence).  So [reduced] is satisfiable iff [goal] is,
   and [extend] turns a model of [reduced] into one of [goal].

   Size.  A pivot (an equality row of [L] variables, eliminating a variable
   in [k] rows) is taken only when the bound [(L - 1)(k - 1)] on the new
   nonzeros it can create (Markowitz's count) keeps the total number of
   nonzero coefficients at most the input's: the system never grows in that
   count, whatever the order.  Why: Z3's own [solve-eqs] (its theory
   solver) made one such system robust to Z3's random seed but ran out of
   memory (over 7 GB) on another of 3,941 variables, where nothing bounds
   its fill-in; with the bound, the elimination on the first system (1,040
   variables, 525 equalities) removed 425 variables and lowered the nonzeros
   from 4,774 to 3,901, and Z3 then decided it under all of 10 seeds within
   12 s and 50 MB (8 of 10 without it). *)
type presolved = { reduced : Formula.t; back : (string * P.t) list }

let presolve (goal : Formula.t) : presolved option =
  let rec conjuncts acc = function
    | Formula.BinaryOp (Formula.And, a, b, _) -> conjuncts (conjuncts acc b) a
    | phi -> phi :: acc
  in
  let linear (p : P.t) =
    Map.Poly.for_alli p ~f:(fun ~key ~data:_ ->
        match key with [] | [ (_, 1) ] -> true | _ -> false)
  in
  (* a row: its polynomial, and how it is compared with 0 *)
  let row_of phi =
    match phi with
    | Formula.Atom (atom, _) -> (
        match lits_of_atom atom with
        | Some [ Eq p ] when linear p -> Some (p, `Eq)
        | Some [ Ge (p, strict) ] when linear p -> Some (p, `Ge strict)
        | Some [ Bool true ] -> Some (P.zero, `Ge false)
        | Some [ Bool false ] -> Some (P.const Q.minus_one, `Ge false)
        | _ -> None
        | exception Unreadable _ -> None)
    | _ -> None
  in
  match Option.all (List.map (conjuncts [] goal) ~f:row_of) with
  | None -> None
  | Some rows_l ->
      let rows = Array.of_list rows_l in
      let n = Array.length rows in
      let alive = Array.create ~len:n true in
      let vars_of (p : P.t) =
        Map.Poly.fold p ~init:[] ~f:(fun ~key ~data:_ acc ->
            match key with [ (x, _) ] -> x :: acc | _ -> acc)
      in
      let occ : (string, Int.Hash_set.t) Hashtbl.t =
        Hashtbl.create (module String)
      in
      let occ_of x =
        Hashtbl.find_or_add occ x ~default:(fun () -> Int.Hash_set.create ())
      in
      Array.iteri rows ~f:(fun i (p, _) ->
          List.iter (vars_of p) ~f:(fun x -> Hash_set.add (occ_of x) i));
      let size (p : P.t) = List.length (vars_of p) in
      let nnz0 = Array.fold rows ~init:0 ~f:(fun acc (p, _) -> acc + size p) in
      let nnz = ref nnz0 in
      let back = ref [] in
      let rec loop () =
        (* the cheapest pivot, ties broken by row and variable order *)
        let best = ref None in
        Array.iteri rows ~f:(fun i (p, kind) ->
            match kind with
            | `Eq when alive.(i) ->
                let l = size p in
                List.iter (vars_of p) ~f:(fun x ->
                    let k = Hash_set.length (occ_of x) in
                    let cost = (l - 1) * (k - 1) in
                    match !best with
                    | Some (c, _, _, _, _) when c <= cost -> ()
                    | _ -> best := Some (cost, i, x, l, k))
            | _ -> ());
        match !best with
        | Some (cost, i, x, l, k) when !nnz + cost - (k - 1) - l <= nnz0 ->
            let p, _ = rows.(i) in
            let a = Map.Poly.find_exn p [ (x, 1) ] in
            (* x = -(p - a x) / a *)
            let def =
              P.scale (Q.neg (Q.inv a)) (P.sub p (P.scale a (P.var x)))
            in
            alive.(i) <- false;
            List.iter (vars_of p) ~f:(fun y -> Hash_set.remove (occ_of y) i);
            nnz := !nnz - l;
            List.iter (Hash_set.to_list (occ_of x)) ~f:(fun j ->
                let pj, kind = rows.(j) in
                let b = Map.Poly.find_exn pj [ (x, 1) ] in
                let before = vars_of pj in
                let pj' =
                  P.add (Map.Poly.remove pj [ (x, 1) ]) (P.scale b def)
                in
                let after = vars_of pj' in
                List.iter before ~f:(fun y -> Hash_set.remove (occ_of y) j);
                List.iter after ~f:(fun y -> Hash_set.add (occ_of y) j);
                nnz := !nnz - List.length before + List.length after;
                rows.(j) <- (pj', kind));
            back := (x, def) :: !back;
            loop ()
        | _ -> ()
      in
      loop ();
      if List.is_empty !back then None
      else
        let atoms =
          List.filter_mapi (Array.to_list rows) ~f:(fun i (p, kind) ->
              if not alive.(i) then None
              else
                let t = P.to_term p and z = T_real.rzero () in
                Some
                  (Formula.mk_atom
                     (match kind with
                     | `Eq -> T_bool.mk_eq t z
                     | `Ge false -> T_real.mk_rgeq t z
                     | `Ge true -> T_real.mk_rgt t z)))
        in
        Some { reduced = Formula.and_of atoms; back = !back }

(* the variables the definitions of [back] mention, which a model of the
   reduced goal must report for [extend] *)
let presolve_inputs { back; _ } =
  List.fold back ~init:String.Set.empty ~f:(fun acc (x, p) ->
      Set.add
        (Map.Poly.fold p ~init:acc ~f:(fun ~key ~data:_ acc ->
             List.fold key ~init:acc ~f:(fun acc (y, _) -> Set.add acc y)))
        x)

(* ---------------------------------------------------------------- *)
(* bounded integer restriction *)

(* [bounded_ints ~ints ~bound goal]: [goal] restricted to the values in
   [-bound, bound] of the variables [ints], each such [x] written in binary:
   Boolean variables [b_0 ... b_(K-1)] with [x = sum_k 2^k [b_k] - bound]
   and [sum_k 2^k [b_k] <= 2 bound] ([K] the bit length of [2 bound]).  In
   every comparison a monomial [q x_1^e_1 ... r] (the [x_i] in [ints], [r]
   the rest) is rewritten, by those equations, as
   [sum q c_S ite(/\ S, r, 0)] over sets [S] of bits, [b^2 = b]: a system
   bilinear in the [ints] and the other variables (the encoding's unknowns
   and multipliers) becomes linear real arithmetic over Booleans, which
   Z3's [smt] core decides (DPLL(T) with an exact simplex).

   Contract.  Pre: [goal] quantifier-free.  Post: the models of the result,
   restricted to [goal]'s variables, are exactly the models of [goal] whose
   [ints] are integers in [-bound, bound] (each [x] stays a variable, tied
   to its bits by an equation, so a comparison whose polynomial cannot be
   read is kept as it is and stays exact).  So a model of it is a model of
   [goal], and over [bound = 1, 2, 4, ...] every integral model of [goal]
   is a model of one of them. *)
let bit_name x k = sprintf "%s__ib%d" x k

let bounded_ints ~(ints : string list) ~bound goal =
  let ints = String.Set.of_list ints in
  let rec bit_length n = if n <= 0 then 0 else 1 + bit_length (n / 2) in
  let nbits = Int.max 1 (bit_length (2 * bound)) in
  let bits x = List.init nbits ~f:(bit_name x) in
  (* [x] as a polynomial in its bits: bit sets (sorted lists) to
     coefficients *)
  let expansion x =
    (Map.Poly.singleton [] (Q.of_int (-bound)))
    |> fun m ->
    List.foldi (bits x) ~init:m ~f:(fun k m b ->
        Map.Poly.set m ~key:[ b ] ~data:(Q.of_bigint (Z.shift_left Z.one k)))
  in
  let mul_bits a b =
    Map.Poly.fold a ~init:Map.Poly.empty ~f:(fun ~key:s1 ~data:q1 acc ->
        Map.Poly.fold b ~init:acc ~f:(fun ~key:s2 ~data:q2 acc ->
            let s = List.dedup_and_sort ~compare:String.compare (s1 @ s2) in
            Map.Poly.change acc s ~f:(fun old ->
                let r = Q.add (Option.value old ~default:Q.zero) (Q.mul q1 q2) in
                if Q.equal r Q.zero then None else Some r)))
  in
  let bit_var b = Formula.of_bool_var (Ident.Tvar b) in
  let term_of_poly (p : P.t) =
    let summands =
      Map.Poly.fold p ~init:[] ~f:(fun ~key:mono ~data:q acc ->
          let im, rm = List.partition_tf mono ~f:(fun (x, _) -> Set.mem ints x) in
          if List.is_empty im then P.to_term (Map.Poly.singleton mono q) :: acc
          else
            let rest = P.to_term (Map.Poly.singleton rm Q.one) in
            let expanded =
              List.fold im ~init:(Map.Poly.singleton [] Q.one)
                ~f:(fun acc (x, e) ->
                  Fn.apply_n_times ~n:e (mul_bits (expansion x)) acc)
            in
            Map.Poly.fold expanded ~init:acc ~f:(fun ~key:s ~data:c acc ->
                let coeff = T_real.mk_real (Q.mul q c) in
                let body =
                  if List.is_empty s then rest
                  else
                    T_bool.ifte
                      (Formula.and_of (List.map s ~f:bit_var))
                      rest (T_real.rzero ())
                in
                T_real.mk_rmul coeff body :: acc))
    in
    match summands with
    | [] -> T_real.rzero ()
    | [ t ] -> t
    | t :: ts -> T_real.mk_rsum t ts
  in
  let rewrite atom =
    match atom with
    | Atom.App (Predicate.Psym sym, [ a; b ], info) -> (
        match P.sub (poly_of_term a) (poly_of_term b) with
        | p when P.mentions ~f:(Set.mem ints) p ->
            Formula.mk_atom
              (Atom.mk_psym_app ~info sym [ term_of_poly p; T_real.rzero () ])
        | _ -> Formula.mk_atom atom
        | exception Unreadable _ -> Formula.mk_atom atom)
    | _ -> Formula.mk_atom atom
  in
  let bit_sum x =
    T_real.mk_rsum (T_real.rzero ())
      (List.mapi (bits x) ~f:(fun k b ->
           T_bool.ifte (bit_var b)
             (T_real.mk_real (Q.of_bigint (Z.shift_left Z.one k)))
             (T_real.rzero ())))
  in
  let ties =
    List.concat_map (Set.to_list ints) ~f:(fun x ->
        [
          Formula.mk_atom
            (T_bool.mk_eq
               (Term.mk_var (Ident.Tvar x) T_real.SReal)
               (T_real.mk_rsub (bit_sum x) (T_real.mk_real (Q.of_int bound))));
          Formula.mk_atom
            (T_real.mk_rleq (bit_sum x) (T_real.mk_real (Q.of_int (2 * bound))));
        ])
  in
  Formula.and_of (Formula.map_atom ~f:rewrite goal :: ties)

(* [fix_unknowns values goal]: [goal] with each unknown named in [values]
   replaced by its rational value.  Pre: [goal] is quantifier-free (the
   encoding is), so the substitution captures nothing.  Post: the result's
   free variables are [goal]'s minus the names in [values]; for a goal that
   is an encoding, a model of the result extended by [values] is a model of
   [goal], so Theorem 1's soundness argument applies to it unchanged.  The
   encoding is linear in its multipliers, so with every unknown fixed the
   result is a linear real system (the Farkas and Handelman certificates),
   which an exact simplex decides; for a case affine in its universals,
   encoded with its emptiness certificate, it has a solution iff the case
   holds at [values] (Farkas' lemma and Motzkin's transposition theorem, as
   for the degree-1 encoding above). *)
let fix_unknowns values goal =
  let sub =
    Map.Poly.of_alist_exn
      (List.map values ~f:(fun (name, q) -> (Ident.Tvar name, T_real.mk_real q)))
  in
  Formula.subst sub goal

(* A value a model gives an unknown: a rational, or a real algebraic number
   [Alg (poly, n, lower)], the [n]-th real root (counted from 1 in increasing
   order) of the univariate polynomial [poly] in the variable [x] -- Z3's
   [root-obj], [LogicOld.T_real.Alge] -- with a rational [lower] bound of it
   for the callers that need a rational (rounding, a printed decimal).  Only
   Z3 answers with [Alg], and only for an irrational value. *)
type value = Rat of Q.t | Alg of Term.t * int * Q.t

(* [approx v]: [v] itself when rational, its lower bound otherwise *)
let approx = function Rat q -> q | Alg (_, _, lower) -> lower

(* [extend pre values]: [values], a model of [pre.reduced] (a variable it
   leaves out being 0, as everywhere a model is read), extended to the
   eliminated variables by their definitions, latest first; a variable
   [values] already gives keeps its value.  An algebraic value among those a
   definition reads leaves [values] as it is: the answer check then decides,
   and a miss costs the answer only. *)
let extend { back; _ } values =
  let env = String.Table.create () in
  let exact =
    List.for_all values ~f:(fun (x, v) ->
        match v with
        | Rat q ->
            Hashtbl.set env ~key:x ~data:q;
            true
        | Alg _ -> false)
  in
  if not exact then values
  else
    let value_of y = Option.value ~default:Q.zero (Hashtbl.find env y) in
    let added =
      List.filter_map back ~f:(fun (x, p) ->
          if Hashtbl.mem env x then None
          else
            let q =
              Map.Poly.fold p ~init:Q.zero ~f:(fun ~key ~data acc ->
                  Q.add acc
                    (List.fold key ~init:data ~f:(fun acc (y, e) ->
                         Fn.apply_n_times ~n:e (Q.mul (value_of y)) acc)))
            in
            Hashtbl.set env ~key:x ~data:q;
            Some (x, Rat q))
    in
    values @ added

(* ---------------------------------------------------------------- *)
(* a linear objective *)

(* [linear_poly p]: [p] has degree at most 1 *)
let linear_poly (p : P.t) =
  Map.Poly.for_alli p ~f:(fun ~key ~data:_ ->
      match key with [] | [ (_, 1) ] -> true | _ -> false)

(* [linear_goal goal]: [goal] is a Boolean combination of linear
   comparisons (no quantifier, no [is_int]), so that a linear objective over
   it is an optimisation question of linear real arithmetic, which Z3's
   optimiser answers exactly: a least value over a finite union of
   polyhedra.  Decided from the formula's shape alone, before any call. *)
let rec linear_goal (phi : Formula.t) =
  match phi with
  | Formula.Atom (atom, _) -> (
      match lits_of_atom atom with
      | Some lits ->
          List.for_all lits ~f:(function
            | Ge (p, _) | Eq p -> linear_poly p
            | Bool _ -> true
            | Int _ -> false)
      | None -> false
      | exception Unreadable _ -> false)
  | Formula.UnaryOp (Not, a, _) -> linear_goal a
  | Formula.BinaryOp ((And | Or | Imply | Iff), a, b, _) ->
      linear_goal a && linear_goal b
  | _ -> false

(* the name of the constant an objective is bound to in the script; no
   unknown or multiplier of the encoding has a name with a double
   underscore followed by this word *)
let objective_name = "coar__pqe_objective"

(* [objective_text ?pre goal obj]: the SMT-LIB text of the linear term [obj]
   over the encoding's unknowns, as a term over the variables of [goal]:
   with [pre] ([goal] its reduced system) each eliminated variable replaced
   by its definition, earliest elimination first (a definition mentions only
   variables eliminated after it or kept), and a variable [goal] does not
   mention read as 0, as a model's omission is read everywhere.  [None] when
   [obj] is not a linear polynomial. *)
let objective_text ?pre goal (obj : Term.t) =
  match poly_of_term obj with
  | exception Unreadable _ -> None
  | p when not (linear_poly p) -> None
  | p ->
      let subst_var x def (p : P.t) =
        match Map.Poly.find p [ (x, 1) ] with
        | None -> p
        | Some c -> P.add (Map.Poly.remove p [ (x, 1) ]) (P.scale c def)
      in
      let p =
        match pre with
        | None -> p
        | Some { back; _ } ->
            List.fold (List.rev back) ~init:p ~f:(fun p (x, def) ->
                subst_var x def p)
      in
      if not (linear_poly p) then None
      else
        let present =
          String.Set.of_list
            (List.map (Set.to_list (Formula.term_sort_env_of goal))
               ~f:(fun (x, _) -> Ident.name_of_tvar x))
        in
        let p =
          Map.Poly.filter_keys p ~f:(List.for_all ~f:(fun (x, _) -> Set.mem present x))
        in
        Some (SMT.Smtlib2.str_of_term (P.to_term p))

(* [solve ~timeout ~unknowns script]: the values Z3 gives the [unknowns] in a
   model of [script], [`Sat values] (an unknown the model leaves out is
   absent), or why there is none.

   The script is parsed into a context of its own and asked once, with no
   scope, of a solver running Z3's [smt] tactic and its [qfnra] tactic (the
   strategy the [z3] command picks for nonlinear real arithmetic, built on
   [nlsat]) in parallel, the first to answer deciding ([par-or]).  Neither
   alone is enough on these systems: on the dumped encodings of the
   omega-regular queries [smt] answered in 0.3-7 s five systems [qfnra]
   took 15-77 s over (bilinear, both [sat] and [unsat]), and did not answer
   in 60 s one that [qfnra] answered in 0.8 s; [par-or] answered all seven
   within 32 s, five of them within 2 s.  (An eighth, answered by neither
   in 60 s, is not answered by [par-or] in 120 s either.)  The tool's shared,
   pooled solvers are not used: they run every query on the incremental
   [smt] core, which is the half that does not answer the second kind.
   An algebraic (irrational) value is returned as [Alg]: the number itself,
   as Z3's [root-obj] (the [n]-th real root of a univariate polynomial), with
   a rational lower bound to 30 decimal digits beside it.  The caller checks
   the values against the entailments; a value Z3 prints in a form this
   reader does not parse falls back to that bound alone ([Rat]), which the
   check may then reject: it costs the answer and nothing else.

   With [objective] (the text of a linear term over the script's variables,
   [objective_text]) the script is asked of Z3's optimiser instead, which
   returns a model where the term takes its least value: the caller passes
   one only for a linear script ([linear_goal]), where that least value is
   exact (Z3's optimiser over linear real arithmetic; with a strict bound
   at the infimum, a model just above it).  The model is still checked by
   the caller like any, so the objective changes which model is returned,
   never whether an answer is right. *)
let solve_z3 ?objective ctx ~timeout ~unknowns script =
  let script =
    match objective with
    | None -> script
    | Some text ->
        (* the objective as a defined constant, declared before the script's
           closing [check-sat] *)
        let body =
          Option.value ~default:script
            (String.chop_suffix script ~suffix:"(check-sat)\n")
        in
        body
        ^ sprintf "(declare-const %s Real)\n(assert (= %s %s))\n"
            objective_name objective_name text
  in
  match Z3.SMT.parse_smtlib2_string ctx script [] [] [] [] with
  | exception Z3.Error msg -> `Unknown ("Z3 could not read the encoding: " ^ msg)
  | assertions -> (
      let params () =
        Option.map timeout ~f:(fun ms ->
            let params = Z3.Params.mk_params ctx in
            Z3.Params.add_int params (Z3.Symbol.mk_string ctx "timeout") ms;
            params)
      in
      let status, model, reason =
        match objective with
        | None ->
            let solver =
              Z3.Solver.mk_solver_t ctx
                (Z3.Tactic.par_or ctx
                   [
                     Z3.Tactic.mk_tactic ctx "smt";
                     Z3.Tactic.mk_tactic ctx "qfnra";
                   ])
            in
            Option.iter (params ()) ~f:(Z3.Solver.set_parameters solver);
            Z3.Solver.add solver (Z3.AST.ASTVector.to_expr_list assertions);
            let status = Z3.Solver.check solver [] in
            ( status,
              (fun () -> Z3.Solver.get_model solver),
              fun () -> Z3.Solver.get_reason_unknown solver )
        | Some _ ->
            let opt = Z3.Optimize.mk_opt ctx in
            Option.iter (params ()) ~f:(Z3.Optimize.set_parameters opt);
            Z3.Optimize.add opt (Z3.AST.ASTVector.to_expr_list assertions);
            let (_ : Z3.Optimize.handle) =
              Z3.Optimize.minimize opt
                (Z3.Arithmetic.Real.mk_const_s ctx objective_name)
            in
            let status = Z3.Optimize.check opt in
            ( status,
              (fun () -> Z3.Optimize.get_model opt),
              fun () -> Z3.Optimize.get_reason_unknown opt )
      in
      match status with
      | Z3.Solver.UNSATISFIABLE -> `Unsat
      | Z3.Solver.UNKNOWN -> `Unknown (reason ())
      | Z3.Solver.SATISFIABLE -> (
          match model () with
          | None -> `Unknown "Z3 gave no model"
          | Some model ->
              let rational e =
                if Z3.Arithmetic.is_rat_numeral e then
                  Some (Rat (Z3.Arithmetic.Real.get_ratio e))
                else if Z3.Arithmetic.is_algebraic_number e then
                  let lower =
                    Z3.Arithmetic.Real.get_ratio
                      (Z3.Arithmetic.Real.AlgebraicNumber.to_lower e 30)
                  in
                  match
                    Z3Smt.Z3interface.parse_root_obj
                      (Sexp.of_string (Z3.Expr.to_string e))
                  with
                  | poly, n -> Some (Alg (poly, n, lower))
                  | exception exn_ when not (Timer.is_async exn_) ->
                      Some (Rat lower)
                else None
              in
              `Sat
                (List.filter_map (Z3.Model.get_const_decls model) ~f:(fun d ->
                     let name = Z3.Symbol.to_string (Z3.FuncDecl.get_name d) in
                     if not (Set.mem unknowns name) then None
                     else
                       Option.bind
                         (Z3.Model.get_const_interp model d)
                         ~f:rational
                       |> Option.map ~f:(fun q -> (name, q))))))

let solve ?objective ~timeout ~unknowns script =
  solve_z3 ?objective (Z3.mk_context [ ("model", "true") ]) ~timeout ~unknowns
    script

(* [start_int_search ~timeout ~unknowns ~ints goal]: in a thread of its own,
   [goal] asked under [bounded_ints] with the bound 1, 2, 4, ... in turn,
   each a fresh Z3 context ([solve_z3]), until one is satisfiable (its
   values, integers on [ints], are the search's answer), one is undecided
   (the search ends with no answer), or [stop_int_search] is called.  An
   unsatisfiable bound only means no integral model within it, so the next
   one is asked.  Complete for integral models: one whose [ints] lie in
   [-B, B] is a model of the query of every bound from [B] on.  Nothing
   bounds the sequence itself: the caller stops it once its own question is
   settled ([solve_with_search]). *)
type int_search = {
  found : (string * value) list option Atomic.t;
  stopped : bool Atomic.t;
  current : Z3.context option Atomic.t;
  ended : bool Atomic.t;
      (** the thread has returned, with or without an answer *)
  refuted : bool Atomic.t;
      (** the question itself is unsatisfiable (only [start_ask] sets it: an
          unsatisfiable bound of the integer search refutes nothing) *)
}

let new_search () =
  {
    found = Atomic.make None;
    stopped = Atomic.make false;
    current = Atomic.make None;
    ended = Atomic.make false;
    refuted = Atomic.make false;
  }

let start_int_search ~timeout ~unknowns ~ints goal =
  let h = new_search () in
  let _thread =
    Caml_threads.Thread.create
      (fun () ->
        Timer.keep_off_this_thread ();
        Timer.protect ~finally:(fun () -> Atomic.set h.ended true) @@ fun () ->
        let rec go bound =
          if not (Atomic.get h.stopped) then (
            let ctx = Z3.mk_context [ ("model", "true") ] in
            Atomic.set h.current (Some ctx);
            (* a stop between the check above and the line before *)
            if Atomic.get h.stopped then ()
            else
              (* the restriction and its text inside the handler too: an
                 exception would end this thread unseen, the search silently
                 answering nothing *)
              match
                try
                  solve_z3 ctx ~timeout ~unknowns
                    (smtlib_of (bounded_ints ~ints ~bound goal))
                with exn_ when not (Timer.is_async exn_) ->
                  `Unknown (Exn.to_string exn_)
              with
              | `Sat values ->
                  ActCensus.note "pqe_native.int_search.sat";
                  Atomic.set h.found (Some values)
              | `Unsat -> go (2 * bound)
              | `Unknown _ -> ActCensus.note "pqe_native.int_search.unknown")
        in
        go 1)
      ()
  in
  h

let stop_int_search h =
  Atomic.set h.stopped true;
  Option.iter (Atomic.get h.current) ~f:(fun ctx ->
      try Z3.interrupt ctx with exn_ when not (Timer.is_async exn_) -> ())

(* [start_ask ~timeout ~unknowns script]: [solve]'s question in a thread of
   its own, as a search handle: its satisfiable answer is [found], any other
   ends it with nothing found.  Used to ask the system with [is_int] beside
   its real relaxation rather than after it: on RevTerm's DoubleNeg the
   Putinar stage's real relaxation stayed undecided for 300 s while the same
   system with [is_int] was answered in 0.3 s. *)
let start_ask ~timeout ~unknowns script =
  let h = new_search () in
  let ctx = Z3.mk_context [ ("model", "true") ] in
  Atomic.set h.current (Some ctx);
  let _thread =
    Caml_threads.Thread.create
      (fun () ->
        Timer.keep_off_this_thread ();
        Timer.protect ~finally:(fun () -> Atomic.set h.ended true) @@ fun () ->
        if not (Atomic.get h.stopped) then
          match
            try solve_z3 ctx ~timeout ~unknowns script
            with exn_ when not (Timer.is_async exn_) ->
              `Unknown (Exn.to_string exn_)
          with
          | `Sat values -> Atomic.set h.found (Some values)
          | `Unsat -> Atomic.set h.refuted true
          | `Unknown _ -> ())
      ()
  in
  h

(* [await_search ~also hs]: [`Sat] with the first model one of [hs] or
   [also] finds, [`Unsat] once one of [hs] is refuted, or [`Unknown] once
   every one of [hs] has ended with neither ([also] is not waited for: an
   integer search need not end by itself) *)
let await_search ?(also = []) hs =
  let rec wait () =
    match List.find_map (hs @ also) ~f:(fun h -> Atomic.get h.found) with
    | Some values -> `Sat values
    | None ->
        if List.exists hs ~f:(fun h -> Atomic.get h.refuted) then `Unsat
        else if List.for_all hs ~f:(fun h -> Atomic.get h.ended) then
          `Unknown "no model"
        else (
          Caml_threads.Thread.delay 0.01;
          wait ())
  in
  wait ()

(* [solve_with_search hs ~timeout ~unknowns script]: [solve]'s answer, unless
   one of the searches [hs] finds a model first, which is then the answer
   (it is a model of the same system, with integral unknowns).  Z3 runs in a
   thread of its own, as in [race_threaded], and is left to end by itself
   when the search wins ([Z3.interrupt] does not stop [par-or] promptly). *)
let solve_with_search hs ~timeout ~unknowns script =
  let ctx = Z3.mk_context [ ("model", "true") ] in
  let z3 = Atomic.make None in
  let z3_thread =
    Caml_threads.Thread.create
      (fun () ->
        Timer.keep_off_this_thread ();
        Atomic.set z3
          (Some
             (try solve_z3 ctx ~timeout ~unknowns script
              with exn_ when not (Timer.is_async exn_) ->
                `Unknown ("Z3: " ^ Exn.to_string exn_))))
      ()
  in
  let interrupt_z3 () =
    try Z3.interrupt ctx with exn_ when not (Timer.is_async exn_) -> ()
  in
  let rec wait () =
    match
      (Atomic.get z3, List.find_map hs ~f:(fun (h : int_search) -> Atomic.get h.found))
    with
    | Some ((`Sat _ | `Unsat) as a), _ ->
        Caml_threads.Thread.join z3_thread;
        a
    | _, Some values ->
        interrupt_z3 ();
        ActCensus.note "pqe_native.int_search.won";
        `Sat
          (List.filter values ~f:(fun (x, _) -> Set.mem unknowns x))
    | Some (`Unknown _ as a), None ->
        Caml_threads.Thread.join z3_thread;
        a
    | None, None ->
        Caml_threads.Thread.delay 0.01;
        wait ()
  in
  try wait ()
  with exn_ ->
    interrupt_z3 ();
    raise exn_

(* [solve_yices ~timeout ~unknowns goal]: [solve]'s answer from Yices's MCSAT
   (de Moura and Jovanovic, "A Model-Constructing Satisfiability Calculus",
   VMCAI 2013; Jovanovic and de Moura, "Solving Non-linear Arithmetic", IJCAR
   2012), run as a separate process on [goal] itself.  A value Yices prints as
   a decimal approximation (an algebraic number) is taken as that decimal;
   the caller's check catches a miss, as for [solve]. *)
let yices_report ~unknowns goal =
  Set.to_list (Formula.term_sort_env_of goal)
  |> List.filter_map ~f:(fun (x, _) ->
      if Set.mem unknowns (Ident.name_of_tvar x) then Some (x, T_real.SReal)
      else None)

let of_yices_answer = function
  | `Unsat -> `Unsat
  | `Unknown why -> `Unknown ("Yices: " ^ why)
  | `Sat values ->
      `Sat
        (List.filter_map values ~f:(fun (x, (v : Yices.YicesSmt.value)) ->
             match v.term with
             | Term.FunApp (T_real.Real q, [], _) ->
                 Some (Ident.name_of_tvar x, Rat q)
             | _ -> None))

let secs_of_ms ms = Int.max 1 ((ms + 999) / 1000)

let solve_yices ~timeout ~unknowns goal =
  of_yices_answer
    (Yices.YicesSmt.check_sat
       ?timeout:(Option.map timeout ~f:secs_of_ms)
       ~report:(yices_report ~unknowns goal)
       goal)

(* [solve_race ~timeout ~unknowns ~goal script]: [solve] and [solve_yices]
   at once, the first decided answer ([`Sat] or [`Unsat]) winning; [`Unknown]
   only when neither decides.  Z3 runs in this thread (its check releases the
   OCaml runtime, as the binding's [n_solver_check] does), Yices in a process
   watched by a system thread that interrupts Z3 ([Z3.interrupt], the
   context's) as soon as Yices decides; when Z3 decides first the process is
   stopped.  The watcher keeps the timer's signals off itself, so a timeout
   of the caller is raised in this thread; on any exception here the process
   is stopped and the watcher joined before it propagates, so no process or
   thread outlives the call.  [on_decider] is told which solver's answer is
   returned (["Z3"] or ["Yices"]; nothing when neither decides), so that a
   trace can say where the race changed the answer [solve] would give.

   With [yices_models = false] a Yices [`Sat] does not end the race: Z3's
   model is taken whenever Z3 decides, and Yices's only when Z3 does not.
   Why: a model steers what the caller asks next (the omega-regular
   synthesis narrows its parameters and templates level by level from it).
   With Yices's models the race lost five pGCL omega-regular files that Z3
   alone decides (one run each, at a local load of 30-45); on the one traced,
   its calls took other models from the second on and later met a bilinear
   system that took 236 s.  The gains traced (two QFL omega-regular files)
   came from a Yices [`Unsat] on a system Z3 did not decide.

   Why both: on 72 systems this encoder wrote for omega-regular and
   lower-bound queries, replayed at 60 s each (Yices 2.7.0, Z3 5.1.0), Yices
   decided all 72 (the slowest in 26 s) and Z3's [par-or] 65, with the same
   verdict wherever both decided; Yices was the faster on 68, Z3 on 4 (by
   0.3-2.8 s).  Z3 is kept in the race so that a system Yices does not
   decide, or an input its encoding refuses, still gets today's answer. *)
(* [standard_literals script]: [script] with every negative numeral written
   [-k] (a spelling Z3 accepts and the SMT-LIB standard does not) written
   [(- k)], which MathSAT requires; nothing else changes *)
let standard_literals script =
  let b = Buffer.create (String.length script + 64) in
  let n = String.length script in
  let is_num_char c = Char.is_digit c || Char.equal c '.' in
  let rec go i =
    if i >= n then ()
    else
      let c = script.[i] in
      let prev_ok = i = 0 || Char.equal script.[i - 1] ' ' || Char.equal script.[i - 1] '(' in
      if Char.equal c '-' && prev_ok && i + 1 < n && Char.is_digit script.[i + 1] then (
        let j = ref (i + 1) in
        while !j < n && is_num_char script.[!j] do incr j done;
        Buffer.add_string b "(- ";
        Buffer.add_string b (String.sub script ~pos:(i + 1) ~len:(!j - i - 1));
        Buffer.add_char b ')';
        go !j)
      else (
        Buffer.add_char b c;
        go (i + 1))
  in
  go 0;
  Buffer.contents b

(* [start_mathsat ~timeout ~unknowns script]: MathSAT 5 started on the very
   script Z3 is given ([smtlib_of]'s, standard literals), asked for the
   values of the [unknowns] it declares; [`Done] when there is no binary *)
let start_mathsat ~timeout ~unknowns script =
  match MathSAT.MathsatSmt.binary () with
  | None -> `Done (`Unknown "MathSAT: no mathsat binary")
  | Some bin ->
      let printed x = SMT.Smtlib2.str_of_term (Term.mk_var (Ident.Tvar x) T_real.SReal) in
      let names =
        List.filter (Set.to_list unknowns) ~f:(fun x ->
            String.is_substring script ~substring:(sprintf "(declare-const %s " (printed x)))
      in
      let body =
        String.chop_suffix_if_exists (standard_literals script) ~suffix:"(check-sat)\n"
      in
      let text =
        "(set-option :produce-models true)\n" ^ body ^ "(check-sat)\n"
        ^ (if List.is_empty names then ""
           else sprintf "(get-value (%s))\n" (String.concat ~sep:" " (List.map names ~f:printed)))
        ^ "(exit)\n"
      in
      let read out =
        match ExternalSmt.SmtText.sexps_of out with
        | Error why -> `Unknown ("MathSAT: " ^ why)
        | Ok (Sexp.Atom "unsat" :: _) -> `Unsat
        | Ok (Sexp.Atom "sat" :: rest) -> (
            let pairs =
              match rest with
              | Sexp.List ps :: _ ->
                  List.filter_map ps ~f:(function
                    | Sexp.List [ Sexp.Atom n; v ] -> Some (n, v)
                    | _ -> None)
              | _ -> []
            in
            let vals =
              List.map names ~f:(fun x ->
                  match List.Assoc.find pairs (printed x) ~equal:String.equal with
                  | None -> None
                  | Some v -> (
                      match MathSAT.MathsatSmt.value_of v with
                      | Some (MathSAT.MathsatSmt.Integer z) -> Some (x, Q.of_bigint z)
                      | Some (Rational q) -> Some (x, q)
                      | _ -> (
                          (* MathSAT prints a non-integral rational as one
                             atom [n/d], or its negation [(- n/d)] *)
                          let frac a =
                            match String.lsplit2 a ~on:'/' with
                            | Some (n, d) -> (
                                try Some (Q.make (Z.of_string n) (Z.of_string d))
                                with exn_ when not (Timer.is_async exn_) -> None)
                            | None -> None
                          in
                          match v with
                          | Sexp.Atom a -> Option.map (frac a) ~f:(fun q -> (x, q))
                          | Sexp.List [ Sexp.Atom "-"; Sexp.Atom a ] ->
                              Option.map (frac a) ~f:(fun q -> (x, Q.neg q))
                          | _ -> None)))
            in
            match Option.all vals with
            | Some vs -> `Sat (List.map vs ~f:(fun (x, q) -> (x, Rat q)))
            | None -> `Unknown "MathSAT: unreadable or inexact model value")
        | Ok (Sexp.Atom a :: _) -> `Unknown ("MathSAT: " ^ a)
        | Ok _ -> `Unknown "MathSAT: no answer"
      in
      `Started
        ( ExternalSmt.ExtProcess.start ~bin ~args:[]
            ?wall_s:(Option.map timeout ~f:(fun ms -> secs_of_ms ms + 1))
            ~prefix:"coar_mathsat" text,
          read )

(* MathSAT's answer in the shape of [solve]'s *)
let of_mathsat_answer = function
  | `Unsat -> `Unsat
  | `Unknown why -> `Unknown ("MathSAT: " ^ why)
  | `Sat values ->
      `Sat
        (List.filter_map values ~f:(fun (x, (v : MathSAT.MathsatSmt.value)) ->
             match v with
             | MathSAT.MathsatSmt.Integer z ->
                 Some (Ident.name_of_tvar x, Rat (Q.of_bigint z))
             | Rational q -> Some (Ident.name_of_tvar x, Rat q)
             | Bool _ -> None))

(* [solve_race ?second ...]: Z3 and a second solver at once, the first
   decided answer winning: [`Yices] (Yices's MCSAT, the default) or
   [`Mathsat] (MathSAT 5); with neither binary, Z3 alone *)
let rec solve_race ?(second = `Yices) ?(yices_models = true)
    ?(on_decider = fun (_ : string) -> ()) ~timeout ~unknowns ~goal script =
  let name, started =
    match second with
    | `Yices ->
        ( "Yices",
          match
            Yices.YicesSmt.start_check_sat
              ?timeout:(Option.map timeout ~f:secs_of_ms)
              ~report:(yices_report ~unknowns goal)
              goal
          with
          | exception exn_ when not (Timer.is_async exn_) ->
              `Done (`Unknown (Exn.to_string exn_))
          | `Done a -> `Done (of_yices_answer a)
          | `Started (proc, read) ->
              `Started (proc, fun out -> of_yices_answer (read out)) )
    | `Mathsat ->
        ( "MathSAT",
          match start_mathsat ~timeout ~unknowns script with
          | exception exn_ when not (Timer.is_async exn_) ->
              `Done (`Unknown (Exn.to_string exn_))
          | started -> started )
  in
  match second with
  | `Yices -> race ~name ~yices_models ~on_decider ~timeout ~unknowns script started
  | `Mathsat -> race_threaded ~name ~on_decider ~timeout ~unknowns script started

(* [race_threaded]: the race with Z3 in a thread of its own, so that a decided
   answer of the second solver is returned at once.  [Z3.interrupt] does not
   stop a solver running the [par-or(smt, qfnra)] tactic promptly: on
   PolyQEnt's [queuing] MathSAT answered [sat] within a second, the interrupt
   was sent, and Z3 ran on to the 200 s limit.  The Z3 thread is then left to
   end by itself (interrupted, or at its own budget); nothing touches its
   context again. *)
and race_threaded ~name ~on_decider ~timeout ~unknowns script started =
  match started with
  | `Done _ -> solve ~timeout ~unknowns script
  | `Started (proc, read) ->
      let ctx = Z3.mk_context [ ("model", "true") ] in
      let z3 = Atomic.make None and other = Atomic.make None in
      let z3_thread =
        Caml_threads.Thread.create
          (fun () ->
            Timer.keep_off_this_thread ();
            Atomic.set z3
              (Some
                 (try solve_z3 ctx ~timeout ~unknowns script
                  with exn_ when not (Timer.is_async exn_) ->
                    `Unknown ("Z3: " ^ Exn.to_string exn_))))
          ()
      in
      let other_thread =
        Caml_threads.Thread.create
          (fun () ->
            Timer.keep_off_this_thread ();
            Atomic.set other
              (Some
                 (try read (ExternalSmt.ExtProcess.finish proc)
                  with exn_ when not (Timer.is_async exn_) ->
                    `Unknown (name ^ ": " ^ Exn.to_string exn_))))
          ()
      in
      let stop_other () =
        ExternalSmt.ExtProcess.stop proc;
        Caml_threads.Thread.join other_thread
      in
      let interrupt_z3 () =
        try Z3.interrupt ctx with exn_ when not (Timer.is_async exn_) -> ()
      in
      let rec wait () =
        match (Atomic.get z3, Atomic.get other) with
        | Some ((`Sat _ | `Unsat) as a), _ ->
            stop_other ();
            Caml_threads.Thread.join z3_thread;
            on_decider "Z3";
            a
        | _, Some ((`Sat _ | `Unsat) as a) ->
            interrupt_z3 ();
            on_decider name;
            a
        | Some (`Unknown zw), Some (`Unknown ow) ->
            Caml_threads.Thread.join z3_thread;
            Caml_threads.Thread.join other_thread;
            `Unknown (zw ^ "; " ^ ow)
        | _ ->
            Caml_threads.Thread.delay 0.01;
            wait ()
      in
      (try wait ()
       with exn_ ->
         interrupt_z3 ();
         ExternalSmt.ExtProcess.stop proc;
         raise exn_)

and race ~name ~yices_models ~on_decider ~timeout ~unknowns script started =
  match started with
  | `Done _ -> solve ~timeout ~unknowns script
  | `Started (proc, read) -> (
      let ctx = Z3.mk_context [ ("model", "true") ] in
      let yices = Atomic.make None in
      let watcher =
        Caml_threads.Thread.create
          (fun () ->
            Timer.keep_off_this_thread ();
            let answer =
              try read (ExternalSmt.ExtProcess.finish proc)
              with exn_ when not (Timer.is_async exn_) ->
                `Unknown (name ^ ": " ^ Exn.to_string exn_)
            in
            (* [COAR_PQE_RACE_TRACE] set: when the second solver ends, what it
               answered, on stderr (a diagnostic; answers are unchanged) *)
            if Option.is_some (Sys.getenv "COAR_PQE_RACE_TRACE") then
              eprintf "[pqe race] %s: %s\n%!" name
                (match answer with
                | `Sat vs -> sprintf "sat (%d values)" (List.length vs)
                | `Unsat -> "unsat"
                | `Unknown why -> "unknown: " ^ String.prefix why 300);
            Atomic.set yices (Some answer);
            match answer with
            | `Sat _ when not yices_models -> ()
            | `Sat _ | `Unsat -> (
                try Z3.interrupt ctx
                with exn_ when not (Timer.is_async exn_) -> ())
            | `Unknown _ -> ())
          ()
      in
      let stop_and_join () =
        ExternalSmt.ExtProcess.stop proc;
        Caml_threads.Thread.join watcher
      in
      match solve_z3 ctx ~timeout ~unknowns script with
      | exception exn_ ->
          stop_and_join ();
          raise exn_
      | (`Sat _ | `Unsat) as z3 ->
          (* Yices may have decided too; its answer is as good, and taking
             Z3's keeps the race's answer the same as [solve]'s whenever Z3
             decides first *)
          stop_and_join ();
          on_decider "Z3";
          z3
      | `Unknown z3_why -> (
          Caml_threads.Thread.join watcher;
          match Atomic.get yices with
          | Some ((`Sat _ | `Unsat) as y) ->
              on_decider name;
              y
          | Some (`Unknown y_why) -> `Unknown (z3_why ^ "; " ^ y_why)
          | None -> `Unknown z3_why))
