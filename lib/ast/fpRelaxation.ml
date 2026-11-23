(* The rounding-error relaxation of a floating-point satisfiability question:
   a sufficient condition, over the reals, for a quantifier-free formula with
   floating-point terms to have no model.

   The standard model of floating-point arithmetic.  For a format with [sb]
   significand bits (the hidden bit included) and least normal exponent
   [emin = 2 - 2^(eb-1)], every real [x] with [|x| <= maxfloat] rounds to

     fl(x) = x (1 + d) + e,   |d| <= u,   |e| <= eta,

   with [u = 2^-sb] and [eta = 2^(emin - sb)] for the two round-to-nearest
   modes, and [u = 2^(1 - sb)], [eta = 2^(emin - sb + 1)] for the three
   directed ones.  Proof: in a binade [2^k <= |x| < 2^(k+1)] with [k >= emin]
   the representable values are [2^(k - sb + 1)] apart, so rounding to
   nearest moves [x] by at most half of that, [2^(k - sb) <= |x| 2^-sb], and a
   directed rounding by less than all of it; below [2^emin] the spacing is
   the subnormals' [2^(emin - sb + 1)], and the same halves give [eta]
   (Higham, Accuracy and Stability of Numerical Algorithms, 2nd ed., ch. 2,
   states this model; the argument above does not rely on it).

   What is built.  For the formula [F], put into negation normal form and
   split at its top-level conjunctions:
   - every floating-point variable becomes a real variable (its value), and
     a variable that a top-level conjunct [y = t] (or [fp.eq y t]) defines
     takes the value of [t] instead of being free;
   - every rounded operation [fl(a o b)] ([+ - * /], [fma], [sqrt], a
     conversion between formats or from a real; each distinct term once,
     however often it occurs) becomes a fresh real [r]
     with [r = (a o b)(1 + d) + e] and [d], [e] fresh and bounded as above;
     negation, absolute value, minimum, maximum and [fp.to_real] are exact;
   - every literal becomes a real formula it implies on finite values (a
     comparison is exact there, [isNaN x] is false, [isNegative x] is
     [x <= 0], the negation of a structural equality is [a <> b \/ a = 0]
     since [+0] and [-0] are structurally different and both 0).
   Four questions come out:
   - [relaxed]: the node equations, the range of each free variable and the
     relaxed literals;
   - [overflow], one question for each rounded operation [k], in the order
     they were built: the equations of the nodes built before [k], the
     ranges, the relaxed conjuncts of [F] that mention no operation built at
     or after [k], and "the exact result of [k] is out of range (or its
     divisor is 0, or the radicand of a square root is negative)";
   - [finite_vars]: a floating-point question, [F]'s conjuncts that contain
     no rounded operation and the disjunction of "some free variable is NaN
     or infinite";
   - [finite_full]: the same disjunction with every conjunct of [F], the
     ones with rounded operations included: its models are exactly the
     models of [F] with a non-finite free variable, and each is a model of
     [finite_vars].

   Theorem (soundness).  If [relaxed], every [overflow] question and
   [finite_vars] (or [finite_full]) are all unsatisfiable, so is [F], in every interpretation of the values SMT-LIB
   leaves unspecified.  Proof: take a model [M] of [F].  Its conjuncts hold,
   so by [finite_vars] (by [finite_full], which [M] would satisfy otherwise)
   every free variable is finite in [M].  Suppose some
   rounded operation has a non-finite value or an out-of-range exact result
   in [M], and let [k] be the first in the build order (arguments are built
   before the operation), so its arguments are finite.  Every node before
   [k] satisfies its equation by the standard model, every node at or after
   [k] can be given values satisfying its equation (each equation is total:
   division by 0 is a total function of the reals in SMT-LIB, and the square
   root's equation is guarded by a non-negative radicand), the conjuncts
   mentioning only nodes before [k] hold as relaxed because each literal's
   translation is implied by the literal on finite values, and [k]'s exact
   result is out of range or undefined: a model of [k]'s [overflow]
   question (the equations of the nodes built after [k] only constrain
   variables that question does not mention).  So no
   operation fails in [M], every floating-point subterm is finite, and [M]'s
   values with the [d], [e] of each node form a model of [relaxed].  Hence a
   model of [F] gives a model of an [overflow] question or of [relaxed].

   Theorem 3 (the bit-precise failure question).  When every rounded
   operation rounds to nearest (RNE or RNA), if [relaxed] and [failure_full]
   are unsatisfiable, so is [F].  Proof: take a model [M] of [F].  By
   [failure_full] every free variable and every rounded term is finite in
   [M], hence every floating-point subterm is (the exact operations of
   finite values are finite).  For a rounded node with finite arguments and
   exact result [x], its value [fl(x)] is finite; if [|x| <= maxfloat] the
   standard model holds, and otherwise rounding to nearest gives a finite
   value only for [|x| < maxfloat + 2^(emax - sb)] (the tie at that point
   goes to the infinity in both modes), where [fl(x) = +-maxfloat] and
   [|fl(x) - x| < 2^(emax - sb) <= u |x|].  So every node satisfies its
   equation, and [M] gives a model of [relaxed].  A directed rounding maps
   every value beyond [maxfloat] to [maxfloat] (towards zero), so there a
   finite result says nothing about the error, and [failure_full] is not
   built.

   The converse fails, on purpose: a model of [relaxed] is a real execution
   with some rounding error, not a floating-point one, so a satisfiable
   [relaxed] says nothing about [F].  The relaxation can only prove.

   Declined ([Error]), with the reason: a binder or a [let], a predicate or
   function variable, an if-then-else of floating-point sort, a NaN or
   infinite literal, [rem], [roundToIntegral], the bit-vector conversions,
   cyclic definitions, and a format whose exponent width is below 2. *)
open Core
open Common.Ext
open LogicOld

type t = {
  relaxed : Formula.t;
      (** satisfiable when [F] has a model in which no operation fails *)
  overflow : Formula.t list;
      (** one question per rounded operation, in the order they were built:
          one is satisfiable when [F] has a model in which some operation
          fails; empty when [F] has no rounded operation *)
  finite_vars : Formula.t option;
      (** floating-point: satisfiable when the operation-free conjuncts of
          [F] allow a free variable to be NaN or infinite; [None] when [F]
          has no free floating-point variable *)
  finite_full : Formula.t option;
      (** floating-point: [F] itself, every conjunct, and "some free
          variable is NaN or infinite"; satisfiable exactly when [F] has a
          model in which a free variable is not finite.  It has more
          conjuncts than [finite_vars], so it is unsatisfiable whenever that
          one is, and it is the question to ask when [finite_vars] is not
          proved: an operation applied to NaN or an
          infinity gives NaN or an infinity, so a conjunct with operations is
          often what rules the non-finite values out; [None] as
          [finite_vars] *)
  failure_full : Formula.t option;
      (** floating-point: [F] itself and "some free variable or some rounded
          floating-point term is NaN or infinite"; [None] when some rounded
          operation rounds in a directed mode, or when there is neither a free
          floating-point variable nor a rounded operation.  When it is
          unsatisfiable it stands for [finite_vars] and every [overflow]
          question at once (Theorem 3) *)
  rounded_ops : int;  (** how many rounded operations were relaxed *)
}

exception Decline of string

let pow2 n = if n >= 0 then Q.of_bigint (Z.shift_left Z.one n) else Q.make Z.one (Z.shift_left Z.one (-n))
let emin (f : IeeeFloat.fmt) = 1 - IeeeFloat.bias f

let maxfloat (f : IeeeFloat.fmt) =
  (* (2 - 2^(1 - sb)) 2^emax with emax = bias *)
  Q.mul (Q.sub (Q.of_int 2) (pow2 (1 - f.sb))) (pow2 (IeeeFloat.bias f))

let bounds (f : IeeeFloat.fmt) (rm : IeeeFloat.rm) =
  match rm with
  | IeeeFloat.RNE | IeeeFloat.RNA -> (pow2 (-f.sb), pow2 (emin f - f.sb))
  | IeeeFloat.RTP | IeeeFloat.RTN | IeeeFloat.RTZ ->
      (pow2 (1 - f.sb), pow2 (emin f - f.sb + 1))

let real q = T_real.mk_real q
let atom a = Formula.mk_atom a
let rleq a b = atom (T_real.mk_rleq a b)
let rlt a b = atom (T_real.mk_rlt a b)
let rgeq a b = atom (T_real.mk_rgeq a b)
let rgt a b = atom (T_real.mk_rgt a b)
let req a b = atom (T_bool.mk_eq a b)
let rneq a b = atom (T_bool.mk_neq a b)

(* [|v| > c] and [|v| < c], for a non-negative constant [c] *)
let abs_gt v c = Formula.or_of [ rgt v (real c); rlt v (real (Q.neg c)) ]
let abs_lt v c = Formula.and_of [ rlt v (real c); rgt v (real (Q.neg c)) ]
let abs_geq v c = Formula.or_of [ rgeq v (real c); rleq v (real (Q.neg c)) ]

let is_fp_sort = function T_fp.SFP _ -> true | _ -> false

let mentions_fp_term t =
  Set.exists (Term.funsyms_of t) ~f:T_fp.is_fp_fsym
  || Set.exists (Term.term_sort_env_of t) ~f:(fun (_, s) -> is_fp_sort s)

(* The state of one translation, local to [relax]: the node equations, the
   failure condition of each rounded operation by its index, the free
   variables and the definitions. *)
type state = {
  taken : Ident.tvar -> bool;
  mutable eqs : (int * Formula.t) list;
      (** node equations and bounds, newest first, each tagged with the
          newest rounded operation whose value it constrains or reads ([-1]:
          none); each is total in the variable it introduces *)
  mutable bads : (int * Formula.t) list;  (** newest first *)
  mutable next : int;  (** index of the next rounded operation *)
  mutable free : (Ident.tvar * IeeeFloat.fmt * Term.t) list;
  mutable vals : (Ident.tvar, Term.t * int) Map.Poly.t;
      (** a translated variable: its real value and the newest operation it
          depends on ([-1]: none) *)
  defs : (Ident.tvar, Term.t) Map.Poly.t;
  mutable in_progress : Ident.tvar Set.Poly.t;
  mutable node_terms : Term.t list;
      (** the floating-point terms whose value is a rounded node's (or an
          exact function of one: a negation, an absolute value), newest first *)
  mutable directed : bool;  (** some rounded node rounds in a directed mode *)
  mutable shared : (string, Term.t * int) Map.Poly.t;
      (** an operation already translated, by its printed form: two
          occurrences of one term have one floating-point value, so they
          share one real value and one rounding error.  The printer spells
          every floating-point symbol with its operation, rounding mode and
          format, so two terms printed alike are the same term *)
}

let fresh st prefix =
  Term.mk_var
    (Ident.mk_fresh_tvar_avoiding ~prefix ~taken:st.taken ())
    T_real.SReal

(* a rounded node over the exact real [exact]; [extra_bad] is a further
   failure condition (a zero divisor, a negative radicand) *)
let rounded st f rm ~exact ~extra_bad =
  let u, eta = bounds f rm in
  (match rm with
  | IeeeFloat.RNE | IeeeFloat.RNA -> ()
  | IeeeFloat.RTP | IeeeFloat.RTN | IeeeFloat.RTZ -> st.directed <- true);
  let r = fresh st "fprelax_r" and d = fresh st "fprelax_d" and e = fresh st "fprelax_e" in
  let k = st.next in
  st.next <- k + 1;
  st.eqs <-
    List.rev_map ~f:(fun phi -> (k, phi))
      [
        req r (T_real.mk_radd (T_real.mk_rmul exact (T_real.mk_radd (T_real.rone ()) d)) e);
        rleq (real (Q.neg u)) d; rleq d (real u);
        rleq (real (Q.neg eta)) e; rleq e (real eta);
      ]
    @ st.eqs;
  st.bads <- (k, Formula.or_of (abs_gt exact (maxfloat f) :: extra_bad)) :: st.bads;
  (r, k)

(* [term st t]: the real value of a floating-point [t], or [t] with its
   floating-point subterms read through their real values when [t] has
   another sort; with the newest rounded operation it depends on *)
let rec term st t =
  match t with
  | Term.FunApp ((T_fp.FPOp _ | T_fp.FPConv _), _, _) -> (
      let key = Term.str_of t in
      match Map.Poly.find st.shared key with
      | Some v -> v
      | None ->
          let before = st.next in
          let v = node st t in
          (if st.next > before && snd v = st.next - 1 && is_fp_sort (Term.sort_of t)
           then st.node_terms <- t :: st.node_terms);
          st.shared <- Map.Poly.set st.shared ~key ~data:v;
          v)
  | _ -> node st t

and node st t =
  match t with
  | Term.Var (x, T_fp.SFP f, _) -> var st x f
  | Term.Var _ -> (t, -1)
  | Term.FunApp (T_fp.FPNum (f, bits), [], _) -> (
      match IeeeFloat.decode f bits with
      | IeeeFloat.Finite q -> (real q, -1)
      | IeeeFloat.Zero _ -> (T_real.rzero (), -1)
      | IeeeFloat.NaN | IeeeFloat.Inf _ -> raise (Decline "a NaN or infinite literal"))
  | Term.FunApp (T_fp.FPOp (op, f), args, _) -> (
      let vs = List.map args ~f:(term st) in
      let idx = List.fold vs ~init:(-1) ~f:(fun m (_, k) -> max m k) in
      let v i = fst (List.nth_exn vs i) in
      match op with
      | IeeeFloat.Neg -> (T_real.mk_rneg (v 0), idx)
      | IeeeFloat.Abs ->
          let r = fresh st "fprelax_a" in
          st.eqs <-
            (idx, Formula.and_of [ rgeq r (T_real.rzero ()); Formula.or_of [ req r (v 0); req r (T_real.mk_rneg (v 0)) ] ])
            :: st.eqs;
          (r, idx)
      | IeeeFloat.Min | IeeeFloat.Max ->
          (* the value of either argument; at two zeros of different signs
             SMT-LIB leaves the choice open, and both are 0 *)
          let r = fresh st "fprelax_m" in
          let side = match op with IeeeFloat.Min -> rleq | _ -> rgeq in
          st.eqs <-
            ( idx,
              Formula.and_of
                [ side r (v 0); side r (v 1); Formula.or_of [ req r (v 0); req r (v 1) ] ] )
            :: st.eqs;
          (r, idx)
      | IeeeFloat.Add rm -> rounded st f rm ~exact:(T_real.mk_radd (v 0) (v 1)) ~extra_bad:[]
      | IeeeFloat.Sub rm -> rounded st f rm ~exact:(T_real.mk_rsub (v 0) (v 1)) ~extra_bad:[]
      | IeeeFloat.Mul rm -> rounded st f rm ~exact:(T_real.mk_rmul (v 0) (v 1)) ~extra_bad:[]
      | IeeeFloat.Div rm ->
          rounded st f rm ~exact:(T_real.mk_rdiv (v 0) (v 1))
            ~extra_bad:[ req (v 1) (T_real.rzero ()) ]
      | IeeeFloat.Fma rm ->
          rounded st f rm
            ~exact:(T_real.mk_radd (T_real.mk_rmul (v 0) (v 1)) (v 2))
            ~extra_bad:[]
      | IeeeFloat.Sqrt rm ->
          (* the exact root [s], constrained only where it exists, so that the
             equation stays satisfiable at a negative radicand *)
          let s = fresh st "fprelax_s" in
          st.eqs <-
            ( idx,
              Formula.mk_imply
                (rgeq (v 0) (T_real.rzero ()))
                (Formula.and_of [ rgeq s (T_real.rzero ()); req (T_real.mk_rmul s s) (v 0) ]) )
            :: st.eqs;
          rounded st f rm ~exact:s ~extra_bad:[ rlt (v 0) (T_real.rzero ()) ]
      | IeeeFloat.Rem | IeeeFloat.RoundToIntegral _ ->
          raise (Decline ("operation " ^ IeeeFloat.str_of_op op)))
  | Term.FunApp (T_fp.FPConv c, [ a ], _) -> (
      match c with
      | IeeeFloat.ToReal _ | IeeeFloat.ToRealOrZero _ -> term st a
      | IeeeFloat.ToFP (_, dst, rm) | IeeeFloat.OfReal (dst, rm) ->
          let va, _ = term st a in
          rounded st dst rm ~exact:va ~extra_bad:[]
      | IeeeFloat.OfSBV (w, dst, rm) | IeeeFloat.OfUBV (w, dst, rm) ->
          (* the bit-vector's integer value, read as the conversion reads
             it (two's complement or unsigned), is the exact real rounded;
             the LLVM frontend writes an integer-to-float conversion of the
             mathematical-integer reading this way *)
          let signed =
            match c with IeeeFloat.OfSBV _ -> true | _ -> false
          in
          let va, _ = term st a in
          rounded st dst rm
            ~exact:
              (T_irb.mk_int_to_real
                 (T_irb.mk_bv_to_int ~size:(Some w) ~signed:(Some signed) va))
            ~extra_bad:[]
      | _ -> raise (Decline "a bit-vector conversion"))
  | Term.FunApp (T_fp.FPConv _, _, _) -> raise (Decline "a malformed conversion")
  | Term.FunApp ((T_bool.Formula _ | T_bool.IfThenElse), _, _) when mentions_fp_term t ->
      raise (Decline "a formula or if-then-else over floating-point terms")
  | Term.FunApp (FVar _, _, _) when mentions_fp_term t ->
      raise (Decline "a function variable over floating-point terms")
  | Term.FunApp (sym, args, _) when mentions_fp_term t ->
      if T_fp.is_fp_fsym sym then raise (Decline "an unknown floating-point symbol")
      else
        let vs = List.map args ~f:(term st) in
        ( Term.mk_fsym_app sym (List.map vs ~f:fst),
          List.fold vs ~init:(-1) ~f:(fun m (_, k) -> max m k) )
  | Term.FunApp _ -> (t, -1)
  | Term.LetTerm _ -> raise (Decline "a let-term")

(* a variable's value: a definition's right-hand side translated once (its
   value then names a fresh real), or a fresh free real.  Every node an
   operation depends on is built before it, so a rounded node's index is
   above its arguments' *)
and var st x f =
  match Map.Poly.find st.vals x with
  | Some v -> v
  | None -> (
      match Map.Poly.find st.defs x with
      | Some rhs ->
          if Set.mem st.in_progress x then raise (Decline "cyclic definitions");
          st.in_progress <- Set.add st.in_progress x;
          let v, k = term st rhs in
          st.in_progress <- Set.remove st.in_progress x;
          let y = fresh st "fprelax_v" in
          st.eqs <- (k, req y v) :: st.eqs;
          st.vals <- Map.Poly.set st.vals ~key:x ~data:(y, k);
          (y, k)
      | None ->
          let y = fresh st "fprelax_x" in
          st.free <- (x, f, y) :: st.free;
          st.vals <- Map.Poly.set st.vals ~key:x ~data:(y, -1);
          (y, -1))

let max_idx l = List.fold l ~init:(-1) ~f:(fun m (_, k) -> max m k)

(* [literal st pos a]: a real formula implied by the atom [a] (by its negation
   when [pos] is false) on finite values *)
let literal st pos (a : Atom.t) =
  let lit phi = if pos then phi else Formula.negate phi in
  match a with
  | Atom.True _ | Atom.False _ -> (lit (Formula.mk_atom a), -1)
  | Atom.App (Predicate.Psym (T_fp.FPCmp (c, _)), [ x; y ], _) ->
      let (vx, kx), (vy, ky) = (term st x, term st y) in
      let phi =
        match c with
        | IeeeFloat.Leq -> rleq vx vy
        | IeeeFloat.Lt -> rlt vx vy
        | IeeeFloat.Geq -> rgeq vx vy
        | IeeeFloat.Gt -> rgt vx vy
        | IeeeFloat.Eq -> req vx vy
      in
      (lit phi, max kx ky)
  | Atom.App (Predicate.Psym (T_fp.FPClass (c, f)), [ x ], _) ->
      let v, k = term st x in
      let zero = T_real.rzero () and least_normal = pow2 (emin f) in
      let phi =
        match (c, pos) with
        | (IeeeFloat.IsNaN | IeeeFloat.IsInfinite), true -> Formula.mk_false ()
        | (IeeeFloat.IsNaN | IeeeFloat.IsInfinite), false -> Formula.mk_true ()
        | IeeeFloat.IsZero, true -> req v zero
        | IeeeFloat.IsZero, false -> rneq v zero
        | IeeeFloat.IsNormal, true -> abs_geq v least_normal
        | IeeeFloat.IsNormal, false -> abs_lt v least_normal
        | IeeeFloat.IsSubnormal, true ->
            Formula.and_of [ rneq v zero; abs_lt v least_normal ]
        | IeeeFloat.IsSubnormal, false ->
            Formula.or_of [ req v zero; abs_geq v least_normal ]
        (* -0 is negative and +0 positive, both of value 0 *)
        | IeeeFloat.IsNegative, true | IeeeFloat.IsPositive, false -> rleq v zero
        | IeeeFloat.IsNegative, false | IeeeFloat.IsPositive, true -> rgeq v zero
      in
      (phi, k)
  | Atom.App (Predicate.Psym ((T_bool.Eq | T_bool.Neq) as p), [ x; y ], _)
    when is_fp_sort (Term.sort_of x) ->
      let (vx, kx), (vy, ky) = (term st x, term st y) in
      let eq = match p with T_bool.Eq -> pos | _ -> not pos in
      let phi =
        if eq then req vx vy
        else Formula.or_of [ rneq vx vy; req vx (T_real.rzero ()) ]
      in
      (phi, max kx ky)
  | Atom.App (Predicate.Psym p, args, _) ->
      if T_fp.is_fp_psym p then raise (Decline "an unknown floating-point predicate")
      else if List.exists args ~f:mentions_fp_term then
        let vs = List.map args ~f:(term st) in
        (lit (Formula.mk_atom (Atom.mk_psym_app p (List.map vs ~f:fst))), max_idx vs)
      else (lit (Formula.mk_atom a), -1)
  | Atom.App _ -> raise (Decline "a predicate variable or a fixpoint")

let rec formula st phi =
  match phi with
  | Formula.Atom (a, _) -> literal st true a
  | Formula.UnaryOp (Formula.Not, Formula.Atom (a, _), _) -> literal st false a
  | Formula.BinaryOp (Formula.And, p, q, _) ->
      let (rp, kp), (rq, kq) = (formula st p, formula st q) in
      (Formula.mk_and rp rq, max kp kq)
  | Formula.BinaryOp (Formula.Or, p, q, _) ->
      let (rp, kp), (rq, kq) = (formula st p, formula st q) in
      (Formula.mk_or rp rq, max kp kq)
  | _ -> raise (Decline "a binder, a let, or an equivalence")

let rec conjuncts = function
  | Formula.BinaryOp (Formula.And, p, q, _) -> conjuncts p @ conjuncts q
  | phi -> [ phi ]

(* a definition [y = t] (or [fp.eq y t]) of a floating-point variable [y] not
   occurring in [t] *)
let definition_of = function
  | Formula.Atom (Atom.App (Predicate.Psym (T_bool.Eq | T_fp.FPCmp (IeeeFloat.Eq, _)), [ a; b ], _), _)
    -> (
      let def y t =
        if Set.mem (Term.fvs_of t) y then None else Some (y, t)
      in
      match (a, b) with
      | Term.Var (y, T_fp.SFP _, _), t when not (Term.is_var t) -> def y t
      | t, Term.Var (y, T_fp.SFP _, _) when not (Term.is_var t) -> def y t
      | Term.Var (y, T_fp.SFP _, _), t -> def y t
      | _ -> None)
  | _ -> None

let relax (f : Formula.t) : (t, string) Result.t =
  try
    if not (Formula.is_quantifier_free f) then raise (Decline "a quantifier");
    let nnf =
      try Formula.nnf_of f
      with e when not (Common.Timer.is_async e) -> raise (Decline "no negation normal form")
    in
    let cs = conjuncts nnf in
    let defs =
      List.fold cs ~init:Map.Poly.empty ~f:(fun m c ->
          match definition_of c with
          | Some (y, t) when not (Map.Poly.mem m y) -> Map.Poly.set m ~key:y ~data:t
          | _ -> m)
    in
    let fvs = Formula.fvs_of f in
    let st =
      {
        taken = Set.mem fvs;
        eqs = [];
        bads = [];
        next = 0;
        free = [];
        node_terms = [];
        directed = false;
        vals = Map.Poly.empty;
        defs;
        in_progress = Set.Poly.empty;
        shared = Map.Poly.empty;
      }
    in
    let rcs = List.map cs ~f:(fun c -> (c, formula st c)) in
    List.iter st.free ~f:(fun (_, fmt, _) ->
        if fmt.IeeeFloat.eb < 2 then raise (Decline "a degenerate format"));
    let ranges =
      List.map st.free ~f:(fun (_, fmt, y) ->
          let m = maxfloat fmt in
          Formula.and_of [ rleq (real (Q.neg m)) y; rleq y (real m) ])
    in
    (* the node equations in the order they were built (arguments before
       the operation), then the ranges: Z3's nonlinear solver is sensitive
       to the order of the conjuncts, and on a binary32 polynomial range
       property it proved the relaxation in 5 s with the equations in
       evaluation order and not within 60 s with them reversed *)
    let eqs = List.rev st.eqs in
    let relaxed =
      Formula.and_of (List.map eqs ~f:snd @ ranges @ List.map rcs ~f:(fun (_, (r, _)) -> r))
    in
    (* one question per rounded operation [k]: only the equations tagged
       below [k] are kept, since the others introduce variables nothing else
       in the question mentions and are total, so dropping them keeps the
       question equisatisfiable; the theorem's disjunction over [k] is asked
       disjunct by disjunct (asked whole, on a binary32 polynomial it took
       27 s where each disjunct took about 1 s) *)
    let overflow =
      List.rev_map st.bads ~f:(fun (k, bad) ->
          Formula.and_of
            (List.filter_map eqs ~f:(fun (t, phi) -> if t < k then Some phi else None)
            @ ranges
            @ List.filter_map rcs ~f:(fun (_, (r, kc)) -> if kc < k then Some r else None)
            @ [ bad ]))
    in
    let finite_vars =
      match st.free with
      | [] -> None
      | free ->
          Some
            (Formula.and_of
               (List.filter_map rcs ~f:(fun (c, (_, kc)) -> if kc < 0 then Some c else None)
               @ [
                   Formula.or_of
                     (List.concat_map free ~f:(fun (x, fmt, _) ->
                          let vx = Term.mk_var x (T_fp.SFP fmt) in
                          [
                            atom (T_fp.mk_fpclass IeeeFloat.IsNaN fmt vx);
                            atom (T_fp.mk_fpclass IeeeFloat.IsInfinite fmt vx);
                          ]));
                 ]))
    in
    let nonfinite free =
      Formula.or_of
        (List.concat_map free ~f:(fun (x, fmt, _) ->
             let vx = Term.mk_var x (T_fp.SFP fmt) in
             [
               atom (T_fp.mk_fpclass IeeeFloat.IsNaN fmt vx);
               atom (T_fp.mk_fpclass IeeeFloat.IsInfinite fmt vx);
             ]))
    in
    let finite_full =
      match st.free with
      | [] -> None
      | free -> Some (Formula.and_of (cs @ [ nonfinite free ]))
    in
    let failure_full =
      let nonfinite_term t =
        match Term.sort_of t with
        | T_fp.SFP fmt ->
            [
              atom (T_fp.mk_fpclass IeeeFloat.IsNaN fmt t);
              atom (T_fp.mk_fpclass IeeeFloat.IsInfinite fmt t);
            ]
        | _ -> []
      in
      match (st.free, st.node_terms) with
      | [], [] -> None
      | _ when st.directed -> None
      | free, terms ->
          Some
            (Formula.and_of
               (cs
               @ [
                   Formula.or_of
                     (nonfinite free :: List.concat_map (List.rev terms) ~f:nonfinite_term);
                 ]))
    in
    Ok { relaxed; overflow; finite_vars; finite_full; failure_full; rounded_ops = st.next }
  with Decline why -> Error why
