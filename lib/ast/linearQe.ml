(* Exact elimination of quantifiers over linear integer and real arithmetic,
   decided from the formula's shape and without a solver.

   [eliminate phi] returns [Some psi] with [psi] quantifier-free and
   equivalent to [phi] in every structure whose integer and real sorts are
   the integers and the reals (the models of the SMT-LIB theories of linear
   arithmetic, uninterpreted functions and sorts beside them), or [None] when
   [phi] falls outside the shapes below.  [None] is always a safe answer: the
   caller then asks its question of [phi] as before.

   The shapes.  Every quantifier is [forall] or [exists] (a random binder,
   a let and a recursive definition are declined).  Blocks are eliminated
   innermost first, one variable at a time, a universal block as the
   negation of an existential one over the negated body.  A bound variable
   of sort Bool is eliminated by expansion, [exists b. F = F[true/b] \/
   F[false/b]].  A bound variable [x] of sort Int or Real may occur only in
   atoms that are linear in [x] -- [c*x + r op 0] with [c] a numeral, [r] free
   of [x], [op] one of the order relations, equality or disequality, and at
   the integers also [d | c*x + r] with [d] a nonzero numeral -- where [r]
   may be any term not mentioning [x] (a product of other variables, a
   division, an array read, an uninterpreted application): in a structure
   [r] denotes one number, which is all the procedures below need.  An
   occurrence of [x] anywhere else (under a predicate variable, inside an
   if-then-else, a division, a non-linear product, a conversion) declines.

   The procedures.
   - The one-point rule ([OnePointRule.eliminate], exact in every structure)
     is tried first on each block: a conjunct [x = t] of an existential (a
     disjunct [x <> t] of a universal) with [x]'s coefficient +-1 removes [x]
     by substitution, at no cost in size.
   - At the integers, D. C. Cooper, "Theorem proving in arithmetic without
     multiplication", Machine Intelligence 7 (1972) 91-99 (Crossref has no
     DOI for it), in the form of J. Harrison, Handbook of Practical Logic and
     Automated Reasoning, Cambridge University Press, 2009:
     with [l] the least common multiple of [x]'s coefficients, [exists x. F]
     is [exists y. l | y /\ F'] where every atom of [F'] has [y]'s coefficient
     +-1; then with [D] the least common multiple of the divisors and [B] the
     lower boundary points, [exists y. G(y)] is
     [\/_{j=1..D} G_{-oo}(j) \/ \/_{j=1..D} \/_{b in B} G(b + j)].
     The side with fewer boundary points is used (the upper side by the
     exact change of variable [y := -y]).
   - At the reals, J. Ferrante and C. Rackoff, "A decision procedure for the
     first order theory of real addition with order", SIAM J. Comput. 4(1)
     (1975) 69-76, doi 10.1137/0204006: with [E] the boundary points
     [-r/c] of [x]'s atoms, [exists x. F] is
     [F[-oo] \/ F[+oo] \/ \/_{e, e' in E} F[(e + e')/2]], since the truth of
     [F] is constant between consecutive boundary points and beyond them.
   Each of these is an equivalence for every value of the free variables
   and of the terms [r], hence in every structure; so [psi] is valid,
   unsatisfiable or satisfiable exactly when [phi] is.

   The size of [psi] is bounded before it is built: a step whose disjunction
   would have more than [max_disjuncts] members (Cooper's [D * (|B| + 1)],
   Ferrante-Rackoff's [|E| (|E| + 1) / 2 + 2]) or whose result exceeds
   [max_size] nodes declines.  No fresh name is drawn. *)
open Core
open Common.Ext
open LogicOld

exception Decline

(* at most this many disjuncts from one variable's elimination *)
let max_disjuncts = 64

(* at most this many nodes in a block's result *)
let max_size = 4000

type kind = Ge | Gt | Eq | Ne | Dvd of Z.t | Ndvd of Z.t

(* the literal [coeff * x + rest kind 0]; for [Dvd d], [d | coeff * x + rest] *)
type 'c lit = { kind : kind; coeff : 'c; rest : Term.t }

(* a negation normal form whose literals mentioning the variable being
   eliminated are read as [lit]s; [Other] is a formula not mentioning it *)
type 'c nf =
  | Lit of 'c lit
  | Other of Formula.t
  | And of 'c nf * 'c nf
  | Or of 'c nf * 'c nf

let mentions x t = Set.mem (Term.tvs_of t) x
let is_x x = function Term.Var (y, _, _) -> Ident.tvar_equal x y | _ -> false

(* [split ~monos ~zero ~add x t]: [(c, r)] with [t = c * x + r] and [r] free
   of [x]; raises [Decline] when [t] is not linear in [x] *)
let split ~monos ~zero ~add x t =
  let ms =
    try monos t with exn_ when not (Common.Timer.is_async exn_) -> raise Decline
  in
  Map.Poly.fold ms ~init:(zero, Map.Poly.empty)
    ~f:(fun ~key ~data (c, rest) ->
      match key with
      | Some v when is_x x v -> (add c data, rest)
      | Some v when mentions x v -> raise Decline
      | _ -> (c, Map.Poly.set rest ~key ~data))

let int_split x t =
  let c, rest =
    split
      ~monos:(Normalizer.linear_int_monomials_of (Value.Int Z.one))
      ~zero:Z.zero
      ~add:(fun c v -> Z.(c + Value.int_of v))
      x t
  in
  (c, AffineTerm.mk_int_term rest)

let real_split x t =
  let c, rest =
    split
      ~monos:(Normalizer.linear_real_monomials_of (Value.Real Q.one))
      ~zero:Q.zero
      ~add:(fun c v -> Q.(c + Value.real_of v))
      x t
  in
  (c, AffineTerm.mk_real_term rest)

let int_of_numeral = function
  | Term.FunApp (T_int.Int d, [], _) -> Some d
  | _ -> None

(* the integer literal an atom mentioning [x] states *)
let int_view x = function
  | Atom.App (Predicate.Psym p, [ t1; t2 ], _) -> (
      let lit kind a b =
        let coeff, rest = int_split x (T_int.mk_sub a b) in
        { kind; coeff; rest }
      in
      let plus1 t = T_int.mk_add t (T_int.one ()) in
      match p with
      | T_int.Geq -> lit Ge t1 t2
      | T_int.Gt -> lit Ge t1 (plus1 t2)
      | T_int.Leq -> lit Ge t2 t1
      | T_int.Lt -> lit Ge t2 (plus1 t1)
      | T_bool.Eq when Term.is_int_sort (Term.sort_of t1) -> lit Eq t1 t2
      | T_bool.Neq when Term.is_int_sort (Term.sort_of t1) -> lit Ne t1 t2
      | (T_int.PDiv | T_int.NotPDiv) when not (mentions x t1) -> (
          match int_of_numeral t1 with
          | Some d when not (Z.equal d Z.zero) ->
              let coeff, rest = int_split x t2 in
              let d = Z.abs d in
              {
                kind = (if Stdlib.( = ) p T_int.PDiv then Dvd d else Ndvd d);
                coeff;
                rest;
              }
          | _ -> raise Decline)
      | _ -> raise Decline)
  | _ -> raise Decline

(* the real literal an atom mentioning [x] states *)
let real_view x = function
  | Atom.App (Predicate.Psym p, [ t1; t2 ], _) -> (
      let lit kind a b =
        let coeff, rest = real_split x (T_real.mk_rsub a b) in
        { kind; coeff; rest }
      in
      match p with
      | T_real.RGeq -> lit Ge t1 t2
      | T_real.RGt -> lit Gt t1 t2
      | T_real.RLeq -> lit Ge t2 t1
      | T_real.RLt -> lit Gt t2 t1
      | T_bool.Eq when Term.is_real_sort (Term.sort_of t1) -> lit Eq t1 t2
      | T_bool.Neq when Term.is_real_sort (Term.sort_of t1) -> lit Ne t1 t2
      | _ -> raise Decline)
  | _ -> raise Decline

(* [to_nf ~view x pos phi]: [phi] (negated when [not pos]) in negation
   normal form, the atoms mentioning [x] read by [view] *)
let rec to_nf ~view x pos = function
  | Formula.Atom (a, _) as phi ->
      if not (Set.mem (Atom.tvs_of a) x) then
        Other (if pos then phi else Formula.mk_neg phi)
      else
        let a =
          if pos then a
          else match Atom.negate a with Some a -> a | None -> raise Decline
        in
        Lit (view x a)
  | Formula.UnaryOp (Formula.Not, p, _) -> to_nf ~view x (not pos) p
  | Formula.BinaryOp (Formula.And, p, q, _) ->
      let p = to_nf ~view x pos p and q = to_nf ~view x pos q in
      if pos then And (p, q) else Or (p, q)
  | Formula.BinaryOp (Formula.Or, p, q, _) ->
      let p = to_nf ~view x pos p and q = to_nf ~view x pos q in
      if pos then Or (p, q) else And (p, q)
  | Formula.BinaryOp (Formula.Imply, p, q, _) ->
      (* [p -> q] is [~p \/ q]; its negation is [p /\ ~q] *)
      let p = to_nf ~view x (not pos) p and q = to_nf ~view x pos q in
      if pos then Or (p, q) else And (p, q)
  | Formula.BinaryOp (((Formula.Iff | Formula.Xor) as op), p, q, _) ->
      (* [p <-> q] is [(p /\ q) \/ (~p /\ ~q)]; [p xor q] is its negation *)
      let iff = Bool.equal (Stdlib.( = ) op Formula.Iff) pos in
      let pp = to_nf ~view x true p and np = to_nf ~view x false p in
      let pq = to_nf ~view x true q and nq = to_nf ~view x false q in
      if iff then Or (And (pp, pq), And (np, nq))
      else Or (And (pp, nq), And (np, pq))
  | _ -> raise Decline

let rec lits_of acc = function
  | Lit l -> l :: acc
  | Other _ -> acc
  | And (p, q) | Or (p, q) -> lits_of (lits_of acc p) q

(* [build f nf]: the formula [nf] denotes with each literal replaced by
   [f lit] *)
let rec build f = function
  | Lit l -> f l
  | Other phi -> phi
  | And (p, q) -> Formula.and_of [ build f p; build f q ]
  | Or (p, q) -> Formula.or_of [ build f p; build f q ]

let check_disjuncts n = if n > max_disjuncts then raise Decline

(* ---- integers: Cooper ---- *)

let zmul c t = if Z.equal c Z.one then t else T_int.mk_mul (T_int.mk_int c) t
let zneg t = T_int.mk_neg t

(* [exists x. F] for [F] read as [nf], every literal's coefficient nonzero
   or the literal free of [x] once rebuilt *)
let cooper (nf : Z.t nf) =
  let lits = lits_of [] nf |> List.filter ~f:(fun l -> not (Z.equal l.coeff Z.zero)) in
  let l = List.fold lits ~init:Z.one ~f:(fun acc lit -> Z.lcm acc (Z.abs lit.coeff)) in
  (* scale: [y = l * x]; every literal becomes [s * y + r' kind 0] with
     [s] = +-1, and equalities, disequalities and divisibilities are turned
     so that [s = 1] *)
  let scale lit =
    if Z.equal lit.coeff Z.zero then lit
    else
      let m = Z.(l / abs lit.coeff) in
      let s = Z.of_int (Z.sign lit.coeff) in
      let rest = zmul m lit.rest in
      match lit.kind with
      | Ge | Gt -> { kind = Ge; coeff = s; rest }
      | Eq | Ne ->
          { lit with coeff = Z.one; rest = (if Z.equal s Z.one then rest else zneg rest) }
      | Dvd d | Ndvd d ->
          let d = Z.(d * m) in
          {
            kind = (match lit.kind with Dvd _ -> Dvd d | _ -> Ndvd d);
            coeff = Z.one;
            rest = (if Z.equal s Z.one then rest else zneg rest);
          }
  in
  let rec map_nf f = function
    | Lit l -> Lit (f l)
    | Other _ as o -> o
    | And (p, q) -> And (map_nf f p, map_nf f q)
    | Or (p, q) -> Or (map_nf f p, map_nf f q)
  in
  let nf = map_nf scale nf in
  let lits = lits_of [] nf |> List.filter ~f:(fun l -> not (Z.equal l.coeff Z.zero)) in
  let lower = function { kind = Ge; coeff; _ } -> Z.equal coeff Z.one | { kind = Eq | Ne; _ } -> true | _ -> false in
  let upper = function { kind = Ge; coeff; _ } -> Z.equal coeff Z.minus_one | { kind = Eq | Ne; _ } -> true | _ -> false in
  let nf =
    if List.count lits ~f:upper < List.count lits ~f:lower then
      (* [exists y. G(y)] is [exists y. G(-y)] *)
      map_nf
        (fun lit ->
          if Z.equal lit.coeff Z.zero then lit
          else
            match lit.kind with
            | Ge | Gt -> { lit with coeff = Z.neg lit.coeff }
            | _ -> { lit with rest = zneg lit.rest })
        nf
    else nf
  in
  let lits = lits_of [] nf |> List.filter ~f:(fun l -> not (Z.equal l.coeff Z.zero)) in
  let delta =
    List.fold lits ~init:l ~f:(fun acc lit ->
        match lit.kind with Dvd d | Ndvd d -> Z.lcm acc d | _ -> acc)
  in
  let bounds =
    List.filter_map lits ~f:(fun lit ->
        match lit.kind with
        | Ge when Z.equal lit.coeff Z.one ->
            Some (T_int.mk_sub (zneg lit.rest) (T_int.one ()))
        | Eq -> Some (T_int.mk_sub (zneg lit.rest) (T_int.one ()))
        | Ne -> Some (zneg lit.rest)
        | _ -> None)
  in
  if Z.gt delta (Z.of_int max_disjuncts) then raise Decline;
  let d = Z.to_int delta in
  check_disjuncts (d * (List.length bounds + 1));
  let inst v lit =
    let sv = if Z.equal lit.coeff Z.zero then T_int.zero () else zmul lit.coeff v in
    let t = T_int.mk_add sv lit.rest in
    Formula.mk_atom
    @@
    match lit.kind with
    | Ge | Gt -> T_int.mk_geq t (T_int.zero ())
    | Eq -> T_bool.mk_eq t (T_int.zero ())
    | Ne -> T_bool.mk_neq t (T_int.zero ())
    | Dvd d -> T_int.mk_pdiv (T_int.mk_int d) t
    | Ndvd d -> T_int.mk_not_pdiv (T_int.mk_int d) t
  in
  let minf v lit =
    if Z.equal lit.coeff Z.zero then inst v lit
    else
      match lit.kind with
      | Ge | Gt -> if Z.equal lit.coeff Z.one then Formula.mk_false () else Formula.mk_true ()
      | Eq -> Formula.mk_false ()
      | Ne -> Formula.mk_true ()
      | Dvd _ | Ndvd _ -> inst v lit
  in
  let scaled v =
    if Z.equal l Z.one then Formula.mk_true ()
    else Formula.mk_atom (T_int.mk_pdiv (T_int.mk_int l) v)
  in
  let js = List.init d ~f:(fun j -> T_int.mk_int (Z.of_int (j + 1))) in
  let at_minf = List.map js ~f:(fun j -> Formula.and_of [ scaled j; build (minf j) nf ]) in
  let at_bounds =
    List.concat_map bounds ~f:(fun b ->
        List.map js ~f:(fun j ->
            let v = T_int.mk_add b j in
            Formula.and_of [ scaled v; build (inst v) nf ]))
  in
  Formula.or_of (at_minf @ at_bounds)

(* ---- reals: Ferrante-Rackoff ---- *)

let qmul c t = if Q.equal c Q.one then t else T_real.mk_rmul (T_real.mk_real c) t

let ferrante_rackoff (nf : Q.t nf) =
  let lits = lits_of [] nf |> List.filter ~f:(fun l -> not (Q.equal l.coeff Q.zero)) in
  let points = List.map lits ~f:(fun lit -> qmul (Q.neg (Q.inv lit.coeff)) lit.rest) in
  let n = List.length points in
  check_disjuncts ((n * (n + 1) / 2) + 2);
  let inst v lit =
    let sv = if Q.equal lit.coeff Q.zero then T_real.rzero () else qmul lit.coeff v in
    let t = T_real.mk_radd sv lit.rest in
    Formula.mk_atom
    @@
    match lit.kind with
    | Ge -> T_real.mk_rgeq t (T_real.rzero ())
    | Gt -> T_real.mk_rgt t (T_real.rzero ())
    | Eq -> T_bool.mk_eq t (T_real.rzero ())
    | Ne -> T_bool.mk_neq t (T_real.rzero ())
    | Dvd _ | Ndvd _ -> raise Decline
  in
  (* the truth of a literal for [x] below (sign -1) or above (sign 1)
     every boundary point *)
  let inf sign lit =
    if Q.equal lit.coeff Q.zero then inst (T_real.rzero ()) lit
    else
      match lit.kind with
      | Ge | Gt -> if Q.sign lit.coeff = sign then Formula.mk_true () else Formula.mk_false ()
      | Eq -> Formula.mk_false ()
      | Ne -> Formula.mk_true ()
      | Dvd _ | Ndvd _ -> raise Decline
  in
  let half = Q.of_ints 1 2 in
  let rec mids = function
    | [] -> []
    | e :: es -> e :: List.map es ~f:(fun e' -> qmul half (T_real.mk_radd e e')) @ mids es
  in
  Formula.or_of
    (build (inf (-1)) nf :: build (inf 1) nf
    :: List.map (mids points) ~f:(fun v -> build (inst v) nf))

(* ---- blocks ---- *)

let one_point_policy =
  OnePointRule.{ int_rule = Isolated; real_rule = Isolated; other_rule = Literal; pairs = false }

(* [exists x. phi], [phi] quantifier-free *)
let elim_exists_var (x, sort) phi =
  if not (Set.mem (Formula.tvs_of phi) x) then phi
  else if Term.is_bool_sort sort then
    Formula.or_of
      [
        Formula.subst (Map.Poly.singleton x (T_bool.mk_true ())) phi;
        Formula.subst (Map.Poly.singleton x (T_bool.mk_false ())) phi;
      ]
  else if Term.is_int_sort sort then cooper (to_nf ~view:int_view x true phi)
  else if Term.is_real_sort sort then
    ferrante_rackoff (to_nf ~view:real_view x true phi)
  else raise Decline

(* [exists bounds. phi], [phi] quantifier-free *)
let elim_exists_block bounds phi =
  let bounds, parts =
    OnePointRule.eliminate one_point_policy `Exists bounds (Formula.conjuncts_list_of phi)
  in
  List.fold_right bounds ~init:(Formula.and_of parts) ~f:(fun b phi ->
      let r = elim_exists_var b phi in
      if Formula.ast_size r > max_size then raise Decline;
      r)

let rec qe = function
  | Formula.Atom _ as phi -> phi
  | Formula.UnaryOp (Formula.Not, p, _) -> Formula.mk_neg (qe p)
  | Formula.BinaryOp (op, p, q, info) -> Formula.mk_binop ~info op (qe p) (qe q)
  | Formula.Bind (Formula.Exists, bounds, body, _) -> elim_exists_block bounds (qe body)
  | Formula.Bind (Formula.Forall, bounds, body, _) ->
      (* [forall X. F] is [~ exists X. ~F]; the one-point rule is tried on
         [F]'s disjuncts first, as negated conjuncts *)
      let body = qe body in
      let bounds, parts =
        OnePointRule.eliminate one_point_policy `Forall bounds (Formula.disjuncts_list_of body)
      in
      let body = Formula.or_of parts in
      if List.is_empty bounds then body
      else Formula.mk_neg (elim_exists_block bounds (Formula.mk_neg body))
  | _ -> raise Decline

let eliminate phi =
  try Some (qe phi) with
  | Decline -> None
  | exn_ when not (Common.Timer.is_async exn_) -> None
