(* Exponential pre-fixpoints for upper bounds of least-fixpoint QFL systems,
   checked in exact rational arithmetic.

   The template family is the one of Wang, Sun, Fu, Chatterjee and
   Goharshady, "Quantitative Analysis of Assertion Violations in
   Probabilistic Programs", PLDI 2021 (doi:10.1145/3453483.3454102), Section
   5.2: [theta_k(v) = exp(a_k . v + b_k)] per equation [k], written here
   multiplicatively as [u_k * prod_i t_{k,i}^{v_i}].  Their Proposition 1 is
   what makes a universally quantified obligation finite: for weights
   [w_j > 0], [sum_j w_j exp(alpha_j . v + beta_j) <= 1] holds on a
   polyhedron [Q + C] (polytope plus cone) iff [alpha_j . c <= 0] for every
   ray [c] of [C] and every [j], and the inequality holds at every vertex of
   [Q] (the left side is convex in [v] and, by the ray condition, does not
   grow along the cone).

   What is ours: the candidate is not trusted.  A floating-point solver of
   the convex program in log space only proposes the exponents; the bases
   [t] and the factors [u] are then rounded to rationals, and every vertex
   inequality, ray condition and the query are re-checked as comparisons of
   rational numbers (a ray condition is a monomial in the bases compared with
   1, a vertex inequality a sum of monomials compared with 1).  A vertex or a
   point the template is evaluated at may be rational; the bases are
   parametrised so that every exponent that occurs is an integer, so no root
   is ever taken.  A [valid] is returned only when every one of these exact
   comparisons holds; any failure, any shape this module does not read, and
   any numerical trouble give [Error], never a wrong answer.

   Soundness of a returned certificate (Park induction): the equations are
   split by a cut of the call graph into the cut ones, which get a template,
   and the others, whose bodies are inlined (their call graph without the cut
   is acyclic, so inlining terminates and does not change the least
   solution).  Each cut equation's inlined body is a finite set of leaves
   [region => c0 + sum_j w_j X_j(A_j v + d_j)] with [w_j > 0], [c0 >= 0], and
   regions the closures of the guards' conjunctions (a closure only adds
   states, so it can only strengthen an obligation; a state in several
   overlapping regions is checked against each, all of which carry the
   body's value there).  The obligation [theta_k(v) >= leaf value] at every
   real [v] of every region makes the templates, extended to the inlined
   equations by their bodies, a pre-fixpoint of the system's monotone
   operator over all states, hence above the least solution; the query
   [theta_0(s0) <= c] then bounds the least solution at [s0]. *)

open Core
open Common.Ext
open Ast
open Ast.LogicOld

exception Decline of string

let decline fmt = Printf.ksprintf (fun s -> raise (Decline s)) fmt

(* ---------------------------------------------------------------------- *)
(* Rational vectors and linear algebra                                     *)
(* ---------------------------------------------------------------------- *)

let qzeros n = Array.create ~len:n Q.zero
let qdot a b = Array.foldi a ~init:Q.zero ~f:(fun i acc x -> Q.add acc (Q.mul x b.(i)))
let qis_zero_vec = Array.for_all ~f:(fun x -> Q.equal x Q.zero)
let qneg_vec = Array.map ~f:Q.neg

(* [qpow q e]: [q^e] for [q > 0] and any integer [e], exactly *)
let qpow (q : Q.t) (e : int) : Q.t =
  if e >= 0 then Q.make (Z.pow (Q.num q) e) (Z.pow (Q.den q) e)
  else Q.make (Z.pow (Q.den q) (-e)) (Z.pow (Q.num q) (-e))

(* [primitive v]: the positive multiple of the nonzero rational vector [v]
   with coprime integer entries (a canonical name for the ray it spans) *)
let primitive (v : Q.t array) : Q.t array =
  let l = Array.fold v ~init:Z.one ~f:(fun acc x -> Z.lcm acc (Q.den x)) in
  let zs = Array.map v ~f:(fun x -> Z.divexact (Z.mul (Q.num x) l) (Q.den x)) in
  let g = Array.fold zs ~init:Z.zero ~f:(fun acc z -> Z.gcd acc z) in
  if Z.equal g Z.zero then v else Array.map zs ~f:(fun z -> Q.of_bigint (Z.divexact z g))

let qvec_equal a b = Array.for_all2_exn a b ~f:Q.equal

(* [rref rows n]: the reduced row echelon form of the matrix whose rows are
   [rows] (each of length [n]), as the list of nonzero rows with the column
   of their pivot.  Exact (rational Gaussian elimination). *)
let rref (rows : Q.t array list) (n : int) : (Q.t array * int) list =
  let rows = Array.of_list (List.map rows ~f:Array.copy) in
  let m = Array.length rows in
  let piv = ref [] in
  let r = ref 0 in
  for c = 0 to n - 1 do
    if !r < m then
      match
        List.find (List.range !r m) ~f:(fun i -> not (Q.equal rows.(i).(c) Q.zero))
      with
      | None -> ()
      | Some i ->
          let tmp = rows.(i) in
          rows.(i) <- rows.(!r);
          rows.(!r) <- tmp;
          let p = rows.(!r).(c) in
          rows.(!r) <- Array.map rows.(!r) ~f:(fun x -> Q.div x p);
          for i' = 0 to m - 1 do
            if i' <> !r && not (Q.equal rows.(i').(c) Q.zero) then (
              let f = rows.(i').(c) in
              let pr = rows.(!r) in
              rows.(i') <- Array.mapi rows.(i') ~f:(fun j x -> Q.sub x (Q.mul f pr.(j))))
          done;
          piv := c :: !piv;
          incr r
  done;
  (* the pivot rows are read only now: every later elimination step
     replaces the arrays of the rows it changes, earlier pivot rows
     included *)
  List.mapi (List.rev !piv) ~f:(fun i c -> (rows.(i), c))

(* [nullspace rows n]: a basis of [{x | row . x = 0 for every row}] *)
let nullspace (rows : Q.t array list) (n : int) : Q.t array list =
  let red = rref rows n in
  let pivots = List.map red ~f:snd in
  List.filter_map (List.range 0 n) ~f:(fun free ->
      if List.mem pivots free ~equal:Int.equal then None
      else
        let x = qzeros n in
        x.(free) <- Q.one;
        List.iter red ~f:(fun (row, c) -> x.(c) <- Q.neg row.(free));
        (* checked, not trusted: a wrong basis vector would make a
           polyhedron's lines or vertices wrong and lose obligations *)
        if not (List.for_all rows ~f:(fun r -> Q.equal (qdot r x) Q.zero)) then
          decline "internal: a null-space vector fails its check";
        Some x)

(* [solve_square rows rhs n]: the unique solution of the square system, or
   [None] when the matrix is singular *)
let solve_square (rows : Q.t array list) (rhs : Q.t list) (n : int) : Q.t array option =
  let aug = List.map2_exn rows rhs ~f:(fun r b -> Array.append r [| b |]) in
  let red = rref aug (n + 1) in
  if List.length red <> n || List.exists red ~f:(fun (_, c) -> c = n) then None
  else
    let x = qzeros n in
    List.iter red ~f:(fun (row, c) -> x.(c) <- row.(n));
    if not (List.for_all2_exn rows rhs ~f:(fun r b -> Q.equal (qdot r x) b)) then
      decline "internal: a solution fails its check";
    Some x

let rec combinations k l =
  if k = 0 then [ [] ]
  else
    match l with
    | [] -> []
    | x :: xs -> List.map (combinations (k - 1) xs) ~f:(fun c -> x :: c) @ combinations k xs

let rec binom n k = if k < 0 || k > n then 0 else if k = 0 || k = n then 1 else binom (n - 1) (k - 1) + binom (n - 1) k

(* ---------------------------------------------------------------------- *)
(* Affine forms and polyhedra                                              *)
(* ---------------------------------------------------------------------- *)

(* [co . v + k] over the parameters of one equation *)
type aff = { co : Q.t array; k : Q.t }

let aff_const n k = { co = qzeros n; k }
let aff_add a b = { co = Array.map2_exn a.co b.co ~f:Q.add; k = Q.add a.k b.k }
let aff_scale q a = { co = Array.map a.co ~f:(Q.mul q); k = Q.mul q a.k }
let aff_neg a = aff_scale Q.minus_one a
let aff_eval a v = Q.add (qdot a.co v) a.k

(* [aff_compose g args]: [g] (over the callee's parameters) at the affine
   arguments [args] (over the caller's), an affine form over the caller's *)
let aff_compose (g : aff) (args : aff array) (n : int) : aff =
  Array.foldi g.co ~init:(aff_const n g.k) ~f:(fun i acc c ->
      if Q.equal c Q.zero then acc else aff_add acc (aff_scale c args.(i)))

(* [fm_empty n cs]: [Some true] when Fourier-Motzkin elimination shows
   that [{v | c . v <= 0 for c in cs}] has no real point, [Some false] when
   it shows a point exists, [None] when the elimination grows past its
   limit.  An independent confirmation of every emptiness that [generators]
   reports: a region wrongly read as empty would drop its obligations. *)
let fm_empty (n : int) (cs : aff list) : bool option =
  let limit = 4000 in
  let rec elim j cs =
    if List.length cs > limit then None
    else if j = n then Some (List.exists cs ~f:(fun c -> Q.gt c.k Q.zero))
    else
      let pos, neg, zero =
        List.fold cs ~init:([], [], []) ~f:(fun (p, ng, z) c ->
            let s = Q.sign c.co.(j) in
            if s > 0 then (c :: p, ng, z) else if s < 0 then (p, c :: ng, z) else (p, ng, c :: z))
      in
      let combined =
        List.concat_map pos ~f:(fun p ->
            List.map neg ~f:(fun q ->
                (* p.co_j > 0 > q.co_j: (-q.co_j) p + p.co_j q eliminates v_j *)
                aff_add (aff_scale (Q.neg q.co.(j)) p) (aff_scale p.co.(j) q)))
      in
      let norm c =
        match Array.find c.co ~f:(fun x -> not (Q.equal x Q.zero)) with
        | None -> c
        | Some x -> aff_scale (Q.inv (Q.abs x)) c
      in
      let cs' =
        List.dedup_and_sort
          ~compare:(fun a b ->
            Poly.compare
              (Array.to_list (Array.map a.co ~f:Q.to_string), Q.to_string a.k)
              (Array.to_list (Array.map b.co ~f:Q.to_string), Q.to_string b.k))
          (List.map (zero @ combined) ~f:norm)
      in
      elim (j + 1) cs'
  in
  elim 0 cs

(* The generators of a nonempty polyhedron [{v | c . v <= 0 for c in cs}]
   (each [c] an affine form): [P = conv(vertices) + cone(rays)], with a line
   given as its two opposite rays. *)
type gens = { vertices : Q.t array list; rays : Q.t array list }

let max_subsets = 20000

(* [generators n cs]: [None] when the polyhedron is empty, else its
   generators.  Exact.  The lineality space [L] is the null space of the
   constraint rows; [P = (P cap L^perp) + L], and [P cap L^perp] is pointed,
   so its vertices are the feasible solutions of [r] linearly independent
   tight constraints plus [v perp L] ([r] the rank), and its extreme rays the
   feasible directions of [r - 1] of them plus [d perp L].  Declines when the
   number of subsets to try exceeds [max_subsets]. *)
let generators (n : int) (cs : aff list) : gens option =
  (* a constraint with no variable: [0 <= -k] *)
  if List.exists cs ~f:(fun c -> qis_zero_vec c.co && Q.gt c.k Q.zero) then None
  else
    let cs = List.filter cs ~f:(fun c -> not (qis_zero_vec c.co)) in
    (* one constraint per direction, the tightest *)
    let cs =
      List.fold cs ~init:[] ~f:(fun acc c ->
          let s = Array.find_exn c.co ~f:(fun x -> not (Q.equal x Q.zero)) |> Q.abs in
          let c = aff_scale (Q.inv s) c in
          match List.find acc ~f:(fun d -> qvec_equal d.co c.co) with
          | Some d when Q.geq d.k c.k -> acc
          | Some d -> c :: List.filter acc ~f:(fun e -> not (phys_equal e d))
          | None -> c :: acc)
    in
    let rows = List.map cs ~f:(fun c -> c.co) in
    let lin = nullspace rows n in
    let r = n - List.length lin in
    let m = List.length cs in
    if binom m r + binom m (r - 1) > max_subsets then
      decline "a guard region with %d constraints in %d dimensions" m n;
    let feasible v = List.for_all cs ~f:(fun c -> Q.leq (aff_eval c v) Q.zero) in
    let idx = List.range 0 m in
    let csa = Array.of_list cs in
    let vertices =
      List.fold (combinations r idx) ~init:[] ~f:(fun acc s ->
          let rows = List.map s ~f:(fun i -> csa.(i).co) @ lin in
          let rhs = List.map s ~f:(fun i -> Q.neg csa.(i).k) @ List.map lin ~f:(fun _ -> Q.zero) in
          match solve_square rows rhs n with
          | Some v when feasible v && not (List.exists acc ~f:(qvec_equal v)) -> v :: acc
          | _ -> acc)
    in
    if List.is_empty vertices then (
      match fm_empty n cs with
      | Some true -> None
      | Some false -> decline "internal: a nonempty region without vertices"
      | None -> decline "a region whose emptiness could not be confirmed")
    else
      let rays =
        if r = 0 then []
        else
          List.fold (combinations (r - 1) idx) ~init:[] ~f:(fun acc s ->
              let rows = List.map s ~f:(fun i -> csa.(i).co) @ lin in
              match nullspace rows n with
              | [ d ] ->
                  List.fold [ d; qneg_vec d ] ~init:acc ~f:(fun acc d ->
                      let d = primitive d in
                      if
                        List.for_all cs ~f:(fun c -> Q.leq (qdot c.co d) Q.zero)
                        && not (List.exists acc ~f:(qvec_equal d))
                      then d :: acc
                      else acc)
              | _ -> acc)
      in
      let lines = List.concat_map lin ~f:(fun d -> let d = primitive d in [ d; qneg_vec d ]) in
      Some { vertices; rays = rays @ lines }

(* ---------------------------------------------------------------------- *)
(* Reading the system                                                      *)
(* ---------------------------------------------------------------------- *)

(* [const_of t]: the value of a closed rational arithmetic term *)
let rec const_of (t : Term.t) : Q.t option =
  let bin f a b = match (const_of a, const_of b) with Some a, Some b -> f a b | _ -> None in
  match t with
  | Term.FunApp (T_real.Real q, [], _) -> Some q
  | Term.FunApp (T_int.Int z, [], _) -> Some (Q.of_bigint z)
  | Term.FunApp ((T_real.RAdd | T_int.Add), [ a; b ], _) -> bin (fun a b -> Some (Q.add a b)) a b
  | Term.FunApp ((T_real.RSub | T_int.Sub), [ a; b ], _) -> bin (fun a b -> Some (Q.sub a b)) a b
  | Term.FunApp ((T_real.RMul | T_int.Mul), [ a; b ], _) -> bin (fun a b -> Some (Q.mul a b)) a b
  | Term.FunApp (T_real.RDiv, [ a; b ], _) ->
      bin (fun a b -> if Q.equal b Q.zero then None else Some (Q.div a b)) a b
  | Term.FunApp ((T_real.RNeg | T_int.Neg), [ a ], _) -> Option.map (const_of a) ~f:Q.neg
  | Term.FunApp (T_irb.IntToReal, [ a ], _) -> const_of a
  | _ -> None

(* [aff_of params n t]: [t] as an affine form over the parameters [params]
   (a variable's index), or a refusal *)
let rec aff_of (params : (Ident.tvar, int) List.Assoc.t) (n : int) (t : Term.t) : aff =
  match const_of t with
  | Some q -> aff_const n q
  | None -> (
      match t with
      | Term.Var (x, _, _) -> (
          match List.Assoc.find params x ~equal:Ident.tvar_equal with
          | Some i ->
              let co = qzeros n in
              co.(i) <- Q.one;
              { co; k = Q.zero }
          | None -> decline "a free variable %s" (Ident.name_of_tvar x))
      | Term.FunApp ((T_real.RAdd | T_int.Add), [ a; b ], _) ->
          aff_add (aff_of params n a) (aff_of params n b)
      | Term.FunApp ((T_real.RSub | T_int.Sub), [ a; b ], _) ->
          aff_add (aff_of params n a) (aff_neg (aff_of params n b))
      | Term.FunApp ((T_real.RNeg | T_int.Neg), [ a ], _) -> aff_neg (aff_of params n a)
      | Term.FunApp ((T_real.RMul | T_int.Mul), [ a; b ], _) -> (
          match (const_of a, const_of b) with
          | Some q, _ -> aff_scale q (aff_of params n b)
          | _, Some q -> aff_scale q (aff_of params n a)
          | None, None -> decline "a nonlinear argument or guard %s" (Term.str_of t))
      | Term.FunApp (T_real.RDiv, [ a; b ], _) -> (
          match const_of b with
          | Some q when not (Q.equal q Q.zero) -> aff_scale (Q.inv q) (aff_of params n a)
          | _ -> decline "a nonlinear argument or guard %s" (Term.str_of t))
      | Term.FunApp (T_irb.IntToReal, [ a ], _) -> aff_of params n a
      | _ -> decline "a non-affine argument or guard %s" (Term.str_of t))

let cross (xs : 'a list list) (ys : 'a list list) : 'a list list =
  List.concat_map xs ~f:(fun x -> List.map ys ~f:(fun y -> x @ y))

(* [tighten ~strict c]: on integer states, the constraint [c <= 0] (or
   [c < 0] when [strict]) as the same set of integer points written
   [c' <= 0] with integer coefficients and the constant rounded inward *)
let tighten ~strict (c : aff) : aff =
  if qis_zero_vec c.co then c
  else
    let l = Array.fold c.co ~init:Z.one ~f:(fun acc x -> Z.lcm acc (Q.den x)) in
    let co = Array.map c.co ~f:(fun x -> Q.mul x (Q.of_bigint l)) in
    let g = Array.fold co ~init:Z.zero ~f:(fun acc x -> Z.gcd acc (Q.num x)) in
    let s = Q.div (Q.of_bigint l) (Q.of_bigint g) in
    let co = Array.map c.co ~f:(Q.mul s) and k = Q.mul s c.k in
    (* integer [co . v <= -k] is [co . v <= floor(-k)]; strict, [<= ceil(-k) - 1] *)
    let k =
      if strict then Q.add (Q.of_bigint (Z.fdiv (Q.num k) (Q.den k))) Q.one
      else Q.of_bigint (Z.cdiv (Q.num k) (Q.den k))
    in
    { co; k }

(* [tighten_lat ~strict dens c]: [tighten] on the lattice where each
   coordinate [i] with [dens.(i) = Some d] takes values in [(1/d)Z]: with
   [v_i = v'_i / d_i] the constraint is one on integer [v'], tightened there
   and read back.  [c] unchanged when it mentions a coordinate with [None]. *)
let tighten_lat ~strict (dens : Z.t option array) (c : aff) : aff =
  if not (Array.for_alli c.co ~f:(fun i x -> Q.equal x Q.zero || Option.is_some dens.(i))) then c
  else
    let d i = match dens.(i) with Some d -> Q.of_bigint d | None -> Q.one in
    let c' = tighten ~strict { c with co = Array.mapi c.co ~f:(fun i x -> Q.div x (d i)) } in
    { c' with co = Array.mapi c'.co ~f:(fun i x -> Q.mul x (d i)) }

(* [dnf ~dens params n ~pos phi]: the closures of the regions where [phi]
   (if [pos]) or its negation (if not) holds, as a disjunction of
   conjunctions of [aff <= 0].  Each disjunct's closure contains the states
   of the disjunct, and the disjuncts cover the formula, so an obligation
   checked over every disjunct holds wherever the formula does.  The
   coordinates [i] with [dens.(i) = Some d] take values in [(1/d)Z] only; a
   constraint on such coordinates alone is tightened to the same lattice
   points ([tighten_lat]): a strict one then excludes its boundary.  An
   atom with no variable (the front end's [3 = 0] on a sampled constant) is
   decided exactly, its strictness included: a disjunct is kept only when it
   holds, so [not (3 = 3)] gives no disjunct, where its closure [0 <= 0]
   would give two that hold everywhere. *)
let rec dnf ~dens params n ~pos (phi : Formula.t) : aff list list =
  let dnf = dnf ~dens in
  match phi with
  | Formula.Atom (Atom.True _, _) -> if pos then [ [] ] else []
  | Formula.Atom (Atom.False _, _) -> if pos then [] else [ [] ]
  | Formula.Atom (Atom.App (Predicate.Psym sym, [ t1; t2 ], _), _) -> (
      let d () = aff_add (aff_of params n t1) (aff_neg (aff_of params n t2)) in
      let mk ~strict c = tighten_lat ~strict dens c in
      (* [c <= 0] (or [c < 0]): a constant one decided, else one constraint *)
      let one ~strict c =
        if qis_zero_vec c.co then
          if (if strict then Q.lt c.k Q.zero else Q.leq c.k Q.zero) then [ [] ] else []
        else [ [ mk ~strict c ] ]
      in
      (* t1 <= t2 (or t1 < t2), t1 >= t2 (or t1 > t2) *)
      let le ~strict = one ~strict (d ()) in
      let ge ~strict = one ~strict (aff_neg (d ())) in
      match sym with
      | T_real.RLeq | T_int.Leq -> if pos then le ~strict:false else ge ~strict:true
      | T_real.RLt | T_int.Lt -> if pos then le ~strict:true else ge ~strict:false
      | T_real.RGeq | T_int.Geq -> if pos then ge ~strict:false else le ~strict:true
      | T_real.RGt | T_int.Gt -> if pos then ge ~strict:true else le ~strict:false
      | T_bool.Eq | T_bool.Neq ->
          let is_eq = match sym with T_bool.Eq -> pos | _ -> not pos in
          if is_eq then cross (le ~strict:false) (ge ~strict:false)
          else le ~strict:true @ ge ~strict:true
      | _ -> decline "a guard atom %s" (Formula.str_of phi))
  | Formula.UnaryOp (Formula.Not, f, _) -> dnf params n ~pos:(not pos) f
  | Formula.BinaryOp (Formula.And, f1, f2, _) ->
      if pos then cross (dnf params n ~pos f1) (dnf params n ~pos f2)
      else dnf params n ~pos f1 @ dnf params n ~pos f2
  | Formula.BinaryOp (Formula.Or, f1, f2, _) ->
      if pos then dnf params n ~pos f1 @ dnf params n ~pos f2
      else cross (dnf params n ~pos f1) (dnf params n ~pos f2)
  | Formula.BinaryOp (Formula.Imply, f1, f2, _) ->
      if pos then dnf params n ~pos:false f1 @ dnf params n ~pos:true f2
      else cross (dnf params n ~pos:true f1) (dnf params n ~pos:false f2)
  | _ -> decline "a guard %s" (Formula.str_of phi)

(* an application [w * X(args)] with [w > 0] *)
type app = { w : Q.t; callee : Ident.tvar; aargs : aff array }

(* a leaf of a body: on the region (a conjunction of [aff <= 0]), the body's
   value is [c0 + sum of apps] *)
type leaf = { region : aff list; apps : app list; c0 : Q.t }

let max_leaves = 20000
let max_obligations = 20000

(* [box_empty ~dens n cs]: [true] only when no state of the lattices
   [dens] satisfies every constraint of [cs] (each [c . v <= 0]).  The test
   reads the constraints on one coordinate, each tightened to that
   coordinate's lattice ([tighten_lat]), as an interval per coordinate, and
   a constraint with no variable as a constant; a constraint on two or more
   coordinates is ignored, so the test proves emptiness of a superset and
   [false] says nothing.  Exact for regions that are boxes. *)
let box_empty ~dens n (cs : aff list) : bool =
  let lo = Array.create ~len:n None and hi = Array.create ~len:n None in
  let tighter better cur b = match cur with Some c when better c b -> cur | _ -> Some b in
  let empty =
    List.exists cs ~f:(fun c ->
        match List.filter (List.range 0 n) ~f:(fun i -> not (Q.equal c.co.(i) Q.zero)) with
        | [] -> Q.gt c.k Q.zero
        | [ i ] ->
            let c = tighten_lat ~strict:false dens c in
            (* [a v_i + k <= 0] *)
            let a = c.co.(i) in
            let b = Q.div (Q.neg c.k) a in
            if Q.gt a Q.zero then hi.(i) <- tighter Q.leq hi.(i) b else lo.(i) <- tighter Q.geq lo.(i) b;
            false
        | _ -> false)
  in
  empty
  || Array.existsi lo ~f:(fun i l ->
         match (l, hi.(i)) with Some l, Some h -> Q.gt l h | _ -> false)

(* [prune ~dens ~dom n l]: the leaves of [l] whose region, conjoined with
   the domain [dom], may hold a state of the lattices [dens]; refuses when
   more than [max_leaves] remain.  A dropped leaf holds no state of the
   closed set the obligations are read on, so it carries no obligation:
   dropping it before a product (a sum's, an inlining's) keeps the product
   from growing with branches that no reachable state takes, and changes no
   certificate. *)
let prune ~dens ~dom n l =
  let l = List.filter l ~f:(fun (lf : leaf) -> not (box_empty ~dens n (dom @ lf.region))) in
  if List.length l > max_leaves then decline "more than %d leaves" max_leaves;
  l

(* [leaves_of ~is_pred params n t]: the leaves of the body [t] over the
   parameters [params].  Requires every coefficient of an application to be
   a nonnegative constant (the operator is then monotone), every argument and
   guard affine; refuses anything else ([min], [max], integrals, products of
   unknowns). *)
let rec leaves_of ~dens ~dom ~is_pred params n (t : Term.t) : leaf list =
  let leaves_of = leaves_of ~dens ~dom in
  let check_size = prune ~dens ~dom n in
  let dnf = dnf ~dens in
  match const_of t with
  | Some q -> [ { region = []; apps = []; c0 = q } ]
  | None -> (
      match t with
      | Term.FunApp (T_bool.IfThenElse, [ c; a; b ], _) ->
          let phi =
            match c with
            | Term.FunApp (T_bool.Formula phi, [], _) -> phi
            | _ -> Evaluator.simplify (Formula.of_bool_term c)
          in
          let la = leaves_of ~is_pred params n a and lb = leaves_of ~is_pred params n b in
          let with_regions regs ls =
            List.concat_map regs ~f:(fun r -> List.map ls ~f:(fun l -> { l with region = r @ l.region }))
          in
          check_size
            (with_regions (dnf params n ~pos:true phi) la @ with_regions (dnf params n ~pos:false phi) lb)
      | Term.FunApp (T_real.RAdd, [ a; b ], _) ->
          let la = leaves_of ~is_pred params n a and lb = leaves_of ~is_pred params n b in
          (* the product filtered as it is built, so that the pairs of
             branches no state takes never materialise *)
          let count = ref 0 in
          List.concat_map la ~f:(fun x ->
              List.filter_map lb ~f:(fun y ->
                  let region = x.region @ y.region in
                  if box_empty ~dens n (dom @ region) then None
                  else (
                    incr count;
                    if !count > max_leaves then decline "more than %d leaves" max_leaves;
                    Some { region; apps = x.apps @ y.apps; c0 = Q.add x.c0 y.c0 })))
      | Term.FunApp (T_real.RSub, [ a; b ], _) -> (
          match const_of b with
          | Some q ->
              List.map (leaves_of ~is_pred params n a) ~f:(fun l -> { l with c0 = Q.sub l.c0 q })
          | None -> decline "a subtracted unknown %s" (Term.str_of t))
      | Term.FunApp (T_real.RMul, [ a; b ], _) -> (
          let scale q t' =
            if Q.lt q Q.zero then decline "a negative coefficient %s" (Term.str_of t)
            else if Q.equal q Q.zero then [ { region = []; apps = []; c0 = Q.zero } ]
            else
              List.map (leaves_of ~is_pred params n t') ~f:(fun l ->
                  { l with c0 = Q.mul q l.c0; apps = List.map l.apps ~f:(fun ap -> { ap with w = Q.mul q ap.w }) })
          in
          match (const_of a, const_of b) with
          | Some q, _ -> scale q b
          | _, Some q -> scale q a
          | None, None -> decline "a product of unknowns %s" (Term.str_of t))
      | Term.FunApp (T_real.RDiv, [ a; b ], _) -> (
          match const_of b with
          | Some q when Q.gt q Q.zero ->
              List.map (leaves_of ~is_pred params n a) ~f:(fun l ->
                  {
                    l with
                    c0 = Q.div l.c0 q;
                    apps = List.map l.apps ~f:(fun ap -> { ap with w = Q.div ap.w q });
                  })
          | _ -> decline "a division %s" (Term.str_of t))
      | Term.FunApp (FVar (f, _, _), args, _) when is_pred f ->
          [
            {
              region = [];
              apps = [ { w = Q.one; callee = f; aargs = Array.of_list (List.map args ~f:(aff_of params n)) } ];
              c0 = Q.zero;
            };
          ]
      | _ -> decline "a body term %s" (Term.str_of t))

(* [apps_of ~is_pred params n t]: the applications of the body [t], as
   [leaves_of] over the reals would put them in its leaves (the weights
   aside), without building the leaves: a branch whose guard is decided
   false (a constant atom) and a subterm scaled by 0 contribute none.  So
   reachability and the lattices can be computed before the leaves, which
   are then built once, on the lattices, where pruning applies. *)
let rec apps_of ~is_pred params n (t : Term.t) : app list =
  let go = apps_of ~is_pred params n in
  let reals = Array.create ~len:n None in
  match const_of t with
  | Some _ -> []
  | None -> (
      match t with
      | Term.FunApp (T_bool.IfThenElse, [ c; a; b ], _) ->
          let phi =
            match c with
            | Term.FunApp (T_bool.Formula phi, [], _) -> phi
            | _ -> Evaluator.simplify (Formula.of_bool_term c)
          in
          let side pos t' = if List.is_empty (dnf ~dens:reals params n ~pos phi) then [] else go t' in
          side true a @ side false b
      | Term.FunApp (T_real.RAdd, [ a; b ], _) -> go a @ go b
      | Term.FunApp (T_real.RSub, [ a; b ], _) -> (
          match const_of b with Some _ -> go a | None -> decline "a subtracted unknown %s" (Term.str_of t))
      | Term.FunApp (T_real.RMul, [ a; b ], _) -> (
          let scale q t' =
            if Q.lt q Q.zero then decline "a negative coefficient %s" (Term.str_of t)
            else if Q.equal q Q.zero then []
            else go t'
          in
          match (const_of a, const_of b) with
          | Some q, _ -> scale q b
          | _, Some q -> scale q a
          | None, None -> decline "a product of unknowns %s" (Term.str_of t))
      | Term.FunApp (T_real.RDiv, [ a; b ], _) -> (
          match const_of b with
          | Some q when Q.gt q Q.zero -> go a
          | _ -> decline "a division %s" (Term.str_of t))
      | Term.FunApp (FVar (f, _, _), args, _) when is_pred f ->
          [ { w = Q.one; callee = f; aargs = Array.of_list (List.map args ~f:(aff_of params n)) } ]
      | _ -> decline "a body term %s" (Term.str_of t))

(* ---------------------------------------------------------------------- *)
(* The cut and the inlining                                                *)
(* ---------------------------------------------------------------------- *)

(* [choose_cut root succs]: the equations reachable from [root] and a set of
   them, containing [root], whose removal leaves the call graph among the
   reachable equations acyclic *)
let choose_cut (root : Ident.tvar) (succs : Ident.tvar -> Ident.tvar list) :
    Ident.tvar list * Ident.tvar list =
  let mem = List.mem ~equal:Ident.tvar_equal in
  let rec reach seen = function
    | [] -> seen
    | x :: xs -> if mem seen x then reach seen xs else reach (x :: seen) (succs x @ xs)
  in
  let nodes = List.rev (reach [] [ root ]) in
  (* a cycle among the nodes outside [cut], as a node on it *)
  let find_cycle cut =
    let state = Hashtbl.Poly.create () in
    (* 1: on the stack, 2: done *)
    let rec dfs x =
      match Hashtbl.find state x with
      | Some 1 -> Some x
      | Some _ -> None
      | None ->
          Hashtbl.set state ~key:x ~data:1;
          let r =
            List.find_map (succs x) ~f:(fun y -> if mem cut y then None else dfs y)
          in
          Hashtbl.set state ~key:x ~data:2;
          r
    in
    List.find_map nodes ~f:(fun x -> if mem cut x then None else dfs x)
  in
  let rec go cut = match find_cycle cut with None -> cut | Some x -> go (x :: cut) in
  (nodes, List.rev (go [ root ]))

(* [inline ~cut ~leaves_of_pred leaf]: [leaf] with every application of an
   equation outside [cut] replaced by that equation's leaves at the
   application's arguments (regions conjoined, coefficients multiplied),
   each step's list passed through [check] (the caller's [prune]).
   Terminates because the equations outside [cut] call each other acyclically. *)
let rec inline ~n ~check ~is_cut ~leaves_of_pred (leaf : leaf) : leaf list =
  match List.findi leaf.apps ~f:(fun _ ap -> not (is_cut ap.callee)) with
  | None -> [ leaf ]
  | Some (i, ap) ->
      let rest = List.filteri leaf.apps ~f:(fun j _ -> j <> i) in
      let sub g = aff_compose g ap.aargs n in
      check
        (List.concat_map (leaves_of_pred ap.callee) ~f:(fun (cl : leaf) ->
             inline ~n ~check ~is_cut ~leaves_of_pred
               {
                 region = leaf.region @ List.map cl.region ~f:sub;
                 apps =
                   rest
                   @ List.map cl.apps ~f:(fun a ->
                         { a with w = Q.mul ap.w a.w; aargs = Array.map a.aargs ~f:sub });
                 c0 = Q.add leaf.c0 (Q.mul ap.w cl.c0);
               }))

(* ---------------------------------------------------------------------- *)
(* Obligations                                                             *)
(* ---------------------------------------------------------------------- *)

(* A linear form in the unknowns: [la] over the log-bases [a_{k,i}] (all
   cut equations' coordinates in one vector), [lb] over the log-factors
   [b_k]. *)
type lin = { la : Q.t array; lb : Q.t array }

(* [sum_j w_j exp(e_j) <= 1] with exponents [e_j] linear in the unknowns *)
type vertex_ob = (Q.t * lin) list

(* ---------------------------------------------------------------------- *)
(* The floating-point seed: a log-barrier interior-point method             *)
(* ---------------------------------------------------------------------- *)

(* A convex constraint [log sum_j exp(g_j . x + h_j) <= 0]. *)
type lse = { gs : float array array; hs : float array }

let fdot a b = Array.foldi a ~init:0. ~f:(fun i acc x -> acc +. (x *. b.(i)))

(* the value of the log-sum-exp at [x]: the same operations, in the same
   order, as [lse_eval]'s value, so the two agree bit for bit *)
let lse_value (c : lse) (x : float array) : float =
  let ys = Array.mapi c.gs ~f:(fun j g -> fdot g x +. c.hs.(j)) in
  let m = Array.fold ys ~init:Float.neg_infinity ~f:Float.max in
  let es = Array.map ys ~f:(fun y -> Float.exp (y -. m)) in
  let s = Array.fold es ~init:0. ~f:( +. ) in
  m +. Float.log s

(* value, gradient and Hessian of the log-sum-exp at [x] *)
let lse_eval (c : lse) (x : float array) : float * float array * float array array =
  let n = Array.length x in
  let ys = Array.mapi c.gs ~f:(fun j g -> fdot g x +. c.hs.(j)) in
  let m = Array.fold ys ~init:Float.neg_infinity ~f:Float.max in
  let es = Array.map ys ~f:(fun y -> Float.exp (y -. m)) in
  let s = Array.fold es ~init:0. ~f:( +. ) in
  let v = m +. Float.log s in
  let p = Array.map es ~f:(fun e -> e /. s) in
  let grad = Array.create ~len:n 0. in
  Array.iteri c.gs ~f:(fun j g -> Array.iteri g ~f:(fun i gi -> grad.(i) <- grad.(i) +. (p.(j) *. gi)));
  let hess = Array.make_matrix ~dimx:n ~dimy:n 0. in
  Array.iteri c.gs ~f:(fun j g ->
      for i = 0 to n - 1 do
        if Float.(g.(i) <> 0.) then
          for i' = 0 to n - 1 do
            hess.(i).(i') <- hess.(i).(i') +. (p.(j) *. g.(i) *. g.(i'))
          done
      done);
  for i = 0 to n - 1 do
    for i' = 0 to n - 1 do
      hess.(i).(i') <- hess.(i).(i') -. (grad.(i) *. grad.(i'))
    done
  done;
  (v, grad, hess)

(* [fsolve a b]: the solution of [a x = b] by Gaussian elimination with
   partial pivoting, or [None] when a pivot vanishes *)
let fsolve (a : float array array) (b : float array) : float array option =
  let n = Array.length b in
  let a = Array.map a ~f:Array.copy and b = Array.copy b in
  let ok = ref true in
  for c = 0 to n - 1 do
    if !ok then (
      let best = ref c in
      for i = c + 1 to n - 1 do
        if Float.(abs a.(i).(c) > abs a.(!best).(c)) then best := i
      done;
      if Float.(abs a.(!best).(c) < 1e-300) then ok := false
      else (
        let t = a.(c) in
        a.(c) <- a.(!best);
        a.(!best) <- t;
        let t = b.(c) in
        b.(c) <- b.(!best);
        b.(!best) <- t;
        for i = c + 1 to n - 1 do
          let f = a.(i).(c) /. a.(c).(c) in
          if Float.(f <> 0.) then (
            for j = c to n - 1 do
              a.(i).(j) <- a.(i).(j) -. (f *. a.(c).(j))
            done;
            b.(i) <- b.(i) -. (f *. b.(c)))
        done))
  done;
  if not !ok then None
  else
    let x = Array.create ~len:n 0. in
    for i = n - 1 downto 0 do
      let s = ref b.(i) in
      for j = i + 1 to n - 1 do
        s := !s -. (a.(i).(j) *. x.(j))
      done;
      x.(i) <- !s /. a.(i).(i)
    done;
    Some x

(* [barrier ~obj ~cons ~stop x0]: approximately minimises [obj . x] subject
   to every [cons] being [< 0], from the strictly feasible [x0], by the
   log-barrier method with damped Newton steps.  Returns a strictly feasible
   point (every constraint negative), the last one at which the barrier was
   centred, or earlier as soon as [stop] holds there.  A floating-point
   heuristic: nothing returned here is trusted. *)
let barrier ~(obj : float array) ~(cons : lse list) ~(stop : float array -> bool) (x0 : float array) :
    float array =
  let n = Array.length x0 in
  let m = Float.of_int (List.length cons) in
  (* [accept tau x f0 t dec]: [x] strictly feasible and the barrier
     objective at [x] at most [f0 - t dec / 4], from one evaluation of the
     constraint values (value only: a line search needs no derivatives) *)
  let values x = List.map cons ~f:(fun c -> lse_value c x) in
  let phi_of tau x vs = List.fold vs ~init:(tau *. fdot obj x) ~f:(fun acc v -> acc -. Float.log (-.v)) in
  let phi tau x = phi_of tau x (values x) in
  let accept tau x f0 t dec =
    let vs = values x in
    List.for_all vs ~f:(fun v -> Float.(v < 0.)) && Float.(phi_of tau x vs <= f0 -. (0.25 *. t *. dec))
  in
  let x = ref x0 and tau = ref 1. and finished = ref false in
  while not !finished do
    (* centring *)
    let iter = ref 0 and centred = ref false in
    while (not !centred) && !iter < 200 do
      incr iter;
      let g = Array.map obj ~f:(fun o -> !tau *. o) in
      let h = Array.make_matrix ~dimx:n ~dimy:n 0. in
      List.iter cons ~f:(fun c ->
          if Array.length c.gs = 1 then (
            (* one term: the value is [g . x + h], the gradient [g] and the
               Hessian exactly 0 ([lse_eval] computes [1 * g_i * g_j - g_i
               * g_j]); the same sums as below without the zero term *)
            let gv = c.gs.(0) in
            let s = -.lse_value c !x in
            for i = 0 to n - 1 do
              g.(i) <- g.(i) +. ((0. +. (1. *. gv.(i))) /. s);
              for j = 0 to n - 1 do
                h.(i).(j) <- h.(i).(j) +. ((0. +. (1. *. gv.(i))) *. (0. +. (1. *. gv.(j))) /. (s *. s))
              done
            done)
          else
            let v, gv, hv = lse_eval c !x in
            let s = -.v in
            for i = 0 to n - 1 do
              g.(i) <- g.(i) +. (gv.(i) /. s);
              for j = 0 to n - 1 do
                h.(i).(j) <- h.(i).(j) +. (hv.(i).(j) /. s) +. (gv.(i) *. gv.(j) /. (s *. s))
              done
            done);
      for i = 0 to n - 1 do
        h.(i).(i) <- h.(i).(i) +. 1e-12
      done;
      match fsolve h (Array.map g ~f:Float.neg) with
      | None -> centred := true
      | Some dx ->
          let dec = -.fdot g dx in
          if Float.(dec /. 2. < 1e-10) then centred := true
          else
            let f0 = phi !tau !x in
            let rec search t k =
              if k > 60 then None
              else
                let x' = Array.mapi !x ~f:(fun i xi -> xi +. (t *. dx.(i))) in
                if accept !tau x' f0 t dec then Some x'
                else search (t *. 0.5) (k + 1)
            in
            (match search 1. 0 with Some x' -> x := x' | None -> centred := true)
    done;
    if stop !x || Float.(m /. !tau < 1e-10) then finished := true else tau := !tau *. 8.
  done;
  !x

(* The stage's time account, output only: with the run's phase account on
   (COAR_PHASE_TIME, or a PCSat [phase_time_report]), the stage is the phase
   [exp-templates], and inside it [seed] is the floating-point search (every
   log-barrier call), [rounding] the snapping of a seed to exact numbers, and
   [exact] the exact checks of a candidate (the rational check of an
   exponential candidate, and the real-arithmetic refutations of the
   polynomial forms' obligations).  A phase never changes what its body
   computes; with the account off each costs one atomic read. *)
let barrier ~obj ~cons ~stop x0 = Common.PhaseTime.with_phase "seed" (fun () -> barrier ~obj ~cons ~stop x0)

(* ---------------------------------------------------------------------- *)
(* Exact numbers from floats                                               *)
(* ---------------------------------------------------------------------- *)

(* [log_q q]: a float approximation of [ln q] for [q > 0], for any size.
   Near 1 it is [log1p (q - 1)], accurate relative to [ln q] itself: a
   probability such as [1 - 10^-7] has [ln q] about [-10^-7], and the
   difference of the two logarithms [ln 9999999 - ln 10^7] loses eight of
   its sixteen digits to cancellation. *)
(* [log_z z]: a float approximation of [ln z] for an integer [z > 0] of any size *)
let log_z (z : Z.t) : float =
  let b = Z.numbits z in
  if b < 1000 then Float.log (Z.to_float z)
  else
    let sh = b - 64 in
    Float.log (Z.to_float (Z.shift_right z sh)) +. (Float.of_int sh *. Float.log 2.)

let log_q (q : Q.t) : float =
  if Q.gt q (Q.of_ints 1 2) && Q.lt q (Q.of_int 2) then Float.log1p (Q.to_float (Q.sub q Q.one)) else
  log_z (Q.num q) -. log_z (Q.den q)

(* [log_ratio_z a b]: a float approximation of [ln (a / b)] for integers
   [a, b > 0], without forming the rational (no gcd of the two); near 1 it
   is [log1p ((a - b) / b)], as in [log_q] *)
let log_ratio_z (a : Z.t) (b : Z.t) : float =
  let d = Z.sub a b in
  if Z.equal d Z.zero then 0.
  else if Z.numbits d < Z.numbits b - 1 then
    let rel = Float.exp (log_z (Z.abs d) -. log_z b) in
    Float.log1p (if Z.sign d < 0 then -.rel else rel)
  else log_z a -. log_z b

(* Powers of integers, kept for one search: the exact checks of the
   candidates of consecutive seed rounds raise the same numerators and
   denominators (hundreds of thousands of bits when a snapped coordinate
   is an exact certificate's factor) to the same exponents *)
module ZPowKey = struct
  type t = Z.t * int

  let equal ((a, i) : t) ((b, j) : t) = i = j && Z.equal a b
  let hash ((a, i) : t) = Z.hash a lxor (i * 65599)
end

module ZPowTbl = Stdlib.Hashtbl.Make (ZPowKey)

(* [zpow_memo tbl z e]: [z^e] for [e >= 0], through [tbl] *)
let zpow_memo (tbl : Z.t ZPowTbl.t) (z : Z.t) (e : int) : Z.t =
  if e = 0 then Z.one
  else if e = 1 then z
  else
    match ZPowTbl.find_opt tbl (z, e) with
    | Some p -> p
    | None ->
        let p = Z.pow z e in
        ZPowTbl.replace tbl (z, e) p;
        p

(* [sums_scaled zpow r pos neg]: integers [(sp, sn)] and a positive
   integer [k] (not returned) with [sp = k * sum pos] and [sn = k * sum
   neg], where a side is a list of terms [(w, e)] standing for [w * r^e]
   ([r] positive rationals, [e] integer exponent vectors).  So the sign of
   [sum pos - sum neg] is that of [sp - sn], and their ratio that of the
   sums, exactly.  No rational is formed: with [r_i = n_i / d_i] in lowest
   terms, [P_i] and [N_i] the largest positive and negative exponents of
   coordinate [i] over both sides, and [B] the product of the weights'
   denominators, [k = B * prod_i d_i^P_i n_i^N_i] makes each term the
   integer [w B * prod_i n_i^(p + N_i - q) d_i^(q + P_i - p)] for its
   [p = max e_i 0], [q = max (-e_i) 0].  Products and powers only: a
   rational product normalises by a gcd, which on numbers of millions of
   bits costs far more than the products themselves. *)
let sums_scaled (zpow : Z.t -> int -> Z.t) (r : Q.t array) (pos : (Q.t * int array) list)
    (neg : (Q.t * int array) list) : Z.t * Z.t =
  let n = Array.length r in
  let all = pos @ neg in
  let pmax = Array.init n ~f:(fun i -> List.fold all ~init:0 ~f:(fun acc (_, e) -> Int.max acc e.(i))) in
  let nmax = Array.init n ~f:(fun i -> List.fold all ~init:0 ~f:(fun acc (_, e) -> Int.max acc (-e.(i)))) in
  let bw = List.fold all ~init:Z.one ~f:(fun acc (w, _) -> Z.lcm acc (Q.den w)) in
  let term (w, e) =
    let acc = ref (Z.mul (Q.num w) (Z.divexact bw (Q.den w))) in
    for i = 0 to n - 1 do
      let p = Int.max e.(i) 0 and q = Int.max (-e.(i)) 0 in
      let a = p + nmax.(i) - q and b = q + pmax.(i) - p in
      if a > 0 then acc := Z.mul !acc (zpow (Q.num r.(i)) a);
      if b > 0 then acc := Z.mul !acc (zpow (Q.den r.(i)) b)
    done;
    !acc
  in
  let total side = List.fold side ~init:Z.zero ~f:(fun acc t -> Z.add acc (term t)) in
  (total pos, total neg)

(* [exp_q y]: a positive rational near [e^y], for any float [y].  For a
   small [y] it is [1 + expm1 y], whose logarithm is [y] to the float's
   relative precision: the float [exp y] is [1 + y] rounded to 2^-52, so a
   log-base parameter of size 10^-11 (a base raised to an exponent in the
   thousands) would be off by about 10^-5 of itself, and the error grows
   by the exponent when the base is raised to it. *)
let exp_q (y : float) : Q.t =
  if not (Float.is_finite y) then raise (Decline "numerical trouble (a non-finite exponent)");
  if Float.(abs y < 0.5) then Q.add Q.one (Q.of_float (Float.expm1 y)) else
  let e = Float.to_int (Float.round_down (y /. Float.log 2.)) in
  let mant = Q.of_float (Float.exp (y -. (Float.of_int e *. Float.log 2.))) in
  if e >= 0 then Q.mul_2exp mant e else Q.div_2exp mant (-e)

(* [float_of_q_approx q]: [q] in decimal scientific notation, for traces
   and messages.  Total: zero prints as ["0"] and a negative [q] with its
   sign, since a candidate's value can be zero or negative (a complement
   [1 - theta] at a state where [theta >= 1]); taking the logarithm of such a
   [q] gave NaN, whose conversion to an integer raised, and the exception
   ended the whole attempt from inside a message, skipping its later
   rounds. *)
let rec float_of_q_approx (q : Q.t) : string =
  if Q.sign q = 0 then "0" else if Q.sign q < 0 then "-" ^ float_of_q_approx (Q.neg q) else
  let l = log_q q /. Float.log 10. in
  let e = Float.to_int (Float.round_down l) in
  sprintf "%.6fe%d" (Float.( ** ) 10. (l -. Float.of_int e)) e

(* ---------------------------------------------------------------------- *)
(* Polynomial-exponential templates                                        *)
(* ---------------------------------------------------------------------- *)

(* A template [t^v * h(v)] for one cut equation: fixed positive rational
   bases [t] (one per coordinate) times a polynomial [h] of bounded total
   degree with rational coefficients, found by a linear program and checked
   exactly.

   Why it can beat a single exponential: when every application in an
   obligation is a translation [X(v + d_j)] of the same template, dividing
   the obligation [t^v h(v) >= c0 + sum_j w_j t^(v + d_j) h(v + d_j)] by
   [t^v > 0] leaves [D(v) >= c0 * t^(-v)] with [D(v) = h(v) - sum_j w_j t^d_j
   h(v + d_j)] a polynomial in [v], linear in [h]'s coefficients.  On a race
   between two counters whose failure probability is a binomial tail, the
   best single exponential is the Chernoff bound, and a degree-4 [h] (the
   harmonic extension, for the exponentially tilted walk, of a nonnegative
   bump) lowers it by a third.

   The obligations, each over the real points of a closed region (the
   integer points the system can reach are among them, so checking the real
   points is stronger than needed):
   - per case of the stage's case split (a region, the applications'
     weights and translations, the constant [c0]): [D(v) >= c0 * M] where
     [M] is the largest value of the monomial [t^(-v)] on the region.  [M]
     is attained at a vertex, since the monomial is convex in [v] and does
     not grow along any ray (checked: [t^(-r) <= 1] for every ray [r]); this
     is sufficient for [D(v) >= c0 t^(-v)], not necessary;
   - per template piece: [h(v) >= 0] on its region (the candidate must lie
     in [0, oo]);
   - the query: [t^s0 h(s0) <= c] (or [<]), exactly.
   A polynomial inequality over a polyhedron is decided by Z3's nonlinear
   real arithmetic ([nlsat], a decision procedure: [unsat] of the negation
   proves it, exactly); [unknown], a timeout or any shape outside the gate
   (more than [max_p1_vars] coordinates or a degree above [max_p1_degree])
   gives no certificate, never a wrong one.

   The search: [h]'s coefficients solve a linear program whose rows are the
   obligations at finitely many sample points, the query among them, with
   the least slack maximised (in floating point, by the log-barrier method
   that seeds the exponential stage; Z3's exact simplex did not finish such
   a program of 15 columns and 450 rows within 30 s), so that the proposal
   is not tight at the samples; it is then made rational and checked
   exactly.  A point where Z3 refutes an obligation is added
   to the samples (with its integer neighbours in the region) and the
   program is solved again, at most [max_p1_rounds] times. *)

type p1_case = { p1_region : aff list; p1_terms : (Q.t * Q.t array) list; p1_c0 : Q.t }
(* the obligation [t^v h(v) >= c0 + sum (w, d) in terms of w t^(v+d) h(v+d)] on [region] *)

let max_p1_vars = 3
let max_p1_degree = 6
let max_p1_rounds = 30
let p1_timeout_ms = 30000

(* exponent vectors of total degree <= d over [n] coordinates *)
let rec monomials n d : int array list =
  if n = 0 then [ [||] ]
  else
    List.concat_map (List.range 0 (d + 1)) ~f:(fun e ->
        List.map (monomials (n - 1) (d - e)) ~f:(fun rest -> Array.append [| e |] rest))

let mono_eval (alpha : int array) (p : Q.t array) : Q.t =
  Array.foldi alpha ~init:Q.one ~f:(fun i acc e -> if e = 0 then acc else Q.mul acc (qpow p.(i) e))

let to_int_exn_p1 (q : Q.t) : int =
  if not (Z.equal (Q.den q) Z.one) then decline "polynomial template: a non-integral exponent";
  if not (Z.fits_int (Q.num q)) then decline "polynomial template: an exponent out of range";
  Z.to_int (Q.num q)

(* [t^v] for an integer vector [v] *)
let qmono (t : Q.t array) (v : Q.t array) : Q.t =
  Array.foldi v ~init:Q.one ~f:(fun i acc e -> Q.mul acc (qpow t.(i) (to_int_exn_p1 e)))

(* [qsimplest ~rel q]: a rational with a small denominator within relative
   distance [rel] of [q > 0] (continued fractions); any positive rational is
   a valid base, the check below being exact for whichever is chosen *)
let qsimplest ~(rel : Q.t) (q : Q.t) : Q.t =
  let tol = Q.mul rel q in
  let rec go x (h1, k1) (h2, k2) depth =
    let a = Z.fdiv (Q.num x) (Q.den x) in
    let h = Z.add (Z.mul a h1) h2 and k = Z.add (Z.mul a k1) k2 in
    let c = Q.make h k in
    let frac = Q.sub x (Q.of_bigint a) in
    if Q.leq (Q.abs (Q.sub c q)) tol || Q.equal frac Q.zero || depth > 60 then c
    else go (Q.inv frac) (h, k) (h1, k1) (depth + 1)
  in
  go q (Z.one, Z.zero) (Z.zero, Z.one) 0

let in_region (region : aff list) (p : Q.t array) = List.for_all region ~f:(fun a -> Q.leq (aff_eval a p) Q.zero)

(* sample points of a region: its vertices, points along its rays, the
   integer points of a box around the vertices and [s0] (at most about 300,
   evenly strided), and the integer points near each vertex and [s0] *)
let p1_samples ?(cap = 300.) ?(grid_only = false) n (region : aff list) (g : gens) (s0 : Q.t array) : Q.t array list =
  let anchors = s0 :: g.vertices in
  let lo = Array.init n ~f:(fun i -> List.fold anchors ~init:s0.(i) ~f:(fun acc v -> Q.min acc v.(i))) in
  let hi = Array.init n ~f:(fun i -> List.fold anchors ~init:s0.(i) ~f:(fun acc v -> Q.max acc v.(i))) in
  let span = Array.foldi lo ~init:(Q.of_int 8) ~f:(fun i acc l -> Q.max acc (Q.sub hi.(i) l)) in
  let zfloor q = Z.fdiv (Q.num q) (Q.den q) in
  let lo = Array.map lo ~f:(fun l -> zfloor (Q.sub l span)) and hi = Array.map hi ~f:(fun h -> zfloor (Q.add h span)) in
  let widths = Array.mapi lo ~f:(fun i l -> Z.to_float (Z.sub hi.(i) l) +. 1.) in
  let cells = Array.fold widths ~init:1. ~f:( *. ) in
  let stride = Int.max 1 (Float.iround_up_exn (Float.( ** ) (cells /. cap) (1. /. Float.of_int n))) in
  let grid =
    let rec go i acc =
      if i = n then [ Array.of_list (List.rev acc) ]
      else
        let rec steps z out = if Z.gt z hi.(i) then List.rev out else steps (Z.add z (Z.of_int stride)) (Q.of_bigint z :: out) in
        List.concat_map (steps lo.(i) []) ~f:(fun x -> go (i + 1) (x :: acc))
    in
    go 0 []
  in
  let near (c : Q.t array) =
    let rec go i acc =
      if i = n then [ Array.of_list (List.rev acc) ]
      else
        List.concat_map (List.range (-3) 4) ~f:(fun dz ->
            go (i + 1) (Q.add (Q.of_bigint (zfloor c.(i))) (Q.of_int dz) :: acc))
    in
    go 0 []
  in
  let along =
    List.concat_map g.vertices ~f:(fun v ->
        List.concat_map g.rays ~f:(fun r ->
            List.map (List.range 0 11) ~f:(fun k ->
                Array.mapi v ~f:(fun i x -> Q.add x (Q.mul (Q.of_int (1 lsl k)) r.(i))))))
  in
  (if grid_only then grid else g.vertices @ along @ grid @ List.concat_map anchors ~f:near)
  |> List.filter ~f:(in_region region)
  |> List.dedup_and_sort ~compare:(fun a b -> Poly.compare (Array.map a ~f:Q.to_string) (Array.map b ~f:Q.to_string))

(* [p1_prove ~log ~degree n t cases pos s0 c strict]: a certificate
   [t^v h(v)] for the cases and positivity regions [pos], or [Error why].
   Requires [t > 0] componentwise and every translation, vertex of a case
   with [c0 > 0], and [s0] integral (the monomials are then rational). *)
let p1_prove_in ?(on_cert : Q.t array -> Q.t array -> int array array -> Q.t array -> unit = fun _ _ _ _ -> ())
    ~(log : string Lazy.t -> unit) ~(degree : int) ~(harmonic : bool) (n : int) (t : Q.t array)
    (cases : p1_case list) (pos : aff list list) (s0 : Q.t array) (c : Q.t) (strict : bool) : (string, string) Result.t =
  try
    if n > max_p1_vars then decline "polynomial template: more than %d coordinates" max_p1_vars;
    if degree > max_p1_degree then decline "polynomial template: degree above %d" max_p1_degree;
    let alphas = Array.of_list (monomials n degree) in
    let na = Array.length alphas in
    (* [h] is written over [u = (v - s0) / sc] and divided by the query's
       limit [c / t^s0], so the query is [h(s0) <= 1] and every number of the
       linear program is of moderate size; a right-hand side is rounded up
       to a short binary fraction (a larger right-hand side only strengthens
       the obligation) *)
    let ts0 = qmono t s0 in
    let norm = Q.div ts0 c in
    let sc =
      Array.init n ~f:(fun i ->
          List.fold cases ~init:Q.one ~f:(fun acc cs ->
              match generators n cs.p1_region with
              | None -> acc
              | Some g -> List.fold g.vertices ~init:acc ~f:(fun acc v -> Q.max acc (Q.abs (Q.sub v.(i) s0.(i))))))
      |> Array.map ~f:(fun q -> Q.of_bigint (Z.cdiv (Q.num q) (Q.den q)))
    in
    let uval (p : Q.t array) = Array.mapi p ~f:(fun i x -> Q.div (Q.sub x s0.(i)) sc.(i)) in
    let round_up (q : Q.t) =
      if Q.leq q Q.zero then q
      else
        let k = 40 - (Z.numbits (Q.num q) - Z.numbits (Q.den q)) in
        let scaled = if k >= 0 then Q.mul_2exp q k else Q.div_2exp q (-k) in
        let z = Q.of_bigint (Z.cdiv (Q.num scaled) (Q.den scaled)) in
        if k >= 0 then Q.div_2exp z k else Q.mul_2exp z (-k)
    in
    (* the bound on [c0 * t^(-v)] per case, normalised *)
    let cases =
      List.filter_map cases ~f:(fun cs ->
          match generators n cs.p1_region with
          | None -> None
          | Some g ->
              let m =
                if Q.equal cs.p1_c0 Q.zero then Q.zero
                else (
                  List.iter g.rays ~f:(fun r ->
                      if Q.gt (qmono t (qneg_vec (primitive r))) Q.one then
                        decline "polynomial template: the exact term grows along a ray");
                  let ms = List.map g.vertices ~f:(fun v -> qmono t (qneg_vec v)) in
                  round_up (Q.mul norm (Q.mul cs.p1_c0 (List.fold ms ~init:Q.zero ~f:Q.max))))
              in
              let ts = List.map cs.p1_terms ~f:(fun (w, d) -> (Q.mul w (qmono t d), d)) in
              Some (cs, g, ts, m))
    in
    let pos = List.filter_map pos ~f:(fun r -> Option.map (generators n r) ~f:(fun g -> (r, g))) in
    (* the linear forms over [h]'s coefficients *)
    let row_h p =
      let u = uval p in
      Array.map alphas ~f:(fun a -> mono_eval a u)
    in
    let row_d ts p =
      let r = row_h p in
      List.iter ts ~f:(fun (wt, d) ->
          let q = Array.mapi p ~f:(fun i x -> Q.add x d.(i)) in
          let uq = uval q in
          Array.iteri alphas ~f:(fun j a -> r.(j) <- Q.sub r.(j) (Q.mul wt (mono_eval a uq))))
      ;
      r
    in
    (* [d_rows ts]: the coefficients of [D(u) = h(u) - sum wt h(u + d/sc)]
       on the monomials [alphas], one row per monomial, as linear forms
       of [h]'s coefficients (exact; [(u + e)^a] expanded binomially) *)
    let mono_idx = Hashtbl.Poly.create () in
    Array.iteri alphas ~f:(fun j a -> Hashtbl.set mono_idx ~key:(Array.to_list a) ~data:j);
    let d_rows ts =
      let cols =
        Array.map alphas ~f:(fun a ->
            let col = qzeros na in
            let add b q =
              let k = Hashtbl.find_exn mono_idx (Array.to_list b) in
              col.(k) <- Q.add col.(k) q
            in
            add a Q.one;
            List.iter ts ~f:(fun (wt, d) ->
                let e = Array.mapi d ~f:(fun i di -> Q.div di sc.(i)) in
                (* every [b <= a] componentwise, with [prod_i C(a_i, b_i) e_i^(a_i - b_i)] *)
                let rec go i b q =
                  if i = n then add (Array.of_list (List.rev b)) (Q.neg (Q.mul wt q))
                  else
                    List.iter (List.range 0 (a.(i) + 1)) ~f:(fun bi ->
                        go (i + 1) (bi :: b)
                          (Q.mul q (Q.mul (Q.of_int (binom a.(i) bi)) (if a.(i) = bi then Q.one else qpow e.(i) (a.(i) - bi)))))
                in
                go 0 [] Q.one);
            col)
      in
      List.init na ~f:(fun k -> Array.init na ~f:(fun j -> cols.(j).(k)))
    in
    (* the harmonic variant: on every case with no exact term and some
       application ([m = 0]), [h] is restricted to the exact null space of
       [d_rows], so [D] is the zero polynomial there and the obligation [D >=
       0] holds identically (no real-arithmetic query); the other cases and
       [h >= 0] are checked as below.  [hb]: a basis of that space, each
       vector scaled to largest entry 1, or [None] (the general variant) *)
    let is_hcase (_, _, ts, m) = harmonic && Q.equal m Q.zero && not (List.is_empty ts) in
    let case_drows = List.map cases ~f:(fun ((_, _, ts, _) as cs) -> if is_hcase cs then Some (d_rows ts) else None) in
    let hb =
      if not harmonic then None
      else
        match nullspace (List.concat (List.filter_opt case_drows)) na with
        | [] -> decline "polynomial template: no polynomial of degree %d makes the template harmonic for these bases" degree
        | bs ->
            Some
              (Array.of_list
                 (List.map bs ~f:(fun b ->
                      let mx = Array.fold b ~init:Q.zero ~f:(fun acc x -> Q.max acc (Q.abs x)) in
                      Array.map b ~f:(fun x -> Q.div x mx))))
    in
    let nb = match hb with None -> na | Some b -> Array.length b in
    (* a row over [h]'s coefficients as a row over the free parameters *)
    let red r = match hb with None -> r | Some b -> Array.map b ~f:(fun bv -> qdot r bv) in
    let coef_of mu =
      match hb with
      | None -> mu
      | Some b -> Array.init na ~f:(fun j -> Array.foldi b ~init:Q.zero ~f:(fun k acc bv -> Q.add acc (Q.mul mu.(k) bv.(j))))
    in
    (match hb with
    | Some b -> log (lazy (sprintf "[exp-templates] polynomial template (harmonic): %d of %d coefficients free" (Array.length b) na))
    | None -> ());
    let case_pts = Array.of_list (List.map cases ~f:(fun (cs, g, _, _) -> ref (p1_samples n cs.p1_region g s0))) in
    let pos_pts = Array.of_list (List.map pos ~f:(fun (r, g) -> ref (p1_samples n r g s0))) in
    (* a denser grid of each region's points (about 2000), on which a
       proposal is evaluated exactly before any real-arithmetic query: a
       point there where an obligation fails refutes the proposal as well
       as a point Z3 would return, at the cost of a polynomial evaluation,
       and several such points are added at once.  Only a proposal that
       meets every obligation on these points goes to Z3.  Built on first
       use: a search that ends at its first proposal never pays for it. *)
    let case_dense =
      Array.of_list
        (List.map cases ~f:(fun (cs, g, ts, _) ->
             lazy (List.map (p1_samples ~cap:2000. ~grid_only:true n cs.p1_region g s0) ~f:(fun p -> (row_d ts p, p)))))
    in
    let pos_dense =
      Array.of_list
        (List.map pos ~f:(fun (r, g) -> lazy (List.map (p1_samples ~cap:2000. ~grid_only:true n r g s0) ~f:(fun p -> (row_h p, p)))))
    in
    (* the points of [pts] (each with its row) where [row . coef < bound],
       at most 16, the smallest [row . coef - bound] first *)
    let violations pts coef bound =
      List.filter_map (Lazy.force pts) ~f:(fun (row, p) ->
          let d = Q.sub (qdot row coef) bound in
          if Q.lt d Q.zero then Some (d, p) else None)
      |> List.sort ~compare:(fun (a, _) (b, _) -> Q.compare a b)
      |> (fun l -> List.take l 16)
      |> List.map ~f:snd
    in
    let ctx = Z3.mk_context [ ("model", "true") ] in
    let num q = Z3.Arithmetic.Real.mk_numeral_s ctx (Q.to_string q) in
    let rat_of e =
      if Z3.Arithmetic.is_rat_numeral e then Some (Z3.Arithmetic.Real.get_ratio e)
      else if Z3.Arithmetic.is_algebraic_number e then
        Some (Z3.Arithmetic.Real.get_ratio (Z3.Arithmetic.Real.AlgebraicNumber.to_lower e 20))
      else None
    in
    (* [propose ()]: coefficients with every sampled row met with a
       positive slack [s] (relative to the row's bound term, or absolute
       where that is 0, [h] being normalised so that the query is [h(s0) <=
       1]) and [h(s0) <= 1 - s], [s] maximised up to 1/8 by the log-barrier
       method in floating point (each row a one-term log-sum-exp constraint,
       which is linear), or [None] when the largest slack found is not
       positive.  Only a proposal: the coefficients are made rational and
       every obligation is then decided exactly. *)
    let propose () =
      let rows =
        List.concat_mapi cases ~f:(fun k ((_, _, ts, m) as cs) ->
            if is_hcase cs then []
            else
              let scale = if Q.gt m Q.zero then m else Q.one in
              List.map !(case_pts.(k)) ~f:(fun p -> (red (row_d ts p), m, scale)))
        @ List.concat_mapi pos ~f:(fun k _ -> List.map !(pos_pts.(k)) ~f:(fun p -> (red (row_h p), Q.zero, Q.one)))
      in
      let na = nb in
      let nv = na + 1 in
      let unit_row i v = Array.init nv ~f:(fun j -> if j = i then v else 0.) in
      let box = 1e4 in
      let cons =
        List.map rows ~f:(fun (r, rhs, scale) ->
            (* [rhs + s * scale - r . c <= 0] *)
            { gs = [| Array.append (Array.map r ~f:(fun q -> -.Q.to_float q)) [| Q.to_float scale |] |]; hs = [| Q.to_float rhs |] })
        @ [
            { gs = [| Array.append (Array.map (red (row_h s0)) ~f:Q.to_float) [| 1. |] |]; hs = [| -1. |] };
            { gs = [| unit_row na 1. |]; hs = [| -0.125 |] };
          ]
        @ List.concat_map (List.range 0 na) ~f:(fun j ->
              [ { gs = [| unit_row j 1. |]; hs = [| -.box |] }; { gs = [| unit_row j (-1.) |]; hs = [| -.box |] } ])
      in
      let s_start =
        -1.
        -. List.fold rows ~init:1. ~f:(fun acc (_, rhs, scale) -> Float.max acc (Q.to_float rhs /. Q.to_float scale))
      in
      let x0 = Array.append (Array.create ~len:na 0.) [| s_start |] in
      let x = barrier ~obj:(unit_row na (-1.)) ~cons ~stop:(fun x -> Float.(x.(na) > 0.12)) x0 in
      log (lazy (sprintf "[exp-templates] polynomial template: slack %g over %d rows" x.(na) (List.length rows)));
      if Float.(x.(na) <= 1e-9) then None
      else
        (* coefficients rounded to multiples of 2^-24 of the largest: the
           real-arithmetic checks below slow down sharply with long
           numerators (a float's 53 bits made one race obligation
           undecided within 30 s), and the slack absorbs the rounding *)
        let big = Array.fold (Array.sub x ~pos:0 ~len:na) ~init:0. ~f:(fun acc v -> Float.max acc (Float.abs v)) in
        let e = if Float.(big > 0.) then Float.to_int (Float.round_up (Float.log2 big)) - 24 else 0 in
        let quantum = if e >= 0 then Q.mul_2exp Q.one e else Q.div_2exp Q.one (-e) in
        Some
          (coef_of
             (Array.init na ~f:(fun j ->
                  let q = Q.div (Q.of_float x.(j)) quantum in
                  Q.mul quantum (Q.of_bigint (Z.fdiv (Z.add (Z.mul (Q.num q) (Z.of_int 2)) (Q.den q)) (Z.mul (Q.den q) (Z.of_int 2)))))))
    in
    let xvars = Array.init n ~f:(fun i -> Z3.Arithmetic.Real.mk_const_s ctx (sprintf "v%d" i)) in
    let hexpr coef (args : Z3.Expr.expr array) =
      let args =
        Array.mapi args ~f:(fun i a ->
            Z3.Arithmetic.mk_mul ctx [ Z3.Arithmetic.mk_sub ctx [ a; num s0.(i) ]; num (Q.inv sc.(i)) ])
      in
      Z3.Arithmetic.mk_add ctx
        (num Q.zero
        :: List.filter_mapi (Array.to_list alphas) ~f:(fun j a ->
               if Q.equal coef.(j) Q.zero then None
               else
                 Some
                   (Z3.Arithmetic.mk_mul ctx
                      (num coef.(j)
                      :: List.concat_mapi (Array.to_list a) ~f:(fun i e -> List.init e ~f:(fun _ -> args.(i)))))))
    in
    let region_expr region =
      List.map region ~f:(fun a ->
          Z3.Arithmetic.mk_le ctx
            (Z3.Arithmetic.mk_add ctx
               (num a.k :: Array.to_list (Array.mapi a.co ~f:(fun i x -> Z3.Arithmetic.mk_mul ctx [ num x; xvars.(i) ]))))
            (num Q.zero))
    in
    (* [refute region bad]: [None] when no real point of [region] satisfies
       [bad] (Z3 answered unsat), [Some p] with such a point (rational, or
       a rational below an algebraic one) *)
    let p1_start = Core_unix.gettimeofday () in
    let elapsed () = Core_unix.gettimeofday () -. p1_start in
    let refute ?(what = "") region bad =
      Common.PhaseTime.with_phase "exact" @@ fun () ->
      let t_call = Core_unix.gettimeofday () in
      let solver =
        Z3.Solver.mk_solver_t ctx
          (Z3.Tactic.par_or ctx [ Z3.Tactic.mk_tactic ctx "smt"; Z3.Tactic.mk_tactic ctx "qfnra" ])
      in
      let params = Z3.Params.mk_params ctx in
      Z3.Params.add_int params (Z3.Symbol.mk_string ctx "timeout") p1_timeout_ms;
      Z3.Solver.set_parameters solver params;
      Z3.Solver.add solver (bad :: region_expr region);
      let res = Z3.Solver.check solver [] in
      log
        (lazy
          (sprintf "[exp-templates] polynomial template: obligation %s: %s in %.2f s (at %.2f s)" what
             (match res with Z3.Solver.UNSATISFIABLE -> "holds" | Z3.Solver.SATISFIABLE -> "refuted" | Z3.Solver.UNKNOWN -> "undecided")
             (Core_unix.gettimeofday () -. t_call) (elapsed ())));
      match res with
      | Z3.Solver.UNSATISFIABLE -> None
      | Z3.Solver.UNKNOWN ->
          log (lazy (sprintf "[exp-templates] polynomial template: the undecided obligation:\n%s" (Z3.Solver.to_string solver)));
          decline "polynomial template: Z3 did not decide the obligation %s (%s)" what (Z3.Solver.get_reason_unknown solver)
      | Z3.Solver.SATISFIABLE -> (
          match Z3.Solver.get_model solver with
          | None -> decline "polynomial template: Z3 gave no model"
          | Some md ->
              Some
                (Array.map xvars ~f:(fun x ->
                     match Option.bind (Z3.Model.eval md x true) ~f:rat_of with Some q -> q | None -> Q.zero)))
    in
    (* a refuting point and its integer neighbours in the region *)
    let add_points pts region p =
      let rounded =
        let rec go i acc =
          if i = n then [ Array.of_list (List.rev acc) ]
          else
            let fl = Q.of_bigint (Z.fdiv (Q.num p.(i)) (Q.den p.(i))) in
            go (i + 1) (fl :: acc) @ go (i + 1) (Q.add fl Q.one :: acc)
        in
        go 0 []
      in
      pts := List.filter (p :: rounded) ~f:(in_region region) @ !pts
    in
    let rec round i =
      if i > max_p1_rounds then decline "polynomial template: no certificate within %d rounds" max_p1_rounds;
      log
        (lazy
          (sprintf "[exp-templates] polynomial template round %d: %d monomials, %d sample points (at %.2f s)" i na
             (Array.fold case_pts ~init:0 ~f:(fun acc r -> acc + List.length !r)
             + Array.fold pos_pts ~init:0 ~f:(fun acc r -> acc + List.length !r))
             (elapsed ())));
      let coef =
        match propose () with
        | Some cf -> cf
        | None -> decline "polynomial template: degree %d meets the sampled obligations with no positive slack" degree
      in
      let args_of d = Array.mapi xvars ~f:(fun i x -> Z3.Arithmetic.mk_add ctx [ x; num d.(i) ]) in
      let failed = ref 0 in
      List.iteri cases ~f:(fun k (cs, _, ts, m) ->
          match List.nth_exn case_drows k with
          | Some rows when List.for_all rows ~f:(fun r -> Q.equal (qdot r coef) Q.zero) ->
              (* [D] is the zero polynomial and the bound term is 0: holds *)
              log (lazy (sprintf "[exp-templates] polynomial template: obligation of case %d holds identically (D = 0)" k))
          | _ -> (
          match violations case_dense.(k) coef m with
          | _ :: _ as ps ->
              log (lazy (sprintf "[exp-templates] polynomial template: obligation of case %d fails at %d grid points" k (List.length ps)));
              incr failed;
              case_pts.(k) := ps @ !(case_pts.(k))
          | [] ->
          let dexp =
            Z3.Arithmetic.mk_sub ctx
              (hexpr coef xvars :: List.map ts ~f:(fun (wt, d) -> Z3.Arithmetic.mk_mul ctx [ num wt; hexpr coef (args_of d) ]))
          in
          let what = sprintf "of case %d (%d terms, bound term %s)" k (List.length ts) (Q.to_string m) in
          match refute ~what cs.p1_region (Z3.Arithmetic.mk_lt ctx dexp (num m)) with
          | None -> ()
          | Some p ->
              incr failed;
              add_points case_pts.(k) cs.p1_region p));
      List.iteri pos ~f:(fun k (r, _) ->
          match violations pos_dense.(k) coef Q.zero with
          | _ :: _ as ps ->
              log (lazy (sprintf "[exp-templates] polynomial template: h >= 0 on piece %d fails at %d grid points" k (List.length ps)));
              incr failed;
              pos_pts.(k) := ps @ !(pos_pts.(k))
          | [] ->
          match refute ~what:(sprintf "h >= 0 on piece %d" k) r (Z3.Arithmetic.mk_lt ctx (hexpr coef xvars) (num Q.zero)) with
          | None -> ()
          | Some p ->
              incr failed;
              add_points pos_pts.(k) r p);
      let bound = Q.mul c (qdot coef (row_h s0)) in
      let query_ok = if strict then Q.lt bound c else Q.leq bound c in
      log
        (lazy
          (sprintf "[exp-templates] polynomial template round %d: bound %s, %d obligations refuted (at %.2f s)" i
             (float_of_q_approx bound) !failed (elapsed ())));
      if !failed = 0 && query_ok then (coef, bound) else round (i + 1)
    in
    let coef, bound = round 1 in
    (* the certificate's data for the record: bases, scales, monomials and
       coefficients of [h] *)
    on_cert t sc alphas coef;
    let str_h =
      String.concat ~sep:" + "
        (List.filter_mapi (Array.to_list alphas) ~f:(fun j a ->
             if Q.equal coef.(j) Q.zero then None
             else
               Some
                 (sprintf "%s%s" (Q.to_string coef.(j))
                    (String.concat (List.concat_mapi (Array.to_list a) ~f:(fun i e -> if e = 0 then [] else [ sprintf "*u%d^%d" i e ]))))))
    in
    Ok
      (sprintf "polynomial-exponential pre-fixpoint (degree %d, exact rational check, real-arithmetic obligations decided by Z3), bound %s: (c / t^s0) * t^v * h(u), u = (v - s0) / (%s), c = %s, s0 = (%s), t = (%s), h = %s"
         degree (float_of_q_approx bound)
         (String.concat ~sep:", " (Array.to_list (Array.map sc ~f:Q.to_string)))
         (Q.to_string c)
         (String.concat ~sep:", " (Array.to_list (Array.map s0 ~f:Q.to_string)))
         (String.concat ~sep:", " (Array.to_list (Array.map t ~f:Q.to_string)))
         str_h)
  with
  | Decline why -> Error why
  | Z3.Error msg -> Error ("polynomial template: Z3: " ^ msg)

(* [harmonic_bases n t cases]: [t] moved onto the harmonic equation of the
   cases with no exact term, or [None].  Those cases must share one list of
   applications [(w_j, d_j)] (weights and translations), and some coordinate
   [i] must have the same step [e = +-1] in every [d_j]; then [sum_j w_j
   t^d_j = 1] is linear in [t_i^e] and is solved for it exactly, the other
   bases kept.  On that equation [t^v] itself is harmonic ([D = 0] for the
   constant [h]), which is what lets a non-constant [h] be harmonic too.
   The result is kept only when it is positive and within a relative
   1/1000 of [t_i]: the exponential stage's optimum lies on (or numerically
   next to) that equation when its interior obligation is the binding one. *)
let harmonic_bases (n : int) (t : Q.t array) (cases : p1_case list) : Q.t array option =
  let key ts =
    List.sort ts ~compare:(fun (w1, d1) (w2, d2) ->
        let c = Q.compare w1 w2 in
        if c <> 0 then c else List.compare Q.compare (Array.to_list d1) (Array.to_list d2))
  in
  match
    List.filter_map cases ~f:(fun cs ->
        if Q.equal cs.p1_c0 Q.zero && not (List.is_empty cs.p1_terms) then Some (key cs.p1_terms) else None)
  with
  | [] -> None
  | ts :: rest ->
      let same a b =
        List.length a = List.length b
        && List.for_all2_exn a b ~f:(fun (w1, d1) (w2, d2) -> Q.equal w1 w2 && Array.for_all2_exn d1 d2 ~f:Q.equal)
      in
      if not (List.for_all rest ~f:(same ts)) then None
      else
        let integral q = Z.equal (Q.den q) Z.one && Z.fits_int (Q.num q) in
        if not (List.for_all ts ~f:(fun (_, d) -> Array.for_all d ~f:integral)) then None
        else
          let cands =
            List.filter_map (List.range 0 n) ~f:(fun i ->
                match ts with
                | [] -> None
                | (_, d0) :: _ ->
                    let e = d0.(i) in
                    if not ((Q.equal e Q.one || Q.equal e Q.minus_one) && List.for_all ts ~f:(fun (_, d) -> Q.equal d.(i) e))
                    then None
                    else
                      let sum =
                        List.fold ts ~init:Q.zero ~f:(fun acc (w, d) ->
                            Q.add acc
                              (Q.mul w
                                 (Array.foldi d ~init:Q.one ~f:(fun k p dk ->
                                      if k = i then p else Q.mul p (qpow t.(k) (Z.to_int (Q.num dk)))))))
                      in
                      if Q.leq sum Q.zero then None
                      else
                        let ti = if Q.equal e Q.one then Q.inv sum else sum in
                        let rel = Q.abs (Q.sub (Q.div ti t.(i)) Q.one) in
                        if Q.gt rel (Q.of_ints 1 1000) then None else Some (rel, i, ti))
          in
          match List.min_elt cands ~compare:(fun (r1, _, _) (r2, _, _) -> Q.compare r1 r2) with
          | None -> None
          | Some (_, i, ti) -> Some (Array.mapi t ~f:(fun k x -> if k = i then ti else x))

(* [p1_prove ~log ~degree n t cases pos s0 c strict]: the harmonic variant
   first (bases from [harmonic_bases], [D = 0] on the cases with no exact
   term), then the general one on [t]; the first certificate found. *)
let p1_prove ?on_cert ~(log : string Lazy.t -> unit) ~(degree : int) (n : int) (t : Q.t array) (cases : p1_case list)
    (pos : aff list list) (s0 : Q.t array) (c : Q.t) (strict : bool) : (string, string) Result.t =
  let general () = p1_prove_in ?on_cert ~log ~degree ~harmonic:false n t cases pos s0 c strict in
  match harmonic_bases n t cases with
  | None -> general ()
  | Some th -> (
      log
        (lazy
          (sprintf "[exp-templates] polynomial template (harmonic): bases (%s)"
             (String.concat ~sep:", " (Array.to_list (Array.map th ~f:Q.to_string)))));
      match p1_prove_in ?on_cert ~log ~degree ~harmonic:true n th cases pos s0 c strict with
      | Ok desc -> Ok (String.substr_replace_first desc ~pattern:"(degree" ~with_:"(harmonic: D = 0 identically where no exact term enters; degree")
      | Error why ->
          log (lazy (sprintf "[exp-templates] polynomial template (harmonic): %s" why));
          general ())

(* ---------------------------------------------------------------------- *)
(* Polynomial-exponential lower bounds with one shared base               *)
(* ---------------------------------------------------------------------- *)

(* The direct lower form with [eta'] polynomial times exponential: on
   template [k] (a cut equation's class of template pieces, one integer
   coordinate), [eta'_k(x) = q_k(x) t^x] with [q_k] a polynomial of degree at
   most [d] and ONE rational base [t] shared by every template, [u = 1] on
   the template pieces with the exact constants elsewhere, and the affine
   ranking supermartingale [r] of the direct lower form (premises (b) and
   (c) of the lower-bound rule do not involve [eta']).  The rule is Kura,
   Unno and Tsukada, "Supermartingales for Unique Fixed Points" (PLDI 2026,
   Theorem 4.1); what remains is [eta' <= F(eta')] and [eta' <= u]:
   - [eta'] needs no sign condition: where [eta' <= F(eta')] and [eta' <=
     u] hold, they hold for [max(eta', 0)] too ([F] is monotone and [F(0) >=
     0]), so [eta' <= max(eta', 0) <= mu F];
   - [eta'_self(x) <= c0 + sum w eta'_k'(x + d)] on a case (every successor
     a translation [x + d], integral [d]; [c0] the leaf's constant and the
     successors in exact classes) is checked exactly at each integer state
     when the case holds few of them (the exact term kept: a successor in
     an exact class, such as the boundary [x - 1 = 0], lands there only on
     such a case); on any other case [c0 >= 0] is dropped (sound: it is on
     the obligation's side) and, divided by [t^x > 0], the obligation reads
     [R(x) = sum w t^d q_k'(x + d) - q_self(x) >= 0], which is required to be
     the zero polynomial (the harmonic variant: linear equalities on the
     coefficients, true at every real [x]); only when that fails on every
     base, [R(x) >= 0] at every real point of the case's interval from its
     least integer on (rows at sample points; a point where Z3's nonlinear
     real arithmetic finds [R < 0], and its integer neighbours, become rows
     of the next round) -- needed where a level of a split meets a template
     the start never reaches (set to 0, it leaves [R = w t^d q(x + d)] on
     the case that enters the level below);
   - [eta' <= 1] on a template piece whose integer states are [x >= lo]:
     [eta'(lo) <= 1] and [q(x) - t q(x + 1) >= 0] at every real point of the
     piece ([eta'] does not increase), the latter decided by Z3's nonlinear
     real arithmetic (unsat of its negation; a refuting point and its integer
     neighbours become rows of the next round); on a piece with few states,
     at each of them;
   - the query [eta'_k(s0) >= c] (or [>]) at every template piece holding
     [s0].
   For a fixed [t] all of this is linear in the coefficients; the rows are
   solved by Z3's exact linear real arithmetic, and every row is then
   re-evaluated in rational arithmetic before the certificate is returned.
   When [t] is a simple root of a loop's harmonic equation [sum w t^d = 1],
   the operator [q -> q - sum w t^d q(. + d)] lowers the degree by exactly
   one, which is what lets a polynomial factor of the value (a repeated
   characteristic root: a restart, a phase of an Erlang clock) be matched;
   the bases tried are the rational roots in [(0, 1)] of each template's
   self-loop harmonic equation, then [extra] (e.g. a seed's bases). *)

type p1l_case = { l_self : int; l_region : aff list; l_terms : (Q.t * Q.t * int) list; l_c0 : Q.t }
(* the obligation [eta'_self(x) <= c0 + sum (w, d, k) w eta'_k(x + d)] on [region] *)

let max_p1l_points = 64

(* the integer interval of a one-dimensional region: [None] when empty,
   [Some (lo, hi)] with [None] for an infinite end *)
let int_interval (region : aff list) : (Z.t option * Z.t option) option =
  let lo = ref None and hi = ref None and empty = ref false in
  List.iter region ~f:(fun a ->
      let co = a.co.(0) in
      if Q.equal co Q.zero then (if Q.gt a.k Q.zero then empty := true)
      else
        let b = Q.div (Q.neg a.k) co in
        if Q.gt co Q.zero then
          let z = Z.fdiv (Q.num b) (Q.den b) in
          hi := Some (match !hi with None -> z | Some h -> Z.min h z)
        else
          let z = Z.cdiv (Q.num b) (Q.den b) in
          lo := Some (match !lo with None -> z | Some l -> Z.max l z));
  match (!lo, !hi) with
  | _ when !empty -> None
  | Some l, Some h when Z.gt l h -> None
  | l, h -> Some (l, h)

(* the integer points of a small interval, or [None] *)
let small_points (iv : Z.t option * Z.t option) : Q.t list option =
  match iv with
  | Some l, Some h when Z.leq (Z.sub h l) (Z.of_int max_p1l_points) ->
      Some (List.init (Z.to_int (Z.sub h l) + 1) ~f:(fun i -> Q.of_bigint (Z.add l (Z.of_int i))))
  | _ -> None

(* rational roots in (0, 1) of [sum w t^d = 1] (integral [d]) *)
let harmonic_roots (terms : (Q.t * Q.t) list) : Q.t list =
  try
    let ds = List.map terms ~f:(fun (_, d) -> to_int_exn_p1 d) in
    let m = List.fold ds ~init:0 ~f:(fun acc d -> Int.max acc (-d)) in
    let top = List.fold ds ~init:m ~f:(fun acc d -> Int.max acc (d + m)) in
    (* coefficients of [sum w t^(d + m) - t^m], lowest degree first *)
    let cs = Array.create ~len:(top + 1) Q.zero in
    List.iter2_exn terms ds ~f:(fun (w, _) d -> cs.(d + m) <- Q.add cs.(d + m) w);
    cs.(m) <- Q.sub cs.(m) Q.one;
    let l = Array.fold cs ~init:Z.one ~f:(fun acc q -> Z.lcm acc (Q.den q)) in
    let zs = Array.map cs ~f:(fun q -> Z.div (Z.mul (Q.num q) l) (Q.den q)) in
    (* strip the zero roots, then the rational root theorem *)
    let lo = match Array.findi zs ~f:(fun _ z -> not (Z.equal z Z.zero)) with Some (i, _) -> i | None -> 0 in
    let hi = Array.foldi zs ~init:0 ~f:(fun i acc z -> if Z.equal z Z.zero then acc else i) in
    if hi <= lo then []
    else
      let a0 = Z.abs zs.(lo) and an = Z.abs zs.(hi) in
      if Z.numbits a0 > 30 || Z.numbits an > 30 then []
      else
        let divisors z =
          let z = Z.to_int z in
          List.filter (List.range 1 (z + 1)) ~f:(fun k -> z % k = 0)
        in
        let eval q = Array.foldi zs ~init:Q.zero ~f:(fun i acc z -> Q.add acc (Q.mul (Q.of_bigint z) (qpow q i))) in
        if Z.gt a0 (Z.of_int 1_000_000) || Z.gt an (Z.of_int 1_000_000) then []
        else
          List.concat_map (divisors a0) ~f:(fun p -> List.map (divisors an) ~f:(fun q -> Q.of_ints p q))
          |> List.filter ~f:(fun q -> Q.gt q Q.zero && Q.lt q Q.one && Q.equal (eval q) Q.zero)
          |> List.dedup_and_sort ~compare:Q.compare
  with Decline _ -> []

(* [p1l_prove ~log ~degree ntm cases pos at_s0 s0 c strict extra]: the
   coefficients [coef.(k)] of [q_k] (monomials [x^0 .. x^degree]) and the
   base [t], or [Error why] *)
let p1l_prove ~(log : string Lazy.t -> unit) ~(degree : int) (ntm : int) (cases : p1l_case list)
    (pos : (int * aff list) list) (at_s0 : int list) (s0 : Q.t) (c : Q.t) (strict : bool) (extra : Q.t list) :
    (Q.t * Q.t array array, string) Result.t =
  try
    if degree > max_p1_degree then decline "polynomial lower template: degree above %d" max_p1_degree;
    if List.is_empty at_s0 then decline "polynomial lower template: the query's state is in no template piece";
    let nc = degree + 1 in
    let cases = List.map cases ~f:(fun cs -> (cs, int_interval cs.l_region)) in
    let cases = List.filter_map cases ~f:(fun (cs, iv) -> Option.map iv ~f:(fun iv -> (cs, iv))) in
    List.iter cases ~f:(fun (cs, iv) ->
        if Option.is_none (small_points iv) && Q.lt cs.l_c0 Q.zero then
          decline "polynomial lower template: a negative constant on an unbounded case");
    let pos = List.filter_map pos ~f:(fun (k, r) -> Option.map (int_interval r) ~f:(fun iv -> (k, iv))) in
    List.iter pos ~f:(fun (_, iv) ->
        if Option.is_none (small_points iv) && Option.is_none (fst iv) then
          decline "polynomial lower template: a template piece unbounded below");
    let bases =
      List.concat_map cases ~f:(fun (cs, _) ->
          harmonic_roots (List.filter_map cs.l_terms ~f:(fun (w, d, k) -> if k = cs.l_self then Some (w, d) else None)))
      @ extra
      |> List.filter ~f:(fun q -> Q.gt q Q.zero)
      |> List.fold ~init:[] ~f:(fun acc q -> if List.mem acc q ~equal:Q.equal then acc else acc @ [ q ])
      |> fun l -> List.take l 6
    in
    if List.is_empty bases then decline "polynomial lower template: no rational base";
    (* [q_k(x)] at a rational [x] as a row over every coefficient *)
    let qrow k (x : Q.t) (scale : Q.t) (row : Q.t array) =
      for j = 0 to degree do
        row.((k * nc) + j) <- Q.add row.((k * nc) + j) (Q.mul scale (qpow x j))
      done
    in
    let nv = ntm * nc in
    let eval row (coef : Q.t array) = qdot row coef in
    (* [slack]: on a case with infinitely many states the divided residual
       [R] is only required to be non-negative at every real point of the
       case (rows at sample points, and a point where Z3 finds [R < 0] and
       its integer neighbours fed back), instead of the zero polynomial;
       tried only after the identities fail on every base *)
    let try_base ~slack (t : Q.t) =
      let tp (x : Q.t) = qpow t (to_int_exn_p1 x) in
      (* rows [row . coef + k >= 0] (or [= 0] when [eq]), and the strict query rows *)
      let ge = ref [] and eqs = ref [] and gt = ref [] in
      (* with [slack]: per unbounded case, its residual's coefficient rows
         (lowest power first), the residual as a row at a point, and the
         case's integer interval *)
      let slack_cases = ref [] in
      let res_pts = ref [] in
      List.iter cases ~f:(fun (cs, iv) ->
          match small_points iv with
          | Some pts ->
              List.iter pts ~f:(fun x ->
                  (* c0 + sum w t^(x+d) q_k(x+d) - t^x q_self(x) >= 0 *)
                  let row = qzeros nv in
                  List.iter cs.l_terms ~f:(fun (w, d, k) -> let y = Q.add x d in qrow k y (Q.mul w (tp y)) row);
                  qrow cs.l_self x (Q.neg (tp x)) row;
                  ge := (row, cs.l_c0) :: !ge)
          | None ->
              (* R(x) = sum w t^d q_k(x + d) - q_self(x) = 0: per power m,
                 sum w t^d sum_j coef_kj C(j, m) d^(j - m) - coef_self,m *)
              let rows =
                List.init (degree + 1) ~f:(fun m ->
                    let row = qzeros nv in
                    List.iter cs.l_terms ~f:(fun (w, d, k) ->
                        let wt = Q.mul w (tp d) in
                        for j = m to degree do
                          row.((k * nc) + j) <-
                            Q.add row.((k * nc) + j) (Q.mul wt (Q.mul (Q.of_int (binom j m)) (qpow d (j - m))))
                        done);
                    row.((cs.l_self * nc) + m) <- Q.sub row.((cs.l_self * nc) + m) Q.one;
                    row)
              in
              if not slack then eqs := List.rev_append rows !eqs
              else (
                (* R(x) >= 0 needs a least state: a residual of positive
                   degree is unbounded on a line *)
                let lo =
                  match fst iv with
                  | Some l -> Q.of_bigint l
                  | None -> decline "polynomial lower template: a case unbounded below (residual with slack)"
                in
                let hi = Option.map (snd iv) ~f:Q.of_bigint in
                let res_row (x : Q.t) =
                  let row = qzeros nv in
                  List.iter cs.l_terms ~f:(fun (w, d, k) -> qrow k (Q.add x d) (Q.mul w (tp d)) row);
                  qrow cs.l_self x Q.minus_one row;
                  row
                in
                let ix = List.length !slack_cases in
                slack_cases := !slack_cases @ [ (Array.of_list rows, lo, hi, res_row) ];
                List.iter (List.range 0 12) ~f:(fun j ->
                    let x = Q.add lo (Q.of_int j) in
                    if match hi with None -> true | Some h -> Q.leq x h then res_pts := (ix, x) :: !res_pts)));
      (* eta' <= 1 *)
      let decr = ref [] in
      List.iter pos ~f:(fun (k, iv) ->
          match small_points iv with
          | Some pts ->
              List.iter pts ~f:(fun x ->
                  let row = qzeros nv in
                  qrow k x (Q.neg (tp x)) row;
                  ge := (row, Q.one) :: !ge)
          | None ->
              let lo = Q.of_bigint (Option.value_exn (fst iv)) in
              let row = qzeros nv in
              qrow k lo (Q.neg (tp lo)) row;
              ge := (row, Q.one) :: !ge;
              decr := (k, lo, Option.map (snd iv) ~f:Q.of_bigint) :: !decr);
      (* q_k(x) - t q_k(x + 1) >= 0 at x: a row *)
      let decr_row k x =
        let row = qzeros nv in
        qrow k x Q.one row;
        qrow k (Q.add x Q.one) (Q.neg t) row;
        row
      in
      let decr_pts = ref [] in
      List.iter !decr ~f:(fun (k, lo, hi) ->
          List.iter (List.range 0 12) ~f:(fun i ->
              let x = Q.add lo (Q.of_int i) in
              if match hi with None -> true | Some h -> Q.lt x h then decr_pts := (k, x) :: !decr_pts));
      (* the query *)
      List.iter at_s0 ~f:(fun k ->
          let row = qzeros nv in
          qrow k s0 (tp s0) row;
          if strict then gt := (row, Q.neg c) :: !gt else ge := (row, Q.neg c) :: !ge);
      let ctx = Z3.mk_context [ ("model", "true") ] in
      let num q = Z3.Arithmetic.Real.mk_numeral_s ctx (Q.to_string q) in
      let vars = Array.init nv ~f:(fun i -> Z3.Arithmetic.Real.mk_const_s ctx (sprintf "c%d" i)) in
      let lin (row, k) =
        Z3.Arithmetic.mk_add ctx
          (num k
          :: List.filter_mapi (Array.to_list row) ~f:(fun i q ->
                 if Q.equal q Q.zero then None else Some (Z3.Arithmetic.mk_mul ctx [ num q; vars.(i) ])))
      in
      let rat_of e =
        if Z3.Arithmetic.is_rat_numeral e then Some (Z3.Arithmetic.Real.get_ratio e)
        else if Z3.Arithmetic.is_algebraic_number e then
          Some (Z3.Arithmetic.Real.get_ratio (Z3.Arithmetic.Real.AlgebraicNumber.to_lower e 20))
        else None
      in
      (* [Some x] with [p(x) < 0] at a real [x] of [[lo, hi]] ([p]'s
         coefficients lowest power first), [None] when [p >= 0] on the whole
         interval: decided exactly (Sturm sequences, rational arithmetic),
         never declined.  The coefficients reach about 10,000 bits (the rows
         [t^x] at states near 1000), where a nonlinear SMT query on the same
         question takes seconds and may stop undecided *)
      let neg_point (p : Q.t array) lo hi =
        Common.PhaseTime.with_phase "exact" @@ fun () -> PolyQEnt.RootIsolation.negative_point p lo hi
      in
      (* [q_k(x) - t q_k(x + 1) < 0] at some real [x] of [[lo, hi - 1]]; the
         polynomial's coefficient of [x^m] is
         [coef_k,m - t sum_(j >= m) C(j, m) coef_k,j] *)
      let refute_decr coef k lo hi =
        let c j = coef.((k * nc) + j) in
        let d =
          Array.init nc ~f:(fun m ->
              let s = ref Q.zero in
              for j = m to degree do
                s := Q.add !s (Q.mul (Q.of_int (binom j m)) (c j))
              done;
              Q.sub (c m) (Q.mul t !s))
        in
        neg_point d lo (Option.map hi ~f:(fun h -> Q.sub h Q.one))
      in
      let rec round i =
        if i > max_p1_rounds then decline "polynomial lower template: no certificate within %d rounds" max_p1_rounds;
        let t_round = Core_unix.gettimeofday () in
        let solver = Z3.Solver.mk_solver_s ctx "QF_LRA" in
        let zero = num Q.zero in
        Z3.Solver.add solver
          (List.map !eqs ~f:(fun row -> Z3.Boolean.mk_eq ctx (lin (row, Q.zero)) zero)
          @ List.map !ge ~f:(fun rk -> Z3.Arithmetic.mk_ge ctx (lin rk) zero)
          @ List.map !gt ~f:(fun rk -> Z3.Arithmetic.mk_gt ctx (lin rk) zero)
          @ List.map !decr_pts ~f:(fun (k, x) -> Z3.Arithmetic.mk_ge ctx (lin (decr_row k x, Q.zero)) zero)
          @ List.map !res_pts ~f:(fun (ix, x) ->
                let _, _, _, res_row = List.nth_exn !slack_cases ix in
                Z3.Arithmetic.mk_ge ctx (lin (res_row x, Q.zero)) zero));
        let t_lra = Core_unix.gettimeofday () in
        let lra_result = Z3.Solver.check solver [] in
        let t_lra = Core_unix.gettimeofday () -. t_lra in
        log (lazy (sprintf "[exp-templates] polynomial lower template, base %s, round %d: coefficient query (QF_LRA) %.3f s, built in %.3f s"
                     (Q.to_string t) i t_lra (Core_unix.gettimeofday () -. t_round -. t_lra)));
        match lra_result with
        | Z3.Solver.UNSATISFIABLE -> decline "polynomial lower template: no coefficients for the base %s" (Q.to_string t)
        | Z3.Solver.UNKNOWN -> decline "polynomial lower template: Z3 did not decide the coefficients (%s)" (Z3.Solver.get_reason_unknown solver)
        | Z3.Solver.SATISFIABLE ->
            let md = match Z3.Solver.get_model solver with Some m -> m | None -> decline "polynomial lower template: no model" in
            let coef =
              Array.map vars ~f:(fun v ->
                  match Option.bind (Z3.Model.eval md v true) ~f:rat_of with Some q -> q | None -> Q.zero)
            in
            (* every row again, in rational arithmetic *)
            if
              not
                (List.for_all !eqs ~f:(fun row -> Q.equal (eval row coef) Q.zero)
                && List.for_all !ge ~f:(fun (row, k) -> Q.geq (Q.add (eval row coef) k) Q.zero)
                && List.for_all !gt ~f:(fun (row, k) -> Q.gt (Q.add (eval row coef) k) Q.zero))
            then decline "polynomial lower template: the coefficients fail their rational re-check";
            let qbits q = max (Z.numbits (Q.num q)) (Z.numbits (Q.den q)) in
            let coef_bits = Array.fold coef ~init:0 ~f:(fun acc q -> max acc (qbits q)) in
            let t_decr = Core_unix.gettimeofday () in
            let failed = ref 0 in
            List.iter !decr ~f:(fun (k, lo, hi) ->
                match refute_decr coef k lo hi with
                | None -> ()
                | Some p ->
                    incr failed;
                    let fl = Q.of_bigint (Z.fdiv (Q.num p) (Q.den p)) in
                    List.iter [ fl; Q.add fl Q.one ] ~f:(fun x ->
                        if Q.geq x lo && match hi with None -> true | Some h -> Q.lt x h then
                          decr_pts := (k, x) :: !decr_pts));
            (* with [slack]: each unbounded case's residual non-negative at
               every real point of its interval *)
            let t_decr = Core_unix.gettimeofday () -. t_decr in
            let t_res = Core_unix.gettimeofday () in
            let res_bits = ref 0 and res_deg = ref (-1) in
            let res_failed = ref 0 in
            List.iteri !slack_cases ~f:(fun ix (rows, lo, hi, _) ->
                let cs = Array.to_list (Array.map rows ~f:(fun row -> eval row coef)) in
                List.iteri cs ~f:(fun j q ->
                    res_bits := max !res_bits (qbits q);
                    if not (Q.equal q Q.zero) then res_deg := max !res_deg j);
                if List.exists cs ~f:(fun q -> not (Q.equal q Q.zero)) then
                  match neg_point (Array.of_list cs) lo hi with
                  | None -> ()
                  | Some p ->
                      incr res_failed;
                      let fl = Q.of_bigint (Z.fdiv (Q.num p) (Q.den p)) in
                      List.iter [ fl; Q.add fl Q.one ] ~f:(fun x ->
                          if Q.geq x lo && match hi with None -> true | Some h -> Q.leq x h then
                            res_pts := (ix, x) :: !res_pts));
            let t_res = Core_unix.gettimeofday () -. t_res in
            log
              (lazy
                (sprintf "[exp-templates] polynomial lower template, base %s, round %d: monotonicity refutations %.3f s (%d cases), residual refutations %.3f s (%d cases, residual degree %d, largest residual coefficient %d bits), largest coefficient %d bits"
                   (Q.to_string t) i t_decr (List.length !decr) t_res (List.length !slack_cases) !res_deg !res_bits coef_bits));
            log
              (lazy
                (sprintf "[exp-templates] polynomial lower template, base %s%s, round %d: %d rows, %d identities, %d monotonicity refutations%s"
                   (Q.to_string t) (if slack then " (residuals with slack)" else "") i
                   (List.length !ge + List.length !gt + List.length !res_pts) (List.length !eqs) !failed
                   (if slack then sprintf ", %d residual refutations" !res_failed else "")));
            if !failed + !res_failed = 0 then (t, Array.init ntm ~f:(fun k -> Array.sub coef ~pos:(k * nc) ~len:nc)) else round (i + 1)
      in
      round 1
    in
    let rec go ~slack errs = function
      | [] -> Error (String.concat ~sep:"; " (List.rev errs))
      | t :: rest -> (
          log
            (lazy
              (sprintf "[exp-templates] polynomial lower template: base %s%s" (Q.to_string t)
                 (if slack then " (residuals with slack)" else "")));
          try Ok (try_base ~slack t) with
          | Decline why -> go ~slack (why :: errs) rest
          | Z3.Error msg -> go ~slack (("polynomial lower template: Z3: " ^ msg) :: errs) rest)
    in
    (* the identities first, so that a certificate they give is the one
       returned; a residual with slack only when they fail on every base *)
    match go ~slack:false [] bases with
    | Ok r -> Ok r
    | Error why1 -> (
        match go ~slack:true [] bases with
        | Ok r -> Ok r
        | Error why2 -> Error (why1 ^ "; with slack: " ^ why2))
  with Decline why -> Error why

(* ---------------------------------------------------------------------- *)
(* Polynomial-exponential upper bounds with one shared base               *)
(* ---------------------------------------------------------------------- *)

(* The upper dual of [p1l_prove]: on template [k] (a cut equation's class of
   template pieces, one integer coordinate), [theta_k(x) = q_k(x) t^x] with
   [q_k] a polynomial of degree at most [d] and ONE rational base [t] shared
   by every template, a pre-fixpoint, so its value at the query's state
   bounds the least solution from above (Park induction):
   - [theta_self(x) >= c0 + sum w theta_k'(x + d)] on a case (every
     successor a translation [x + d], integral [d]; [c0] the leaf's constant
     and the successors in exact classes) is checked exactly at each integer
     state when the case holds few of them (the exact term kept); on any
     other case, divided by [t^x > 0], it reads [R(x) = q_self(x) - sum w t^d
     q_k'(x + d) >= c0 t^(-x)], and [R] is required to be the zero
     polynomial (linear equalities on the coefficients), which needs [c0 <=
     0] there (a positive constant on an unbounded case is declined);
   - [theta >= 0], i.e. [q_k(x) >= 0] at every real point of each template
     piece from its least integer on (rows at sample points; a point where
     [q_k < 0], found exactly by root isolation, and its integer neighbours
     become rows of the next round); on a piece with few states, at each of
     them;
   - the query [theta_k(s0) <= c] (or [<]) at every template piece holding
     [s0].
   For a fixed [t] all of this is linear in the coefficients; the rows are
   solved by Z3's exact linear real arithmetic and every row is re-evaluated
   in rational arithmetic before the certificate is returned.  The bases
   tried are the rational roots in [(0, 1)] of each case's self-loop
   harmonic equation [sum w t^d = 1].  Why these and the identities: at a
   threshold equal to the value [mu(s0)], a pre-fixpoint equal to the value
   at [s0] equals it at every state reachable from [s0], so on a case with
   infinitely many reachable states [R] has infinitely many roots and is
   zero; on a case whose applications all stay in its own template that
   forces [t] onto the case's harmonic equation, and a rational [t] is then
   among its rational roots.  So when every template piece carries
   infinitely many states reachable from [s0], restricting to identities
   and to these bases loses no certificate of this family.  The value of a
   walk restarted after a kill, [(1 + x/4) (2/3)^x] and [(1 + 5x/16 +
   x^2/32) (2/3)^x], is such a certificate with two and three templates;
   no sum of exponentials per piece is (its generating function has only
   simple poles). *)
let p1u_prove ~(log : string Lazy.t -> unit) ~(degree : int) (ntm : int) (cases : p1l_case list)
    (pos : (int * aff list) list) (at_s0 : int list) (s0 : Q.t) (c : Q.t) (strict : bool) :
    (Q.t * Q.t array array, string) Result.t =
  try
    if degree > max_p1_degree then decline "polynomial upper template: degree above %d" max_p1_degree;
    if List.is_empty at_s0 then decline "polynomial upper template: the query's state is in no template piece";
    let nc = degree + 1 in
    let cases = List.filter_map cases ~f:(fun cs -> Option.map (int_interval cs.l_region) ~f:(fun iv -> (cs, iv))) in
    List.iter cases ~f:(fun (cs, iv) ->
        if Option.is_none (small_points iv) && Q.gt cs.l_c0 Q.zero then
          decline "polynomial upper template: a positive constant on an unbounded case");
    let pos = List.filter_map pos ~f:(fun (k, r) -> Option.map (int_interval r) ~f:(fun iv -> (k, iv))) in
    List.iter pos ~f:(fun (_, iv) ->
        if Option.is_none (small_points iv) && Option.is_none (fst iv) then
          decline "polynomial upper template: a template piece unbounded below");
    let bases =
      List.concat_map cases ~f:(fun (cs, _) ->
          harmonic_roots (List.filter_map cs.l_terms ~f:(fun (w, d, k) -> if k = cs.l_self then Some (w, d) else None)))
      |> List.fold ~init:[] ~f:(fun acc q -> if List.mem acc q ~equal:Q.equal then acc else acc @ [ q ])
      |> fun l -> List.take l 6
    in
    if List.is_empty bases then decline "polynomial upper template: no rational root of a harmonic equation";
    let qrow k (x : Q.t) (scale : Q.t) (row : Q.t array) =
      for j = 0 to degree do
        row.((k * nc) + j) <- Q.add row.((k * nc) + j) (Q.mul scale (qpow x j))
      done
    in
    let nv = ntm * nc in
    let eval row (coef : Q.t array) = qdot row coef in
    let try_base (t : Q.t) =
      let tp (x : Q.t) = qpow t (to_int_exn_p1 x) in
      (* rows [row . coef + k >= 0], [row . coef = 0], [row . coef + k > 0] *)
      let ge = ref [] and eqs = ref [] and gt = ref [] in
      List.iter cases ~f:(fun (cs, iv) ->
          match small_points iv with
          | Some pts ->
              List.iter pts ~f:(fun x ->
                  (* t^x q_self(x) - sum w t^(x+d) q_k(x+d) - c0 >= 0 *)
                  let row = qzeros nv in
                  qrow cs.l_self x (tp x) row;
                  List.iter cs.l_terms ~f:(fun (w, d, k) ->
                      let y = Q.add x d in
                      qrow k y (Q.neg (Q.mul w (tp y))) row);
                  ge := (row, Q.neg cs.l_c0) :: !ge)
          | None ->
              (* R(x) = q_self(x) - sum w t^d q_k(x + d) = 0: per power m,
                 coef_self,m - sum w t^d sum_j coef_kj C(j, m) d^(j - m) *)
              eqs :=
                List.rev_append
                  (List.init (degree + 1) ~f:(fun m ->
                       let row = qzeros nv in
                       List.iter cs.l_terms ~f:(fun (w, d, k) ->
                           let wt = Q.mul w (tp d) in
                           for j = m to degree do
                             row.((k * nc) + j) <-
                               Q.sub row.((k * nc) + j) (Q.mul wt (Q.mul (Q.of_int (binom j m)) (qpow d (j - m))))
                           done);
                       row.((cs.l_self * nc) + m) <- Q.add row.((cs.l_self * nc) + m) Q.one;
                       row))
                  !eqs);
      (* q_k >= 0: at each state of a small piece; otherwise rows at sample
         points and the refutations of later rounds *)
      let nonneg = ref [] and nonneg_pts = ref [] in
      List.iter pos ~f:(fun (k, iv) ->
          match small_points iv with
          | Some pts ->
              List.iter pts ~f:(fun x ->
                  let row = qzeros nv in
                  qrow k x Q.one row;
                  ge := (row, Q.zero) :: !ge)
          | None ->
              let lo = Q.of_bigint (Option.value_exn (fst iv)) in
              let hi = Option.map (snd iv) ~f:Q.of_bigint in
              nonneg := (k, lo, hi) :: !nonneg;
              List.iter (List.range 0 12) ~f:(fun j ->
                  let x = Q.add lo (Q.of_int j) in
                  if match hi with None -> true | Some h -> Q.leq x h then nonneg_pts := (k, x) :: !nonneg_pts));
      let pt_row k x =
        let row = qzeros nv in
        qrow k x Q.one row;
        row
      in
      (* the query: c - t^s0 q_k(s0) >= 0 (> 0 when strict) *)
      List.iter at_s0 ~f:(fun k ->
          let row = qzeros nv in
          qrow k s0 (Q.neg (tp s0)) row;
          if strict then gt := (row, c) :: !gt else ge := (row, c) :: !ge);
      let ctx = Z3.mk_context [ ("model", "true") ] in
      let num q = Z3.Arithmetic.Real.mk_numeral_s ctx (Q.to_string q) in
      let vars = Array.init nv ~f:(fun i -> Z3.Arithmetic.Real.mk_const_s ctx (sprintf "c%d" i)) in
      let lin (row, k) =
        Z3.Arithmetic.mk_add ctx
          (num k
          :: List.filter_mapi (Array.to_list row) ~f:(fun i q ->
                 if Q.equal q Q.zero then None else Some (Z3.Arithmetic.mk_mul ctx [ num q; vars.(i) ])))
      in
      let rat_of e =
        if Z3.Arithmetic.is_rat_numeral e then Some (Z3.Arithmetic.Real.get_ratio e)
        else if Z3.Arithmetic.is_algebraic_number e then
          Some (Z3.Arithmetic.Real.get_ratio (Z3.Arithmetic.Real.AlgebraicNumber.to_lower e 20))
        else None
      in
      let rec round i =
        if i > max_p1_rounds then decline "polynomial upper template: no certificate within %d rounds" max_p1_rounds;
        let t_round = Core_unix.gettimeofday () in
        let solver = Z3.Solver.mk_solver_s ctx "QF_LRA" in
        let zero = num Q.zero in
        Z3.Solver.add solver
          (List.map !eqs ~f:(fun row -> Z3.Boolean.mk_eq ctx (lin (row, Q.zero)) zero)
          @ List.map !ge ~f:(fun rk -> Z3.Arithmetic.mk_ge ctx (lin rk) zero)
          @ List.map !gt ~f:(fun rk -> Z3.Arithmetic.mk_gt ctx (lin rk) zero)
          @ List.map !nonneg_pts ~f:(fun (k, x) -> Z3.Arithmetic.mk_ge ctx (lin (pt_row k x, Q.zero)) zero));
        let t_lra = Core_unix.gettimeofday () in
        let lra_result = Z3.Solver.check solver [] in
        let t_lra = Core_unix.gettimeofday () -. t_lra in
        log
          (lazy
            (sprintf "[exp-templates] polynomial upper template, base %s, round %d: coefficient query (QF_LRA) %.3f s, built in %.3f s"
               (Q.to_string t) i t_lra (Core_unix.gettimeofday () -. t_round -. t_lra)));
        match lra_result with
        | Z3.Solver.UNSATISFIABLE -> decline "polynomial upper template: no coefficients for the base %s" (Q.to_string t)
        | Z3.Solver.UNKNOWN ->
            decline "polynomial upper template: Z3 did not decide the coefficients (%s)" (Z3.Solver.get_reason_unknown solver)
        | Z3.Solver.SATISFIABLE ->
            let md = match Z3.Solver.get_model solver with Some m -> m | None -> decline "polynomial upper template: no model" in
            let coef =
              Array.map vars ~f:(fun v ->
                  match Option.bind (Z3.Model.eval md v true) ~f:rat_of with Some q -> q | None -> Q.zero)
            in
            if
              not
                (List.for_all !eqs ~f:(fun row -> Q.equal (eval row coef) Q.zero)
                && List.for_all !ge ~f:(fun (row, k) -> Q.geq (Q.add (eval row coef) k) Q.zero)
                && List.for_all !gt ~f:(fun (row, k) -> Q.gt (Q.add (eval row coef) k) Q.zero))
            then decline "polynomial upper template: the coefficients fail their rational re-check";
            (* q_k >= 0 at every real point of each unbounded piece, decided
               exactly (Sturm sequences, rational arithmetic) *)
            let failed = ref 0 in
            List.iter !nonneg ~f:(fun (k, lo, hi) ->
                match
                  Common.PhaseTime.with_phase "exact" @@ fun () ->
                  PolyQEnt.RootIsolation.negative_point (Array.sub coef ~pos:(k * nc) ~len:nc) lo hi
                with
                | None -> ()
                | Some p ->
                    incr failed;
                    let fl = Q.of_bigint (Z.fdiv (Q.num p) (Q.den p)) in
                    List.iter [ fl; Q.add fl Q.one ] ~f:(fun x ->
                        if Q.geq x lo && match hi with None -> true | Some h -> Q.leq x h then
                          nonneg_pts := (k, x) :: !nonneg_pts));
            log
              (lazy
                (sprintf "[exp-templates] polynomial upper template, base %s, round %d: %d rows, %d identities, %d non-negativity refutations"
                   (Q.to_string t) i
                   (List.length !ge + List.length !gt + List.length !nonneg_pts)
                   (List.length !eqs) !failed));
            if !failed = 0 then (t, Array.init ntm ~f:(fun k -> Array.sub coef ~pos:(k * nc) ~len:nc)) else round (i + 1)
      in
      round 1
    in
    let rec go errs = function
      | [] -> Error (String.concat ~sep:"; " (List.rev errs))
      | t :: rest -> (
          log (lazy (sprintf "[exp-templates] polynomial upper template: base %s" (Q.to_string t)));
          try Ok (try_base t) with
          | Decline why -> go (why :: errs) rest
          | Z3.Error msg -> go (("polynomial upper template: Z3: " ^ msg) :: errs) rest)
    in
    go [] bases
  with Decline why -> Error why

(* ---------------------------------------------------------------------- *)
(* The stage                                                               *)
(* ---------------------------------------------------------------------- *)

(* The four certificate forms.  [Upper]: a pre-fixpoint [theta]
   (Park induction; the query [theta(s0) <= c]).  [Upper_compl]: a
   pre-fixpoint [1 - theta], [theta <= 1].  [Lower_compl] and
   [Lower_direct]: a post-fixpoint [eta' = 1 - theta] or [eta' = theta]
   with [eta'(s0) > c], which bounds the least solution from below by the
   rule of Kura, Unno and Tsukada ("Supermartingales for Unique Fixed
   Points", PLDI 2026, Theorem 4.1) with [u = 1] on the template pieces and
   the exact constants elsewhere (a pre-fixpoint when every body is
   sub-stochastic and every constant lies in [0, 1]), [eta' <= u], and an
   affine [u]-ranking supermartingale [r] ([r >= sum_l w_l r(succ_l) + 1]
   on the template pieces, [r >= the constant] on the exact ones, [r >= 0]),
   found by a linear program and checked exactly.  No almost-sure
   termination is assumed: [r] witnesses that the fixpoint below [u] is
   unique. *)
type mode = Upper | Upper_compl | Lower_compl | Lower_direct

let mode_name = function
  | Upper -> "pre-fixpoint"
  | Upper_compl -> "pre-fixpoint 1 - theta"
  | Lower_compl -> "post-fixpoint 1 - theta under a ranking supermartingale"
  | Lower_direct -> "post-fixpoint theta under a ranking supermartingale"

let is_lower = function Lower_compl | Lower_direct -> true | Upper | Upper_compl -> false

(* [snap_solve eqs nx fallback]: rationals [r] with [prod_i r_i^(e_i) =
   rhs] for each [(e, rhs)] of [eqs] (integer exponents, positive [rhs]),
   by integer elimination and exact roots, the coordinates the equations
   do not fix (or whose root is irrational) taken from [fallback].  A
   heuristic: the result is only a candidate, checked exactly by the
   caller.  [None] when the numbers grow too large.
   Staged: [snap_solve_prep eqs nx] does the elimination, which reads
   [eqs] only (the size guard included), and returns the
   back-substitution as a function of [fallback]; a caller that meets the
   same equations again (consecutive seed rounds) keeps the stage. *)
let snap_solve_prep (eqs : (int array * Q.t) list) (nx : int) : (Q.t array -> Q.t array) option =
  let too_big q = Z.numbits (Q.num q) > 100000 || Z.numbits (Q.den q) > 100000 in
  try
    let rows = ref (List.filter eqs ~f:(fun (e, _) -> Array.exists e ~f:(fun x -> x <> 0))) in
    let piv = ref [] in
    for col = 0 to nx - 1 do
      let cands = List.filter !rows ~f:(fun (e, _) -> e.(col) <> 0) in
      match List.min_elt cands ~compare:(fun (a, _) (b, _) -> Int.compare (abs a.(col)) (abs b.(col))) with
      | None -> ()
      | Some ((pe, pr) as p) ->
          let a = pe.(col) in
          let elim ((e, r) as row) =
            if phys_equal row p || e.(col) = 0 then row
            else
              let b = e.(col) in
              let e' = Array.mapi e ~f:(fun i x -> (a * x) - (b * pe.(i))) in
              if Array.exists e' ~f:(fun x -> abs x > 1_000_000) then raise Exit;
              let r' = Q.div (qpow r a) (qpow pr b) in
              if too_big r' then raise Exit;
              (e', r')
          in
          rows := List.filter_map !rows ~f:(fun row ->
              if phys_equal row p then None
              else
                let ((e, _) as row') = elim row in
                if Array.for_all e ~f:(fun x -> x = 0) then None else Some row');
          piv := (col, p) :: List.map !piv ~f:(fun (c, row) -> (c, elim row))
    done;
    let piv = !piv in
    Some (fun fallback ->
    let r = Array.copy fallback in
    (* every pivot row now mentions its pivot and free coordinates only *)
    List.iter piv ~f:(fun (col, (e, rhs)) ->
        let rest =
          Array.foldi e ~init:Q.one ~f:(fun i acc x ->
              if i = col || x = 0 then acc else Q.mul acc (qpow r.(i) x))
        in
        let target = Q.div rhs rest in
        let a = e.(col) in
        let target, a = if a < 0 then (Q.inv target, -a) else (target, a) in
        let root z = let x = Z.root z a in if Z.equal (Z.pow x a) z then Some x else None in
        match (root (Q.num target), root (Q.den target)) with
        | Some n, Some d -> r.(col) <- Q.make n d
        | _ -> ());
    r)
  with Exit -> None

let snap_solve (eqs : (int array * Q.t) list) (nx : int) (fallback : Q.t array) : Q.t array option =
  Option.map (snap_solve_prep eqs nx) ~f:(fun back -> back fallback)

(* [coprime_base zs]: pairwise coprime integers above 1 such that every
   [z > 0] of [zs] is a product of their powers (a coprime base, by
   repeated gcd splitting; no factorisation).  Pairwise coprime integers
   above 1 are multiplicatively independent (unique factorisation), so a
   product of their powers names its exponent vector uniquely.  [None]
   when the splitting runs past its fuel. *)
let coprime_base (zs : Z.t list) : Z.t list option =
  let fuel = ref 100_000 in
  let rec insert base z =
    decr fuel;
    if !fuel < 0 then raise Exit;
    if Z.leq z Z.one then base
    else
      match List.find base ~f:(fun b -> not (Z.equal (Z.gcd b z) Z.one)) with
      | None -> z :: base
      | Some b ->
          let g = Z.gcd b z in
          let rest = List.filter base ~f:(fun b' -> not (phys_equal b' b)) in
          List.fold [ g; Z.divexact b g; Z.divexact z g ] ~init:rest ~f:insert
  in
  try Some (List.fold zs ~init:[] ~f:insert) with Exit -> None

(* [exps_over base q]: the exponent vector of [q > 0] over a coprime base,
   or [None] when [q] is not a product of its powers *)
let exps_over (base : Z.t array) (q : Q.t) : Q.t array option =
  let over z =
    let e = Array.create ~len:(Array.length base) 0 in
    let rest =
      Array.foldi base ~init:z ~f:(fun i acc b ->
          let acc', k = Z.remove acc b in
          if k > 0 then (e.(i) <- k; acc') else acc)
    in
    if Z.equal rest Z.one then Some e else None
  in
  match (over (Q.num q), over (Q.den q)) with
  | Some en, Some ed -> Some (Array.map2_exn en ed ~f:(fun a b -> Q.of_int (a - b)))
  | _ -> None

(* [snap_solve_exps eqs nx fallback]: as [snap_solve], for equations
   [(e, rhs, margin)], solved in exponent space: every [rhs] is written as
   an exponent vector over a coprime base of the numerators and
   denominators of all of them, so that [prod_i r_i^(e_i) = rhs] becomes
   the rational linear system [e . X = R] in the unknowns' exponent
   vectors, and no power of a right-hand side is formed while eliminating
   (the elimination of [snap_solve] raises right-hand sides to the pivots'
   exponents, and on a certificate whose exponents are in the thousands
   those powers exceed any fixed size although the solution itself is
   moderate).  The equations are taken in the order of their margins at the
   seed, smallest first, and one that contradicts those already taken
   (two tight constraints on one monomial with different right-hand sides,
   at most one of which can hold) is left out.  A coordinate is set when its
   reduced row mentions no free coordinate, or only free ones with integer
   coefficients over the [fallback] values, and its value is a rational
   ([X] integral, or an exact root); otherwise it keeps its [fallback].
   Also returns, for the trace, the counts of equations taken and left out,
   and the largest numerator or denominator size of the result in bits.
   A heuristic like [snap_solve]: the caller checks the result exactly.
   Staged like [snap_solve]: [snap_exps_order] is the order the equations
   are taken in, [snap_solve_exps_prep] on that list does the base, the
   exponent vectors and the elimination, which read the equations only,
   and returns the back-substitution as a function of [fallback]; that
   function keeps each coordinate's value in [values] by the base, the
   coordinate's reduced row and the [fallback] values of the free
   coordinates the row mentions, so that a coordinate no free one enters (a
   number of hundreds of thousands of bits, formed by a power and an exact
   root) is formed once however many seed rounds meet the same equations,
   in whatever order their margins put them; a caller that passes one
   [values] to several calls shares it among them. *)
let snap_exps_order (eqs : (int array * Q.t * float) list) : (int array * Q.t) list =
  List.filter eqs ~f:(fun (e, _, _) -> Array.exists e ~f:(fun x -> x <> 0))
  |> List.stable_sort ~compare:(fun (_, _, m) (_, _, m') -> Float.compare (Float.abs m) (Float.abs m'))
  |> List.map ~f:(fun (e, r, _) -> (e, r))

let snap_solve_exps_prep ?(values : (string, Q.t option) Hashtbl.t = Hashtbl.create (module String))
    (eqs : (int array * Q.t) list) (nx : int) : (Q.t array -> Q.t array * int * int * int) option =
  let zs = List.concat_map eqs ~f:(fun (_, r) -> [ Q.num r; Q.den r ]) in
  match coprime_base zs with
  | None -> None
  | Some base -> (
      let base = Array.of_list base in
      let na = Array.length base in
      let rows = List.map eqs ~f:(fun (e, r) -> (e, exps_over base r)) in
      if List.exists rows ~f:(fun (_, x) -> Option.is_none x) then None
      else
        let width = nx + na in
        (* the taken rows, fully reduced: each is [(pivot, row)], zero at
           every other taken row's pivot *)
        let taken = ref [] and dropped = ref 0 in
        List.iter rows ~f:(fun (e, x) ->
            let x = Option.value_exn x in
            let row = Array.init width ~f:(fun i -> if i < nx then Q.of_int e.(i) else x.(i - nx)) in
            let row =
              List.fold !taken ~init:row ~f:(fun row (p, pr) ->
                  let f = row.(p) in
                  if Q.equal f Q.zero then row else Array.mapi row ~f:(fun j y -> Q.sub y (Q.mul f pr.(j))))
            in
            match Array.findi row ~f:(fun i y -> i < nx && not (Q.equal y Q.zero)) with
            | None -> if Array.exists row ~f:(fun y -> not (Q.equal y Q.zero)) then incr dropped
            | Some (p, a) ->
                let row = Array.map row ~f:(fun y -> Q.div y a) in
                taken :=
                  (p, row)
                  :: List.map !taken ~f:(fun (p', pr) ->
                         let f = pr.(p) in
                         if Q.equal f Q.zero then (p', pr)
                         else (p', Array.mapi pr ~f:(fun j y -> Q.sub y (Q.mul f row.(j))))));
        let pivots = List.map !taken ~f:fst in
        let taken = List.map !taken ~f:(fun (p, row) ->
            (* [x_p = sum_a row_a log base_a - sum_f row_f log fallback_f] *)
            let frees =
              List.filter (List.range 0 nx) ~f:(fun f ->
                  f <> p && (not (Q.equal row.(f) Q.zero)) && not (List.mem pivots f ~equal:Int.equal))
            in
            (* the coordinate's value is a function of the base, its row
               and the free coordinates' values: the key of [values] *)
            let key =
              String.concat ~sep:" "
                (Array.to_list (Array.map base ~f:Z.to_string)
                @ ("|" :: Int.to_string p :: Array.to_list (Array.map row ~f:Q.to_string)))
            in
            (p, row, frees, key))
        in
        let ntaken = List.length taken and dropped = !dropped in
        Some (fun fallback ->
        let r = Array.copy fallback in
        List.iter taken ~f:(fun (p, row, frees, rkey) ->
            let key = String.concat ~sep:" " (rkey :: "|" :: List.map frees ~f:(fun f -> Q.to_string fallback.(f))) in
            match Hashtbl.find values key with
            | Some v -> Option.iter v ~f:(fun v -> r.(p) <- v)
            | None ->
            let v =
            if List.for_all frees ~f:(fun f -> Z.equal (Q.den row.(f)) Z.one) then
              let d =
                Array.fold (Array.sub row ~pos:nx ~len:na) ~init:Z.one ~f:(fun acc y -> Z.lcm acc (Q.den y))
              in
              (* the size of [r_p^d] in bits, estimated before it is formed:
                 an exponent that only a pathological input produces (the
                 corpus's largest snapped number has 357,639 bits) must not
                 build a number of gigabytes *)
              let est =
                Array.foldi base ~init:0. ~f:(fun a acc b ->
                    acc +. (Float.abs (Q.to_float row.(nx + a)) *. Z.to_float d *. Float.of_int (Z.numbits b)))
                +. List.fold frees ~init:0. ~f:(fun acc f ->
                       acc
                       +. Float.abs (Q.to_float row.(f)) *. Z.to_float d
                          *. Float.of_int (Z.numbits (Q.num fallback.(f)) + Z.numbits (Q.den fallback.(f))))
              in
              if Z.fits_int d && Float.(est < 1e7) then
                let d = Z.to_int d in
                (* [r_p^d] as an exact rational, then its [d]-th root *)
                let pow_d =
                  List.fold frees
                    ~init:
                      (Array.foldi base ~init:Q.one ~f:(fun a acc b ->
                           let y = Q.mul row.(nx + a) (Q.of_int d) in
                           if Q.equal y Q.zero then acc else Q.mul acc (qpow (Q.of_bigint b) (Z.to_int (Q.num y)))))
                    ~f:(fun acc f -> Q.mul acc (qpow fallback.(f) (-d * Z.to_int (Q.num row.(f)))))
                in
                let root z = let x = Z.root z d in if Z.equal (Z.pow x d) z then Some x else None in
                match (root (Q.num pow_d), root (Q.den pow_d)) with
                | Some n, Some dn -> Some (Q.make n dn)
                | _ -> None
              else None
            else None
            in
            Hashtbl.set values ~key ~data:v;
            Option.iter v ~f:(fun v -> r.(p) <- v));
        let bits = Array.fold r ~init:0 ~f:(fun acc q -> max acc (max (Z.numbits (Q.num q)) (Z.numbits (Q.den q)))) in
        (r, ntaken, dropped, bits)))

let snap_solve_exps (eqs : (int array * Q.t * float) list) (nx : int) (fallback : Q.t array) :
    (Q.t array * int * int * int) option =
  Option.map (snap_solve_exps_prep (snap_exps_order eqs) nx) ~f:(fun back -> back fallback)

let to_int_exn (q : Q.t) : int =
  if not (Z.equal (Q.den q) Z.one) then decline "a non-integral exponent";
  if not (Z.fits_int (Q.num q)) then decline "an exponent out of range";
  Z.to_int (Q.num q)

(* [prove ~log ~shapes ~complement ~lower qfl query]: [Ok (`Valid,
   witness)] when an exponential pre-fixpoint certifying the upper-bound
   query was found and checked exactly, [Ok (`Invalid, witness)] when an
   exponential post-fixpoint above the threshold and a ranking
   supermartingale certifying it a lower bound were ([lower]), [Error
   reason] otherwise.  [shapes] are tried in order: [false] one template
   per cut equation, [true] one per class of pieces; with [complement], each
   shape is followed by its complement form, whose candidate is [1 - theta]
   with [theta <= 1] (Park induction on [1 - theta] needs no termination
   argument; its obligations are the reverse inequalities [sum_l w_l
   theta_l(succ_l) >= theta(v) + kappa], decided exactly at single points
   and, elsewhere, where at most one term depends on the state).  The lower
   forms ([mode]) come after every upper one.  Requires: every equation a
   least fixpoint, the query a bound [X s0 <= c] (or [<]) or [X s0 >= c]
   (or [>]) at constant arguments with no parameters, no precondition and
   no existential parameters; on a lower-bound query the verdicts are
   swapped (an upper bound below [c] is an [invalid], a lower bound at
   least [c] a [valid]).  Never raises except for an asynchronous
   exception (a timeout), which is passed through. *)
(* With [poly_degree > 0], when every form has failed and the first plain
   upper-form candidate with one template was a pre-fixpoint whose bound
   missed the threshold, that candidate is tried once more as [t^v * h(v)]
   with [h] a polynomial of at most that degree and the candidate's bases
   rounded to rationals ([p1_prove]); and, after it and before the level
   splits, when every equation has one integer coordinate, the upper template
   [q_k(x) t^x] with one base shared by every template ([p1u_prove]), queued
   from the first plain upper attempt with no candidate needed. *)
let prove ~(log : string Lazy.t -> unit) ~(shapes : bool list) ~(complement : bool) ~(lower : bool)
    ?(poly_degree = 0) ?(poly_lower = false) ?(certificate = false) ?(level_saturation_skip = false)
    (qfl : QFL.Problem.t) (query : QFL.Problem.check) : ([ `Valid | `Invalid ] * string, string) Result.t =
  Common.PhaseTime.with_phase "exp-templates" @@ fun () ->
  try
    (* a lower-bound query [X s0 >= c] is answered by the same certificates
       with the verdicts swapped: an upper bound below [c] refutes it, a
       lower bound at least [c] proves it *)
    let lb = match query.kind with QFL.Problem.UB -> false | QFL.Problem.LB -> true in
    (* the polynomial lower template ([poly_lower]) answers either kind of
       query: a lower bound proves [X s0 >= c] and refutes [X s0 <= c] *)
    let poly_degree_lower = if poly_lower then poly_degree else 0 in
    (* the polynomial upper template with one shared base ([p1u_prove])
       answers either kind of query: an upper bound proves [X s0 <= c] and
       refutes [X s0 >= c].  Why an upper bound refutes: the value is the
       least fixed point of the system's monotone operator [F], and a
       pre-fixed point [F theta <= theta] bounds it from above (Park
       induction), so [X s0 <= theta(s0) < c] contradicts [X s0 >= c] (and
       [theta(s0) <= c] contradicts [X s0 > c]) *)
    let poly_degree_upper = poly_degree in
    let poly_degree = if lb then 0 else poly_degree in
    if QFL.Problem.has_eparams query then decline "a query with existential parameters";
    (* a universal query [forall p. left(p) => X(s(p)) R c] whose parameters
       occur only at arguments [X]'s solution does not read: the solution is
       constant in those arguments ([QFL.Pred.irrelevant_args], computed with
       the domains ignored: the system read on every state, which agrees with
       the declared one on the domains once they are checked closed below),
       so the query is its instance at any point [w] of [left].  [w] is an
       integral vertex of [left]'s polyhedron (one conjunction, integer
       parameters only), which satisfies [left] exactly; a [left] with no such
       vertex is declined.  Below, [left => D_X(s(p))] is checked over
       [left]'s generators, so every instance lies in the domain. *)
    let query, forall_inst =
      if List.is_empty query.params && Option.is_none query.left then (query, None)
      else
        let pvs = List.map query.params ~f:fst in
        let np = List.length pvs in
        if not (List.for_all query.params ~f:(fun (_, s) -> match s with T_int.SInt -> true | _ -> false))
        then decline "a query parameter that is not an integer";
        let qp =
          match List.find qfl.preds ~f:(fun (p : QFL.Pred.t) -> Ident.tvar_equal p.name query.name) with
          | Some p -> p
          | None -> decline "an undefined function %s" (Ident.name_of_tvar query.name)
        in
        let irr =
          match Map.Poly.find (QFL.Pred.irrelevant_args ~read_domains:false qfl.preds) query.name with
          | Some l -> List.map l ~f:fst
          | None -> []
        in
        let mentions_param t = Set.exists (Term.tvs_of t) ~f:(List.mem pvs ~equal:Ident.tvar_equal) in
        if mentions_param query.bound then decline "a query bound that mentions a parameter";
        List.iteri query.args ~f:(fun j t ->
            if mentions_param t then
              match List.nth qp.args j with
              | Some (x, _) when List.mem irr x ~equal:Ident.tvar_equal -> ()
              | _ -> decline "a query parameter at an argument the solution reads");
        let pparams = List.mapi pvs ~f:(fun i x -> (x, i)) in
        let ints = Array.create ~len:np (Some Z.one) in
        let left = match query.left with Some phi -> dnf ~dens:ints pparams np ~pos:true phi | None -> [ [] ] in
        let left =
          match left with [ d ] -> d | [] -> decline "an unsatisfiable query precondition" | _ -> decline "a disjunctive query precondition"
        in
        let g =
          match generators np left with Some g -> g | None -> decline "an unsatisfiable query precondition"
        in
        let w =
          match List.find g.vertices ~f:(Array.for_all ~f:(fun q -> Z.equal (Q.den q) Z.one)) with
          | Some w -> w
          | None -> decline "a query precondition with no integral vertex"
        in
        let saffs = List.map query.args ~f:(aff_of pparams np) in
        let args =
          List.map saffs ~f:(fun a ->
              let q = aff_eval a w in
              if Z.equal (Q.den q) Z.one then T_int.mk_int (Q.num q) else T_real.mk_real q)
        in
        log
          (lazy
            (sprintf "[exp-templates] universal query read at the witness %s"
               (String.concat ~sep:", "
                  (List.map2_exn pvs (Array.to_list w) ~f:(fun x q -> Ident.name_of_tvar x ^ " = " ^ Q.to_string q)))));
        ({ query with params = []; left = None; args }, Some (g, saffs, w))
    in
    let preds = qfl.preds in
    if
      List.exists preds ~f:(fun (p : QFL.Pred.t) ->
          (match p.kind with Predicate.Mu -> false | _ -> true)
          || not (List.is_empty p.annots))
    then decline "a greatest fixpoint or an annotation";
    let find_pred f = List.find preds ~f:(fun (p : QFL.Pred.t) -> Ident.tvar_equal p.name f) in
    let is_pred f = Option.is_some (find_pred f) in
    let pred_exn f =
      match find_pred f with Some p -> p | None -> decline "an undefined function %s" (Ident.name_of_tvar f)
    in
    let params_of (p : QFL.Pred.t) = List.mapi p.args ~f:(fun i (x, _) -> (x, i)) in
    (* the domain of each equation, its [requires] conjuncts read as one
       conjunction of [aff <= 0] on the lattices [dens] (each constraint
       tightened to them, a strict one on a real coordinate taken closed):
       [D_f].  The stage reads the system on the states of [D_f] and the
       lattices only, after checking below that they are a closed set (the
       query's state is one, and every application of a leaf of [f] at a
       state of [D_f] lands in [D_g]); on a closed set the least solution
       restricted to it is the least solution of the system read on it, so
       the obligations are checked there only.  The solution so bounded is
       that of the system with [requires] ignored, which on a closed domain
       is the one [requires] declares.  A disjunctive [requires] is
       declined (a union of polyhedra). *)
    let domain ~(dens : Z.t option array) f =
      let p = pred_exn f in
      let n = List.length p.args in
      List.concat_map p.arg_constrs ~f:(fun phi ->
          match dnf ~dens (params_of p) n ~pos:true phi with
          | [ d ] -> d
          | [] -> [ aff_const n Q.one ]
          | _ -> decline "a disjunctive requires %s" (Formula.str_of phi))
    in
    let raw_leaves = Hashtbl.Poly.create () in
    let den_key dens =
      String.concat ~sep:","
        (Array.to_list (Array.map dens ~f:(function Some d -> Z.to_string d | None -> "R")))
    in
    let leaves_in ~dens f =
      let p = pred_exn f in
      let dens = dens f (List.length p.args) in
      let key = (den_key dens, Ident.name_of_tvar f) in
      match Hashtbl.find raw_leaves key with
      | Some l -> l
      | None ->
          let n = List.length p.args in
          let dom = domain ~dens f in
          let l =
            leaves_of ~dens ~dom ~is_pred (params_of p) n p.body
            |> List.map ~f:(fun (lf : leaf) -> { lf with region = dom @ lf.region })
          in
          Hashtbl.set raw_leaves ~key ~data:l;
          l
    in
    (* the applications of each body, read before the lattices are known *)
    let apps_tbl = Hashtbl.Poly.create () in
    let body_apps f =
      Hashtbl.find_or_add apps_tbl f ~default:(fun () ->
          let p = pred_exn f in
          apps_of ~is_pred (params_of p) (List.length p.args) p.body)
    in
    (* the lattice of each coordinate, a greatest fixpoint: a coordinate
       [i] of a reachable equation is given [Some d] when it takes values in
       [(1/d)Z] only, [None] when it may take any real.  Every coordinate
       starts at [Some 1] (the integers); one fed a value outside its
       lattice (the query's state, or an application's argument [a . v + k]
       with [d' k] not an integer, or a coefficient [a_j] on a coordinate in
       [(1/d_j)Z] with [d' a_j / d_j] not an integer, or any coefficient on a
       real coordinate) moves to the next lattice: from [Z] to [(1/N)Z], [N]
       the least common denominator of every constant and coefficient of the
       query's state and of the applications' arguments, and from there to
       the reals.  Each step only enlarges a lattice, so the iteration ends,
       and at its end every application maps a state of the lattices to a
       state of the lattices and the query's state is one: these states are
       a closed set, and Park induction (and the lower-bound rule) may be
       restricted to them.  A walk on multiples of 1/10 so keeps the gap
       between a guard [x + y + z <= 1000] and the next one [>= 1000.1] empty,
       which the reals would fill with states of value 0. *)
    let integral q = Z.equal (Q.den q) Z.one in
    let reachable =
      let rec reach seen = function
        | [] -> List.rev seen
        | f :: fs when List.mem seen f ~equal:Ident.tvar_equal -> reach seen fs
        | f :: fs ->
            reach (f :: seen)
              (List.map (body_apps f) ~f:(fun ap -> ap.callee) @ fs)
      in
      reach [] [ query.name ]
    in
    let lcd =
      let qs =
        List.filter_map query.args ~f:const_of
        @ List.concat_map reachable ~f:(fun f ->
              List.concat_map (body_apps f) ~f:(fun ap ->
                  List.concat_map (Array.to_list ap.aargs) ~f:(fun a -> a.k :: Array.to_list a.co)))
      in
      List.fold qs ~init:Z.one ~f:(fun acc q -> Z.lcm acc (Q.den q))
    in
    let next = function
      | Some d when Z.equal d Z.one && not (Z.equal lcd Z.one) -> Some lcd
      | _ -> None
    in
    let in_lat d q = match d with Some d -> integral (Q.mul (Q.of_bigint d) q) | None -> true in
    let int_tbl = Hashtbl.Poly.create () in
    List.iter reachable ~f:(fun f ->
        Hashtbl.set int_tbl ~key:f ~data:(Array.create ~len:(List.length (pred_exn f).args) (Some Z.one)));
    (match Hashtbl.find int_tbl query.name with
    | Some a ->
        List.iteri query.args ~f:(fun i t ->
            let rec fit () =
              match const_of t with
              | Some q when in_lat a.(i) q -> ()
              | Some _ ->
                  a.(i) <- next a.(i);
                  fit ()
              | None -> a.(i) <- None
            in
            fit ())
    | None -> ());
    let changed = ref true in
    while !changed do
      changed := false;
      List.iter reachable ~f:(fun f ->
          let mine = Hashtbl.find_exn int_tbl f in
          List.iter (body_apps f) ~f:(fun ap ->
              match Hashtbl.find int_tbl ap.callee with
              | None -> ()
              | Some theirs ->
                  Array.iteri ap.aargs ~f:(fun i a ->
                      let ok d' =
                        in_lat d' a.k
                        && Array.for_alli a.co ~f:(fun j x ->
                               Q.equal x Q.zero
                               ||
                               match (mine.(j), d') with
                               | _, None -> true
                               | None, Some _ -> false
                               | Some dj, Some d' ->
                                   integral (Q.div (Q.mul (Q.of_bigint d') x) (Q.of_bigint dj)))
                      in
                      while Option.is_some theirs.(i) && not (ok theirs.(i)) do
                        theirs.(i) <- next theirs.(i);
                        changed := true
                      done)))
    done;
    let dens f n = match Hashtbl.find int_tbl f with Some a -> Array.copy a | None -> Array.create ~len:n None in
    log
      (lazy
        (sprintf "[exp-templates] integer coordinates: %s"
           (String.concat ~sep:"; "
              (List.map reachable ~f:(fun f ->
                   sprintf "%s %s" (Ident.name_of_tvar f)
                     (String.concat ~sep:" "
                        (Array.to_list
                           (Array.map (Hashtbl.find_exn int_tbl f) ~f:(function
                             | Some d when Z.equal d Z.one -> "Z"
                             | Some d -> "Z/" ^ Z.to_string d
                             | None -> "R")))))))));
    let leaves_of_pred = leaves_in ~dens in
    (* the closure of the domains: at every state of a leaf's region (its
       equation's domain included), every application lands in its callee's
       domain, decided exactly over the region's generators (each callee
       constraint at the arguments is [<= 0] at every vertex and does not
       grow along any ray) *)
    let n_of f = List.length (pred_exn f).args in
    let has_domain f = not (List.is_empty (pred_exn f).arg_constrs) in
    if List.exists reachable ~f:has_domain then
      List.iter reachable ~f:(fun f ->
          let n = n_of f in
          List.iter (leaves_of_pred f) ~f:(fun (l : leaf) ->
              let callees = List.filter l.apps ~f:(fun ap -> has_domain ap.callee) in
              if not (List.is_empty callees) then
                match generators n l.region with
                | None -> ()
                | Some g ->
                    List.iter callees ~f:(fun ap ->
                        let dg = domain ~dens:(dens ap.callee (n_of ap.callee)) ap.callee in
                        List.iter dg ~f:(fun c ->
                            let c = aff_compose c ap.aargs n in
                            if
                              not
                                (List.for_all g.vertices ~f:(fun v -> Q.leq (aff_eval c v) Q.zero)
                                && List.for_all g.rays ~f:(fun d -> Q.leq (qdot c.co d) Q.zero))
                            then
                              decline "an application of %s from %s leaves the requires domain"
                                (Ident.name_of_tvar ap.callee) (Ident.name_of_tvar f)))));
    let succs f =
      List.concat_map (leaves_of_pred f) ~f:(fun l -> List.map l.apps ~f:(fun ap -> ap.callee))
      |> List.dedup_and_sort ~compare:Ident.tvar_compare
    in
    let _nodes, cut = choose_cut query.name succs in
    let is_cut f = List.mem cut f ~equal:Ident.tvar_equal in
    let cut_idx f =
      match List.findi cut ~f:(fun _ g -> Ident.tvar_equal f g) with
      | Some (i, _) -> i
      | None -> decline "an application of %s outside the cut" (Ident.name_of_tvar f)
    in
    let cuta = Array.of_list cut in
    let dims = Array.map cuta ~f:(fun f -> List.length (pred_exn f).args) in
    log
      (lazy
        (sprintf "[exp-templates] cut: %s"
           (String.concat ~sep:", " (List.map cut ~f:Ident.name_of_tvar))));
    (* every cut equation's inlined body, as pieces with nonempty regions *)
    let pieces =
      Array.mapi cuta ~f:(fun k f ->
          let n = dims.(k) in
          let check = prune ~dens:(dens f n) ~dom:(domain ~dens:(dens f n) f) n in
          List.concat_map (leaves_of_pred f) ~f:(inline ~n ~check ~is_cut ~leaves_of_pred)
          |> List.filter_map ~f:(fun (l : leaf) ->
                 if Q.lt l.c0 Q.zero then decline "a negative constant in a body";
                 if List.exists l.apps ~f:(fun ap -> Q.leq ap.w Q.zero) then
                   decline "a nonpositive coefficient";
                 Option.map (generators n l.region) ~f:(fun g -> (l, g)))
          |> Array.of_list)
    in
    log
      (lazy
        (sprintf "[exp-templates] pieces: %s"
           (String.concat ~sep:", "
              (Array.to_list
                 (Array.mapi cuta ~f:(fun k f ->
                      sprintf "%s %d" (Ident.name_of_tvar f) (Array.length pieces.(k))))))));
    let has_apps (l : leaf) = not (List.is_empty l.apps) in
    let s0 =
      Array.of_list
        (List.map query.args ~f:(fun t ->
             match const_of t with Some q -> q | None -> decline "a query argument %s" (Term.str_of t)))
    in
    (* the query's state lies in its equation's domain *)
    if
      not
        (List.for_all (domain ~dens:(dens query.name (Array.length s0)) query.name) ~f:(fun c ->
             Q.leq (aff_eval c s0) Q.zero))
    then decline "the query's state lies outside the requires domain";
    (match forall_inst with
    | None -> ()
    | Some (g, saffs, _) ->
        let sa = Array.of_list saffs in
        let np = Array.length (List.hd_exn g.vertices) in
        List.iter (domain ~dens:(dens query.name (Array.length s0)) query.name) ~f:(fun c ->
            let c = aff_compose c sa np in
            if
              not
                (List.for_all g.vertices ~f:(fun v -> Q.leq (aff_eval c v) Q.zero)
                && List.for_all g.rays ~f:(fun d -> Q.leq (qdot c.co d) Q.zero))
            then decline "a state of the universal query lies outside the requires domain"));
    (* the interval closed set: for each cut equation a box [lo_i <= v_i <=
       hi_i] (each bound possibly infinite) such that the query's state lies
       in its equation's box and every application of a piece, at every
       state of the piece's region inside its equation's box, lands in the
       callee's box.  Those states (with the lattices above) are then a
       closed set, the least solution on them depends on them only, and
       Park induction and the lower-bound rule may be restricted to them:
       each piece's region is intersected with its equation's box.  Why: a
       counter reset by one loop and bounded by another (a nested loop's
       [j := 0 ... while j <= 15]) gives regions unbounded in both
       directions on the integers, where opposite ray conditions force the
       counter's base to 1, although its value is an exponential of the
       counter on the states that are reached.  Computed as an interval
       abstract interpretation over the pieces: the image of a region cut
       by a box is bounded by the affine argument's extremes over the
       generators (a ray along which the argument grows makes that side
       infinite); joins, widening after the third round to the next guard
       threshold (below) or to infinity, then
       decreasing rounds from the post-fixpoint reached (each again a
       post-fixpoint, by monotonicity).  The result is re-checked: the box
       is used only when the image of every piece lies in the boxes,
       compared exactly.  It is used only when it bounds a piece with
       applications along one of that piece's rays (otherwise the pieces
       keep their regions and the attempts below are those without it). *)
    (* the boxes when they restrict the pieces, for the certificate record *)
    let boxes_used = ref None in
    let pieces =
      let ncut = Array.length cuta in
      let box_cons k (bx : (Q.t option * Q.t option) array) =
        let n = dims.(k) in
        List.concat
          (List.init n ~f:(fun i ->
               let e s = Array.init n ~f:(fun j -> if j = i then s else Q.zero) in
               (match fst bx.(i) with Some lo -> [ { co = e Q.minus_one; k = lo } ] | None -> [])
               @ match snd bx.(i) with Some hi -> [ { co = e Q.one; k = Q.neg hi } ] | None -> []))
      in
      (* [images x]: the boxes of the query's state and of every successor
         of a state in [x]'s boxes ([None]: no state) *)
      let images (x : (Q.t option * Q.t option) array option array) =
        let out = Array.create ~len:ncut None in
        let join m (img : (Q.t option * Q.t option) array) =
          out.(m) <-
            Some
              (match out.(m) with
              | None -> img
              | Some cur ->
                  Array.map2_exn cur img ~f:(fun (l1, h1) (l2, h2) ->
                      ( (match (l1, l2) with Some a, Some b -> Some (Q.min a b) | _ -> None),
                        match (h1, h2) with Some a, Some b -> Some (Q.max a b) | _ -> None )))
        in
        join (cut_idx query.name) (Array.map s0 ~f:(fun q -> (Some q, Some q)));
        Array.iteri pieces ~f:(fun k ps ->
            match x.(k) with
            | None -> ()
            | Some bx ->
                Array.iter ps ~f:(fun ((l : leaf), _) ->
                    if has_apps l then
                      match generators dims.(k) (l.region @ box_cons k bx) with
                      | None -> ()
                      | Some g ->
                          List.iter l.apps ~f:(fun ap ->
                              let m = cut_idx ap.callee in
                              join m
                                (Array.map ap.aargs ~f:(fun a ->
                                     let vals = List.map g.vertices ~f:(aff_eval a) in
                                     let grows = List.exists g.rays ~f:(fun d -> Q.gt (qdot a.co d) Q.zero) in
                                     let falls = List.exists g.rays ~f:(fun d -> Q.lt (qdot a.co d) Q.zero) in
                                     ( (if falls then None else List.min_elt vals ~compare:Q.compare),
                                       if grows then None else List.max_elt vals ~compare:Q.compare ))))));
        out
      in
      let leq_bound ~lower a b =
        (* [a] within [b] on its side *)
        match (a, b) with
        | _, None -> true
        | None, Some _ -> false
        | Some a, Some b -> if lower then Q.geq a b else Q.leq a b
      in
      let sub (x : (Q.t option * Q.t option) array option array) y =
        Array.for_all2_exn x y ~f:(fun a b ->
            match (a, b) with
            | None, _ -> true
            | Some _, None -> false
            | Some a, Some b ->
                Array.for_all2_exn a b ~f:(fun (l1, h1) (l2, h2) ->
                    leq_bound ~lower:true l1 l2 && leq_bound ~lower:false h1 h2))
      in
      let eq x y = sub x y && sub y x in
      (* widening thresholds: every bound a guard puts on one coordinate,
         every coordinate of the query's state, and each of these moved by
         an argument's constant (a guard [i <= 19] and a step [i + 1] give
         20); a bound that grows past every threshold becomes infinite *)
      let thresholds =
        let guards =
          Array.to_list pieces
          |> List.concat_map ~f:(fun ps ->
                 Array.to_list ps
                 |> List.concat_map ~f:(fun ((l : leaf), _) ->
                        List.filter_map l.region ~f:(fun c ->
                            match List.filter (List.init (Array.length c.co) ~f:Fn.id) ~f:(fun i -> not (Q.equal c.co.(i) Q.zero)) with
                            | [ i ] -> Some (Q.div (Q.neg c.k) c.co.(i))
                            | _ -> None)))
        in
        let shifts =
          Q.zero
          :: (Array.to_list pieces
             |> List.concat_map ~f:(fun ps ->
                    Array.to_list ps
                    |> List.concat_map ~f:(fun ((l : leaf), _) ->
                           List.concat_map l.apps ~f:(fun ap -> List.map (Array.to_list ap.aargs) ~f:(fun a -> a.k)))))
          |> List.dedup_and_sort ~compare:Q.compare
        in
        List.concat_map (guards @ Array.to_list s0) ~f:(fun t -> List.map shifts ~f:(Q.add t))
        |> List.dedup_and_sort ~compare:Q.compare
      in
      let widen_up h = List.find thresholds ~f:(fun t -> Q.geq t h) in
      let widen_down l = List.find (List.rev thresholds) ~f:(fun t -> Q.leq t l) in
      try
        (* ascending rounds with widening *)
        let rec up x round =
          if round > 200 then decline "interval closed set: no post-fixpoint";
          let f = images x in
          if sub f x then x
          else
            let joined =
              Array.map2_exn x f ~f:(fun a b ->
                  match (a, b) with
                  | None, b -> b
                  | a, None -> a
                  | Some a, Some b ->
                      Some
                        (Array.map2_exn a b ~f:(fun (l1, h1) (l2, h2) ->
                             let widen = round >= 3 in
                             ( (if leq_bound ~lower:true l2 l1 then l1
                                else if widen then Option.bind l2 ~f:widen_down
                                else l2),
                               if leq_bound ~lower:false h2 h1 then h1
                               else if widen then Option.bind h2 ~f:widen_up
                               else h2 ))))
            in
            up joined (round + 1)
        in
        let x = up (Array.create ~len:ncut None) 0 in
        (* decreasing rounds: [images x] is again a post-fixpoint *)
        let rec down x round =
          if round >= 10 then x
          else
            let f = images x in
            if eq f x then x else down f (round + 1)
        in
        let x = down x 0 in
        if not (sub (images x) x) then decline "interval closed set: not inductive";
        let bounds_a_ray =
          Array.existsi pieces ~f:(fun k ps ->
              match x.(k) with
              | None -> false
              | Some bx ->
                  Array.exists ps ~f:(fun ((l : leaf), g) ->
                      has_apps l
                      && List.exists g.rays ~f:(fun d ->
                             Array.existsi d ~f:(fun i di ->
                                 (Q.gt di Q.zero && Option.is_some (snd bx.(i)))
                                 || (Q.lt di Q.zero && Option.is_some (fst bx.(i)))))))
        in
        let str_b = function
          | None -> "inf"
          | Some q ->
              if Z.numbits (Q.num q) < 60 && Z.numbits (Q.den q) < 60 then Q.to_string q
              else (if Q.sign q < 0 then "-" else "") ^ float_of_q_approx (Q.abs q)
        in
        log
          (lazy
            (sprintf "[exp-templates] interval closed set%s: %s"
               (if bounds_a_ray then "" else " (not used: it bounds no ray of a piece with applications)")
               (String.concat ~sep:"; "
                  (List.mapi (Array.to_list x) ~f:(fun k b ->
                       sprintf "%s %s" (Ident.name_of_tvar cuta.(k))
                         (match b with
                         | None -> "unreached"
                         | Some bx ->
                             String.concat ~sep:" "
                               (Array.to_list
                                  (Array.map bx ~f:(fun (l, h) ->
                                       sprintf "[%s, %s]"
                                         (match l with Some _ -> str_b l | None -> "-inf")
                                         (str_b h))))))))));
        if not bounds_a_ray then pieces
        else (
          let boxed =
          Array.mapi pieces ~f:(fun k ps ->
              match x.(k) with
              | None -> [||]
              | Some bx ->
                  Array.filter_map ps ~f:(fun ((l : leaf), _) ->
                      let l = { l with region = l.region @ box_cons k bx } in
                      Option.map (generators dims.(k) l.region) ~f:(fun g -> (l, g))))
          in
          boxes_used := Some x;
          boxed)
      with exn when not (Common.Timer.is_async exn) ->
        let why = match exn with Decline why -> why | _ -> Exn.to_string exn in
        log (lazy (sprintf "[exp-templates] interval closed set not used: %s" why));
        pieces
    in
    let c =
      match const_of query.bound with
      | Some c when Q.gt c Q.zero -> c
      | _ -> decline "a query bound that is not a positive constant"
    in
    let k0 = cut_idx query.name in
    (* [below_c q]: an upper bound [q] answers the query ([valid] of [X s0
       <= c], [X s0 < c]; [invalid] of [X s0 >= c], [X s0 > c]) *)
    let below_c q =
      match (lb, query.strict) with
      | false, true | true, false -> Q.lt q c
      | false, false | true, true -> Q.leq q c
    in
    (* the pieces of the query's equation whose closed region holds [s0] *)
    let at_s0 =
      List.filter (Array.to_list (Array.mapi pieces.(k0) ~f:(fun j p -> (j, p)))) ~f:(fun (_, ((l : leaf), _)) ->
          List.for_all l.region ~f:(fun a -> Q.leq (aff_eval a s0) Q.zero))
    in
    (* [above_c q]: a lower bound [q] answers the query ([invalid] of an
       upper-bound query, [valid] of a lower-bound one) *)
    let above_c q =
      match (lb, query.strict) with
      | false, true | true, false -> Q.geq q c
      | false, false | true, true -> Q.gt q c
    in
    let exact_at_s0 = List.filter_map at_s0 ~f:(fun (_, ((l : leaf), _)) -> if has_apps l then None else Some l.c0) in
    (* [attempt ~per_region]: one template per cut equation, or one per
       class of pieces with the same applications ([per_region]); a piece
       without applications is exact (its constant).  The candidate function
       of equation [k] is, at [v], the largest value among the pieces whose
       closed region holds [v] (a template piece by its class's template, an
       exact piece by its constant, possibly 0), so the obligation of a
       template piece is: on its closed region, its template is at least its
       leaf's value, where each application's successor takes the value of a
       piece whose closed region holds the successor.  An application is
       split over the classes of its equation, the successor constrained to
       a polyhedron containing every closed region of the class; since the
       pieces' closed regions cover every state, every state and every
       choice of the largest piece at each successor falls in some checked
       case, with that piece's value. *)
    (* the polynomial attempt, kept for after every other form has
       failed: it is slower, and a later form may answer at once *)
    (* the key of a piece's class under [per_region]: its applications *)
    let region_key (l : leaf) =
      String.concat ~sep:"|"
        (List.sort ~compare:String.compare
           (List.map l.apps ~f:(fun ap ->
                sprintf "%s*%s(%s)" (Q.to_string ap.w) (Ident.name_of_tvar ap.callee)
                  (String.concat ~sep:","
                     (Array.to_list
                        (Array.map ap.aargs ~f:(fun a ->
                             String.concat ~sep:" "
                               (Q.to_string a.k :: Array.to_list (Array.map a.co ~f:Q.to_string)))))))))
    in
    let p1_pending = ref None in
    (* the polynomial lower template, kept like [p1_pending] for after every
       other form, from the first direct lower attempt with [u = 1] *)
    let p1l_pending = ref None in
    (* the polynomial upper template of several templates with one shared
       base, kept like [p1_pending], from the first plain upper attempt *)
    let p1u_pending = ref None in
    (* [expu] (with [Lower_direct] only): the lower-bound rule with an
       exponential [u] instead of [u = 1] (R1): a second template [psi] per
       class, [u] being [psi] on the template pieces and the exact constants
       elsewhere, with [u] a pre-fixpoint ([psi(v) >= c0 + sum_l w_l
       u(succ_l)]), the linear part contracting ([sum_l w_l u(succ_l) <=
       lambda psi(v)] with the leaf's own constant left out, [lambda < 1]
       fixed below) and [eta' = theta <= psi]; then [r = u / (1 - lambda)]
       is a [u]-ranking supermartingale ([P r + u <= lambda r + (1 - lambda)
       r = r]), so no linear program is solved.  Why: a walk that does not
       terminate almost surely (a gambler's ruin with an upward drift) has
       no ranking supermartingale against [u = 1], whose rank would have to
       fall by 1 per step on states that never stop. *)
    let expu_lambda = Q.sub Q.one (Q.of_ints 1 (1 lsl 20)) in
    (* the plain upper form's last seed per template class ([per_region],
       equation, class): its log-bases and log-factor, the direct lower
       form's start *)
    let hints : (bool * int * int, float array * float) Hashtbl.t = Hashtbl.Poly.create () in
    (* the hints of the level-split attempts, per split: their classes are
       numbered differently *)
    let level_hints : (int * int, (bool * int * int, float array * float) Hashtbl.t) Hashtbl.t =
      Hashtbl.Poly.create ()
    in
    (* [saturated]: per coordinate [i], the least number of levels [kk]
       whose split of [i] left no rest piece (every [v_i >= b + kk/d] part
       of a template piece had no real point and was dropped).  Then the
       split with any [kk' > kk] levels is the same split -- its levels
       [j >= kk] and its rest lie inside those empty parts, and [generators]
       drops exactly the empty parts -- so with [level_saturation_skip] its
       attempts are skipped: they would repeat the [kk]-split's, which all
       failed (the attempt reads [kk] only through the split and the record
       of a certificate, the hints are kept per split, and the pending
       polynomial templates are reset after each attempt) *)
    let saturated : (int, int) Hashtbl.t = Hashtbl.Poly.create () in
    let saturation_skips = ref 0 in
    (* [levels = Some (i, kk)]: the level split of coordinate [i].  In every
       cut equation whose coordinate [i] lies on a lattice [(1/d)Z] and is
       bounded below, by [b], on every template piece (the least value of a
       vertex, no ray decreasing it), each template piece is cut into the
       levels [v_i = b + j/d] for [j < kk] and the rest [v_i >= b + kk/d],
       each level its own class (with [per_region]).  The levels partition
       the piece's lattice states and keep its body, so the system and its
       least solution are unchanged, and every obligation is the same kind of
       obligation on a smaller region.  Why: next to an exit the solution
       leaves the exponential of the interior -- a walk of steps [-2] and
       [+1] killed below 0 has the value [alpha + beta phi^x + gamma
       (-1/phi)^x], whose constant term moves it by about [phi^(-x)] of
       itself near 0, and two walks whose second coordinate must stay
       positive have a value whose dependence on that coordinate is not
       exponential near 1 -- so one exponential per piece misses thresholds
       that one exponential per level near the exit, and one on the rest,
       reach.  Used only after every other form has failed. *)
    let attempt ?levels ~per_region ~mode ~expu () : string =
      let expu = expu && Poly.equal mode Lower_direct in
      let lower = is_lower mode in
      let is_plain_upper = match mode with Upper -> true | Upper_compl | Lower_compl | Lower_direct -> false in
      let bounded_by_one = match mode with Upper_compl | Lower_direct -> true | Upper | Lower_compl -> false in
      (* the polynomial templates are not tried on a level split, except the
         polynomial lower and upper templates on a system with an equation
         of two or more coordinates: there each level of the split
         coordinate is a piece along which only the other coordinates vary,
         and a template of one of them ([try_p1_lower], [try_p1_upper]) can
         follow a value whose polynomial factor's degree grows with the
         level (a restart count held in a variable) *)
      let poly_degree, poly_degree_lower, poly_degree_upper =
        match levels with
        | None -> (poly_degree, poly_degree_lower, poly_degree_upper)
        | Some _ ->
            if Array.exists dims ~f:(fun d -> d >= 2) then (0, poly_degree_lower, poly_degree_upper) else (0, 0, 0)
      in
      let hints =
        match levels with
        | None -> hints
        | Some lv -> Hashtbl.find_or_add level_hints lv ~default:(fun () -> Hashtbl.Poly.create ())
      in
      (* the pieces, split by [levels]; [ptag.(k).(j)]: the level of piece
         [j] of equation [k] ("" when not split); [level_rec.(k)]: the split
         of equation [k] as (coordinate, [b], [d], [kk]) for the record *)
      let pieces, ptag, level_rec =
        match levels with
        | None -> (pieces, Array.map pieces ~f:(fun ps -> Array.map ps ~f:(fun _ -> "")), Array.map cuta ~f:(fun _ -> None))
        | Some (i, kk) ->
            let level_rec = Array.map cuta ~f:(fun _ -> None) in
            let split =
              Array.mapi pieces ~f:(fun k ps ->
                  let keep = Array.map ps ~f:(fun p -> (p, "")) in
                  if i >= dims.(k) then keep
                  else
                    match (dens cuta.(k) dims.(k)).(i) with
                    | None -> keep
                    | Some d ->
                        let tps = List.filter (Array.to_list ps) ~f:(fun ((l : leaf), _) -> has_apps l) in
                        let bounded =
                          (not (List.is_empty tps))
                          && List.for_all tps ~f:(fun (_, g) -> List.for_all g.rays ~f:(fun r -> Q.geq r.(i) Q.zero))
                        in
                        if not bounded then keep
                        else
                          match
                            List.concat_map tps ~f:(fun (_, g) -> List.map g.vertices ~f:(fun v -> v.(i)))
                            |> List.min_elt ~compare:Q.compare
                          with
                          | None -> keep
                          | Some b ->
                          let dq = Q.of_bigint d in
                          if not (integral (Q.mul dq b)) then keep
                          else (
                            level_rec.(k) <- Some (i, b, d, kk);
                            let n = dims.(k) in
                            let e s = Array.init n ~f:(fun j -> if j = i then s else Q.zero) in
                            let at j = Q.add b (Q.div (Q.of_int j) dq) in
                            Array.concat_map ps ~f:(fun ((l : leaf), g) ->
                                if not (has_apps l) then [| ((l, g), "") |]
                                else
                                  let parts =
                                    List.init kk ~f:(fun j ->
                                        ( [ { co = e Q.one; k = Q.neg (at j) }; { co = e Q.minus_one; k = at j } ],
                                          sprintf "#L%d" j ))
                                    @ [ ([ { co = e Q.minus_one; k = at kk } ], sprintf "#L%d+" kk) ]
                                  in
                                  Array.of_list
                                    (List.filter_map parts ~f:(fun (cons, tag) ->
                                         let l = { l with region = l.region @ cons } in
                                         Option.map (generators n l.region) ~f:(fun g -> ((l, g), tag)))))))
            in
            if Array.for_all level_rec ~f:Option.is_none then
              decline "levels: coordinate %d is on no lattice or bounded below on no equation's template pieces" i;
            (* no rest piece survived (a rest's tag ends in "+"): the split of
               [i] is saturated at [kk] *)
            if Array.for_all split ~f:(Array.for_all ~f:(fun (_, tag) -> not (String.is_suffix tag ~suffix:"+"))) then
              ignore (Hashtbl.add saturated ~key:i ~data:kk : [ `Ok | `Duplicate ]);
            (Array.map split ~f:(Array.map ~f:fst), Array.map split ~f:(Array.map ~f:snd), level_rec)
      in
      let at_s0 =
        match levels with
        | None -> at_s0
        | Some _ ->
            List.filter (Array.to_list (Array.mapi pieces.(k0) ~f:(fun j p -> (j, p)))) ~f:(fun (_, ((l : leaf), _)) ->
                List.for_all l.region ~f:(fun a -> Q.leq (aff_eval a s0) Q.zero))
      in
      (* the exact pieces at [s0]: their value is the solution's there *)
      List.iter exact_at_s0 ~f:(fun v ->
          if (not lower) && not (below_c v) then
            decline "the body's exact value %s at the query's state is above the threshold" (Q.to_string v);
          if lower && not (above_c v) then
            decline "lower: the body's exact value %s at the query's state is not above the threshold" (Q.to_string v));
      (* [u = 1] is a pre-fixpoint only below constants in [0, 1] *)
      if lower then
        Array.iter pieces ~f:(Array.iter ~f:(fun ((l : leaf), _) ->
            if (not (has_apps l)) && Q.gt l.c0 Q.one then decline "lower: an exact value above 1"));
      (* the pieces of each equation in classes: template pieces by their
         applications ([per_region]; one class in [per_equation]), each
         constant piece alone (a class of constants under one polyhedron
         lets a successor fall in it almost anywhere, and the case split
         then grows with every application); each class with a polyhedron containing
         every member's closed region (the member constraints valid on all
         members), over which a successor is placed in the class *)
      let app_key (l : leaf) = if not per_region then "" else region_key l in
      let classes =
        Array.mapi pieces ~f:(fun k ps ->
            let keyed =
              Array.to_list
                (Array.mapi ps ~f:(fun j ((l : leaf), g) ->
                     ((if has_apps l then `T (app_key l ^ ptag.(k).(j)) else `C j), (j, l, g))))
            in
            let keys = List.dedup_and_sort ~compare:Poly.compare (List.map keyed ~f:fst) in
            List.map keys ~f:(fun key ->
                let members = List.filter_map keyed ~f:(fun (k', m) -> if Poly.equal k' key then Some m else None) in
                let valid_on (c : aff) =
                  List.for_all members ~f:(fun (_, _, g) ->
                      List.for_all g.vertices ~f:(fun v -> Q.leq (aff_eval c v) Q.zero)
                      && List.for_all g.rays ~f:(fun d -> Q.leq (qdot c.co d) Q.zero))
                in
                let hull =
                  List.concat_map members ~f:(fun (_, (l : leaf), _) -> l.region) |> List.filter ~f:valid_on
                in
                let value = match members with (_, l, _) :: _ -> l.c0 | [] -> Q.zero in
                (key, List.map members ~f:(fun (j, _, _) -> j), hull, value))
            |> Array.of_list)
      in
      (* template ids: one per template class *)
      let tmpls0 =
        List.concat_mapi cut ~f:(fun k _ ->
            List.filter_mapi (Array.to_list classes.(k)) ~f:(fun gi (key, _, _, _) ->
                match key with `T _ -> Some (k, gi) | `C _ -> None))
      in
      (* with [expu], the templates [psi] of [u] follow those of [theta],
         template [t]'s [psi] being [t + ntm0] *)
      let ntm0 = List.length tmpls0 in
      let tmpls = if expu then tmpls0 @ tmpls0 else tmpls0 in
      let tmpla = Array.of_list tmpls in
      let ntm = Array.length tmpla in
      let tid k gi =
        match List.findi tmpls ~f:(fun _ (k', gi') -> k = k' && gi = gi') with
        | Some (i, _) -> i
        | None -> decline "no template for a class"
      in
      let class_of k j =
        match Array.findi classes.(k) ~f:(fun _ (_, ms, _, _) -> List.mem ms j ~equal:Int.equal) with
        | Some (gi, _) -> gi
        | None -> decline "a piece in no class"
      in
      let tdim = Array.map tmpla ~f:(fun (k, _) -> dims.(k)) in
      let offs = Array.of_list (List.folding_map (Array.to_list tdim) ~init:0 ~f:(fun acc d -> (acc + d, acc))) in
      let na = Array.fold tdim ~init:0 ~f:( + ) in
      (* on a level split, the levels of one class share its log-bases and
         keep their own log-factors: the template of level [j] is [u_j t^v].
         Why: with a base per level, a successor in the next level along a
         ray of the level's line (the other coordinates growing) has a ratio
         [(t'/t)^v] that must not decrease for the reverse obligations and
         must not grow for the forward ones, which forces equal bases and
         leaves no strictly feasible point for the seed; the bases being
         shared, that ratio is the constant [u'/u].  On coordinate [i] itself
         a level is a single value, so its base there only rescales [u_j]. *)
      let offs, na =
        match levels with
        | None -> (offs, na)
        | Some _ ->
            let group t =
              let k, gi = tmpla.(t) in
              let key, _, _, _ = classes.(k).(gi) in
              let base =
                match key with
                | `T s -> (match String.substr_index s ~pattern:"#L" with Some i -> String.prefix s i | None -> s)
                | `C _ -> ""
              in
              (t >= ntm0, k, base)
            in
            let firsts = Hashtbl.Poly.create () in
            let next = ref 0 in
            let offs =
              Array.init ntm ~f:(fun t ->
                  Hashtbl.find_or_add firsts (group t) ~default:(fun () ->
                      let o = !next in
                      next := !next + tdim.(t);
                      o))
            in
            (offs, !next)
      in
      let rays = ref [] (* (a-space lin) <= 0 *) and verts = ref [] and lowers = ref [] in
      (* the plain form's cases and template pieces, for the polynomial
         template: (template, region, applications with their template,
         constant) and (template, region) *)
      let p1_cases = ref [] and p1_pos = ref [] in
      (* the direct lower form's cases, for the polynomial lower template:
         (template, region, applications with their template, constant) *)
      let p1l_cases = ref [] in
      let zero_lin () = { la = qzeros na; lb = qzeros ntm } in
      let nonempty n region = Option.is_some (generators n region) in
      let emitted = ref 0 and emitted_nonempty = ref 0 in
      (* the ranking supermartingale's cases: the region's generators, the
         piece's template, the applications into template classes, those
         into constant classes (weight, equation, class) *)
      let rcases = ref [] in
      Array.iteri pieces ~f:(fun k ps ->
          let n = dims.(k) in
          Array.iteri ps ~f:(fun j ((l : leaf), _) ->
              if has_apps l then (
                let self = tid k (class_of k j) in
                p1_pos := (self, l.region) :: !p1_pos;
                (* [lin_of ~ray v parts]: the signed sum of the log-values
                   of [parts] at the point [v] (or their homogeneous parts
                   along the direction [v]), the template of this piece
                   ([`Self]) or an application's at its successor *)
                let lin_of ~ray (v : Q.t array) parts =
                  let ln = zero_lin () in
                  List.iter parts ~f:(fun (sg, part) ->
                      match part with
                      | `Self ->
                          for i = 0 to n - 1 do
                            ln.la.(offs.(self) + i) <- Q.add ln.la.(offs.(self) + i) (Q.mul sg v.(i))
                          done;
                          if not ray then ln.lb.(self) <- Q.add ln.lb.(self) sg
                      | `SelfT t ->
                          for i = 0 to n - 1 do
                            ln.la.(offs.(t) + i) <- Q.add ln.la.(offs.(t) + i) (Q.mul sg v.(i))
                          done;
                          if not ray then ln.lb.(t) <- Q.add ln.lb.(t) sg
                      | `App ((ap : app), t') ->
                          Array.iteri ap.aargs ~f:(fun i a ->
                              let x = if ray then qdot a.co v else aff_eval a v in
                              ln.la.(offs.(t') + i) <- Q.add ln.la.(offs.(t') + i) (Q.mul sg x));
                          if not ray then ln.lb.(t') <- Q.add ln.lb.(t') sg);
                  ln
                in
                (* in the complement form the candidate is [1 - theta]:
                   [theta <= 1] on the piece's closed region keeps it in
                   [0, 1]; in the direct lower form [theta <= 1 = u] *)
                (if bounded_by_one then
                   (* with [expu], [theta <= psi] instead of [theta <= 1] *)
                   let parts = if expu then [ (Q.one, `Self); (Q.minus_one, `SelfT (self + ntm0)) ] else [ (Q.one, `Self) ] in
                   let g = snd ps.(j) in
                   List.iter g.rays ~f:(fun d ->
                       let ln = lin_of ~ray:true d parts in
                       if not (qis_zero_vec ln.la) then rays := ln.la :: !rays);
                   List.iter g.vertices ~f:(fun v ->
                       verts := [ (Q.one, lin_of ~ray:false v parts) ] :: !verts));
                (* the applications in groups whose successors take the
                   value of the same class at every state of the piece's
                   region, so that a group is split once rather than once
                   per member (eighteen applications with three
                   overlapping constant classes each made more than 3^9
                   cases).  Two applications of one equation share a group
                   when their arguments are equal, or when every class's
                   polyhedron, read at their arguments, is the same list of
                   constraints over this piece's parameters and, on the
                   piece's region, no template class's polyhedron meets
                   another class's.  Why that suffices: the successors then
                   lie in the same closed regions of the callee's pieces at
                   every state; where only constant pieces overlap, the
                   largest value among them is the same constant for both,
                   and a successor in a template class's polyhedron lies in
                   no other class's, so both take that class's template.
                   Hence each choice of the largest piece at the successors
                   is a choice per group, and the cases below still cover
                   every state. *)
                let groups =
                  let same_aff a b = qvec_equal a.co b.co && Q.equal a.k b.k in
                  let composed (ap : app) =
                    let k' = cut_idx ap.callee in
                    let sub g = aff_compose g ap.aargs n in
                    Array.map classes.(k') ~f:(fun (_, _, hull, _) -> List.map hull ~f:sub)
                  in
                  let separated (ap : app) h =
                    let k' = cut_idx ap.callee in
                    Array.for_alli classes.(k') ~f:(fun g1 (key1, _, _, _) ->
                        match key1 with
                        | `C _ -> true
                        | `T _ ->
                            Array.for_alli classes.(k') ~f:(fun g2 _ ->
                                g1 = g2 || not (nonempty n (l.region @ h.(g1) @ h.(g2)))))
                  in
                  List.fold l.apps ~init:[] ~f:(fun acc (ap : app) ->
                      let h = composed ap in
                      let joins ((rep : app), h0, sep, _) =
                        Ident.tvar_equal rep.callee ap.callee
                        && (Array.for_all2_exn rep.aargs ap.aargs ~f:same_aff
                           || (Array.for_all2_exn h0 h ~f:(List.equal same_aff) && Lazy.force sep))
                      in
                      match List.findi acc ~f:(fun _ g -> joins g) with
                      | Some (i, _) ->
                          List.mapi acc ~f:(fun i' ((rep, h0, sep, ms) as g) ->
                              if i = i' then (rep, h0, sep, ap :: ms) else g)
                      | None -> acc @ [ (ap, h, lazy (separated ap h), [ ap ]) ])
                  |> List.map ~f:(fun (rep, h, _, ms) -> (rep, h, List.rev ms))
                in
                (* the choices for each group, depth first, with the
                   regions pruned when empty *)
                let rec go region tapps c0 capps = function
                  | [] -> emit region tapps c0 capps
                  | ((rep : app), h, members) :: rest ->
                      let k' = cut_idx rep.callee in
                      Array.iteri classes.(k') ~f:(fun gi (key, _, _, value) ->
                          let region' = region @ h.(gi) in
                          if nonempty n region' then
                            match key with
                            | `T _ ->
                                go region'
                                  (List.rev_map members ~f:(fun ap -> (ap, tid k' gi)) @ tapps)
                                  c0 capps rest
                            | `C _ ->
                                go region' tapps
                                  (List.fold members ~init:c0 ~f:(fun acc (ap : app) ->
                                       Q.add acc (Q.mul ap.w value)))
                                  (List.map members ~f:(fun (ap : app) -> (ap.w, k', gi)) @ capps)
                                  rest)
                and emit region tapps c0 capps =
                  incr emitted;
                  (* [go] reaches here only through nonempty regions *)
                  incr emitted_nonempty;
                  if !emitted > max_obligations then
                    decline "more than %d obligations" max_obligations;
                  let mass = List.fold tapps ~init:c0 ~f:(fun acc ((ap : app), _) -> Q.add acc ap.w) in
                  if lower && Q.gt mass Q.one then decline "lower: a body above 1 (u = 1 is no pre-fixpoint)";
                  (if lower then
                     match generators n region with
                     | None -> ()
                     | Some g -> rcases := (n, self, g, tapps, capps) :: !rcases);
                  if expu then emit_psi region tapps c0;
                  match mode with
                  | Upper_compl -> emit_complement region tapps (Q.sub mass Q.one)
                  | Lower_direct ->
                      if not expu then p1l_cases := (self, region, tapps, c0) :: !p1l_cases;
                      emit_complement region tapps (Q.neg c0)
                  | Upper | Lower_compl ->
                  (* [Lower_compl]: [1 - theta(v) <= c0 + sum_l w_l (1 -
                     theta_l(succ_l))] is [sum_l w_l theta_l(succ_l) + (1 -
                     mass) <= theta(v)], the upper form with the constant [1 -
                     mass] *)
                  let c0 = if lower then Q.sub Q.one mass else c0 in
                  if is_plain_upper && ((not (List.is_empty tapps)) || Q.gt c0 Q.zero) then
                    p1_cases := (self, region, tapps, c0) :: !p1_cases;
                  if (not (List.is_empty tapps)) || Q.gt c0 Q.zero then
                    match generators n region with
                    | None -> ()
                    | Some g ->
                        (* the exponent of each term at point [v] (the vertex
                           form) or along direction [v] (the ray form, no
                           constants) *)
                        let term_lin ~ray (v : Q.t array) tap =
                          let la = qzeros na and lb = qzeros ntm in
                          for i = 0 to n - 1 do
                            la.(offs.(self) + i) <- Q.sub la.(offs.(self) + i) v.(i)
                          done;
                          if not ray then lb.(self) <- Q.sub lb.(self) Q.one;
                          (match tap with
                          | None -> ()
                          | Some ((ap : app), t') ->
                              Array.iteri ap.aargs ~f:(fun i a ->
                                  let x = if ray then qdot a.co v else aff_eval a v in
                                  la.(offs.(t') + i) <- Q.add la.(offs.(t') + i) x);
                              if not ray then lb.(t') <- Q.add lb.(t') Q.one);
                          { la; lb }
                        in
                        let terms = List.map tapps ~f:(fun ((ap : app), t') -> (ap.w, Some (ap, t'))) in
                        let terms = if Q.gt c0 Q.zero then (c0, None) :: terms else terms in
                        List.iter g.rays ~f:(fun d ->
                            List.iter terms ~f:(fun (_, tap) ->
                                let ln = term_lin ~ray:true d tap in
                                if not (qis_zero_vec ln.la) then rays := ln.la :: !rays));
                        List.iter g.vertices ~f:(fun v ->
                            verts := List.map terms ~f:(fun (w, tap) -> (w, term_lin ~ray:false v tap)) :: !verts)
                (* the reverse obligation [sum_l w_l theta_l(succ_l) >=
                   theta_self(v) + kappa]: the complement form's [1 -
                   theta_self(v) >= c0 + sum_l w_l (1 - theta_l(succ_l))]
                   with [kappa = c0 + sum_l w_l - 1], and the direct lower
                   form's [theta_self(v) <= c0 + sum_l w_l theta_l(succ_l)]
                   with [kappa = -c0].  At a single point, exactly.  With no
                   application and [kappa < 0], as [theta_self <= -kappa] by
                   the ray and vertex conditions.  Elsewhere [kappa <= 0] is
                   required and the obligation is read divided by
                   [theta_self(v)]: [sum_l w_l ratio_l(v) + (-kappa) /
                   theta_self(v) >= 1], a sum of exponentials of affine
                   functions of [v].  The terms that are the same at every
                   state of the region (translations of one template) form a
                   constant [K]; of the others one is kept and the rest
                   dropped (dropping a positive term only strengthens the
                   obligation), and the kept one is required not to decrease
                   along any ray.  Then on the region [P = conv(V) +
                   cone(C)] its exponent is at least its least value at a
                   vertex, so the obligation at every vertex implies it
                   everywhere (a reset of a counter to a constant, or a
                   successor in an exact region, gives such a term). *)
                (* [u]'s obligations on one case ([expu]): [sum_l w_l
                   psi_l(succ_l) + c0 <= psi(v)] (a pre-fixpoint, [c0]
                   holding the leaf's constant and the successors in exact
                   classes) and [sum_l w_l psi_l(succ_l) + (c0 - leaf
                   constant) <= lambda psi(v)] (the linear part contracts),
                   each a sum of exponentials at most 1 after division by
                   [psi(v)], by the ray and vertex conditions of the upper
                   form *)
                and emit_psi region tapps c0 =
                  match generators n region with
                  | None -> ()
                  | Some g ->
                      let ob scale k =
                        let terms =
                          List.map tapps ~f:(fun ((ap : app), t') ->
                              ( Q.mul scale ap.w,
                                fun ~ray v ->
                                  lin_of ~ray v [ (Q.one, `App (ap, t' + ntm0)); (Q.minus_one, `SelfT (self + ntm0)) ] ))
                        in
                        let terms =
                          if Q.gt k Q.zero then
                            (Q.mul scale k, fun ~ray v -> lin_of ~ray v [ (Q.minus_one, `SelfT (self + ntm0)) ]) :: terms
                          else terms
                        in
                        if not (List.is_empty terms) then (
                          List.iter g.rays ~f:(fun d ->
                              List.iter terms ~f:(fun (_, f) ->
                                  let ln = f ~ray:true d in
                                  if not (qis_zero_vec ln.la) then rays := ln.la :: !rays));
                          List.iter g.vertices ~f:(fun v ->
                              verts := List.map terms ~f:(fun (w, f) -> (w, f ~ray:false v)) :: !verts))
                      in
                      ob Q.one c0;
                      ob (Q.inv expu_lambda) (Q.sub c0 l.c0)
                and emit_complement region tapps kappa =
                  match generators n region with
                  | None -> ()
                  | Some g -> (
                      match (g.rays, g.vertices, tapps) with
                      | [], [ v ], _ ->
                          let pos =
                            List.map tapps ~f:(fun (((ap : app), _) as tap) ->
                                (ap.w, lin_of ~ray:false v [ (Q.one, `App tap) ]))
                          in
                          let neg = [ (Q.one, lin_of ~ray:false v [ (Q.one, `Self) ]) ] in
                          let pos = if Q.lt kappa Q.zero then (Q.neg kappa, zero_lin ()) :: pos else pos in
                          let neg = if Q.gt kappa Q.zero then (kappa, zero_lin ()) :: neg else neg in
                          lowers := (pos, neg) :: !lowers
                      | _, _, [] ->
                          if Q.geq kappa Q.zero then decline "complement: no room below the constant";
                          List.iter g.rays ~f:(fun d ->
                              let ln = lin_of ~ray:true d [ (Q.one, `Self) ] in
                              if not (qis_zero_vec ln.la) then rays := ln.la :: !rays);
                          List.iter g.vertices ~f:(fun v ->
                              verts := [ (Q.inv (Q.neg kappa), lin_of ~ray:false v [ (Q.one, `Self) ]) ] :: !verts)
                      | _, v0 :: _, _ ->
                          if Q.gt kappa Q.zero then
                            decline "complement: a positive remainder on a region that is not a point";
                          let ratio ~ray v tap = lin_of ~ray v [ (Q.one, `App tap); (Q.minus_one, `Self) ] in
                          let terms =
                            List.map tapps ~f:(fun (((ap : app), _) as tap) -> (ap.w, fun ~ray v -> ratio ~ray v tap))
                          in
                          let terms =
                            if Q.lt kappa Q.zero then
                              (Q.neg kappa, fun ~ray v -> lin_of ~ray v [ (Q.minus_one, `Self) ]) :: terms
                            else terms
                          in
                          let same a b = qvec_equal a.la b.la && qvec_equal a.lb b.lb in
                          let dependent (_, f) =
                            List.exists g.rays ~f:(fun d -> not (qis_zero_vec (f ~ray:true d).la))
                            || List.exists g.vertices ~f:(fun v -> not (same (f ~ray:false v) (f ~ray:false v0)))
                          in
                          let dep, indep = List.partition_tf terms ~f:dependent in
                          let at v = List.map indep ~f:(fun (w, f) -> (w, f ~ray:false v)) in
                          (match dep with
                          | [] -> lowers := (at v0, [ (Q.one, zero_lin ()) ]) :: !lowers
                          | (wd, fd) :: _ ->
                              List.iter g.rays ~f:(fun d ->
                                  let ln = fd ~ray:true d in
                                  if not (qis_zero_vec ln.la) then rays := qneg_vec ln.la :: !rays);
                              List.iter g.vertices ~f:(fun v ->
                                  lowers := ((wd, fd ~ray:false v) :: at v, [ (Q.one, zero_lin ()) ]) :: !lowers))
                      | _, [], _ -> ())
                in
                let before = !emitted_nonempty in
                go l.region [] l.c0 [] groups;
                (* the cases of a nonempty piece cover its region, so at
                   least one of them is nonempty *)
                if !emitted_nonempty = before then (
                  let str_aff a =
                    String.concat ~sep:" "
                      (Array.to_list (Array.map a.co ~f:Q.to_string) @ [ "|"; Q.to_string a.k ])
                  in
                  log
                    (lazy
                      (sprintf "[exp-templates] piece without cases: region [%s]; apps [%s]; classes [%s]"
                         (String.concat ~sep:"; " (List.map l.region ~f:str_aff))
                         (String.concat ~sep:"; "
                            (List.map l.apps ~f:(fun ap ->
                                 String.concat ~sep:", " (Array.to_list (Array.map ap.aargs ~f:str_aff)))))
                         (String.concat ~sep:" || "
                            (List.map (Array.to_list classes.(k)) ~f:(fun (_, _, hull, _) ->
                                 String.concat ~sep:"; " (List.map hull ~f:str_aff))))));
                  decline "internal: a piece with applications got no obligation"))));
      (* the query: every template piece whose region holds [s0] *)
      let qlins =
        List.filter_map at_s0 ~f:(fun (j, ((l : leaf), _)) ->
            if not (has_apps l) then None
            else
              let t = tid k0 (class_of k0 j) in
              let la = qzeros na and lb = qzeros ntm in
              Array.iteri s0 ~f:(fun i x -> la.(offs.(t) + i) <- x);
              lb.(t) <- Q.one;
              Some { la; lb })
        |> List.dedup_and_sort ~compare:(fun a b ->
               Poly.compare
                 (Array.map (Array.append a.la a.lb) ~f:Q.to_string)
                 (Array.map (Array.append b.la b.lb) ~f:Q.to_string))
      in
      (* the query as a bound on [theta(s0)]: [theta(s0) <= c] ([Upper]),
         [theta(s0) >= 1 - c] ([Upper_compl]), [theta(s0) < 1 - c]
         ([Lower_compl]), [theta(s0) > c] ([Lower_direct]); the reverse
         ones also as lower obligations, so that the seed keeps them *)
      let one_minus_c = Q.sub Q.one c in
      (match mode with
      | Upper_compl when Q.gt one_minus_c Q.zero ->
          List.iter qlins ~f:(fun q -> lowers := ([ (Q.one, q) ], [ (one_minus_c, zero_lin ()) ]) :: !lowers)
      | Lower_direct -> List.iter qlins ~f:(fun q -> lowers := ([ (Q.one, q) ], [ (c, zero_lin ()) ]) :: !lowers)
      | Lower_compl when Q.leq one_minus_c Q.zero -> decline "lower: a threshold of at least 1"
      | _ -> ());
      (* equalities forced by opposite ray conditions; the log-bases are
         parametrised by the null space [basis] of the equalities found, so
         that the exact candidate satisfies them exactly *)
      let rec find_basis eqs =
        let basis = nullspace eqs na in
        let proj la = Array.of_list (List.map basis ~f:(fun bcol -> qdot la bcol)) in
        let projected =
          List.filter_map !rays ~f:(fun la ->
              let p = proj la in
              if qis_zero_vec p then None else Some (la, primitive p))
        in
        match
          List.find projected ~f:(fun (_, p) ->
              List.exists projected ~f:(fun (_, p') -> qvec_equal p' (qneg_vec p)))
        with
        | Some (la, _) -> find_basis (la :: eqs)
        | None -> basis
      in
      let basis = Array.of_list (find_basis []) in
      let nw = Array.length basis in
      let proj la = Array.map basis ~f:(fun bcol -> qdot la bcol) in
      (* scale each parameter so that every exponent at a point is an integer *)
      let point_lins =
        qlins @ List.concat_map !verts ~f:(List.map ~f:snd)
        @ List.concat_map !lowers ~f:(fun (p, n) -> List.map (p @ n) ~f:snd)
      in
      let scale =
        Array.init nw ~f:(fun l ->
            List.fold point_lins ~init:Z.one ~f:(fun acc ln -> Z.lcm acc (Q.den (proj ln.la).(l))))
      in
      let wvec la = Array.mapi (proj la) ~f:(fun l x -> Q.mul x (Q.of_bigint scale.(l))) in
      (* final forms over [x = (w, b)] *)
      let nx = nw + ntm in
      let xvec (ln : lin) = Array.append (wvec ln.la) ln.lb in
      let ray_forms =
        List.filter_map !rays ~f:(fun la ->
            let v = wvec la in
            if qis_zero_vec v then None else Some (primitive (Array.append v (qzeros ntm))))
        |> List.dedup_and_sort ~compare:(fun a b ->
               Poly.compare (Array.map a ~f:Q.to_string) (Array.map b ~f:Q.to_string))
      in
      let vert_forms = List.map !verts ~f:(fun terms -> List.map terms ~f:(fun (w, ln) -> (w, xvec ln))) in
      let qforms = List.map qlins ~f:xvec in
      let lower_forms =
        List.map !lowers ~f:(fun (p, n) ->
            (List.map p ~f:(fun (w, ln) -> (w, xvec ln)), List.map n ~f:(fun (w, ln) -> (w, xvec ln))))
      in
      log
        (lazy
          (sprintf
             "[exp-templates] %s: %d templates, %d log-base parameters, %d ray conditions, %d vertex \
              inequalities, %d query pieces"
             (if per_region then "per region" else "per equation")
             ntm nw (List.length ray_forms) (List.length vert_forms) (List.length qforms)));
      (* the seed *)
      let to_f = Array.map ~f:Q.to_float in
      let box = 2e4 in
      let box_cons nvar =
        List.concat_map (List.range 0 nvar) ~f:(fun i ->
            let e s = Array.init nvar ~f:(fun j -> if j = i then s else 0.) in
            [ { gs = [| e 1. |]; hs = [| -.box |] }; { gs = [| e (-1.) |]; hs = [| -.box |] } ])
      in
      let logc = log_q c in
      let cons =
        List.map ray_forms ~f:(fun r -> { gs = [| to_f r |]; hs = [| 0. |] })
        @ List.map vert_forms ~f:(fun terms ->
              {
                gs = Array.of_list (List.map terms ~f:(fun (_, v) -> to_f v));
                hs = Array.of_list (List.map terms ~f:(fun (w, _) -> log_q w));
              })
      in
      (* the objective: the first query piece's log-value, minimised (or
         maximised in the complement form); the other query pieces are
         constraints (the complement form's are among [lower_forms]) *)
      let fq, cons, target =
        match qforms with
        | [] -> (Array.create ~len:nx 0., cons, Float.infinity)
        | q :: qs when (match mode with Upper_compl | Lower_direct -> true | Upper | Lower_compl -> false) ->
            let lt =
              match mode with
              | Lower_direct -> logc
              | _ -> if Q.gt one_minus_c Q.zero then log_q one_minus_c else Float.neg_infinity
            in
            ignore qs;
            (Array.map (to_f q) ~f:Float.neg, cons, -.lt)
        | q :: qs ->
            let lt = match mode with Lower_compl -> log_q one_minus_c | _ -> logc in
            (to_f q, cons @ List.map qs ~f:(fun q -> { gs = [| to_f q |]; hs = [| -.lt |] }), lt)
      in
      (* a lower obligation [P(x) >= N(x)] (sums of exponentials), made
         convex at [x0] by replacing [log P] with its tangent there, a lower
         bound of it: [log N(z) - tangent(z) <= 0] implies the obligation *)
      let linearize x0 (pos, neg) =
        let pc = { gs = Array.of_list (List.map pos ~f:(fun (_, v) -> to_f v)); hs = Array.of_list (List.map pos ~f:(fun (w, _) -> log_q w)) } in
        let v, g, _ = lse_eval pc x0 in
        let const = v -. fdot g x0 in
        {
          gs = Array.of_list (List.map neg ~f:(fun (_, u) -> Array.mapi (to_f u) ~f:(fun i ui -> ui -. g.(i))));
          hs = Array.of_list (List.map neg ~f:(fun (w, _) -> log_q w -. const));
        }
      in
      (* [solve xs]: phase I (min s subject to [F_m(x) <= s]) and then the
         barrier on the objective, from [xs] *)
      (* [Ok x]: a strictly feasible point, improved on the objective;
         [Error (why, y, reached)]: phase I's last point [y] when it found
         none, [reached] its largest constraint value there *)
      let solve_in nv fq xs cons =
        let worst =
          List.fold cons ~init:Float.neg_infinity ~f:(fun acc c ->
              let v, _, _ = lse_eval c xs in
              Float.max acc v)
        in
        let x =
          if Float.(worst < -1e-9) then Ok xs
          else
            let cons1 =
              List.map cons ~f:(fun c -> { c with gs = Array.map c.gs ~f:(fun g -> Array.append g [| -1. |]) })
              @ List.map (box_cons nv) ~f:(fun c ->
                    { c with gs = Array.map c.gs ~f:(fun g -> Array.append g [| 0. |]) })
            in
            let obj1 = Array.init (nv + 1) ~f:(fun i -> if i = nv then 1. else 0.) in
            let y =
              barrier ~obj:obj1 ~cons:cons1
                ~stop:(fun y -> Float.(y.(nv) < -1e-6))
                (Array.append xs [| worst +. 1. |])
            in
            if Float.(y.(nv) >= 0.) then
              Error
                ( sprintf "no strictly feasible exponents (phase I reached %g)" y.(nv),
                  Array.sub y ~pos:0 ~len:nv,
                  y.(nv) )
            else Ok (Array.sub y ~pos:0 ~len:nv)
        in
        match x with
        | Error _ -> x
        | Ok x ->
            if List.is_empty qforms then Ok x
            else Ok (barrier ~obj:fq ~cons:(cons @ box_cons nv) ~stop:(fun x -> Float.(fdot fq x < target -. 1e-3)) x)
      in
      (* [solve xs cons]: [solve_in] over the span of the forms' coefficient
         vectors.  Every form reads [x] only through its coefficient
         vector, so [x] and its orthogonal projection on their span give the
         same values; a direction outside the span (a template's factor and
         its base along a coordinate that is constant on every piece, such
         as a flag fixed to 1 where the template applies) is curved only by
         the box, many orders of magnitude below the constraints, and the
         Newton systems of the barrier lose that direction's precision and
         with it every step.  So the barrier runs in coordinates [z] of the
         span ([x = B z], [B]'s columns a basis of it) and its result is
         mapped back; with the span the whole space, [B] is the identity. *)
      let span_basis =
        let vecs =
          ray_forms @ qforms
          @ List.concat_map vert_forms ~f:(List.map ~f:snd)
          @ List.concat_map lower_forms ~f:(fun (p, n) -> List.map (p @ n) ~f:snd)
          |> List.filter ~f:(Fn.non qis_zero_vec)
          |> List.map ~f:primitive
          |> List.dedup_and_sort ~compare:(fun a b ->
                 Poly.compare (Array.map a ~f:Q.to_string) (Array.map b ~f:Q.to_string))
        in
        let red = rref vecs nx in
        if List.length red >= nx || List.is_empty red then None
        else Some (Array.of_list (List.map red ~f:(fun (row, _) -> to_f row)))
      in
      let solve xs cons =
        match span_basis with
        | None -> solve_in nx fq xs cons
        | Some bs ->
            let k = Array.length bs in
            (* [zf v]: the coefficients of [v . (B z)] in [z] *)
            let zf v = Array.map bs ~f:(fun b -> fdot v b) in
            let of_z z = Array.init nx ~f:(fun i -> Array.foldi bs ~init:0. ~f:(fun j acc b -> acc +. (z.(j) *. b.(i)))) in
            (* the start: the least-squares [z] with [B z] nearest [xs] *)
            let gram = Array.map bs ~f:(fun b -> Array.map bs ~f:(fun b' -> fdot b b')) in
            let z0 = match fsolve gram (zf xs) with Some z when Array.for_all z ~f:Float.is_finite -> z | _ -> Array.create ~len:k 0. in
            let cz = List.map cons ~f:(fun c -> { c with gs = Array.map c.gs ~f:zf }) in
            (match solve_in k (zf fq) z0 cz with
            | Ok z -> Ok (of_z z)
            | Error (why, y, r) -> Error (why, of_z y, r))
      in
      (* the exact check of a candidate; [Some reason] when it fails *)
      let int_terms = List.map ~f:(fun (w, v) -> (w, Array.map v ~f:to_int_exn)) in
      let one = [ (Q.one, qzeros nx) ] in
      let zpow_tbl : Z.t ZPowTbl.t = ZPowTbl.create 16 in
      let check_r r =
        let mono (v : Q.t array) =
          Array.foldi v ~init:Q.one ~f:(fun i acc e ->
              if Q.equal e Q.zero then acc else Q.mul acc (qpow r.(i) (to_int_exn e)))
        in
        (* each ray, vertex and lower condition compares two sums of
           monomials, decided exactly by [sums_scaled] (the same answer as
           the rational sums, without their gcds) *)
        let sides pos neg = sums_scaled (zpow_memo zpow_tbl) r (int_terms pos) (int_terms neg) in
        (* the failure names the first violated condition, its index and
           the log of its two sides' ratio (for the trace only) *)
        let ratio (a, b) = sprintf "log-ratio %.3g" (log_ratio_z a b) in
        let violated = List.findi ~f:(fun _ (pos, neg) -> let a, b = sides pos neg in Z.gt a b) in
        match violated (List.map ray_forms ~f:(fun rf -> ([ (Q.one, rf) ], one))) with
        | Some (i, (pos, neg)) ->
            Error (sprintf "the rounded candidate violates a ray condition (%d of %d, %s)" (i + 1)
                     (List.length ray_forms) (ratio (sides pos neg)))
        | None -> (
        match violated (List.map vert_forms ~f:(fun terms -> (terms, one))) with
        | Some (i, (terms, one)) ->
            Error (sprintf "the rounded candidate violates a vertex inequality (%d of %d, %d terms, %s)" (i + 1)
                     (List.length vert_forms) (List.length terms) (ratio (sides terms one)))
        | None -> (
        match List.findi lower_forms ~f:(fun _ (pos, neg) -> let a, b = sides pos neg in Z.lt a b) with
        | Some (i, (pos, neg)) ->
            let a, b = sides pos neg in
            Error (sprintf "the rounded candidate violates a lower obligation (%d of %d, %d+%d terms, %s)" (i + 1)
                     (List.length lower_forms) (List.length pos) (List.length neg)
                     (if Z.leq a Z.zero then "left side 0" else ratio (a, b)))
        | None ->
          let bounds = List.map qforms ~f:mono in
          let values =
            match mode with Upper_compl | Lower_compl -> List.map bounds ~f:(Q.sub Q.one) | Upper | Lower_direct -> bounds
          in
          let ok b = if lower then above_c b else below_c b in
          match List.find values ~f:(fun b -> not (ok b)) with
          | Some b when Q.sign b <= 0 ->
              Error (sprintf "the rounded candidate gives a bound <= 0, not above the threshold %s" (float_of_q_approx c))
          | Some b ->
              Error
                (sprintf "the rounded candidate gives the bound %s, %s the threshold %s" (float_of_q_approx b)
                   (if lower then "not above" else "above")
                   (float_of_q_approx c))
          | None -> Ok (r, values)))
      in
      (* the exact check depends on the candidate only, and consecutive
         seed rounds often snap to the same candidate (the same tight
         equations), whose check with numbers of hundreds of thousands of
         bits takes seconds: a candidate is checked once per attempt *)
      let checked : (string, (Q.t array * Q.t list, string) Result.t) Hashtbl.t = Hashtbl.create (module String) in
      let check_r r =
        let key = String.concat ~sep:" " (Array.to_list (Array.map r ~f:Q.to_string)) in
        match Hashtbl.find checked key with
        | Some res -> res
        | None ->
            let res = Common.PhaseTime.with_phase "exact" (fun () -> check_r r) in
            Hashtbl.set checked ~key ~data:res;
            res
      in
      let check x = check_r (Array.map x ~f:exp_q) in
      (* the snapping's elimination stages, per attempt, by the equations
         they read: consecutive seed rounds at nearby points find the same
         tight equations, and the elimination over them (in exponent space,
         with numbers of hundreds of thousands of bits) is then the same *)
      let eqs_key (eqs : (int array * Q.t) list) =
        String.concat ~sep:";"
          (List.map eqs ~f:(fun (e, r) ->
               String.concat ~sep:" " (Q.to_string r :: List.map (Array.to_list e) ~f:Int.to_string)))
      in
      let staged (tbl : (string, _ option) Hashtbl.t) (prep : (int array * Q.t) list -> int -> _ option) eqs =
        let key = eqs_key eqs in
        match Hashtbl.find tbl key with
        | Some st -> st
        | None ->
            let st = Common.PhaseTime.with_phase "rounding" (fun () -> prep eqs nx) in
            Hashtbl.set tbl ~key ~data:st;
            st
      in
      let exps_stages = Hashtbl.create (module String) and elim_stages = Hashtbl.create (module String) in
      let exps_values = Hashtbl.create (module String) in
      (* [refine_free fixed x0]: the coordinates [l] with [fixed.(l) = Some
         r] set to [ln r], and a strictly feasible point of the others for
         the constraints (the lower obligations linearised at [x0]) by
         phase I; the candidate with the fixed rationals and the others
         rounded, or [None] when phase I finds no strictly feasible point *)
      let refine_free (fixed : Q.t option array) (x0 : float array) : Q.t array option =
        let fv = Array.map fixed ~f:(Option.map ~f:log_q) in
        let free = List.filter (List.range 0 nx) ~f:(fun l -> Option.is_none fixed.(l)) in
        let nf = List.length free in
        let reduce (c : lse) =
          {
            gs = Array.map c.gs ~f:(fun g -> Array.of_list (List.map free ~f:(fun l -> g.(l))));
            hs =
              Array.mapi c.hs ~f:(fun i h ->
                  Array.foldi c.gs.(i) ~init:h ~f:(fun l acc gl ->
                      match fv.(l) with Some v -> acc +. (gl *. v) | None -> acc));
          }
        in
        let cs =
          List.map (cons @ List.map lower_forms ~f:(linearize x0)) ~f:reduce
          |> List.filter ~f:(fun c -> Array.exists c.gs ~f:(Array.exists ~f:(fun g -> Float.(g <> 0.))))
        in
        let start = Array.of_list (List.map free ~f:(fun l -> x0.(l))) in
        let worst = List.fold cs ~init:Float.neg_infinity ~f:(fun acc c -> let v, _, _ = lse_eval c start in Float.max acc v) in
        if List.is_empty cs || Float.(worst < -1e-9) then
          Some (Array.mapi x0 ~f:(fun l y -> match fixed.(l) with Some q -> q | None -> exp_q y))
        else
          let cs1 =
            List.map cs ~f:(fun c -> { c with gs = Array.map c.gs ~f:(fun g -> Array.append g [| -1. |]) })
            @ List.map (box_cons nf) ~f:(fun c -> { c with gs = Array.map c.gs ~f:(fun g -> Array.append g [| 0. |]) })
          in
          let obj1 = Array.init (nf + 1) ~f:(fun i -> if i = nf then 1. else 0.) in
          let y = barrier ~obj:obj1 ~cons:cs1 ~stop:(fun y -> Float.(y.(nf) < -1e-6)) (Array.append start [| worst +. 1. |]) in
          if Float.(y.(nf) >= 0.) || Array.exists y ~f:(Fn.non Float.is_finite) then None
          else
            let r = Array.copy (Array.map fixed ~f:(Option.value ~default:Q.one)) in
            List.iteri free ~f:(fun j l -> r.(l) <- exp_q y.(j));
            Some r
      in
      (* [snap x]: the candidate whose single-term constraints that are
         tight at [x] (to the seed's precision) hold with equality, solved
         exactly ([snap_solve]); it reaches a threshold equal to the least
         solution when that solution is itself of the template's form (a
         geometric value with rational ratio), which no rounding of [x]
         does.  Only a candidate: [check_r] decides. *)
      (* the candidates, in order: the exponent-space solution
         ([snap_solve_exps], the tight equations by increasing margin), then
         [snap_solve]'s; the first that passes the exact check is taken *)
      let snap x : Q.t array list =
        let tol = 1e-5 in
        try
          let eqs = ref [] in
          let add v rhs m = eqs := (Array.map v ~f:to_int_exn, rhs, m) :: !eqs in
          let near y = Float.(abs y < tol) in
          List.iter ray_forms ~f:(fun rf -> let m = fdot (to_f rf) x in if near m then add rf Q.one m);
          List.iter vert_forms ~f:(function
            | [ (w, v) ] -> let m = log_q w +. fdot (to_f v) x in if near m then add v (Q.inv w) m
            | _ -> ());
          List.iter lower_forms ~f:(function
            | [ (wp, pv) ], [ (wn, nv) ] ->
                let m = log_q wp +. fdot (to_f pv) x -. log_q wn -. fdot (to_f nv) x in
                if near m then add (Array.map2_exn pv nv ~f:Q.sub) (Q.div wn wp) m
            | _ -> ());
          (match mode with
          | Upper | Upper_compl ->
              let tq = match mode with Upper -> c | _ -> one_minus_c in
              if Q.gt tq Q.zero then
                List.iter qforms ~f:(fun q ->
                    let m = fdot (to_f q) x -. log_q tq in
                    if near m then add q tq m)
          | Lower_compl | Lower_direct -> ());
          let eqs = List.rev !eqs in
          let fb = Array.map x ~f:exp_q in
          let first =
            match
              Option.map (staged exps_stages (snap_solve_exps_prep ~values:exps_values) (snap_exps_order eqs))
                ~f:(fun back -> back fb)
            with
            | Some (r, taken, dropped, bits) ->
                log
                  (lazy
                    (sprintf
                       "[exp-templates] snap (exponent space): %d tight equations, %d taken, %d contradicting \
                        ones left out; largest number %d bits"
                       (List.length eqs) taken dropped bits));
                [ r ]
            | None ->
                log (lazy (sprintf "[exp-templates] snap (exponent space): no coprime base for %d equations" (List.length eqs)));
                []
          in
          let second =
            match
              Option.map (staged elim_stages snap_solve_prep (List.map eqs ~f:(fun (e, r, _) -> (e, r))))
                ~f:(fun back -> back fb)
            with
            | Some r -> [ r ]
            | None ->
                log (lazy "[exp-templates] snap (elimination): a number above its size guard");
                []
          in
          (* rational reconstruction: each parameter's rational with the
             smallest denominator within 10^-9 of it (continued fractions).
             It reaches a certificate pinned by ties of obligations with
             several terms, which no equation above fixes: the exact value
             (1/2)^x of a walk as a lower bound is a post-fixpoint whose base
             is a root of [1/3 t^-1 + 2/3 t = 1] and whose factor makes the
             boundary obligation [t <= 1/3 + 2/3 t^2] an equality *)
          let recon = Array.map fb ~f:(qsimplest ~rel:(Q.of_ints 1 1_000_000_000)) in
          (* the reconstruction's simple coordinates (denominator below 2^10,
             numerator below 2^16: a coordinate the seed leaves at a generic
             real has such a rational within 10^-9 of it with probability
             about 10^-3) fixed, and the others solved again for a strictly
             feasible point: a tie pins some templates (the lower bound's)
             while the others (its [u]) have room, which phase I's minimax
             point does not use *)
          let fixed =
            Array.map recon ~f:(fun q -> if Z.numbits (Q.den q) <= 10 && Z.numbits (Q.num q) <= 16 then Some q else None)
          in
          let fourth =
            if Array.for_all fixed ~f:Option.is_some || Array.for_all fixed ~f:Option.is_none then []
            else
              match refine_free fixed x with
              | Some r -> [ r ]
              | None -> []
          in
          first @ second @ [ recon ] @ fourth
        with Decline _ -> []
      in
      (* the first snapped candidate that passes, else the first failure *)
      let snap_check x : (Q.t array * Q.t list, string) Result.t option =
        let rec go first i = function
          | [] -> first
          | r :: rest -> (
              match check_r r with
              | Ok res ->
                  log (lazy (sprintf "[exp-templates] snapped candidate %d passes" i));
                  Some (Ok res)
              | Error w -> go (match first with None -> Some (Error w) | Some _ -> first) (i + 1) rest)
        in
        go None 1 (snap x)
      in
      (* sequential convex rounds when there are lower obligations, the
         tangents moved to the last point; one round otherwise *)
      let rounds = if List.is_empty lower_forms then 1 else 16 in
      (* the certificate, approximately: [ln t] is [sum_l basis_l * scale_l * ln r_l] *)
      let base_of x t i =
        let col = offs.(t) + i in
        Array.foldi basis ~init:0. ~f:(fun l acc bcol ->
            acc +. (Q.to_float bcol.(col) *. Z.to_float scale.(l) *. x.(l)))
      in
      (* the certificate record for a separate checker ([QflExpCert]): the
         form [mode_s], the parameters [r] (bases, then prefactors), the
         ranking function [rank] of the lower forms with [u = 1], and for
         the polynomial template [poly] its bases, centre, scales,
         monomials and coefficients *)
      let record ~mode_s ~(r : Q.t array) ~rank ~poly =
        QflExpCert.(
          let aff_row (a : aff) = qs (Array.append a.co [| a.k |]) in
          let bnd = function Some b -> q b | None -> Null in
          emit
            (O
               [
                 ("mode", S mode_s);
                 ("per_region", B per_region);
                 (* the system the stage read, for an input that is not a
                    .qhes file (a pGCL program translated to QFL) *)
                 ("system", S (QFL.Problem.str_of qfl));
                 ( "query",
                   O
                     [
                       ("pred", S (Ident.name_of_tvar query.name));
                       ("args", qs s0);
                       ("bound", q c);
                       ("strict", B query.strict);
                       (* a lower-bound query swaps the verdicts *)
                       ("kind", S (if lb then "lb" else "ub"));
                       (* a universal query: the point of its precondition
                          [args] is the instance at *)
                       ("witness", match forall_inst with Some (_, _, w) -> qs w | None -> Null);
                     ] );
                 ( "lattice",
                   O
                     (List.map reachable ~f:(fun f ->
                          ( Ident.name_of_tvar f,
                            L
                              (Array.to_list
                                 (Array.map (Hashtbl.find_exn int_tbl f) ~f:(function
                                   | Some d -> S (Z.to_string d)
                                   | None -> Null))) ))) );
                 ("cut", L (List.map cut ~f:(fun f -> S (Ident.name_of_tvar f))));
                 (* the requires domains of the cut equations ([null]: none),
                    rows [co, k] of [co . v + k <= 0] on the lattices: a
                    closed set the stage checked (the query's state in it,
                    every application from a state of it landing in it), to
                    which every leaf is restricted *)
                 ( "domains",
                   if List.for_all cut ~f:(fun f -> List.is_empty (pred_exn f).arg_constrs) then Null
                   else
                     O
                       (List.map cut ~f:(fun f ->
                            let n = n_of f in
                            (Ident.name_of_tvar f, L (List.map (domain ~dens:(dens f n) f) ~f:aff_row)))) );
                 (* the interval closed set when it restricts the pieces: per
                    cut equation a box [lo, hi] per coordinate ([null]: no
                    bound), or [null] for an equation no reached state is in *)
                 ( "boxes",
                   match !boxes_used with
                   | None -> Null
                   | Some x ->
                       O
                         (List.mapi cut ~f:(fun k f ->
                              ( Ident.name_of_tvar f,
                                match x.(k) with
                                | None -> Null
                                | Some bx -> L (Array.to_list (Array.map bx ~f:(fun (lo, hi) -> L [ bnd lo; bnd hi ])))
                              ))) );
                 (* the level split ([null] when none): per cut equation
                    [null] or [[i, b, d, kk]], the template pieces cut into
                    [v_i = b + j/d] ([j < kk]) and [v_i >= b + kk/d] *)
                 ( "levels",
                   if Array.for_all level_rec ~f:Option.is_none then Null
                   else
                     O
                       (List.mapi cut ~f:(fun k f ->
                            ( Ident.name_of_tvar f,
                              match level_rec.(k) with
                              | None -> Null
                              | Some (i, b, d, kk) ->
                                  L [ S (Int.to_string i); q b; S (Z.to_string d); S (Int.to_string kk) ] ))) );
                 ( "classes",
                   O
                     (List.mapi cut ~f:(fun k f ->
                          ( Ident.name_of_tvar f,
                            L
                              (List.mapi (Array.to_list classes.(k)) ~f:(fun gi (key, _, hull, value) ->
                                   O
                                     [
                                       ("hull", L (List.map hull ~f:aff_row));
                                       ( "template",
                                         match key with `T _ -> S (Int.to_string (tid k gi)) | `C _ -> Null );
                                       ("value", q value);
                                     ])) ))) );
                 ("params", qs (Array.sub r ~pos:0 ~len:nw));
                 ( "templates",
                   L
                     (List.mapi tmpls ~f:(fun t (k, gi) ->
                          O
                            ([ ("pred", S (Ident.name_of_tvar cuta.(k))); ("class", S (Int.to_string gi)) ]
                            @
                            match Option.map poly ~f:(fun f -> f t) with
                            | Some (tb, s0', sc, alphas, coef) ->
                                (* [(c / t^s0) * t^v * h((v - s0) / sc)] with [h] the
                                   sum of [coef_j * u^alphas_j] *)
                                [
                                  ( "poly",
                                    O
                                      [
                                        ("bases", qs tb);
                                        ("centre", qs s0');
                                        ("scales", qs sc);
                                        ("c", q c);
                                        ( "monomials",
                                          L
                                            (List.map (Array.to_list alphas) ~f:(fun a ->
                                                 L (List.map (Array.to_list a) ~f:(fun e -> S (Int.to_string e))))) );
                                        ("coef", qs coef);
                                      ] );
                                ]
                            | None ->
                                [
                                  ("u", q r.(nw + t));
                                  ( "exps",
                                    L
                                      (List.init tdim.(t) ~f:(fun i ->
                                           L
                                             (List.init nw ~f:(fun l ->
                                                  q (Q.mul basis.(l).(offs.(t) + i) (Q.of_bigint scale.(l))))))) );
                                ]))) );
                 (* with an exponential [u]: [psi] of template [t] is template
                    [t + psi_offset], and [lambda] the contraction factor *)
                 ( "expu",
                   if expu then O [ ("lambda", q expu_lambda); ("psi_offset", S (Int.to_string ntm0)) ] else Null );
                 ( "ranking",
                   match rank with
                   | None -> Null
                   | Some (y, roff) ->
                       L
                         (List.init ntm ~f:(fun t ->
                              qs (Array.sub y ~pos:roff.(t) ~len:(tdim.(t) + 1)))) );
               ]))
      in
      (* the polynomial template from the last candidate's bases: one
         template, every application a translation of it (the division by
         [t^v] then leaves a polynomial) *)
      let rec defer_p1 x why =
        (* kept once per query, and only for a candidate that is a
           pre-fixpoint whose bound misses the threshold: [h] starts from
           its bases, which say nothing when the candidate fails an
           obligation *)
        if
          poly_degree > 0 && is_plain_upper && ntm = 1 && Option.is_none !p1_pending
          && String.is_prefix why ~prefix:"the rounded candidate gives the bound"
        then p1_pending := Some (fun () -> try_p1 x)
      and try_p1 x =
        (
          let n = tdim.(0) in
          let translation ((ap : app), _) =
            if
              not
                (Array.for_alli ap.aargs ~f:(fun i a ->
                     Array.for_alli a.co ~f:(fun j q -> Q.equal q (if i = j then Q.one else Q.zero))))
            then None
            else Some (ap.w, Array.map ap.aargs ~f:(fun a -> a.k))
          in
          let cases =
            List.map !p1_cases ~f:(fun (_, region, tapps, c0) ->
                let ts = List.map tapps ~f:translation in
                if List.exists ts ~f:Option.is_none then None
                else Some { p1_region = region; p1_terms = List.filter_map ts ~f:Fn.id; p1_c0 = c0 })
          in
          if List.exists cases ~f:Option.is_none then (
            log (lazy "[exp-templates] polynomial template: an application that is not a translation");
            None)
          else
            let t =
              Array.init n ~f:(fun i -> qsimplest ~rel:(Q.of_ints 1 1_000_000) (exp_q (base_of x 0 i)))
            in
            let on_cert tb sc alphas coef =
              if certificate then
                record ~mode_s:"upper_polyexp" ~r:(Array.create ~len:(nw + ntm) Q.one) ~rank:None
                  ~poly:(Some (fun _ -> (tb, s0, sc, alphas, coef)))
            in
            match
              p1_prove ~on_cert ~log ~degree:poly_degree n t (List.filter_map cases ~f:Fn.id)
                (List.map !p1_pos ~f:snd) s0 c query.strict
            with
            | Ok desc -> Some desc
            | Error why ->
                log (lazy (sprintf "[exp-templates] polynomial template: %s" why));
                None)
      in
      (* a round is a function of its start [xs] alone: the seed solve is
         deterministic, the caches it shares with other rounds ([checked],
         the snapping's stages) only keep results, and [hints] is
         overwritten with a value of the round's point.  So when a round
         starts from a point an earlier round started from (bit for bit),
         the rounds from there repeat with that period, none of them
         passing (the earlier ones did not), and the round number only
         decides when they stop: whole periods are skipped, and the
         remaining rounds are the ones the full count would end with *)
      let started : (string, int) Hashtbl.t = Hashtbl.create (module String) in
      let start_key xs =
        String.concat ~sep:" " (Array.to_list (Array.map xs ~f:(fun y -> Int64.to_string (Int64.bits_of_float y))))
      in
      let rec iterate i xs =
        let key = start_key xs in
        let i =
          match Hashtbl.find started key with
          | Some j when i < rounds ->
              let p = i - j in
              let skip = p * ((rounds - i) / p) in
              if skip > 0 then
                log
                  (lazy
                    (sprintf "[exp-templates] seed round %d starts where round %d did: rounds %d to %d skipped" i j i
                       (i + skip - 1)));
              i + skip
          | _ -> i
        in
        Hashtbl.set started ~key ~data:i;
        match solve xs (cons @ List.map lower_forms ~f:(linearize xs)) with
        | Error (why, y, reached) ->
            (* no strictly feasible point: the tangents move to phase I's
               last point for the next round (sequential convex rounds on
               feasibility too); a point that is feasible up to the seed's
               precision (the threshold equal to the optimum leaves no
               interior) is still offered to the exact check and the
               snapping *)
            log (lazy (sprintf "[exp-templates] seed round %d: %s" i why));
            let near =
              if Float.(reached < 1e-6) then
                match check y with
                | Ok res -> Some res
                | Error _ -> (match snap_check y with Some (Ok res) -> Some res | _ -> None)
              else None
            in
            (match near with
            | Some res ->
                log (lazy "[exp-templates] the boundary candidate passes");
                (y, res)
            | None ->
                if i >= rounds || List.is_empty lower_forms || Array.exists y ~f:(Fn.non Float.is_finite) then
                  decline "%s" why
                else iterate (i + 1) y)
        | Ok x ->
        log (lazy (sprintf "[exp-templates] seed round %d: objective %g against %g" i (fdot fq x) target));
        (if (match mode with Upper -> true | Upper_compl | Lower_compl | Lower_direct -> false) && not expu then
           Array.iteri tmpla ~f:(fun t (k, gi) ->
               Hashtbl.set hints ~key:(per_region, k, gi)
                 ~data:(Array.init tdim.(t) ~f:(base_of x t), x.(nw + t))));
        match check x with
        | Ok res -> (x, res)
        | Error why -> (
            match snap_check x with
            | Some (Ok res) ->
                log (lazy "[exp-templates] the snapped candidate passes");
                (x, res)
            | snapped ->
                log
                  (lazy
                    (sprintf "[exp-templates] round %d: %s; snapped: %s" i why
                       (match snapped with None -> "none" | Some (Error w) -> w | Some (Ok _) -> "ok")));
                if i >= rounds then defer_p1 x why;
                if i >= rounds then decline "%s" why else iterate (i + 1) x)
      in
      (* the start of the seed: the origin (every base 1, every factor 1),
         except in the direct lower form with an exponential [u] ([expu]),
         which starts from the plain upper form's last seed on the same
         classes when there is one, for [theta]'s and [u]'s templates.  Why: its post-fixpoint obligations
         are reverse ones, linearised at the start, and a one-dimensional
         walk's [p t + q / t >= 1] has two branches, [t] below the least
         root or above 1; the tangent at [t = 1] keeps only the upper one,
         whereas a lower bound below an upper bound needs the lower one
         (Theorem BS: the upper bound's base selects the convex branch).
         The direct lower form on a level split starts there too, from the
         plain upper form on the same split (tried just before it, on the
         same classes): from the origin its tangents kept the upper branch
         of [3/8 r + 1/(8 r) + ... >= 1] for two walks whose lower bound
         needs [r] below [2 - sqrt 3], and phase I stalled; from the upper
         seed it answers.  Only a start: the exact check decides. *)
      let from_upper_seed = expu || (Option.is_some levels && Poly.equal mode Lower_direct) in
      let start =
        let z = Array.create ~len:nx 0. in
        if not from_upper_seed then z
        else
          let target = Array.create ~len:na 0. in
          let found = ref false in
          Array.iteri tmpla ~f:(fun t (k, gi) ->
              match Hashtbl.find hints (per_region, k, gi) with
              | None -> ()
              | Some (lbs, lf) ->
                  found := true;
                  Array.iteri lbs ~f:(fun i b -> if i < tdim.(t) then target.(offs.(t) + i) <- b);
                  z.(nw + t) <- lf);
          if not !found then z
          else
            (* least squares for the log-base parameters: [ln t = C w], [C]'s
               column [l] being [basis_l * scale_l] *)
            let col l = Array.map basis.(l) ~f:(fun q -> Q.to_float q *. Z.to_float scale.(l)) in
            let cols = Array.init nw ~f:col in
            let m = Array.init nw ~f:(fun l -> Array.init nw ~f:(fun l' -> fdot cols.(l) cols.(l'))) in
            let rhs = Array.init nw ~f:(fun l -> fdot cols.(l) target) in
            (match if nw = 0 then Some [||] else fsolve m rhs with
            | Some w when Array.for_all w ~f:Float.is_finite ->
                Array.iteri w ~f:(fun l x -> z.(l) <- Float.max (-.box) (Float.min box x))
            | _ -> ());
            if Array.for_all z ~f:Float.is_finite then z else Array.create ~len:nx 0.
      in
      (* the lower forms' ranking supermartingale: an affine [r_t] per
         template class and a constant [r_C] per constant class, from a
         linear program over the generators of every case (rows [g . y + h
         <= 0]); the equalities forced by opposite homogeneous rows are
         eliminated by a null-space basis, a strictly feasible point is
         sought by the log-barrier phase I, and the point found, doubled
         (which leaves every homogeneous row and every [r_C >= value] row
         satisfied and gives each ranking row a margin of 1), is checked
         exactly *)
      let ranking () =
        let cconsts =
          List.concat_mapi cut ~f:(fun k _ ->
              List.filter_mapi (Array.to_list classes.(k)) ~f:(fun gi (key, _, _, value) ->
                  match key with `C _ -> Some ((k, gi), value) | `T _ -> None))
        in
        let roff = Array.of_list (List.folding_map (Array.to_list tdim) ~init:0 ~f:(fun acc d -> (acc + d + 1, acc))) in
        let nt = Array.fold tdim ~init:0 ~f:(fun acc d -> acc + d + 1) in
        let ny = nt + List.length cconsts in
        let cvar k gi =
          match List.findi cconsts ~f:(fun _ ((k', gi'), _) -> k = k' && gi = gi') with
          | Some (i, _) -> nt + i
          | None -> decline "lower: no constant class"
        in
        let rows = ref [] in
        let row () = qzeros ny in
        let add_r g t (v : Q.t array) ~ray sg =
          Array.iteri v ~f:(fun i x -> g.(roff.(t) + i) <- Q.add g.(roff.(t) + i) (Q.mul sg x));
          if not ray then g.(roff.(t) + tdim.(t)) <- Q.add g.(roff.(t) + tdim.(t)) sg
        in
        List.iter !rcases ~f:(fun (_, self, (g : gens), tapps, capps) ->
            let one ~ray v =
              let r = row () in
              List.iter tapps ~f:(fun ((ap : app), t') ->
                  let succ = Array.map ap.aargs ~f:(fun a -> if ray then qdot a.co v else aff_eval a v) in
                  add_r r t' succ ~ray ap.w);
              if not ray then
                List.iter capps ~f:(fun (w, k', gi) -> let i = cvar k' gi in r.(i) <- Q.add r.(i) w);
              add_r r self v ~ray Q.minus_one;
              rows := (r, if ray then Q.zero else Q.one) :: !rows
            in
            List.iter g.vertices ~f:(one ~ray:false);
            List.iter g.rays ~f:(one ~ray:true));
        Array.iteri pieces ~f:(fun k ps ->
            Array.iteri ps ~f:(fun j ((l : leaf), (g : gens)) ->
                if has_apps l then (
                  let t = tid k (class_of k j) in
                  List.iter g.vertices ~f:(fun v ->
                      let r = row () in
                      add_r r t v ~ray:false Q.minus_one;
                      rows := (r, Q.zero) :: !rows);
                  List.iter g.rays ~f:(fun d ->
                      let r = row () in
                      add_r r t d ~ray:true Q.minus_one;
                      rows := (r, Q.zero) :: !rows))));
        List.iteri cconsts ~f:(fun i (_, value) ->
            let r = row () in
            r.(nt + i) <- Q.minus_one;
            rows := (r, value) :: !rows);
        let rows = !rows in
        let homog = List.filter_map rows ~f:(fun (g, h) -> if Q.equal h Q.zero then Some g else None) in
        let rec fb eqs =
          let basis = nullspace eqs ny in
          let proj g = Array.of_list (List.map basis ~f:(fun b -> qdot g b)) in
          let projected =
            List.filter_map homog ~f:(fun g -> let p = proj g in if qis_zero_vec p then None else Some (g, primitive p))
          in
          match
            List.find projected ~f:(fun (_, p) -> List.exists projected ~f:(fun (_, p') -> qvec_equal p' (qneg_vec p)))
          with
          | Some (g, _) -> fb (g :: eqs)
          | None -> basis
        in
        let basis = Array.of_list (fb []) in
        let nz = Array.length basis in
        let proj g = Array.map basis ~f:(fun b -> qdot g b) in
        let rows_z = List.map rows ~f:(fun (g, h) -> (proj g, h)) in
        if List.exists rows_z ~f:(fun (g, h) -> qis_zero_vec g && Q.gt h Q.zero) then
          decline "lower: no ranking supermartingale (a case without room)";
        let rows_z = List.filter rows_z ~f:(fun (g, _) -> not (qis_zero_vec g)) in
        let lbox = 1e6 in
        let cons1 =
          List.map rows_z ~f:(fun (g, h) -> { gs = [| Array.append (to_f g) [| -1. |] |]; hs = [| Q.to_float h |] })
          @ List.concat_map (List.range 0 nz) ~f:(fun i ->
                let e sg = Array.init (nz + 1) ~f:(fun j -> if j = i then sg else 0.) in
                [ { gs = [| e 1. |]; hs = [| -.lbox |] }; { gs = [| e (-1.) |]; hs = [| -.lbox |] } ])
        in
        let worst0 = List.fold rows_z ~init:0. ~f:(fun acc (_, h) -> Float.max acc (Q.to_float h)) in
        let z =
          barrier
            ~obj:(Array.init (nz + 1) ~f:(fun i -> if i = nz then 1. else 0.))
            ~cons:cons1
            ~stop:(fun y -> Float.(y.(nz) < -1e-6))
            (Array.append (Array.create ~len:nz 0.) [| worst0 +. 1. |])
        in
        if Float.(z.(nz) >= 0.) then decline "lower: no ranking supermartingale found (phase I reached %g)" z.(nz);
        let y =
          Array.foldi basis ~init:(qzeros ny) ~f:(fun l acc b ->
              let zl = Q.mul (Q.of_int 2) (Q.of_float z.(l)) in
              Array.mapi acc ~f:(fun i x -> Q.add x (Q.mul zl b.(i))))
        in
        if List.exists rows ~f:(fun (g, h) -> Q.gt (Q.add (qdot g y) h) Q.zero) then
          decline "lower: the ranking supermartingale fails its exact check";
        log (lazy (sprintf "[exp-templates] ranking supermartingale: %d rows, %d unknowns" (List.length rows) nz));
        (y, roff)
      in
      let is_unit_row j (a : aff) = Array.for_alli a.co ~f:(fun j' q -> Q.equal q (if j = j' then Q.one else Q.zero)) in
      (* [p1_system what i src]: the cases [src] (template, region,
         applications with their template, constant) and the template
         pieces projected onto coordinate [i], and the templates whose pieces
         hold [s0], and the projection itself; [what] names the form in a
         refusal *)
      let p1_system what i src =
        let n = tdim.(0) in
        if not (Array.for_all tdim ~f:(fun d -> d = n)) || i >= n then
          decline "polynomial %s template: equations of different arities" what;
        (* the integer states (and the lower form's monotonicity step [x ->
           x + 1]) need every template's coordinates on the integers *)
        Array.iter tmpla ~f:(fun (k, _) ->
            match Hashtbl.find int_tbl cuta.(k) with
            | Some a when Array.for_all a ~f:(function Some d -> Z.equal d Z.one | None -> false) -> ()
            | _ -> decline "polynomial %s template: a coordinate not on the integers" what);
        let translation ((ap : app), t') =
          if Array.length ap.aargs = n && Array.for_alli ap.aargs ~f:is_unit_row then Some (ap.w, ap.aargs.(i).k, t') else None
        in
        (* the region's projection onto coordinate [i], as a region of one
           coordinate; [None] when empty *)
        let project (region : aff list) : aff list option =
          Option.map (generators n region) ~f:(fun (g : gens) ->
              let vs = List.map g.vertices ~f:(fun v -> v.(i)) in
              let lo =
                if List.exists g.rays ~f:(fun r -> Q.lt r.(i) Q.zero) then None
                else List.min_elt vs ~compare:Q.compare
              in
              let hi =
                if List.exists g.rays ~f:(fun r -> Q.gt r.(i) Q.zero) then None
                else List.max_elt vs ~compare:Q.compare
              in
              List.filter_opt
                [ Option.map lo ~f:(fun l -> { co = [| Q.minus_one |]; k = l });
                  Option.map hi ~f:(fun h -> { co = [| Q.one |]; k = Q.neg h }) ])
        in
        let cases =
          List.filter_map src ~f:(fun (self, region, tapps, c0) ->
              let ts = List.map tapps ~f:translation in
              if List.exists ts ~f:Option.is_none then
                decline "polynomial %s template: an application that is not a translation" what;
              Option.map (project region) ~f:(fun region ->
                  { l_self = self; l_region = region; l_terms = List.filter_map ts ~f:Fn.id; l_c0 = c0 }))
        in
        let pos = List.filter_map !p1_pos ~f:(fun (t, region) -> Option.map (project region) ~f:(fun r -> (t, r))) in
        let at_s0 =
          List.filter_map !p1_pos ~f:(fun (t, region) ->
              if fst tmpla.(t) = k0 && in_region region s0 then Some t else None)
          |> List.dedup_and_sort ~compare:Int.compare
        in
        (n, cases, pos, at_s0, project)
      in
      (* the polynomial lower template ([poly_lower]): [eta'_k = q_k(x) t^x]
         with one shared base on the cases collected above, [u = 1] and the
         ranking supermartingale above ([p1l_prove] says what is checked).
         [x] is coordinate [i] of every equation (all of one arity): each
         template is a function of that coordinate alone, the base of every
         other coordinate being 1, so a case's obligation, divided by [t^x],
         is a polynomial in [x] whatever the other coordinates are, and it is
         required on the projection of the case's region onto [x] (a
         superset of the case's states, so sufficient; at a bounded
         projection's integers it is the obligation at every state over
         them, exactly, the exact term kept).  Every application must be a
         translation in every coordinate.  With one coordinate this is the
         template of one coordinate per equation; with several it is tried on
         level splits, where each level fixes the split coordinate *)
      let try_p1_lower i =
        let n, cases, pos, at_s0, project = p1_system "lower" i !p1l_cases in
        (* the plain upper form's seed bases on these classes, after the
           harmonic roots -- only from a class that some application enters
           with a step along [x] (an argument other than [x + 0]).  Why: a
           class that no application enters along [x] has its values at
           different [x] tied to each other by no obligation of the seed (its
           [x]-slices are each bounded below by other classes only, or move
           only within a slice), and the seed's objective reads [s0] alone, so
           the seed leaves its base along [x] undetermined and the log-barrier
           drifts along it: log-bases of about 14142 and 1279-1806 were
           observed (a level entered only at the start; a level that no
           transition moves along [x]), giving integer bases of 556-6142
           digits whose exact rows [t^x] never finished.  Such a hint says
           nothing about the value; the harmonic roots and the other hints are
           unaffected, and every certificate is still checked exactly. *)
        let entered_along_x t =
          List.exists !p1l_cases ~f:(fun (_, _, tapps, _) ->
              List.exists tapps ~f:(fun ((ap : app), t') ->
                  t' = t
                  && (Array.length ap.aargs <= i
                     || not (is_unit_row i ap.aargs.(i) && Q.equal ap.aargs.(i).k Q.zero))))
        in
        let extra =
          Array.to_list tmpla
          |> List.filter_mapi ~f:(fun t (k, gi) ->
                 Option.bind (Hashtbl.find hints (per_region, k, gi)) ~f:(fun (lbs, _) ->
                     let taken = entered_along_x t in
                     log
                       (lazy
                         (sprintf "[exp-templates] polynomial lower template: seed hint of %s[class %d]%s: log-bases (%s); its pieces on x: %s"
                            (Ident.name_of_tvar cuta.(k)) gi
                            (if taken then "" else " (not taken: no application enters it along x)")
                            (String.concat ~sep:", " (Array.to_list (Array.map lbs ~f:(sprintf "%g"))))
                            (String.concat ~sep:" "
                               (List.filter_map !p1_pos ~f:(fun (t', region) ->
                                    if t' <> t then None
                                    else
                                      Some
                                        (match Option.bind (project region) ~f:int_interval with
                                        | None -> "empty"
                                        | Some (l, h) ->
                                            sprintf "[%s, %s]"
                                              (Option.value_map l ~default:"-inf" ~f:Z.to_string)
                                              (Option.value_map h ~default:"inf" ~f:Z.to_string)))))));
                     if taken then Some (qsimplest ~rel:(Q.of_ints 1 1_000_000) (exp_q lbs.(i))) else None))
        in
        let rank = ranking () in
        (* a lower bound above [c] answers the query: [X s0 >= c] needs
           [eta'(s0) >= c], [X s0 > c] and the refutation of [X s0 <= c] need
           [eta'(s0) > c] *)
        let strict = Bool.equal lb query.strict in
        match
          p1l_prove ~log ~degree:poly_degree_lower ntm cases pos at_s0 s0.(i) c strict extra
        with
        | Error why ->
            log (lazy (sprintf "[exp-templates] %s" why));
            None
        | Ok (t, coefs) ->
            let deg = poly_degree_lower in
            (if certificate then
               (* [(c / t^0) t^x h(x)], [h = q_k / c]; base 1, exponent 0 in
                  every other coordinate *)
               record ~mode_s:"lower_polyexp" ~r:(Array.create ~len:(nw + ntm) Q.one) ~rank:(Some rank)
                 ~poly:
                   (Some
                      (fun k ->
                        ( Array.init n ~f:(fun j -> if j = i then t else Q.one),
                          Array.create ~len:n Q.zero,
                          Array.create ~len:n Q.one,
                          Array.init (deg + 1) ~f:(fun j -> Array.init n ~f:(fun j' -> if j' = i then j else 0)),
                          Array.map coefs.(k) ~f:(fun q -> Q.div q c) ))));
            let qstr cf =
              String.concat ~sep:" + "
                (List.filter_mapi (Array.to_list cf) ~f:(fun j q ->
                     if Q.equal q Q.zero then None
                     else Some (if j = 0 then Q.to_string q else sprintf "%s*x^%d" (Q.to_string q) j)))
            in
            let bound =
              match at_s0 with
              | k :: _ ->
                  Q.mul (Array.foldi coefs.(k) ~init:Q.zero ~f:(fun j acc q -> Q.add acc (Q.mul q (qpow s0.(i) j))))
                    (qpow t (to_int_exn_p1 s0.(i)))
              | [] -> Q.zero
            in
            Some
              (sprintf
                 "polynomial-exponential post-fixpoint under a ranking supermartingale (one base %s shared by %d templates, degree %d%s, exact rational check, eta' <= 1 decided by Z3), bound %s: %s"
                 (Q.to_string t) ntm deg
                 (if n > 1 then sprintf ", x = coordinate %d%s" i
                      (match levels with Some (li, kk) -> sprintf ", %d levels of coordinate %d" kk li | None -> "")
                  else "")
                 (float_of_q_approx bound)
                 (String.concat ~sep:"; "
                    (List.mapi (Array.to_list tmpla) ~f:(fun k (e, gi) ->
                         sprintf "%s%s(x) >= (%s) * %s^x" (Ident.name_of_tvar cuta.(e))
                           (if per_region then sprintf "[class %d]" gi else "")
                           (qstr coefs.(k)) (Q.to_string t)))))
      in
      (* the coordinate [x]: the only one of an equation of one coordinate;
         on a level split, each coordinate other than the split one *)
      let p1l_coords =
        match levels with
        | None -> if Array.for_all tdim ~f:(fun d -> d = 1) then [ 0 ] else []
        | Some (li, _) -> if ntm > 0 then List.filter (List.init tdim.(0) ~f:Fn.id) ~f:(fun j -> j <> li) else []
      in
      if
        poly_degree_lower > 0 && Poly.equal mode Lower_direct && (not expu)
        && Option.is_none !p1l_pending
        && ntm > 0
        && not (List.is_empty p1l_coords)
      then
        p1l_pending :=
          Some
            (fun () ->
              List.find_map p1l_coords ~f:(fun i ->
                  try try_p1_lower i
                  with exn when not (Common.Timer.is_async exn) ->
                    log
                      (lazy
                        (sprintf "[exp-templates] polynomial lower template: %s"
                           (match exn with Decline why -> why | _ -> Exn.to_string exn)));
                    None));
      (* the polynomial upper template ([p1u_prove]): [theta_k = q_k(x) t^x]
         with one shared base on the plain upper form's cases, [x] the only
         coordinate of a system of one integer coordinate, or on a level
         split each coordinate other than the split one in turn (as for the
         lower template).  Queued from the system's shape alone, with no
         candidate: the bases are the harmonic equations' rational roots, so
         a walk restarted after a kill, whose value has a polynomial factor
         on every restart level and therefore lies outside every exponential
         form, is answered at its value.  Why the projection onto [x] is
         sound on a level split: [theta] reads [x] alone, every application
         is a translation whose target piece is fixed by its case, and each
         case is checked at every point of its region's projection onto
         [x], a superset of the [x] its states take, so the pre-fixed-point
         rows checked imply those at every state of the region.  The
         query's state in an exact piece too: that piece's constant must
         answer the query as well, the candidate there being the largest
         value of the pieces holding it *)
      let try_p1_upper i =
        let n, cases, pos, at_s0, _ = p1_system "upper" i !p1_cases in
        if not (List.for_all exact_at_s0 ~f:below_c) then
          decline "polynomial upper template: an exact piece at the query's state misses the threshold";
        (* an upper bound below [c] answers the query: [X s0 <= c] and the
           refutation of [X s0 > c] need [theta(s0) <= c], [X s0 < c] and the
           refutation of [X s0 >= c] need [theta(s0) < c] *)
        let strict = not (Bool.equal lb query.strict) in
        match p1u_prove ~log ~degree:poly_degree_upper ntm cases pos at_s0 s0.(i) c strict with
        | Error why ->
            log (lazy (sprintf "[exp-templates] %s" why));
            None
        | Ok (t, coefs) ->
            let deg = poly_degree_upper in
            (if certificate then
               (* [(c / t^0) t^x h(x)], [h = q_k / c]; base 1, exponent 0 in
                  every other coordinate *)
               record ~mode_s:"upper_polyexp" ~r:(Array.create ~len:(nw + ntm) Q.one) ~rank:None
                 ~poly:
                   (Some
                      (fun k ->
                        ( Array.init n ~f:(fun j -> if j = i then t else Q.one),
                          Array.create ~len:n Q.zero,
                          Array.create ~len:n Q.one,
                          Array.init (deg + 1) ~f:(fun j -> Array.init n ~f:(fun j' -> if j' = i then j else 0)),
                          Array.map coefs.(k) ~f:(fun q -> Q.div q c) ))));
            let qstr cf =
              String.concat ~sep:" + "
                (List.filter_mapi (Array.to_list cf) ~f:(fun j q ->
                     if Q.equal q Q.zero then None
                     else Some (if j = 0 then Q.to_string q else sprintf "%s*x^%d" (Q.to_string q) j)))
            in
            let bound =
              List.fold at_s0 ~init:Q.zero ~f:(fun acc k ->
                  Q.max acc
                    (Q.mul
                       (Array.foldi coefs.(k) ~init:Q.zero ~f:(fun j acc q -> Q.add acc (Q.mul q (qpow s0.(i) j))))
                       (qpow t (to_int_exn_p1 s0.(i)))))
            in
            Some
              (sprintf
                 "polynomial-exponential pre-fixpoint (one base %s shared by %d templates, degree %d%s, identities on the unbounded cases, exact rational check, theta >= 0 decided by root isolation), bound %s: %s"
                 (Q.to_string t) ntm deg
                 (if n > 1 then sprintf ", x = coordinate %d%s" i
                      (match levels with Some (li, kk) -> sprintf ", %d levels of coordinate %d" kk li | None -> "")
                  else "")
                 (float_of_q_approx bound)
                 (String.concat ~sep:"; "
                    (List.mapi (Array.to_list tmpla) ~f:(fun k (e, gi) ->
                         sprintf "%s%s(x) <= (%s) * %s^x" (Ident.name_of_tvar cuta.(e))
                           (if per_region then sprintf "[class %d]" gi else "")
                           (qstr coefs.(k)) (Q.to_string t)))))
      in
      if
        poly_degree_upper > 0 && is_plain_upper
        && Option.is_none !p1u_pending
        && ntm > 0
        && not (List.is_empty p1l_coords)
      then
        p1u_pending :=
          Some
            (fun () ->
              List.find_map p1l_coords ~f:(fun i ->
                  try try_p1_upper i
                  with exn when not (Common.Timer.is_async exn) ->
                    log
                      (lazy
                        (sprintf "[exp-templates] polynomial upper template: %s"
                           (match exn with Decline why -> why | _ -> Exn.to_string exn)));
                    None));
      if from_upper_seed && Array.exists start ~f:(fun y -> Float.(y <> 0.)) then
        log (lazy "[exp-templates] the seed starts from the plain upper form's seed");
      let x, (r, bounds) = iterate 1 start in
      let rank = if lower && not expu then Some (ranking ()) else None in
      if certificate then
        record
          ~mode_s:
            (match mode with
            | Upper -> "upper"
            | Upper_compl -> "upper_compl"
            | Lower_compl -> "lower_compl"
            | Lower_direct -> "lower_direct")
          ~r ~rank ~poly:None;
      (* the certificate, approximately: [ln t] is [sum_l basis_l * scale_l * ln r_l] *)
      let base t i =
        let col = offs.(t) + i in
        Array.foldi basis ~init:0. ~f:(fun l acc bcol ->
            acc +. (Q.to_float bcol.(col) *. Z.to_float scale.(l) *. log_q r.(l)))
      in
      let desc =
        String.concat ~sep:"; "
          (List.mapi tmpls ~f:(fun t (k, gi) ->
               let p = pred_exn cuta.(k) in
               sprintf "%s%s%s(%s) %s %s%s" (if t >= ntm0 then "u: " else "") (Ident.name_of_tvar cuta.(k))
                 (if per_region then sprintf "[class %d]" gi else "")
                 (String.concat ~sep:"," (List.map p.args ~f:(fun (x, _) -> Ident.name_of_tvar x)))
                 (match mode with Upper -> "<=" | Upper_compl | Lower_compl -> "= 1 -" | Lower_direct -> ">=")
                 (float_of_q_approx r.(nw + t))
                 (String.concat
                    (List.mapi p.args ~f:(fun i (x, _) ->
                         sprintf " * %.9g^%s" (Float.exp (base t i)) (Ident.name_of_tvar x))))))
      in
      ignore x;
      sprintf "exponential %s%s (%s, exact rational check), bound %s: %s"
        (mode_name mode) (if expu then " with an exponential u" else "")
        (if per_region then "per region" else "per equation")
        (match bounds with [] -> "exact" | b :: _ -> float_of_q_approx b)
        desc
    in
    (* the upper forms on every shape first, then the lower ones, the
       direct lower form with an exponential [u] last *)
    let tries =
      List.concat_map shapes ~f:(fun per_region ->
          (per_region, Upper, false) :: (if complement then [ (per_region, Upper_compl, false) ] else []))
      @
      if lower then
        List.concat_map shapes ~f:(fun per_region ->
            [ (per_region, Lower_compl, false); (per_region, Lower_direct, false) ])
        @ List.map shapes ~f:(fun per_region -> (per_region, Lower_direct, true))
      else []
    in
    (* a per-region attempt whose classes are those of the per-equation
       attempt (one class of template pieces in every equation) is the same
       computation: it is skipped when the per-equation attempt of its form
       comes first, with that attempt's outcome *)
    let one_class =
      Array.for_all pieces ~f:(fun ps ->
          List.length
            (List.dedup_and_sort ~compare:String.compare
               (List.filter_map (Array.to_list ps) ~f:(fun ((l : leaf), _) ->
                    if has_apps l then Some (region_key l) else None)))
          <= 1)
    in
    let tries =
      if not one_class then tries
      else
        List.filter tries ~f:(fun (per_region, mode, expu) ->
            not
              (per_region
              && List.exists tries ~f:(fun (pr, m, e) -> (not pr) && Poly.equal m mode && Bool.equal e expu)))
    in
    (* the level splits, after every other form and the polynomial ones:
       per number of levels (growing), per coordinate, the plain upper form
       and the direct lower form with [u = 1], all per region.  The numbers
       of levels: 4 suffices for two walks whose second coordinate must stay
       positive, 16 for a start within 11 steps of the walk's exit, 64 for a
       lower bound within 0.1% of a value that exceeds its exponential near
       the exit by a factor [1 + phi^(-x)].  64 levels only when every cut
       equation has one coordinate: with two or more, the levels of one
       coordinate are each a ray of the others, and on two walks of Wang et
       al. an attempt with 64 levels of either coordinate took 30 to 65 s
       without an answer.  The coordinates in the order of the query state's distance
       to the least value [b] its equation's template pieces allow (a
       coordinate with no such bound last; ties by index): the solution
       leaves the interior's exponential next to the exit that is near, so
       the split there is the one that can answer, and it is tried first
       (two walks from [x = 1000], [y = 10] whose [y] must stay positive
       need the levels of [y]) *)
    let level_tries =
      if not (List.mem shapes true ~equal:Bool.equal) then []
      else
        let maxdim = Array.fold dims ~init:0 ~f:Int.max in
        let dist i =
          if i >= dims.(k0) then None
          else
            let tps = List.filter (Array.to_list pieces.(k0)) ~f:(fun ((l : leaf), _) -> has_apps l) in
            if
              List.is_empty tps
              || not (List.for_all tps ~f:(fun (_, g) -> List.for_all g.rays ~f:(fun r -> Q.geq r.(i) Q.zero)))
            then None
            else
              List.concat_map tps ~f:(fun (_, g) -> List.map g.vertices ~f:(fun v -> v.(i)))
              |> List.min_elt ~compare:Q.compare
              |> Option.map ~f:(fun b -> Q.sub s0.(i) b)
        in
        let coords =
          List.stable_sort (List.init maxdim ~f:Fn.id) ~compare:(fun i j ->
              match (dist i, dist j) with
              | Some a, Some b -> Q.compare a b
              | Some _, None -> -1
              | None, Some _ -> 1
              | None, None -> 0)
        in
        List.concat_map (if maxdim <= 1 then [ 4; 16; 64 ] else [ 4; 16 ]) ~f:(fun kk ->
            List.concat_map coords ~f:(fun i ->
                (Some (i, kk), Upper) :: (if lower then [ (Some (i, kk), Lower_direct) ] else [])))
    in
    let level_tries = ref level_tries in
    let started = Common.Clock.now_s () in
    let rec portfolio errs = function
      | [] when Option.is_none !p1_pending && Option.is_none !p1u_pending && Option.is_none !p1l_pending
                && not (List.is_empty !level_tries) ->
          let lt = !level_tries in
          level_tries := [];
          (* the polynomial lower and upper templates queued by the splits'
             attempts, each with the verdict its certificate gives, in the
             order they were queued; run once every split has been
             tried.  Why after, not right after each split: the templates'
             tries (the identities on each base, then the slack retry with
             its Z3 refutations) took 17 s of the 37 s on a coupon collector
             whose answer came from a later split's attempt, and pushed that
             answer past the time limit on the 500-step instance; the files
             they answer have splits that all decline within seconds.  The
             set of tries is the same; only their order changes. *)
          let deferred = ref [] in
          let rec run_deferred errs = function
            | [] -> portfolio errs []
            | (f, verdict) :: rest -> (
                match f () with
                | Some desc -> Ok (verdict, desc)
                | None -> run_deferred errs rest)
          in
          let rec go errs = function
            | [] ->
                if !saturation_skips > 0 then
                  log
                    (lazy
                      (sprintf "[exp-templates] level saturation: %d attempts skipped" !saturation_skips));
                run_deferred errs (List.rev !deferred)
            | (levels, mode) :: rest
              when level_saturation_skip
                   && (match Hashtbl.find saturated (fst (Option.value_exn levels)) with
                      | Some k0 -> k0 < snd (Option.value_exn levels)
                      | None -> false) ->
                let i, kk = Option.value_exn levels in
                let k0 = Hashtbl.find_exn saturated i in
                incr saturation_skips;
                log
                  (lazy
                    (sprintf
                       "[exp-templates] level saturation: skipping %s (per region, %d levels of coordinate %d), the same split as %d levels"
                       (mode_name mode) kk i k0));
                go
                  (sprintf "%slevels %d of coordinate %d: the same split as %d levels"
                     (match mode with Lower_direct -> "lower direct " | _ -> "")
                     kk i k0
                  :: errs)
                  rest
            | (levels, mode) :: rest -> (
                let i, kk = Option.value_exn levels in
                (match Hashtbl.find saturated i with
                | Some k0 when k0 < kk -> Common.ActCensus.note "qfl.exp_templates.level_saturation_skip"
                | _ -> ());
                log
                  (lazy
                    (sprintf "[exp-templates] trying %s (per region, %d levels of coordinate %d) at %.1f s"
                       (mode_name mode) kk i (Common.Clock.now_s () -. started)));
                try
                  Ok
                    ( (if Bool.equal (is_lower mode) lb then `Valid else `Invalid),
                      try attempt ?levels ~per_region:true ~mode ~expu:false ()
                      with exn when not (Common.Timer.is_async exn) -> (
                        match exn with Decline _ -> raise exn | _ -> raise (Decline (Exn.to_string exn))) )
                with Decline why -> (
                  let errs =
                    sprintf "%slevels %d of coordinate %d: %s"
                      (match mode with Lower_direct -> "lower direct " | _ -> "")
                      kk i why
                    :: errs
                  in
                  (* the polynomial upper and lower templates on this split
                     (queued by the attempt on a system of two or more
                     coordinates) are set aside, so that the next split's
                     attempt can queue its own; all run after the last
                     split *)
                  Option.iter !p1u_pending ~f:(fun f ->
                      deferred := (f, if lb then `Invalid else `Valid) :: !deferred);
                  p1u_pending := None;
                  Option.iter !p1l_pending ~f:(fun f ->
                      deferred := (f, if lb then `Valid else `Invalid) :: !deferred);
                  p1l_pending := None;
                  go errs rest))
          in
          go errs lt
      | [] when Option.is_some !p1_pending -> (
          let f = Option.value_exn !p1_pending in
          p1_pending := None;
          match f () with Some desc -> Ok (`Valid, desc) | None -> portfolio errs [])
      | [] when Option.is_some !p1u_pending -> (
          let f = Option.value_exn !p1u_pending in
          p1u_pending := None;
          match f () with Some desc -> Ok ((if lb then `Invalid else `Valid), desc) | None -> portfolio errs [])
      | [] when Option.is_some !p1l_pending -> (
          let f = Option.value_exn !p1l_pending in
          p1l_pending := None;
          match f () with Some desc -> Ok ((if lb then `Valid else `Invalid), desc) | None -> portfolio errs [])
      | [] -> Error (String.concat ~sep:"; " (List.rev errs))
      | (per_region, mode, expu) :: rest -> (
          let attempt () =
            log
              (lazy
                (sprintf "[exp-templates] trying %s%s (%s) at %.1f s" (mode_name mode)
                   (if expu then " with an exponential u" else "")
                   (if per_region then "per region" else "per equation")
                   (Common.Clock.now_s () -. started)));
            (* a failure of one form (numerical or otherwise) is that form's
               refusal; the next form is still tried *)
            try attempt ~per_region ~mode ~expu () with exn when not (Common.Timer.is_async exn) -> (
              match exn with Decline _ -> raise exn | _ -> raise (Decline (Exn.to_string exn)))
          in
          try Ok ((if Bool.equal (is_lower mode) lb then `Valid else `Invalid), attempt ())
          with Decline why ->
            let name =
              (match mode with
              | Upper -> ""
              | Upper_compl -> "complement "
              | Lower_compl -> "lower complement "
              | Lower_direct -> "lower direct ")
              ^ (if expu then "exponential u " else "")
              ^ if per_region then "per region" else "per equation"
            in
            portfolio ((name ^ ": " ^ why) :: errs) rest)
    in
    portfolio [] tries
  with
  | Decline why -> Error why
  | exn when not (Common.Timer.is_async exn) -> Error (Exn.to_string exn)
