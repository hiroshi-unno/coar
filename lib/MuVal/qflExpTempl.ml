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
          piv := (rows.(!r), c) :: !piv;
          incr r
  done;
  List.rev !piv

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
    if List.is_empty vertices then None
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

(* [dnf ~ints params n ~pos phi]: the closures of the regions where [phi]
   (if [pos]) or its negation (if not) holds, as a disjunction of
   conjunctions of [aff <= 0].  Each disjunct's closure contains the states
   of the disjunct, and the disjuncts cover the formula, so an obligation
   checked over every disjunct holds wherever the formula does.  The
   coordinates [i] with [ints.(i)] take integer values only; a constraint
   on such coordinates alone is tightened to the same integer points
   ([tighten]): a strict one then excludes its boundary. *)
let rec dnf ~ints params n ~pos (phi : Formula.t) : aff list list =
  let dnf = dnf ~ints in
  match phi with
  | Formula.Atom (Atom.True _, _) -> if pos then [ [] ] else []
  | Formula.Atom (Atom.False _, _) -> if pos then [] else [ [] ]
  | Formula.Atom (Atom.App (Predicate.Psym sym, [ t1; t2 ], _), _) -> (
      let d () = aff_add (aff_of params n t1) (aff_neg (aff_of params n t2)) in
      let mk ~strict c =
        if Array.for_alli c.co ~f:(fun i x -> Q.equal x Q.zero || ints.(i)) then tighten ~strict c else c
      in
      (* t1 <= t2 (or t1 < t2), t1 >= t2 (or t1 > t2) *)
      let le ~strict = [ [ mk ~strict (d ()) ] ] in
      let ge ~strict = [ [ mk ~strict (aff_neg (d ())) ] ] in
      match sym with
      | T_real.RLeq | T_int.Leq -> if pos then le ~strict:false else ge ~strict:true
      | T_real.RLt | T_int.Lt -> if pos then le ~strict:true else ge ~strict:false
      | T_real.RGeq | T_int.Geq -> if pos then ge ~strict:false else le ~strict:true
      | T_real.RGt | T_int.Gt -> if pos then ge ~strict:true else le ~strict:false
      | T_bool.Eq | T_bool.Neq ->
          let is_eq = match sym with T_bool.Eq -> pos | _ -> not pos in
          if is_eq then [ [ mk ~strict:false (d ()); mk ~strict:false (aff_neg (d ())) ] ]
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

let check_size l =
  if List.length l > max_leaves then decline "more than %d leaves" max_leaves;
  l

(* [leaves_of ~is_pred params n t]: the leaves of the body [t] over the
   parameters [params].  Requires every coefficient of an application to be
   a nonnegative constant (the operator is then monotone), every argument and
   guard affine; refuses anything else ([min], [max], integrals, products of
   unknowns). *)
let rec leaves_of ~ints ~is_pred params n (t : Term.t) : leaf list =
  let leaves_of = leaves_of ~ints in
  let dnf = dnf ~ints in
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
          check_size
            (List.concat_map la ~f:(fun x ->
                 List.map lb ~f:(fun y ->
                     { region = x.region @ y.region; apps = x.apps @ y.apps; c0 = Q.add x.c0 y.c0 })))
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
   application's arguments (regions conjoined, coefficients multiplied).
   Terminates because the equations outside [cut] call each other acyclically. *)
let rec inline ~n ~is_cut ~leaves_of_pred (leaf : leaf) : leaf list =
  match List.findi leaf.apps ~f:(fun _ ap -> not (is_cut ap.callee)) with
  | None -> [ leaf ]
  | Some (i, ap) ->
      let rest = List.filteri leaf.apps ~f:(fun j _ -> j <> i) in
      let sub g = aff_compose g ap.aargs n in
      check_size
        (List.concat_map (leaves_of_pred ap.callee) ~f:(fun (cl : leaf) ->
             inline ~n ~is_cut ~leaves_of_pred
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
  let feasible x = List.for_all cons ~f:(fun c -> let v, _, _ = lse_eval c x in Float.(v < 0.)) in
  let phi tau x =
    List.fold cons ~init:(tau *. fdot obj x) ~f:(fun acc c ->
        let v, _, _ = lse_eval c x in
        acc -. Float.log (-.v))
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
                if feasible x' && Float.(phi !tau x' <= f0 -. (0.25 *. t *. dec)) then Some x'
                else search (t *. 0.5) (k + 1)
            in
            (match search 1. 0 with Some x' -> x := x' | None -> centred := true)
    done;
    if stop !x || Float.(m /. !tau < 1e-10) then finished := true else tau := !tau *. 8.
  done;
  !x

(* ---------------------------------------------------------------------- *)
(* Exact numbers from floats                                               *)
(* ---------------------------------------------------------------------- *)

(* [log_q q]: a float approximation of [ln q] for [q > 0], for any size *)
let log_q (q : Q.t) : float =
  let log_z z =
    let b = Z.numbits z in
    if b < 1000 then Float.log (Z.to_float z)
    else
      let sh = b - 64 in
      Float.log (Z.to_float (Z.shift_right z sh)) +. (Float.of_int sh *. Float.log 2.)
  in
  log_z (Q.num q) -. log_z (Q.den q)

(* [exp_q y]: a positive rational near [e^y], for any float [y] *)
let exp_q (y : float) : Q.t =
  let e = Float.to_int (Float.round_down (y /. Float.log 2.)) in
  let mant = Q.of_float (Float.exp (y -. (Float.of_int e *. Float.log 2.))) in
  if e >= 0 then Q.mul_2exp mant e else Q.div_2exp mant (-e)

let float_of_q_approx (q : Q.t) : string =
  let l = log_q q /. Float.log 10. in
  let e = Float.to_int (Float.round_down l) in
  sprintf "%.6fe%d" (Float.( ** ) 10. (l -. Float.of_int e)) e

(* ---------------------------------------------------------------------- *)
(* The stage                                                               *)
(* ---------------------------------------------------------------------- *)

let to_int_exn (q : Q.t) : int =
  if not (Z.equal (Q.den q) Z.one) then decline "a non-integral exponent";
  if not (Z.fits_int (Q.num q)) then decline "an exponent out of range";
  Z.to_int (Q.num q)

(* [prove_upper ~log ~shapes qfl query]: [Ok witness] when an exponential
   pre-fixpoint certifying the upper-bound query was found and checked
   exactly, [Error reason] otherwise.  [shapes] are tried in order: [false]
   one template per cut equation, [true] one per class of pieces; with
   [complement], each shape is followed by its complement form, whose
   candidate is [1 - theta] with [theta <= 1] (Park induction on [1 - theta]
   needs no termination argument; its obligations are the reverse
   inequalities [sum_l w_l theta_l(succ_l) >= theta(v) + kappa], decided
   exactly at single points and, elsewhere, only where they do not depend on
   the state).  Requires: every equation a least
   fixpoint, the query an upper bound [X s0 <= c] (or [<]) at constant
   arguments with no parameters, no precondition and no existential
   parameters.  Never raises except for an asynchronous exception (a
   timeout), which is passed through. *)
let prove_upper ~(log : string Lazy.t -> unit) ~(shapes : bool list) ~(complement : bool) (qfl : QFL.Problem.t) (query : QFL.Problem.check) :
    (string, string) Result.t =
  try
    (match query.kind with QFL.Problem.UB -> () | QFL.Problem.LB -> decline "a lower-bound query");
    if (not (List.is_empty query.params)) || Option.is_some query.left || QFL.Problem.has_eparams query then
      decline "a query with parameters";
    let preds = qfl.preds in
    if
      List.exists preds ~f:(fun (p : QFL.Pred.t) ->
          (match p.kind with Predicate.Mu -> false | _ -> true)
          || (not (List.is_empty p.annots))
          || not (List.is_empty p.arg_constrs))
    then decline "a greatest fixpoint, an annotation or an argument constraint";
    let find_pred f = List.find preds ~f:(fun (p : QFL.Pred.t) -> Ident.tvar_equal p.name f) in
    let is_pred f = Option.is_some (find_pred f) in
    let pred_exn f =
      match find_pred f with Some p -> p | None -> decline "an undefined function %s" (Ident.name_of_tvar f)
    in
    let params_of (p : QFL.Pred.t) = List.mapi p.args ~f:(fun i (x, _) -> (x, i)) in
    let raw_leaves = Hashtbl.Poly.create () in
    let leaves_in ~ints f =
      let p = pred_exn f in
      let ints = ints f (List.length p.args) in
      match Hashtbl.find raw_leaves (ints, f) with
      | Some l -> l
      | None ->
          let l = leaves_of ~ints ~is_pred (params_of p) (List.length p.args) p.body in
          Hashtbl.set raw_leaves ~key:(ints, f) ~data:l;
          l
    in
    let real_leaves = leaves_in ~ints:(fun _ n -> Array.create ~len:n false) in
    (* the coordinates that take integer values only, a greatest fixpoint:
       every coordinate of every reachable equation starts integral; one
       fed a non-integral value (the query's state, or an application's
       argument with a non-integer constant or a non-integer coefficient or
       any coefficient on a non-integral coordinate) is not.  The states
       with those coordinates integral are then a closed set, so Park
       induction may be restricted to them *)
    let integral q = Z.equal (Q.den q) Z.one in
    let reachable =
      let rec reach seen = function
        | [] -> List.rev seen
        | f :: fs when List.mem seen f ~equal:Ident.tvar_equal -> reach seen fs
        | f :: fs ->
            reach (f :: seen)
              (List.concat_map (real_leaves f) ~f:(fun l -> List.map l.apps ~f:(fun ap -> ap.callee)) @ fs)
      in
      reach [] [ query.name ]
    in
    let int_tbl = Hashtbl.Poly.create () in
    List.iter reachable ~f:(fun f ->
        Hashtbl.set int_tbl ~key:f ~data:(Array.create ~len:(List.length (pred_exn f).args) true));
    (match Hashtbl.find int_tbl query.name with
    | Some a ->
        List.iteri query.args ~f:(fun i t ->
            match const_of t with Some q when integral q -> () | _ -> a.(i) <- false)
    | None -> ());
    let changed = ref true in
    while !changed do
      changed := false;
      List.iter reachable ~f:(fun f ->
          let mine = Hashtbl.find_exn int_tbl f in
          List.iter (real_leaves f) ~f:(fun l ->
              List.iter l.apps ~f:(fun ap ->
                  match Hashtbl.find int_tbl ap.callee with
                  | None -> ()
                  | Some theirs ->
                      Array.iteri ap.aargs ~f:(fun i a ->
                          let ok =
                            integral a.k
                            && Array.for_alli a.co ~f:(fun j x -> Q.equal x Q.zero || (mine.(j) && integral x))
                          in
                          if theirs.(i) && not ok then (
                            theirs.(i) <- false;
                            changed := true)))))
    done;
    let ints f n = match Hashtbl.find int_tbl f with Some a -> Array.copy a | None -> Array.create ~len:n false in
    log
      (lazy
        (sprintf "[exp-templates] integer coordinates: %s"
           (String.concat ~sep:"; "
              (List.map reachable ~f:(fun f ->
                   sprintf "%s %s" (Ident.name_of_tvar f)
                     (String.concat
                        (Array.to_list (Array.map (Hashtbl.find_exn int_tbl f) ~f:(fun b -> if b then "Z" else "R")))))))));
    let leaves_of_pred = leaves_in ~ints in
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
          List.concat_map (leaves_of_pred f) ~f:(inline ~n ~is_cut ~leaves_of_pred)
          |> List.filter_map ~f:(fun (l : leaf) ->
                 if Q.lt l.c0 Q.zero then decline "a negative constant in a body";
                 if List.exists l.apps ~f:(fun ap -> Q.leq ap.w Q.zero) then
                   decline "a nonpositive coefficient";
                 Option.map (generators n l.region) ~f:(fun g -> (l, g)))
          |> Array.of_list)
    in
    let has_apps (l : leaf) = not (List.is_empty l.apps) in
    let s0 =
      Array.of_list
        (List.map query.args ~f:(fun t ->
             match const_of t with Some q -> q | None -> decline "a query argument %s" (Term.str_of t)))
    in
    let c =
      match const_of query.bound with
      | Some c when Q.gt c Q.zero -> c
      | _ -> decline "a query bound that is not a positive constant"
    in
    let k0 = cut_idx query.name in
    let below_c q = if query.strict then Q.lt q c else Q.leq q c in
    (* the pieces of the query's equation whose closed region holds [s0] *)
    let at_s0 =
      List.filter (Array.to_list (Array.mapi pieces.(k0) ~f:(fun j p -> (j, p)))) ~f:(fun (_, ((l : leaf), _)) ->
          List.for_all l.region ~f:(fun a -> Q.leq (aff_eval a s0) Q.zero))
    in
    List.iter at_s0 ~f:(fun (_, ((l : leaf), _)) ->
        if (not (has_apps l)) && not (below_c l.c0) then
          decline "the body's exact value %s at the query's state is above the threshold" (Q.to_string l.c0));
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
    let attempt ~per_region ~complement : string =
      (* the pieces of each equation in classes: template pieces by their
         applications ([per_region]; one class in [per_equation]), each
         constant piece alone (a class of constants under one polyhedron
         lets a successor fall in it almost anywhere, and the case split
         then grows with every application); each class with a polyhedron containing
         every member's closed region (the member constraints valid on all
         members), over which a successor is placed in the class *)
      let app_key (l : leaf) =
        if not per_region then ""
        else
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
      let classes =
        Array.map pieces ~f:(fun ps ->
            let keyed =
              Array.to_list
                (Array.mapi ps ~f:(fun j ((l : leaf), g) ->
                     ((if has_apps l then `T (app_key l) else `C j), (j, l, g))))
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
      let tmpls =
        List.concat_mapi cut ~f:(fun k _ ->
            List.filter_mapi (Array.to_list classes.(k)) ~f:(fun gi (key, _, _, _) ->
                match key with `T _ -> Some (k, gi) | `C _ -> None))
      in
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
      let rays = ref [] (* (a-space lin) <= 0 *) and verts = ref [] and lowers = ref [] in
      let zero_lin () = { la = qzeros na; lb = qzeros ntm } in
      let nonempty n region = Option.is_some (generators n region) in
      let emitted = ref 0 in
      Array.iteri pieces ~f:(fun k ps ->
          let n = dims.(k) in
          Array.iteri ps ~f:(fun j ((l : leaf), _) ->
              if has_apps l then (
                let self = tid k (class_of k j) in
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
                      | `App ((ap : app), t') ->
                          Array.iteri ap.aargs ~f:(fun i a ->
                              let x = if ray then qdot a.co v else aff_eval a v in
                              ln.la.(offs.(t') + i) <- Q.add ln.la.(offs.(t') + i) (Q.mul sg x));
                          if not ray then ln.lb.(t') <- Q.add ln.lb.(t') sg);
                  ln
                in
                (* in the complement form the candidate is [1 - theta]:
                   [theta <= 1] on the piece's closed region keeps it in
                   [0, 1] *)
                (if complement then
                   let g = snd ps.(j) in
                   List.iter g.rays ~f:(fun d ->
                       let ln = lin_of ~ray:true d [ (Q.one, `Self) ] in
                       if not (qis_zero_vec ln.la) then rays := ln.la :: !rays);
                   List.iter g.vertices ~f:(fun v ->
                       verts := [ (Q.one, lin_of ~ray:false v [ (Q.one, `Self) ]) ] :: !verts));
                (* the choices for each application, depth first, with the
                   regions pruned when empty *)
                let rec go region tapps c0 = function
                  | [] -> emit region tapps c0
                  | (ap : app) :: rest ->
                      let k' = cut_idx ap.callee in
                      let sub g = aff_compose g ap.aargs n in
                      Array.iteri classes.(k') ~f:(fun gi (key, _, hull, value) ->
                          let region' = region @ List.map hull ~f:sub in
                          if nonempty n region' then
                            match key with
                            | `T _ -> go region' ((ap, tid k' gi) :: tapps) c0 rest
                            | `C _ -> go region' tapps (Q.add c0 (Q.mul ap.w value)) rest)
                and emit region tapps c0 =
                  incr emitted;
                  if !emitted > max_obligations then
                    decline "more than %d obligations" max_obligations;
                  if complement then emit_complement region tapps c0
                  else if (not (List.is_empty tapps)) || Q.gt c0 Q.zero then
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
                (* the complement form's obligation [1 - theta_self(v) >=
                   c0 + sum_l w_l (1 - theta_l(succ_l))], that is [sum_l w_l
                   theta_l(succ_l) >= theta_self(v) + kappa] with [kappa =
                   c0 + sum_l w_l - 1]: at a single point, exactly; on a
                   larger region only when every ratio
                   [theta_l(succ_l) / theta_self(v)] is the same at every
                   state of the region (translations of one template) and
                   [kappa <= 0], as [sum_l w_l * ratio_l >= 1], which then
                   implies it; with no application and [kappa < 0], as
                   [theta_self <= -kappa] by the ray and vertex conditions *)
                and emit_complement region tapps c0 =
                  match generators n region with
                  | None -> ()
                  | Some g -> (
                      let kappa =
                        Q.sub (List.fold tapps ~init:c0 ~f:(fun acc ((ap : app), _) -> Q.add acc ap.w)) Q.one
                      in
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
                          if Q.geq kappa Q.zero then decline "complement: a constant at least 1";
                          List.iter g.rays ~f:(fun d ->
                              let ln = lin_of ~ray:true d [ (Q.one, `Self) ] in
                              if not (qis_zero_vec ln.la) then rays := ln.la :: !rays);
                          List.iter g.vertices ~f:(fun v ->
                              verts := [ (Q.inv (Q.neg kappa), lin_of ~ray:false v [ (Q.one, `Self) ]) ] :: !verts)
                      | _, v0 :: _, _ ->
                          if Q.gt kappa Q.zero then
                            decline "complement: a positive remainder on a region that is not a point";
                          let ratio ~ray v tap = lin_of ~ray v [ (Q.one, `App tap); (Q.minus_one, `Self) ] in
                          let same a b = qvec_equal a.la b.la && qvec_equal a.lb b.lb in
                          List.iter tapps ~f:(fun tap ->
                              List.iter g.rays ~f:(fun d ->
                                  if not (qis_zero_vec (ratio ~ray:true d tap).la) then
                                    decline "complement: an obligation that depends on the state");
                              List.iter g.vertices ~f:(fun v ->
                                  if not (same (ratio ~ray:false v tap) (ratio ~ray:false v0 tap)) then
                                    decline "complement: an obligation that depends on the state"));
                          lowers :=
                            ( List.map tapps ~f:(fun (((ap : app), _) as tap) -> (ap.w, ratio ~ray:false v0 tap)),
                              [ (Q.one, zero_lin ()) ] )
                            :: !lowers
                      | _, [], _ -> ())
                in
                go l.region [] l.c0 l.apps)));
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
      (* the complement form's query [1 - theta(s0) <= c]: [theta(s0) >= 1 - c] *)
      let one_minus_c = Q.sub Q.one c in
      if complement && Q.gt one_minus_c Q.zero then
        List.iter qlins ~f:(fun q -> lowers := ([ (Q.one, q) ], [ (one_minus_c, zero_lin ()) ]) :: !lowers);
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
        | q :: qs when complement ->
            let lomc = if Q.gt one_minus_c Q.zero then log_q one_minus_c else Float.neg_infinity in
            ignore qs;
            (Array.map (to_f q) ~f:Float.neg, cons, -.lomc)
        | q :: qs -> (to_f q, cons @ List.map qs ~f:(fun q -> { gs = [| to_f q |]; hs = [| -.logc |] }), logc)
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
      let solve xs cons =
        let worst =
          List.fold cons ~init:Float.neg_infinity ~f:(fun acc c ->
              let v, _, _ = lse_eval c xs in
              Float.max acc v)
        in
        let x =
          if Float.(worst < -1e-9) then xs
          else
            let cons1 =
              List.map cons ~f:(fun c -> { c with gs = Array.map c.gs ~f:(fun g -> Array.append g [| -1. |]) })
              @ List.map (box_cons nx) ~f:(fun c ->
                    { c with gs = Array.map c.gs ~f:(fun g -> Array.append g [| 0. |]) })
            in
            let obj1 = Array.init (nx + 1) ~f:(fun i -> if i = nx then 1. else 0.) in
            let y =
              barrier ~obj:obj1 ~cons:cons1
                ~stop:(fun y -> Float.(y.(nx) < -1e-6))
                (Array.append xs [| worst +. 1. |])
            in
            if Float.(y.(nx) >= 0.) then decline "no strictly feasible exponents (phase I reached %g)" y.(nx);
            Array.sub y ~pos:0 ~len:nx
        in
        if List.is_empty qforms then x
        else barrier ~obj:fq ~cons:(cons @ box_cons nx) ~stop:(fun x -> Float.(fdot fq x < target -. 1e-3)) x
      in
      (* the exact check of a candidate; [Some reason] when it fails *)
      let check x =
        let r = Array.map x ~f:exp_q in
        let mono (v : Q.t array) =
          Array.foldi v ~init:Q.one ~f:(fun i acc e ->
              if Q.equal e Q.zero then acc else Q.mul acc (qpow r.(i) (to_int_exn e)))
        in
        let sum terms = List.fold terms ~init:Q.zero ~f:(fun acc (w, v) -> Q.add acc (Q.mul w (mono v))) in
        if List.exists ray_forms ~f:(fun rf -> Q.gt (mono rf) Q.one) then
          Error "the rounded candidate violates a ray condition"
        else if List.exists vert_forms ~f:(fun terms -> Q.gt (sum terms) Q.one) then
          Error "the rounded candidate violates a vertex inequality"
        else if List.exists lower_forms ~f:(fun (pos, neg) -> Q.lt (sum pos) (sum neg)) then
          Error "the rounded candidate violates a lower obligation"
        else
          let bounds = List.map qforms ~f:mono in
          let values = if complement then List.map bounds ~f:(Q.sub Q.one) else bounds in
          match List.find values ~f:(fun b -> not (below_c b)) with
          | Some b ->
              Error
                (sprintf "the rounded candidate gives the bound %s, above the threshold %s" (float_of_q_approx b)
                   (float_of_q_approx c))
          | None -> Ok (r, values)
      in
      (* sequential convex rounds when there are lower obligations, the
         tangents moved to the last point; one round otherwise *)
      let rounds = if List.is_empty lower_forms then 1 else 8 in
      let rec iterate i xs =
        let x = solve xs (cons @ List.map lower_forms ~f:(linearize xs)) in
        log (lazy (sprintf "[exp-templates] seed round %d: objective %g against %g" i (fdot fq x) target));
        match check x with
        | Ok res -> (x, res)
        | Error why -> if i >= rounds then decline "%s" why else iterate (i + 1) x
      in
      let x, (r, bounds) = iterate 1 (Array.create ~len:nx 0.) in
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
               sprintf "%s%s(%s) <= %s%s" (Ident.name_of_tvar cuta.(k))
                 (if per_region then sprintf "[class %d]" gi else "")
                 (String.concat ~sep:"," (List.map p.args ~f:(fun (x, _) -> Ident.name_of_tvar x)))
                 (float_of_q_approx r.(nw + t))
                 (String.concat
                    (List.mapi p.args ~f:(fun i (x, _) ->
                         sprintf " * %.9g^%s" (Float.exp (base t i)) (Ident.name_of_tvar x))))))
      in
      ignore x;
      sprintf "exponential %s (%s, exact rational check), bound %s: %s"
        (if complement then "pre-fixpoint 1 - theta" else "pre-fixpoint")
        (if per_region then "per region" else "per equation")
        (match bounds with [] -> "exact" | b :: _ -> float_of_q_approx b)
        desc
    in
    let rec portfolio errs = function
      | [] -> Error (String.concat ~sep:"; " (List.rev errs))
      | per_region :: rest -> (
          try Ok (attempt ~per_region ~complement:false)
          with Decline why -> (
            let errs = ((if per_region then "per region: " else "per equation: ") ^ why) :: errs in
            if not complement then portfolio errs rest
            else
              try Ok (attempt ~per_region ~complement:true)
              with Decline why ->
                portfolio (((if per_region then "complement per region: " else "complement per equation: ") ^ why) :: errs) rest))
    in
    portfolio [] shapes
  with
  | Decline why -> Error why
  | exn when not (Common.Timer.is_async exn) -> Error (Exn.to_string exn)
