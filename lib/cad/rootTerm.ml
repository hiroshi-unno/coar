(* Root terms: the pieces of a probability expression built by quantifier
   elimination over a cylindrical algebraic decomposition.  A root term is a
   quotient [num / den] of polynomials over Q in the real variables
   0 .. nvars-1 and in auxiliary variables nvars, nvars+1, ..., the i-th of
   which stands for an indexed root atom: the [index]-th (from 0, increasing)
   real root in the variable [var] of a polynomial [q] of level [var], as a
   function of the variables below [var].  Such a function is well defined
   (and continuous) over a cell of a CAD whose basis contains [q], where
   [q] is delineable; a root term is meant to be read over such a cell.

   Integration over a sector of a cell, between two boundaries of the cell,
   of a piece times a probability density is exact: an antiderivative in
   the integration variable evaluated at the boundaries.  It is defined only
   when the piece and the density are polynomial in that variable; otherwise
   [Not_polynomial_in] is raised, never an approximation (the integral of a
   rational function of the drawn variable can leave the semialgebraic
   functions -- a logarithm -- which no root term represents). *)

type atom = { q : Poly.t; var : int; index : int }

(* Invariant: [den] is not the zero polynomial; every variable of [num] and
   [den] is < nvars + Array.length atoms; for every atom, [Poly.level q =
   var < nvars]. *)
type t = { nvars : int; atoms : atom array; num : Poly.t; den : Poly.t }

exception Not_polynomial_in of int
exception Outside_cell

let atom_equal a b = a.var = b.var && a.index = b.index && Poly.equal a.q b.q
let of_poly nvars p = { nvars; atoms = [||]; num = p; den = Poly.one }
let const nvars c = of_poly nvars (Poly.const c)
let zero nvars = const nvars Q.zero

(* [rename_aux t atoms']: [t] rewritten over the atom table [atoms'], which
   must contain every atom of [t]; each auxiliary variable is moved to the
   position of its atom in [atoms'].  Substitutions are simultaneous: the
   variables are first moved above every used index, then down. *)
let rename_aux t (atoms' : atom array) =
  let n = t.nvars in
  let pos a =
    let rec find i =
      if i = Array.length atoms' then invalid_arg "RootTerm.rename_aux"
      else if atom_equal atoms'.(i) a then i
      else find (i + 1)
    in
    find 0
  in
  let top = n + Array.length t.atoms + Array.length atoms' in
  let move p =
    let p = ref p in
    Array.iteri
      (fun i _ -> p := Poly.subst (n + i) (Poly.var (top + i)) !p)
      t.atoms;
    Array.iteri
      (fun i a -> p := Poly.subst (top + i) (Poly.var (n + pos a)) !p)
      t.atoms;
    !p
  in
  { t with atoms = atoms'; num = move t.num; den = move t.den }

(* Bring two terms over one atom table (the atoms of [a], then the new ones
   of [b]). *)
let unify a b =
  if a.nvars <> b.nvars then
    invalid_arg "RootTerm: different numbers of variables";
  let extra =
    List.filter
      (fun x -> not (Array.exists (atom_equal x) a.atoms))
      (Array.to_list b.atoms)
  in
  let atoms = Array.append a.atoms (Array.of_list extra) in
  (rename_aux a atoms, rename_aux b atoms)

let add a b =
  let a, b = unify a b in
  if Poly.equal a.den b.den then { a with num = Poly.add a.num b.num }
  else
    {
      a with
      num = Poly.add (Poly.mul a.num b.den) (Poly.mul b.num a.den);
      den = Poly.mul a.den b.den;
    }

let neg a = { a with num = Poly.neg a.num }
let sub a b = add a (neg b)

let mul a b =
  let a, b = unify a b in
  { a with num = Poly.mul a.num b.num; den = Poly.mul a.den b.den }

let scale c a = { a with num = Poly.scale c a.num }

(* [atom_value pt a]: the value of the atom at the point [pt] (length >=
   [a.var]; only the first [a.var] coordinates are read).  Raises
   [Outside_cell] when [q] has too few roots there or vanishes identically. *)
let atom_value (pt : Ran.t array) a =
  match Ran.lift (Array.sub pt 0 a.var) a.q with
  | rs -> (
      match List.nth_opt rs a.index with
      | Some r -> r
      | None -> raise Outside_cell)
  | exception Ran.Nullified -> raise Outside_cell

(* The point extended by the atoms' values, for [Ran.sign_at]. *)
let extend t (pt : Ran.t array) =
  if Array.length pt < t.nvars then invalid_arg "RootTerm: point too short";
  let base = Array.sub pt 0 t.nvars in
  Array.append base (Array.map (atom_value base) t.atoms)

(* [sign_minus pt t c]: the sign of t(pt) - c, exactly.  Raises
   [Division_by_zero] when the denominator vanishes at [pt]. *)
let sign_minus pt t c =
  let ext = extend t pt in
  let sd = Ran.sign_at ext t.den in
  if sd = 0 then raise Division_by_zero;
  sd * Ran.sign_at ext (Poly.sub t.num (Poly.scale c t.den))

(* [sign_at pt t]: the sign of t(pt). *)
let sign_at pt t = sign_minus pt t Q.zero

(* [equal_at pt a b]: whether a(pt) = b(pt). *)
let equal_at pt a b = sign_at pt (sub a b) = 0

(* [graph ~theta ~aux_base ~base_sample t]: a quantifier-free formula in the
   real variables, [theta] and the auxiliary variables [aux_base + i], whose
   projection onto (real variables, theta) is the graph theta = t over the
   cell of [base_sample]: theta * den = num, den <> 0, and for each atom the
   Thom encoding of its root -- q(x, y_i) = 0 and the signs, at the root over
   [base_sample], of the derivatives of q in its main variable.  Those signs
   are constant over the cell when the CAD's basis contains [q] and is closed
   under derivatives in the main variable (as [Decomp]'s is), and then, by
   Thom's lemma, the conditions single out exactly the [index]-th root.
   [theta] and the auxiliary variables must be >= nvars and distinct. *)
let graph ~theta ~aux_base ~(base_sample : Ran.t array) t =
  let n = t.nvars in
  let move p =
    let top = max theta aux_base + Array.length t.atoms + n + 1 in
    let p = ref p in
    Array.iteri
      (fun i _ -> p := Poly.subst (n + i) (Poly.var (top + i)) !p)
      t.atoms;
    Array.iteri
      (fun i _ -> p := Poly.subst (top + i) (Poly.var (aux_base + i)) !p)
      t.atoms;
    !p
  in
  let num = move t.num and den = move t.den in
  let main =
    Formula.atom (Poly.sub (Poly.mul (Poly.var theta) den) num) Formula.Eq
  in
  let nonzero = Formula.atom den Formula.Ne in
  let thom =
    List.concat
      (List.mapi
         (fun i a ->
           let y = aux_base + i in
           let r = atom_value base_sample a in
           let at_root = Array.append (Array.sub base_sample 0 a.var) [| r |] in
           let d = Poly.degree a.var a.q in
           let rec derivs k p acc =
             if k > d then List.rev acc
             else derivs (k + 1) (Poly.deriv a.var p) (p :: acc)
           in
           List.mapi
             (fun k p ->
               let s = if k = 0 then 0 else Ran.sign_at at_root p in
               Formula.atom
                 (Poly.subst a.var (Poly.var y) p)
                 (Formula.rel_of_sign s))
             (derivs 0 a.q []))
         (Array.to_list t.atoms))
  in
  Formula.and_ (main :: nonzero :: thom)

(* [antiderivative k p]: the polynomial P with dP/dx_k = p and P = 0 at
   x_k = 0. *)
let antiderivative k p =
  let a = Poly.coeffs_in k p in
  Poly.of_coeffs_in k
    (Array.init
       (Array.length a + 1)
       (fun i ->
         if i = 0 then Poly.zero else Poly.scale (Q.of_int i |> Q.inv) a.(i - 1)))

(* A boundary of the integration interval, in the variable being
   integrated, as a function of the variables below it. *)
type bound = Neg_inf | Pos_inf | At_root of atom

(* [eval_at_bound t k b p]: [p] with x_k replaced by the boundary [b]: a
   numerator over [t]'s atom table extended as needed, and a denominator
   factor.  A root of a polynomial linear in x_k is substituted as the
   rational function -c0/c1, so no atom is introduced. *)
let eval_at_bound atoms nvars k b p =
  match b with
  | Neg_inf | Pos_inf -> invalid_arg "RootTerm.eval_at_bound: infinite"
  | At_root a ->
      if a.var <> k then invalid_arg "RootTerm: boundary in another variable";
      let cs = Poly.coeffs_in k a.q in
      if Array.length cs = 2 then (
        (* q = c1 x_k + c0: p(-c0/c1) = sum_i p_i (-c0)^i c1^(d-i) / c1^d *)
        let c0 = cs.(0)
        and c1 = cs.(1) in
        let pc = Poly.coeffs_in k p in
        let d = Array.length pc - 1 in
        let num = ref Poly.zero in
        Array.iteri
          (fun i pi ->
            num :=
              Poly.add !num
                (Poly.mul pi
                   (Poly.mul (Poly.pow (Poly.neg c0) i) (Poly.pow c1 (d - i)))))
          pc;
        (atoms, !num, Poly.pow c1 (max d 0)))
      else
        let atoms, i =
          match
            List.find_opt
              (fun (_, x) -> atom_equal x a)
              (List.mapi (fun i x -> (i, x)) (Array.to_list atoms))
          with
          | Some (i, _) -> (atoms, i)
          | None -> (Array.append atoms [| a |], Array.length atoms)
        in
        (atoms, Poly.subst k (Poly.var (nvars + i)) p, Poly.one)

(* [integrate ~var:k ~lo ~hi ~density t]: the integral over x_k from [lo] to
   [hi] of [t * density], as a root term in the variables other than x_k,
   valid over a base cell (in the variables below k) over which [lo] and
   [hi] bound a sector of the CAD.  [density] is a root term too (for a
   uniform density on [a, b] with parametric endpoints: 1 / (b - a)).
   Requires [t] and [density] polynomial in x_k: no denominator mentions x_k
   and no atom depends on x_k (an atom of a variable above k); otherwise
   raises [Not_polynomial_in k].  An infinite bound is accepted only for an
   integrand identically zero (the integral of a nonzero polynomial over an
   unbounded interval diverges): [Invalid_argument] otherwise.  The result
   mentions x_k nowhere. *)
let integrate ~var:k ~lo ~hi ~density t =
  let f = mul t density in
  let mentions p = List.mem k (Poly.vars p) in
  if mentions f.den || Array.exists (fun a -> a.var > k) f.atoms then
    raise (Not_polynomial_in k);
  if Poly.is_zero f.num then zero f.nvars
  else
    match (lo, hi) with
    | (Neg_inf | Pos_inf), _ | _, (Neg_inf | Pos_inf) ->
        invalid_arg
          "RootTerm.integrate: unbounded sector with a nonzero integrand"
    | _ ->
        let big = antiderivative k f.num in
        let atoms, nu, du = eval_at_bound f.atoms f.nvars k hi big in
        let atoms, nl, dl = eval_at_bound atoms f.nvars k lo big in
        let upper =
          { nvars = f.nvars; atoms; num = nu; den = Poly.mul du f.den }
        in
        let lower =
          { nvars = f.nvars; atoms; num = nl; den = Poly.mul dl f.den }
        in
        sub upper lower

(* The boundary of [Decomp] read as an integration bound. *)
let bound_of_decomp m = function
  | Decomp.Minus_inf -> Neg_inf
  | Decomp.Plus_inf -> Pos_inf
  | Decomp.Root (q, j) -> At_root { q; var = m; index = j }

let to_string t =
  let atoms =
    String.concat ", "
      (Array.to_list
         (Array.mapi
            (fun i a ->
              Printf.sprintf "x%d = root_%d_x%d(%s)" (t.nvars + i) a.index a.var
                (Poly.to_string a.q))
            t.atoms))
  in
  Printf.sprintf "(%s) / (%s)%s" (Poly.to_string t.num) (Poly.to_string t.den)
    (if atoms = "" then "" else " where " ^ atoms)
