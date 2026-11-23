(* Irreducible factors over Q of a multivariate polynomial, in a canonical
   form, for constructions that must tell distinct irreducible polynomials
   apart (a factor is stored once, so "p <> b" and set membership are
   decidable, and a closure under factorisation is finite).

   Canonical form: [Poly.normalize]d (rational leading coefficient 1 along
   the recursive representation), so two factors that differ by a nonzero
   rational constant are stored as the same polynomial.

   Method.  The content in the main variable and the primitive part are
   factored separately (the content recursively).  A primitive part in one
   variable is factored by [Factor.irreducible_factors] (Zassenhaus).  A
   primitive part in several variables is factored by Kronecker's
   substitution: with D greater than its degree in every variable, the map
   S sending x_{v_i} to y^(D^i) is injective on polynomials whose degree in
   every variable is below D, and every factor q of p has that property, so
   S(q) divides S(p); the univariate factors of S(p) are recombined, smallest
   subsets first, and a candidate product c is accepted when S^-1(c) divides
   p exactly.  Every factor found is irreducible: a proper factor of it
   would have been found as a smaller subset first.

   Totality.  The recombination is exponential in the number of univariate
   factors, and the substituted degree grows as D^k; past the bounds below
   (a shape bound, never a clock), or when the univariate factoriser stops
   splitting, the remainder is returned as one factor and the result is
   marked uncertified: it is then still a product of coprime square-free
   factors, but one of them may be reducible. *)

(* bounds on the Kronecker route: the substituted degree and the number of
   univariate factors recombined *)
let max_subst_degree = 4000
let max_recombined = 14

(* [certified] is set to false when some factor returned may be reducible. *)
type result = { factors : Poly.t list; certified : bool }

let add_unique acc p =
  if Poly.is_const p || List.exists (Poly.equal p) acc then acc else p :: acc

(* [uirred u]: the monic irreducible factors over Q of a square-free
   univariate [u] of degree >= 1, and whether the split is certified (the
   Zassenhaus recombination did not hit its cap) *)
let uirred (u : Ran.U.t) =
  if Ran.U.deg u <= 1 then ([ Ran.U.monic u ], true)
  else
    let z = Factor.primitive_of_q u in
    match Factor.factor_sqfree_z z with
    | fs -> (List.map Factor.monic_q_of_z fs, true)
    | exception Factor.Too_many_factors -> ([ Factor.monic_q_of_z z ], false)

(* the univariate route on a square-free polynomial in the one variable [v] *)
let univariate v (p : Poly.t) =
  let fs, cert = uirred (Ran.to_u v p) in
  (List.map (fun f -> Poly.normalize (Ran.of_u v f)) fs, cert)

(* factors with multiplicity of a nonzero univariate polynomial, via its
   square-free part; and whether certified *)
let univ_factor_multi (u : Ran.U.t) =
  let sq = Ran.U.sqfree u in
  if Ran.U.deg sq <= 0 then ([], true)
  else
    let fs, cert = uirred sq in
    let with_mult =
      List.concat_map
        (fun f ->
          let rec count a n =
            let q, r = Ran.U.divrem a f in
            if Ran.U.is_zero r then count q (n + 1) else n
          in
          List.init (max (count u 0) 1) (fun _ -> f))
        fs
    in
    (with_mult, cert)

(* Kronecker substitution of a polynomial in the variables [vs] (increasing)
   with base [d]: the univariate array, index = sum of e_i d^i. *)
let kronecker vs d p =
  let size = (* global-ok: local to one call *) ref 1 in
  List.iter (fun _ -> size := !size * d) vs;
  let a = Array.make !size Q.zero in
  let rec walk p mult idx =
    match p with
    | Poly.C q -> a.(idx) <- Q.add a.(idx) (Q.mul mult q)
    | Poly.P (v, cs) ->
        let rec pos i = function
          | [] -> assert false
          | w :: _ when w = v -> i
          | _ :: rest -> pos (i + 1) rest
        in
        let i = pos 0 vs in
        let stride = ref 1 in
        for _ = 1 to i do
          stride := !stride * d
        done;
        Array.iteri (fun k c -> walk c mult (idx + (k * !stride))) cs
  in
  walk p Q.one 0;
  Ran.U.norm a

(* the inverse of [kronecker] on an array whose length is at most d^|vs| *)
let unkronecker vs d (a : Ran.U.t) =
  let acc = (* global-ok: local to one call *) ref Poly.zero in
  Array.iteri
    (fun idx c ->
      if not (Q.equal c Q.zero) then (
        let rem = ref idx in
        let mono = ref (Poly.const c) in
        List.iter
          (fun v ->
            let e = !rem mod d in
            rem := !rem / d;
            if e > 0 then mono := Poly.mul !mono (Poly.var_pow v e))
          vs;
        acc := Poly.add !acc !mono))
    a;
  !acc

(* subsets of [l] of size [k], in a fixed order *)
let rec subsets k l =
  if k = 0 then [ [] ]
  else
    match l with
    | [] -> []
    | x :: rest ->
        List.map (fun s -> x :: s) (subsets (k - 1) rest) @ subsets k rest

(* remove one occurrence of each element of [sub] (physical identity of the
   tagged entries) from [l] *)
let remove_tagged sub l =
  List.filter (fun (i, _) -> not (List.mem_assoc i sub)) l

(* [primitive_multivariate p]: factors of a nonconstant polynomial primitive
   in its main variable and mentioning at least two variables *)
let primitive_multivariate p =
  let vs = Poly.vars p in
  let d = 1 + List.fold_left (fun m v -> max m (Poly.degree v p)) 0 vs in
  let rec total k = if k = 0 then 1 else d * total (k - 1) in
  if total (List.length vs) > max_subst_degree then ([ Poly.normalize p ], false)
  else
    let u = kronecker vs d p in
    let ufs, ucert = univ_factor_multi u in
    if (not ucert) || List.length ufs > max_recombined then
      ([ Poly.normalize p ], false)
    else
      let tagged = List.mapi (fun i f -> (i, f)) ufs in
      let found = ref [] in
      let rec search rest p k =
        if Poly.is_const p then ()
        else if 2 * k > List.length rest then
          found := Poly.normalize p :: !found
        else
          let rec try_subsets = function
            | [] -> search rest p (k + 1)
            | sub :: more -> (
                let c =
                  List.fold_left
                    (fun acc (_, f) -> Ran.U.mul acc f)
                    [| Q.one |] sub
                in
                let q = unkronecker vs d c in
                if Poly.is_const q then try_subsets more
                else
                  match Poly.div_exact p q with
                  | p' ->
                      found := Poly.normalize q :: !found;
                      search (remove_tagged sub rest) p' k
                  | exception Poly.Not_divisible -> try_subsets more)
          in
          try_subsets (subsets k rest)
      in
      search tagged p 1;
      (!found, true)

(* [factors p]: the distinct irreducible factors of [p] over Q in canonical
   form, nonconstant ones only (the empty list for a constant), and whether
   every one of them is certified irreducible.  Deterministic. *)
let rec factors p : result =
  if Poly.is_const p then { factors = []; certified = true }
  else
    let p = Poly.sqfree p in
    match p with
    | Poly.C _ -> { factors = []; certified = true }
    | Poly.P (v, _) ->
        let c = Poly.content v p in
        let pp = Poly.primpart v p in
        let rc = factors c in
        let fs, cert =
          match Poly.vars pp with
          | [] -> ([], true)
          | [ w ] -> univariate w pp
          | _ -> primitive_multivariate pp
        in
        let all = List.fold_left add_unique [] (rc.factors @ fs) in
        {
          factors = List.sort Poly.compare all;
          certified = rc.certified && cert;
        }
