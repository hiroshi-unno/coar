(* Multivariate polynomials with rational coefficients, in the recursive dense
   representation over a fixed variable order: variables are the integers
   0, 1, 2, ..., ordered by value, and a polynomial is either a rational
   constant or a univariate polynomial in its largest variable (its main
   variable, or level) whose coefficients are polynomials in smaller
   variables.  This is the representation in which cylindrical algebraic
   decomposition works level by level (Collins 1975).

   Invariant (canonical form), established by [mk] and preserved by every
   function below:
     - in [P (v, cs)], [Array.length cs >= 2], the last coefficient is not
       the zero constant, and every coefficient has level < v;
     - the zero polynomial is [C Q.zero] and nothing else.
   Hence two polynomials are equal iff they are structurally equal, which
   [equal] decides (Zarith's [Q.equal] on the leaves; never [Stdlib.( = )]
   on a value holding Q.t, whose structural comparison is not
   value equality for non-normalised rationals).

   The arrays inside a value are never mutated after [mk] returns it. *)

type t = C of Q.t | P of int * t array

let zero = C Q.zero
let one = C Q.one
let const q = C q
let of_int n = C (Q.of_int n)
let is_zero = function C q -> Q.equal q Q.zero | P _ -> false
let is_const = function C _ -> true | P _ -> false

(* The level (main variable) of [p]; [-1] for a constant. *)
let level = function C _ -> -1 | P (v, _) -> v

let rec equal p q =
  match (p, q) with
  | C a, C b -> Q.equal a b
  | P (v, cs), P (w, ds) ->
      v = w && Array.length cs = Array.length ds && Array.for_all2 equal cs ds
  | _ -> false

(* A total order compatible with [equal]: constants first, then by level,
   degree and coefficients from the leading one down. *)
let rec compare p q =
  match (p, q) with
  | C a, C b -> Q.compare a b
  | C _, P _ -> -1
  | P _, C _ -> 1
  | P (v, cs), P (w, ds) ->
      if v <> w then Int.compare v w
      else
        let n = Array.length cs and m = Array.length ds in
        if n <> m then Int.compare n m
        else
          let rec go i =
            if i < 0 then 0
            else
              let c = compare cs.(i) ds.(i) in
              if c <> 0 then c else go (i - 1)
          in
          go (n - 1)

(* [mk v cs]: the polynomial sum_i cs.(i) * x_v^i, assuming every cs.(i)
   has level < v; strips trailing zeros so that the result is canonical. *)
let mk v cs =
  let n = (* global-ok: local to one call *) ref (Array.length cs) in
  while !n > 0 && is_zero cs.(!n - 1) do
    decr n
  done;
  if !n = 0 then zero
  else if !n = 1 then cs.(0)
  else P (v, if !n = Array.length cs then cs else Array.sub cs 0 !n)

let var v =
  if v < 0 then invalid_arg "Poly.var: negative variable"
  else P (v, [| zero; one |])

let rec add p q =
  match (p, q) with
  | C a, C b -> C (Q.add a b)
  | P (v, cs), C _ ->
      let cs = Array.copy cs in
      cs.(0) <- add cs.(0) q;
      mk v cs
  | C _, P _ -> add q p
  | P (v, cs), P (w, ds) ->
      if v = w then
        let n = max (Array.length cs) (Array.length ds) in
        mk v
          (Array.init n (fun i ->
               let a = if i < Array.length cs then cs.(i) else zero in
               let b = if i < Array.length ds then ds.(i) else zero in
               add a b))
      else if v > w then (
        let cs = Array.copy cs in
        cs.(0) <- add cs.(0) q;
        mk v cs)
      else add q p

let rec neg = function
  | C a -> C (Q.neg a)
  | P (v, cs) -> P (v, Array.map neg cs)

let sub p q = add p (neg q)

let rec scale q p =
  if Q.equal q Q.zero then zero
  else
    match p with
    | C a -> C (Q.mul q a)
    | P (v, cs) -> P (v, Array.map (scale q) cs)

let rec mul p q =
  match (p, q) with
  | C a, _ -> scale a q
  | _, C b -> scale b p
  | P (v, cs), P (w, ds) ->
      if v = w then (
        let n = Array.length cs and m = Array.length ds in
        let r = Array.make (n + m - 1) zero in
        for i = 0 to n - 1 do
          for j = 0 to m - 1 do
            r.(i + j) <- add r.(i + j) (mul cs.(i) ds.(j))
          done
        done;
        mk v r)
      else if v > w then mk v (Array.map (fun c -> mul c q) cs)
      else mk w (Array.map (fun d -> mul p d) ds)

let rec pow p n =
  if n < 0 then invalid_arg "Poly.pow: negative exponent"
  else if n = 0 then one
  else if n = 1 then p
  else
    let h = pow p (n / 2) in
    let h2 = mul h h in
    if n mod 2 = 0 then h2 else mul h2 p

(* [var_pow v k] = x_v^k. *)
let var_pow v k =
  if k = 0 then one
  else mk v (Array.init (k + 1) (fun i -> if i = k then one else zero))

(* The degree of [p] in the variable [v]; [-1] for the zero polynomial. *)
let rec degree v p =
  match p with
  | C q -> if Q.equal q Q.zero then -1 else 0
  | P (w, cs) ->
      if w < v then 0
      else if w = v then Array.length cs - 1
      else Array.fold_left (fun acc c -> max acc (degree v c)) 0 cs

(* The coefficients of [p] as a polynomial in [v]: an array [a] with
   [p = sum_i a.(i) * x_v^i], no [a.(i)] mentioning [v], and [a] of length
   [degree v p + 1] (the empty array for zero).  The [a.(i)] may mention
   variables greater than [v]. *)
let rec coeffs_in v p =
  match p with
  | C _ -> if is_zero p then [||] else [| p |]
  | P (w, cs) ->
      if w < v then [| p |]
      else if w = v then cs
      else
        let parts = Array.map (coeffs_in v) cs in
        let d =
          Array.fold_left (fun acc a -> max acc (Array.length a)) 0 parts
        in
        Array.init d (fun k ->
            mk w
              (Array.map
                 (fun a -> if k < Array.length a then a.(k) else zero)
                 parts))

(* The inverse of [coeffs_in v]: sum_i a.(i) * x_v^i for coefficients that
   do not mention [v] (they may mention larger variables). *)
let of_coeffs_in v a =
  let acc = (* global-ok: local to one call *) ref zero in
  Array.iteri
    (fun i c -> if not (is_zero c) then acc := add !acc (mul c (var_pow v i)))
    a;
  !acc

(* The leading coefficient of [p] in [v] (zero for the zero polynomial). *)
let lcoeff_in v p =
  let a = coeffs_in v p in
  if Array.length a = 0 then zero else a.(Array.length a - 1)

(* The rational leading coefficient: follow leading coefficients down to a
   constant.  Nonzero iff [p] is nonzero. *)
let rec lc_rat = function
  | C q -> q
  | P (_, cs) -> lc_rat cs.(Array.length cs - 1)

(* [p] divided by its rational leading coefficient (zero stays zero): the
   representative used for results defined up to a nonzero rational unit
   (gcd, square-free part). *)
let normalize p = if is_zero p then p else scale (Q.inv (lc_rat p)) p

let rec deriv v p =
  match p with
  | C _ -> zero
  | P (w, cs) ->
      if w < v then zero
      else if w = v then
        mk v
          (Array.init
             (Array.length cs - 1)
             (fun i -> scale (Q.of_int (i + 1)) cs.(i + 1)))
      else mk w (Array.map (deriv v) cs)

(* [eval_var v r p]: [p] with x_v replaced by the rational [r]. *)
let rec eval_var v r p =
  match p with
  | C _ -> p
  | P (w, cs) ->
      if w < v then p
      else if w = v then (
        (* Horner; the coefficients do not mention v *)
        let acc = ref zero in
        for i = Array.length cs - 1 downto 0 do
          acc := add (scale r !acc) cs.(i)
        done;
        !acc)
      else mk w (Array.map (eval_var v r) cs)

(* [eval env p]: the value of [p] at a full rational assignment; [env v]
   must be defined for every variable of [p]. *)
let rec eval env p =
  match p with
  | C q -> q
  | P (w, cs) ->
      let x = env w in
      let acc = ref Q.zero in
      for i = Array.length cs - 1 downto 0 do
        acc := Q.add (Q.mul x !acc) (eval env cs.(i))
      done;
      !acc

(* [subst v s p]: [p] with x_v replaced by the polynomial [s]. *)
let subst v s p =
  let a = coeffs_in v p in
  let acc = (* global-ok: local to one call *) ref zero in
  for i = Array.length a - 1 downto 0 do
    acc := add (mul s !acc) a.(i)
  done;
  !acc

let rec vars_acc acc = function
  | C _ -> acc
  | P (v, cs) ->
      Array.fold_left vars_acc (if List.mem v acc then acc else v :: acc) cs

(* The variables occurring in [p], increasing. *)
let vars p = List.sort_uniq Int.compare (vars_acc [] p)

exception Not_divisible

(* [div_exact a b]: the polynomial [q] with [a = q * b]; raises
   [Not_divisible] if there is none, and [Division_by_zero] if [b] is zero.
   By induction on the level of [b]: the long division in its main variable
   divides leading coefficients by [lcoeff b], which has a smaller level. *)
let rec div_exact a b =
  match b with
  | C q ->
      if Q.equal q Q.zero then raise Division_by_zero else scale (Q.inv q) a
  | P (v, bs) ->
      let db = Array.length bs - 1 in
      let lb = bs.(db) in
      let r = Array.copy (coeffs_in v a) in
      let da = Array.length r - 1 in
      if da < db then if is_zero a then zero else raise Not_divisible
      else
        let q = Array.make (da - db + 1) zero in
        for k = da downto db do
          if not (is_zero r.(k)) then (
            let c = div_exact r.(k) lb in
            q.(k - db) <- c;
            for i = 0 to db do
              r.(k - db + i) <- sub r.(k - db + i) (mul c bs.(i))
            done)
        done;
        for i = 0 to db - 1 do
          if not (is_zero r.(i)) then raise Not_divisible
        done;
        of_coeffs_in v q

(* [prem v a b]: the pseudo-remainder of [a] by [b] in the variable [v],
   [deg_v b >= 0]: the [r] with [deg_v r < deg_v b] and
   [lcoeff_in v b ^ (deg_v a - deg_v b + 1) * a = q * b + r] for some [q]
   (when [deg_v a < deg_v b], [r = a]). *)
let prem v a b =
  let bs = coeffs_in v b in
  let db = Array.length bs - 1 in
  if db < 0 then raise Division_by_zero;
  let r = Array.copy (coeffs_in v a) in
  let da = Array.length r - 1 in
  if da < db then a
  else
    let lb = bs.(db) in
    for k = da downto db do
      (* r <- lb * r - r.(k) * x^(k-db) * b, which clears degree k *)
      let c = r.(k) in
      for i = 0 to k do
        r.(i) <- mul lb r.(i)
      done;
      for i = 0 to db do
        r.(k - db + i) <- sub r.(k - db + i) (mul c bs.(i))
      done
    done;
    of_coeffs_in v (Array.sub r 0 db)

(* [coprime_certified v f g]: [true] only if f and g, both of main variable
   [v], have no common factor of positive degree in [v] over Q; [false] means
   "not certified" (they may or may not have one).

   Certificate: a ring homomorphism phi from the rationals whose denominators
   are prime to a prime P, extended to the lower variables by
   x_i |-> a_i (fixed residues), into Z/P; it is defined on f and g when P
   divides no denominator of their coefficients.  If phi(lc_v f) and
   phi(lc_v g) are nonzero and gcd(phi f, phi g) in (Z/P)[x_v] is a unit,
   then deg_v gcd(f, g) = 0.  Proof: R = Z_(P)[x_0 .. x_(v-1)] is a UFD with
   field of fractions containing Q(x_0 .. x_(v-1)); by Gauss's lemma a
   common factor h of positive degree in v of f and g over Q can be taken in
   R[x_v] with f = h f1 and g = h g1, f1, g1 in R[x_v]; then
   phi(lc_v f) = phi(lc_v h) phi(lc_v f1) <> 0 forces deg phi(h) = deg_v h
   > 0, and phi(h) divides phi(f) and phi(g).  (The standard degree bound
   of modular gcd algorithms, e.g. Geddes, Czapor and Labahn, Algorithms for
   Computer Algebra, 1992, Lemma 7.3.)  Exact by this argument: a [true]
   answer is never wrong, and a [false] one only sends the caller to its
   exact computation. *)
let coprime_prime = 2147483647 (* 2^31 - 1: products of residues fit in 62 bits *)

let coprime_certified v f g =
  let pz = Z.of_int coprime_prime in
  let exception Undefined in
  let md x =
    let r = x mod coprime_prime in
    if r < 0 then r + coprime_prime else r
  in
  let inv a =
    (* the inverse of a <> 0 mod P, by the extended Euclidean algorithm *)
    let rec go r0 r1 s0 s1 =
      if r1 = 0 then s0 else go r1 (r0 mod r1) s1 (s0 - (r0 / r1 * s1))
    in
    md (go coprime_prime a 0 1)
  in
  let of_q q =
    let n = Z.to_int (Z.erem (Q.num q) pz) in
    if Z.equal (Q.den q) Z.one then n
    else
      let d = Z.to_int (Z.erem (Q.den q) pz) in
      if d = 0 then raise Undefined else n * inv d mod coprime_prime
  in
  (* the residue of the lower variable [i] *)
  let point i = md (1_000_003 + (7_919 * i * i) + (104_729 * i)) in
  let rec ev p =
    match p with
    | C q -> of_q q
    | P (w, cs) ->
        let a = point w in
        let acc = (* global-ok: local to one call *) ref 0 in
        for i = Array.length cs - 1 downto 0 do
          acc := md ((!acc * a) + ev cs.(i))
        done;
        !acc
  in
  let image p =
    match p with
    | P (w, cs) when w = v -> Array.map ev cs
    | _ -> raise Undefined
  in
  (* degree of the gcd of two residue polynomials (low to high), leading
     coefficients nonzero *)
  let strip a =
    let n = (* global-ok: local to one call *) ref (Array.length a) in
    while !n > 0 && a.(!n - 1) = 0 do
      decr n
    done;
    Array.sub a 0 !n
  in
  let rem a b =
    (* a mod b, b with nonzero leading coefficient *)
    let a = Array.copy a in
    let db = Array.length b - 1 in
    let il = inv b.(db) in
    for k = Array.length a - 1 downto db do
      let c = a.(k) * il mod coprime_prime in
      if c <> 0 then
        for i = 0 to db do
          a.(k - db + i) <- md (a.(k - db + i) - (c * b.(i) mod coprime_prime))
        done
    done;
    strip (Array.sub a 0 (min (Array.length a) db))
  in
  let rec gdeg a b =
    if Array.length b = 0 then Array.length a - 1 else gdeg b (rem a b)
  in
  match (image f, image g) with
  | exception Undefined -> false
  | fa, ga ->
      let n = Array.length fa and m = Array.length ga in
      n >= 2 && m >= 2 && fa.(n - 1) <> 0 && ga.(m - 1) <> 0
      && (if n >= m then gdeg fa ga else gdeg ga fa) = 0

(* [gcd p q]: a greatest common divisor in Q[x0, x1, ...], [normalize]d
   (so defined exactly, not only up to a unit); [gcd 0 0 = 0].  By recursion
   on the main variable: contents by [gcd] of the coefficients, primitive
   parts by a primitive pseudo-remainder sequence.
   [content v p]: the gcd of the coefficients of [p] in [v] ([normalize p] if
   [p] does not mention [v]); [primpart v p = p / content v p], so that
   [content v p * primpart v p = p] exactly. *)
let rec gcd p q =
  if is_zero p then normalize q
  else if is_zero q then normalize p
  else
    match (p, q) with
    | C _, _ | _, C _ -> one
    | P (v, _), P (w, _) ->
        if v < w then gcd p (content w q)
        else if w < v then gcd (content v p) q
        else
          let cp = content v p and cq = content v q in
          let c = gcd cp cq in
          let pp = div_exact p cp and pq = div_exact q cq in
          let a, b =
            if degree v pp >= degree v pq then (pp, pq) else (pq, pp)
          in
          (* When the primitive parts are certified coprime in [v], the
             sequence below would end in [one] (a remainder of degree 0:
             it cannot end in a divisor of positive degree), so the result
             is computed from [one] directly -- the same value, without the
             pseudo-remainders, whose rational coefficients dominated the
             coprime-basis construction of the decompositions. *)
          if coprime_certified v pp pq then normalize (mul c (primpart v one))
          else
          (* primitive pseudo-remainder sequence *)
          let rec prs a b =
            let r = prem v a b in
            if is_zero r then b
            else if degree v r = 0 then one
            else prs b (normalize (primpart v r))
          in
          normalize (mul c (primpart v (prs a b)))

and content v p =
  match p with
  | P (w, cs) when w = v -> Array.fold_left (fun acc c -> gcd acc c) zero cs
  | _ -> normalize p

and primpart v p = if is_zero p then p else div_exact p (content v p)

(* The square-free part of [p] in its main variable times the square-free
   part of its content, recursively: a polynomial with the same zero set as
   [p] and no repeated factor; [normalize]d. *)
let rec sqfree p =
  match p with
  | C q -> if Q.equal q Q.zero then zero else one
  | P (v, _) ->
      let c = content v p in
      let pp = div_exact p c in
      let g = gcd pp (deriv v pp) in
      normalize (mul (sqfree c) (div_exact pp g))

(* [psc_det v a b j]: the j-th principal subresultant coefficient of [a] and
   [b] in [v], as the determinant of the (m+n-2j)-square matrix formed by the
   leading m+n-2j columns of the rows x^(n-j-1)a, ..., a, x^(m-j-1)b, ..., b
   (m = deg_v a, n = deg_v b, 0 <= j <= min m n), computed by fraction-free
   Bareiss elimination.  The reference definition; [psc] and [resultant]
   are checked against it. *)
let psc_det v a b j =
  let ac = coeffs_in v a and bc = coeffs_in v b in
  let m = Array.length ac - 1 and n = Array.length bc - 1 in
  if m < 0 || n < 0 then zero
  else if j < 0 || j > min m n then
    invalid_arg "Poly.psc_det: index out of range"
  else
    let size = m + n - (2 * j) in
    if size = 0 then one
    else
      let width = m + n - j in
      (* coefficient of x^(width - 1 - col) *)
      let row_of coeffs deg shift =
        Array.init size (fun col ->
            let e = width - 1 - col - shift in
            if e >= 0 && e <= deg then coeffs.(e) else zero)
      in
      let rows =
        Array.append
          (Array.init (n - j) (fun i -> row_of ac m (n - j - 1 - i)))
          (Array.init (m - j) (fun i -> row_of bc n (m - j - 1 - i)))
      in
      let mat = Array.map Array.copy rows in
      let sign = ref 1 in
      let prev = ref one in
      let singular = ref false in
      (try
         for k = 0 to size - 2 do
           (* pivot *)
           if is_zero mat.(k).(k) then (
             let r = ref (k + 1) in
             while !r < size && is_zero mat.(!r).(k) do
               incr r
             done;
             if !r = size then (
               singular := true;
               raise Exit);
             let tmp = mat.(k) in
             mat.(k) <- mat.(!r);
             mat.(!r) <- tmp;
             sign := - !sign);
           for i = k + 1 to size - 1 do
             for l = k + 1 to size - 1 do
               mat.(i).(l) <-
                 div_exact
                   (sub
                      (mul mat.(i).(l) mat.(k).(k))
                      (mul mat.(i).(k) mat.(k).(l)))
                   !prev
             done;
             mat.(i).(k) <- zero
           done;
           prev := mat.(k).(k)
         done
       with Exit -> ());
      if !singular then zero
      else
        let d = mat.(size - 1).(size - 1) in
        if !sign < 0 then neg d else d

(* [resultant v a b]: Res_v(a, b), by the subresultant algorithm (Cohen, A
   Course in Computational Algebraic Number Theory, Algorithm 3.3.7, without
   the optional content extraction).  Zero if either argument is zero; equal
   to [psc_det v a b 0] otherwise. *)
let resultant v a b =
  if is_zero a || is_zero b then zero
  else
    let deg = degree v in
    let a, b, s =
      if deg a < deg b then
        (b, a, if deg a mod 2 = 1 && deg b mod 2 = 1 then -1 else 1)
      else (a, b, 1)
    in
    if deg b = 0 then
      (* Res(a, c) = c^deg a for a constant c in v *)
      let r = pow b (deg a) in
      if s < 0 then neg r else r
    else
      let rec loop a b g h s =
        let da = deg a and db = deg b in
        let delta = da - db in
        let s = if da mod 2 = 1 && db mod 2 = 1 then -s else s in
        let r = prem v a b in
        let a' = b in
        if is_zero r then None
        else
          let b' = div_exact r (mul g (pow h delta)) in
          let g' = lcoeff_in v a' in
          let h' =
            if delta = 0 then h
            else div_exact (pow g' delta) (pow h (delta - 1))
          in
          if deg b' > 0 then loop a' b' g' h' s
          else
            let da' = deg a' in
            let h'' =
              if da' = 0 then h' (* not reached: deg a' = deg b > 0 *)
              else div_exact (pow (lcoeff_in v b') da') (pow h' (da' - 1))
            in
            Some (if s < 0 then neg h'' else h'')
      in
      match loop a b one one s with None -> zero | Some r -> r

(* The discriminant of [p] in [v], deg_v p = d >= 1, a = lcoeff_in v p:
   Res_v(p, p') = (-1)^(d(d-1)/2) * a * disc_v(p). *)
let discriminant v p =
  let d = degree v p in
  if d < 1 then invalid_arg "Poly.discriminant: degree < 1"
  else
    let r = div_exact (resultant v p (deriv v p)) (lcoeff_in v p) in
    if d * (d - 1) / 2 mod 2 = 1 then neg r else r

(* The principal subresultant coefficients psc_j for j = 0 .. min m n - 1,
   index j at position j (by the reference determinant for now; a
   subresultant-chain implementation replaces it once it can be checked
   against this one). *)
let psc v a b =
  let m = degree v a and n = degree v b in
  if m < 0 || n < 0 then [||]
  else Array.init (min m n) (fun j -> psc_det v a b j)

(* Printing, for diagnostics: variables are written x0, x1, ... *)
let rec to_string p =
  match p with
  | C q -> Q.to_string q
  | P (v, cs) ->
      let terms = ref [] in
      Array.iteri
        (fun i c ->
          if not (is_zero c) then
            let cs =
              match c with C _ -> to_string c | P _ -> "(" ^ to_string c ^ ")"
            in
            let mono =
              if i = 0 then cs
              else
                let x =
                  if i = 1 then Printf.sprintf "x%d" v
                  else Printf.sprintf "x%d^%d" v i
                in
                if equal c one then x else cs ^ "*" ^ x
            in
            terms := mono :: !terms)
        cs;
      String.concat " + " !terms
