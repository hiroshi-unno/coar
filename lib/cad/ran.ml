(* Real algebraic numbers, exactly: root isolation of univariate rational
   polynomials, comparison, the sign of a polynomial at a point whose
   coordinates are real algebraic numbers, and the real roots of a polynomial
   whose lower variables are fixed to such a point (lifting, the step by which
   a cylindrical algebraic decomposition passes from one level to the next).
   Every answer is exact: rationals are Zarith rationals, and no floating
   point is used except in [to_float], which is for printing. *)

(* Univariate polynomials over Q, dense: index = degree, the last entry
   nonzero, the zero polynomial is the empty array.  Every function returns a
   normalised array and never mutates its arguments. *)
module U = struct
  type t = Q.t array

  let norm (a : t) : t =
    let n = ref (Array.length a) in
    while !n > 0 && Q.equal a.(!n - 1) Q.zero do
      decr n
    done;
    if !n = Array.length a then a else Array.sub a 0 !n

  let deg (a : t) = Array.length a - 1
  let is_zero (a : t) = Array.length a = 0
  let lc (a : t) = a.(deg a)

  let eval (a : t) x =
    let acc = ref Q.zero in
    for i = Array.length a - 1 downto 0 do
      acc := Q.add (Q.mul !acc x) a.(i)
    done;
    !acc

  (* The sign of [a] at [x].  When every coefficient is an integer (the
     members of [sturm] are made so), it is the sign of the integer
     d^deg a(n/d) for x = n/d with d > 0 (Zarith keeps denominators
     positive), computed by Horner's rule over Z: the same sign without a
     gcd per operation, which rational arithmetic pays. *)
  let sign_at a x =
    let n = Array.length a in
    if n > 0 && Array.for_all (fun c -> Z.equal (Q.den c) Z.one) a then (
      let num = Q.num x and den = Q.den x in
      let acc = (* global-ok: local to one call *) ref (Q.num a.(n - 1)) in
      let dpow = (* global-ok: local to one call *) ref Z.one in
      for i = n - 2 downto 0 do
        dpow := Z.mul !dpow den;
        acc := Z.add (Z.mul !acc num) (Z.mul (Q.num a.(i)) !dpow)
      done;
      Z.sign !acc)
    else Q.sign (eval a x)
  let scale c (a : t) = norm (Array.map (Q.mul c) a)

  let sub (a : t) (b : t) =
    let n = max (Array.length a) (Array.length b) in
    norm
      (Array.init n (fun i ->
           let x = if i < Array.length a then a.(i) else Q.zero in
           let y = if i < Array.length b then b.(i) else Q.zero in
           Q.sub x y))

  let mul (a : t) (b : t) =
    if is_zero a || is_zero b then [||]
    else
      let r = Array.make (Array.length a + Array.length b - 1) Q.zero in
      Array.iteri
        (fun i x ->
          Array.iteri (fun j y -> r.(i + j) <- Q.add r.(i + j) (Q.mul x y)) b)
        a;
      norm r

  let deriv (a : t) =
    if Array.length a <= 1 then [||]
    else
      norm
        (Array.init
           (Array.length a - 1)
           (fun i -> Q.mul (Q.of_int (i + 1)) a.(i + 1)))

  (* [divrem a b] with [b] nonzero: [(q, r)] with [a = q*b + r], [deg r < deg b]. *)
  let divrem (a : t) (b : t) =
    if is_zero b then raise Division_by_zero;
    let db = deg b in
    let r = Array.copy a in
    let da = deg a in
    if da < db then ([||], a)
    else
      let q = Array.make (da - db + 1) Q.zero in
      let lb = lc b in
      for k = da downto db do
        let c = Q.div r.(k) lb in
        q.(k - db) <- c;
        if not (Q.equal c Q.zero) then
          for i = 0 to db do
            r.(k - db + i) <- Q.sub r.(k - db + i) (Q.mul c b.(i))
          done
      done;
      (norm q, norm (Array.sub r 0 db))

  let monic a = if is_zero a then a else scale (Q.inv (lc a)) a

  (* The monic gcd ([gcd 0 0 = 0]). *)
  let rec gcd a b =
    (* monic remainders keep the coefficient sizes polynomial (they are
       quotients of subresultants); unnormalised Euclid over Q grows them
       exponentially *)
    if is_zero b then monic a else gcd b (monic (snd (divrem a b)))

  (* The monic square-free part: same real and complex zeros, all simple. *)
  let sqfree a =
    if deg a <= 0 then monic a else monic (fst (divrem a (gcd a (deriv a))))

  (* [interpolate pts]: the polynomial of degree < length pts through the
     points [(x_i, y_i)], the x_i distinct (Newton's divided differences). *)
  let interpolate pts =
    let xs = Array.of_list (List.map fst pts) in
    let c = Array.of_list (List.map snd pts) in
    let n = Array.length xs in
    for j = 1 to n - 1 do
      for i = n - 1 downto j do
        c.(i) <- Q.div (Q.sub c.(i) c.(i - 1)) (Q.sub xs.(i) xs.(i - j))
      done
    done;
    (* Horner on the Newton form *)
    let acc = ref [||] in
    for i = n - 1 downto 0 do
      acc := sub (mul !acc [| Q.neg xs.(i); Q.one |]) [| Q.neg c.(i) |]
    done;
    !acc

  (* A Sturm sequence of a nonzero [p]: p, p', and then each member the
     negated remainder of the two before it, each member scaled to its
     positive multiple with coprime integer coefficients.  Every member is a positive rational
     multiple of the corresponding member of the classical sequence
     p, p', -rem(p, p'), ... (by induction: if a = c b0 and b = d b1 with
     c, d > 0, then -rem(a, b) = -c rem(b0, b1), since the remainder is
     linear in the dividend and unchanged by scaling the divisor), so the
     two have the same sign at every point, the same sign changes, and
     [count] answers the same; the stored sequence is only ever read
     through [count] and [changes].  Why the scaling: the unscaled
     remainders over Q grow their coefficients exponentially along the
     sequence (as unnormalised Euclid does, see [gcd]), and on a lifting
     step of a two-variable decomposition with 20 input polynomials the
     isolation of the lifted roots took 142 s of a 175 s reading, almost
     all in big-integer gcds of those coefficients. *)
  let sturm p =
    (* the positive rational multiple of a nonzero [a] with coprime integer
       coefficients *)
    let prim a =
      if is_zero a then a
      else
        let l =
          Array.fold_left (fun acc c -> Z.lcm acc (Q.den c)) Z.one a
        in
        let g =
          Array.fold_left (fun acc c -> Z.gcd acc (Q.num c)) Z.zero a
        in
        scale (Q.make l g) a
    in
    let rec go a b acc =
      if is_zero b then List.rev acc
      else
        let r = prim (norm (Array.map Q.neg (snd (divrem a b)))) in
        go b r (b :: acc)
    in
    let p = prim p in
    go p (prim (deriv p)) [ p ]

  let changes seq x =
    let _, n =
      List.fold_left
        (fun (prev, n) a ->
          let s = sign_at a x in
          if s = 0 then (prev, n)
          else if prev <> 0 && s <> prev then (s, n + 1)
          else (s, n))
        (0, 0) seq
    in
    n

  (* With [seq = sturm p] for a square-free [p] and [a < b]: the number of
     distinct real roots of [p] in the half-open interval (a, b]. *)
  let count seq a b = changes seq a - changes seq b

  (* A rational strictly greater than the absolute value of every complex
     root of a nonzero [p] of degree >= 1 (Cauchy's bound, plus one). *)
  let root_bound a =
    let l = lc a in
    let m = ref Q.zero in
    for i = 0 to deg a - 1 do
      m := Q.max !m (Q.abs (Q.div a.(i) l))
    done;
    Q.add !m (Q.of_int 2)
end

(* [to_u v p]: the coefficients of [p] in [v]; [p] must mention no variable
   other than [v] (else [Invalid_argument]). *)
let to_u v p : U.t =
  if List.exists (fun w -> w <> v) (Poly.vars p) then
    invalid_arg "Ran.to_u: polynomial is not univariate in the given variable";
  U.norm
    (Array.map
       (function Poly.C q -> q | Poly.P _ -> invalid_arg "Ran.to_u")
       (Poly.coeffs_in v p))

let of_u v (a : U.t) = Poly.mk v (Array.map Poly.const a)

(* An irrational-or-not algebraic number given by isolation.
   Invariant: [p] is square-free of degree >= 2 with exactly one real root in
   the open interval (lo, hi), lo < hi, p(lo) <> 0, p(hi) <> 0, and
   [s_lo = sign p(lo)]; [sturm] is the Sturm sequence of [p].  When a
   bisection point happens to be the root, [exact] records it, and from then
   on the number is that rational.  Refinement only shrinks the interval
   around the same root, so the value never changes. *)
type alg = {
  p : U.t;
  sturm : U.t list;
  mutable lo : Q.t;
  mutable hi : Q.t;
  s_lo : int;
  mutable exact : Q.t option;
}

type t = Rat of Q.t | Alg of alg

exception Nullified
exception Degenerate

let of_q q = Rat q
let norm = function Alg { exact = Some q; _ } -> Rat q | x -> x
let is_rational a = match norm a with Rat _ -> true | Alg _ -> false

(* Halve the isolating interval (keeps the invariant; may set [exact]). *)
let refine al =
  if al.exact = None then
    let m = Q.div (Q.add al.lo al.hi) (Q.of_int 2) in
    let s = U.sign_at al.p m in
    if s = 0 then al.exact <- Some m
    else if s = al.s_lo then al.lo <- m
    else al.hi <- m

(* An interval [l, h] of rationals containing the number (a point for a
   rational). *)
let bounds a = match norm a with Rat q -> (q, q) | Alg al -> (al.lo, al.hi)

let to_float a =
  let l, h = bounds a in
  Q.to_float (Q.div (Q.add l h) (Q.of_int 2))

let to_string a =
  match norm a with
  | Rat q -> Q.to_string q
  | Alg al ->
      Printf.sprintf "root of %s in (%s, %s) ~ %g"
        (Poly.to_string (of_u 0 al.p))
        (Q.to_string al.lo) (Q.to_string al.hi) (to_float a)

(* [cmp_alg_rat al q] = compare(alpha, q) for the number [al]. *)
let rec cmp_alg_rat al q =
  match al.exact with
  | Some r -> Q.compare r q
  | None ->
      if Q.leq q al.lo then 1
      else if Q.geq q al.hi then -1
      else if U.sign_at al.p q = 0 then 0
      else (
        refine al;
        cmp_alg_rat al q)

(* Exact comparison.  Two isolated numbers are equal iff the gcd of their
   defining polynomials has a root in the intersection of their intervals
   (each interval holds one root of its polynomial only); otherwise they
   differ, and refining both separates the intervals. *)
let rec compare a b =
  match (norm a, norm b) with
  | Rat x, Rat y -> Q.compare x y
  | Alg al, Rat y -> cmp_alg_rat al y
  | Rat x, Alg al -> -cmp_alg_rat al x
  | Alg a1, Alg a2 ->
      if a1 == a2 then 0
      else if Q.leq a1.hi a2.lo then -1
      else if Q.leq a2.hi a1.lo then 1
      else
        let l = Q.max a1.lo a2.lo and h = Q.min a1.hi a2.hi in
        let g = U.gcd a1.p a2.p in
        if U.deg g >= 1 && U.count (U.sturm g) l h > 0 then 0
        else (
          refine a1;
          refine a2;
          compare a b)

let equal a b = compare a b = 0

(* [roots_u p]: the distinct real roots of a univariate [p], increasing; [[]]
   for a constant (including zero).  Rational roots found by a bisection or
   of a linear factor of the square-free part come back as [Rat]. *)
let isolate_sqfree (ps : U.t) =
  if U.deg ps <= 0 then []
  else if U.deg ps = 1 then [ Rat (Q.neg (Q.div ps.(0) ps.(1))) ]
  else
    let seq = U.sturm ps in
    let zero_at x = U.sign_at ps x = 0 in
    (* the roots in the open interval (lo, hi), n of them *)
    let rec iso lo hi n =
      if n = 0 then []
      else if n = 1 && (not (zero_at lo)) && not (zero_at hi) then
        [
          Alg
            {
              p = ps;
              sturm = seq;
              lo;
              hi;
              s_lo = U.sign_at ps lo;
              exact = None;
            };
        ]
      else
        let m = Q.div (Q.add lo hi) (Q.of_int 2) in
        let zm = zero_at m in
        let nl = U.count seq lo m - if zm then 1 else 0 in
        let nr = U.count seq m hi - if zero_at hi then 1 else 0 in
        iso lo m nl @ (if zm then [ Rat m ] else []) @ iso m hi nr
    in
    let b = U.root_bound ps in
    iso (Q.neg b) b (U.count seq (Q.neg b) b)

(* [roots_u p]: the distinct real roots of a univariate [p], increasing; [[]]
   for a constant (including zero).  The square-free part is split into its
   irreducible factors over Q first, so that every irrational root carries
   its minimal polynomial (up to a rational factor) -- which keeps the
   degrees of the resultants in [sign_at] and [lift] at their least --
   and every rational root comes back as [Rat]. *)
let roots_u (p : U.t) =
  if U.deg p <= 0 then []
  else
    let ps = U.sqfree p in
    let factors =
      if U.deg ps <= 1 then [ ps ] else Factor.irreducible_factors ps
    in
    List.sort compare (List.concat_map isolate_sqfree factors)

(* [roots p]: the distinct real roots of a polynomial in at most one
   variable, increasing. *)
let roots p = match Poly.level p with -1 -> [] | v -> roots_u (to_u v p)

(* The sign of a univariate rational polynomial at [a].  Zero iff the gcd
   with the defining polynomial vanishes inside the isolating interval;
   otherwise the interval is shrunk until [q] has no root in it, and the
   sign is read at its midpoint. *)
let sign_u a (q : U.t) =
  match norm a with
  | Rat x -> U.sign_at q x
  | Alg al ->
      if U.is_zero q then 0
      else if U.deg q = 0 then Q.sign q.(0)
      else
        let g = U.gcd al.p q in
        if U.deg g >= 1 && U.count (U.sturm g) al.lo al.hi > 0 then 0
        else
          let qs = U.sturm (U.sqfree q) in
          let rec loop () =
            match al.exact with
            | Some r -> U.sign_at q r
            | None ->
                (* roots of q in the open interval: a root of q at a
                   fixed endpoint must not keep the loop refining *)
                let open_count =
                  U.count qs al.lo al.hi
                  - if U.sign_at q al.hi = 0 then 1 else 0
                in
                if open_count = 0 then
                  U.sign_at q (Q.div (Q.add al.lo al.hi) (Q.of_int 2))
                else (
                  refine al;
                  loop ())
          in
          loop ()

(* [sign_univariate a q]: the sign of [q] at [a], for [q] in at most one
   variable (whichever it is). *)
let sign_univariate a q =
  match Poly.level q with
  | -1 -> U.sign_at (to_u 0 q) Q.zero
  | v -> sign_u a (to_u v q)

(* Exact interval evaluation of [p] on a box: [box v] is a closed rational
   interval for variable [v]; the result is a closed interval containing every
   value of [p] on the box, whose width tends to zero with the box's. *)
let rec ieval box p =
  match p with
  | Poly.C q -> (q, q)
  | Poly.P (w, cs) ->
      let xl, xh = box w in
      let mul (a, b) (c, d) =
        let l = [ Q.mul a c; Q.mul a d; Q.mul b c; Q.mul b d ] in
        (List.fold_left Q.min (List.hd l) l, List.fold_left Q.max (List.hd l) l)
      in
      let acc = ref (ieval box cs.(Array.length cs - 1)) in
      for i = Array.length cs - 2 downto 0 do
        let l, h = mul !acc (xl, xh) in
        let cl, ch = ieval box cs.(i) in
        acc := (Q.add l cl, Q.add h ch)
      done;
      !acc

let alg_of a = match norm a with Alg al -> Some al | Rat _ -> None

(* The sign of [q] at a point of at least two algebraic coordinates.  The
   value beta = q(point) is a root of R(y) = res over the algebraic
   coordinates of (y - q) with their defining polynomials, which is never the
   zero polynomial (its leading coefficient in y is a product of leading
   coefficients of defining polynomials).  If R(0) <> 0 then beta <> 0, and
   interval evaluation on shrinking boxes eventually excludes 0.  If R(0) = 0,
   every nonzero root of R has absolute value above a computable delta
   (Cauchy's bound on the reciprocal polynomial), so beta = 0 as soon as the
   interval lies inside (-delta, delta). *)
let sign_multi (pt : t array) q vs =
  let box v = bounds pt.(v) in
  let refine_all () =
    List.iter
      (fun i -> match alg_of pt.(i) with Some al -> refine al | None -> ())
      vs
  in
  let decided () =
    let l, h = ieval box q in
    if Q.gt l Q.zero then Some 1 else if Q.lt h Q.zero then Some (-1) else None
  in
  (* a nonzero sign is almost always decided by a few refinements; the
     resultant below, whose degree is the product of the defining
     polynomials' degrees, is needed only to certify a zero *)
  let rec cheap n =
    match decided () with
    | Some s -> Some s
    | None ->
        if n = 0 then None
        else (
          refine_all ();
          cheap (n - 1))
  in
  match cheap 8 with
  | Some s -> s
  | None ->
      (* beta = q(point) is a root of R(y) = res over the algebraic
         coordinates of (y - q) with their defining polynomials; R is never
         zero (its leading coefficient in y is a product of leading
         coefficients of defining polynomials) and has degree at most the
         product D of their degrees.  R is never formed symbolically: R(c)
         for a rational c is a chain of resultants of c - q, which has one
         variable fewer, and R's coefficients, needed only when R(0) = 0, are
         interpolated from R(0), ..., R(D). *)
      let r_at c =
        let f =
          List.fold_left
            (fun f i ->
              match alg_of pt.(i) with
              | Some al -> Poly.resultant i f (of_u i al.p)
              | None -> (
                  match norm pt.(i) with
                  | Rat r -> Poly.eval_var i r f
                  | Alg _ -> assert false))
            (Poly.sub (Poly.const c) q)
            vs
        in
        match f with Poly.C v -> v | Poly.P _ -> assert false
      in
      let delta =
        if not (Q.equal (r_at Q.zero) Q.zero) then None
        else
          let d =
            List.fold_left
              (fun d i ->
                match alg_of pt.(i) with Some al -> d * U.deg al.p | None -> d)
              1 vs
          in
          let r =
            U.interpolate
              (List.init (d + 1) (fun j ->
                   let c = Q.of_int j in
                   (c, r_at c)))
          in
          (* r = y^m * s with s(0) <> 0: the nonzero roots of r are the roots
             of s (no square-free part needed) *)
          let m0 = ref 0 in
          while Q.equal r.(!m0) Q.zero do
            incr m0
          done;
          let s = Array.sub r !m0 (Array.length r - !m0) in
          let m = ref Q.zero in
          for i = 1 to U.deg s do
            m := Q.max !m (Q.abs (Q.div s.(i) s.(0)))
          done;
          Some (Q.inv (Q.add Q.one !m))
      in
      let rec loop () =
        match decided () with
        | Some s -> s
        | None -> (
            let l, h = ieval box q in
            match delta with
            | Some d when Q.lt (Q.neg d) l && Q.lt h d -> 0
            | _ ->
                refine_all ();
                loop ())
      in
      loop ()

(* [sign_at pt q]: the sign of [q] at the point whose coordinate for variable
   [i] is [pt.(i)]; every variable of [q] must be < [Array.length pt] (else
   [Invalid_argument]).  Exact. *)
let sign_at (pt : t array) q =
  if Poly.level q >= Array.length pt then
    invalid_arg "Ran.sign_at: variable outside the point";
  let q = (* global-ok: local to one call *) ref q in
  Array.iteri
    (fun i a ->
      match norm a with Rat r -> q := Poly.eval_var i r !q | Alg _ -> ())
    pt;
  match Poly.vars !q with
  | [] -> ( match !q with Poly.C c -> Q.sign c | Poly.P _ -> assert false)
  | [ i ] -> sign_u pt.(i) (to_u i !q)
  | vs -> sign_multi pt !q vs

(* [lift pt p]: the distinct real roots, increasing, of the univariate
   polynomial p(pt.(0), ..., pt.(k-1), x) in x = variable k, k = Array.length
   pt; [p] must have level <= k.  Raises [Nullified] when that polynomial is
   identically zero (every coefficient in x vanishes at the point).
   Method: the coefficients that vanish at the point are dropped (the
   polynomial is unchanged there); the algebraic coordinates are eliminated by
   resultants with their defining polynomials, giving a univariate R(x) of
   which every root of p(pt, x) is a root; the roots of R are kept where p
   vanishes, by [sign_at].  A resultant that comes out zero means the current
   polynomial shares a factor g with the defining polynomial; when g does not
   vanish at the coordinate, the defining polynomial is divided by g and the
   step retried.  Raises [Degenerate] when that does not resolve it (the
   answer is then unknown, never wrong). *)
(* Whether [lift] tries the sign-change proof of a root, and
   [Decomp] the known-zero signs ([sign_nonzero]), before the exact zero
   test; both are exact, so this changes only the time.  The environment
   variable COAR_CAD_NO_FAST_SIGNS turns them off (a same-binary control). *)
let fast_signs =
  (* global-ok: read once from the environment (a same-binary control) *)
  Sys.getenv_opt "COAR_CAD_NO_FAST_SIGNS" = None

let lift (pt : t array) p =
  let k = Array.length pt in
  if Poly.level p > k then
    invalid_arg "Ran.lift: polynomial above the lifting variable";
  let p = (* global-ok: local to one call *) ref p in
  Array.iteri
    (fun i a ->
      match norm a with Rat r -> p := Poly.eval_var i r !p | Alg _ -> ())
    pt;
  let cs = Poly.coeffs_in k !p in
  let cs = Array.map (fun c -> if sign_at pt c = 0 then Poly.zero else c) cs in
  if Array.for_all Poly.is_zero cs then raise Nullified;
  let p = Poly.of_coeffs_in k cs in
  if Poly.degree k p <= 0 then []
  else
    let algs = List.filter (fun v -> v < k) (Poly.vars p) in
    let f =
      List.fold_left
        (fun f i ->
          match alg_of pt.(i) with
          | None -> (
              match norm pt.(i) with
              | Rat r -> Poly.eval_var i r f
              | Alg _ -> assert false)
          | Some al ->
              let rec step (pi : U.t) =
                let r = Poly.resultant i f (of_u i pi) in
                if not (Poly.is_zero r) then r
                else
                  let g = to_u i (Poly.gcd f (of_u i pi)) in
                  if U.deg g >= 1 && sign_u pt.(i) g <> 0 then
                    step (fst (U.divrem pi g))
                  else raise Degenerate
              in
              step al.p)
        p algs
    in
    if Poly.is_zero f then raise Degenerate;
    let r = to_u k f in
    (* most candidates are roots of another conjugate's factor: exclude them
       first by interval evaluation on a few refinements, which is cheap,
       and decide the rest exactly *)
    let excluded b =
      let pt' = Array.append pt [| b |] in
      let box v = bounds pt'.(v) in
      let rec go n =
        let l, h = ieval box p in
        if Q.gt l Q.zero || Q.lt h Q.zero then true
        else if n = 0 then false
        else (
          Array.iter
            (fun a -> match alg_of a with Some al -> refine al | None -> ())
            pt';
          go (n - 1))
      in
      go 12
    in
    (* A candidate b is a root of p(pt, x) exactly when its sign there is
       zero; deciding a zero by [sign_at] costs a resultant chain of degree
       the product of every algebraic coordinate's degree (on a 2-variable
       decomposition with coordinates of degree 9 and 27, hundreds of
       resultants per candidate), so a cheaper exact proof is tried first.
       Every root of p(pt, x) is a root of r.  If b's isolating interval
       (lo, hi) holds no other root of r's square-free part and neither
       endpoint is a root of it, then p(pt, x) has at most the one root b in
       [lo, hi], and when it takes opposite nonzero signs at lo and hi it has
       a root there (intermediate values), which must be b.  The endpoint
       signs are signs at a point whose last coordinate is rational, so they
       are taken one level down.  Where the test does not apply (b rational,
       an endpoint sign zero, no sign change -- for instance a root of even
       multiplicity), [sign_at] decides as before. *)
    let rs = U.sqfree r in
    let rseq = lazy (U.sturm rs) in
    let by_sign_change b =
      match alg_of b with
      | None -> false
      | Some al ->
          let rec isolated n =
            if al.exact <> None || n > 40 then false
            else if
              U.sign_at rs al.lo <> 0
              && U.sign_at rs al.hi <> 0
              && U.count (Lazy.force rseq) al.lo al.hi = 1
            then true
            else (
              refine al;
              isolated (n + 1))
          in
          isolated 0
          &&
          let at x = sign_at pt (Poly.eval_var k x p) in
          let sl = at al.lo and sh = at al.hi in
          sl <> 0 && sh <> 0 && sl <> sh
    in
    List.filter
      (fun b ->
        (not (excluded b))
        && ((fast_signs && by_sign_change b)
           || sign_at (Array.append pt [| b |]) p = 0))
      (roots_u r)

(* [sign_nonzero pt q]: [sign_at pt q] for a [q] the caller knows does not
   vanish at [pt] (in a decomposition: a basis member at a sample where its
   lifting found no root, and which is not identically zero on the fibre).
   The value being nonzero, interval evaluation on shrinking boxes decides
   it, and no resultant is needed to certify a zero.  After a bounded
   number of refinements it falls back to [sign_at], which is exact
   whatever the caller knew, so a wrong premise costs time, never a wrong
   sign. *)
let sign_nonzero (pt : t array) q =
  if Poly.level q >= Array.length pt then
    invalid_arg "Ran.sign_nonzero: variable outside the point";
  let q' = (* global-ok: local to one call *) ref q in
  Array.iteri
    (fun i a ->
      match norm a with Rat r -> q' := Poly.eval_var i r !q' | Alg _ -> ())
    pt;
  match Poly.vars !q' with
  | [] | [ _ ] -> sign_at pt q
  | vs ->
      let box v = bounds pt.(v) in
      let rec loop n =
        let l, h = ieval box !q' in
        if Q.gt l Q.zero then 1
        else if Q.lt h Q.zero then -1
        else if n = 0 then sign_at pt q
        else (
          List.iter
            (fun i ->
              match alg_of pt.(i) with Some al -> refine al | None -> ())
            vs;
          loop (n - 1))
      in
      loop 60

(* The simplest rational found in the open interval (u, l), u < l: an integer
   (0 first) when one lies there, else the dyadic with the least power of two. *)
let simple_between u l =
  let floor q = Q.of_bigint (Z.fdiv (Q.num q) (Q.den q)) in
  let ceil q = Q.of_bigint (Z.cdiv (Q.num q) (Q.den q)) in
  if Q.lt u Q.zero && Q.lt Q.zero l then Q.zero
  else
    let n =
      if Q.geq u Q.zero then Q.add (floor u) Q.one else Q.sub (ceil l) Q.one
    in
    if Q.lt u n && Q.lt n l then n
    else
      let rec go s =
        let n = Q.div (Q.add (floor (Q.mul u s)) Q.one) s in
        if Q.lt n l then n else go (Q.mul s (Q.of_int 2))
      in
      go (Q.of_int 2)

(* [between a b], [a < b] (else [Invalid_argument]): a simple rational
   strictly between them. *)
let rec between a b =
  let u = match norm a with Rat r -> r | Alg al -> al.hi in
  let l = match norm b with Rat r -> r | Alg al -> al.lo in
  if Q.lt u l then simple_between u l
  else (
    (match (alg_of a, alg_of b) with
    | None, None -> invalid_arg "Ran.between: not a < b"
    | x, y ->
        Option.iter refine x;
        Option.iter refine y);
    between a b)

(* [below a] < a and [above a] > a, integers. *)
let below a =
  let floor q = Q.of_bigint (Z.fdiv (Q.num q) (Q.den q)) in
  match norm a with
  | Rat r ->
      let f = floor r in
      if Q.lt f r then f else Q.sub f Q.one
  | Alg al -> floor al.lo

let above a =
  let ceil q = Q.of_bigint (Z.cdiv (Q.num q) (Q.den q)) in
  match norm a with
  | Rat r ->
      let c = ceil r in
      if Q.gt c r then c else Q.add c Q.one
  | Alg al -> ceil al.hi
