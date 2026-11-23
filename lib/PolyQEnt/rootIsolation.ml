(* Exact real-root isolation of univariate polynomials with rational
   coefficients, and the characteristic polynomial of a rational matrix: the
   candidate multipliers of the consecution condition of Ji, Fu, Fang and
   Chen, "Affine Loop Invariant Generation via Matrix Algebra", CAV 2022,
   are the real roots of [det(T^T - mu I)] (Prop. 1, the unguarded case) and
   of univariate rational equations (Prop. 5, the guarded one).

   Methods.  Roots are counted by Sturm's theorem on the square-free part
   ([p / gcd(p, p')], same roots, all simple): the number of distinct real
   roots in [(a, b]] is [V(a) - V(b)], [V] the number of sign changes of the
   Sturm sequence.  Every root lies in [(-B, B)] with Cauchy's bound
   [B = 1 + max |a_i / a_n|].  Intervals are bisected at their midpoints
   until each holds one root; a midpoint that is a root is reported exactly.
   The characteristic polynomial is Faddeev-LeVerrier's recurrence, exact
   over the rationals.  Everything is exact rational arithmetic (Zarith);
   nothing is rounded.

   Contract of [isolate p]: for [p] not identically zero, the list of its
   distinct real roots in increasing order, each either [Exact r] ([p(r) =
   0]) or [Interval (a, b)] with [a < b] rational, neither a root, and
   exactly one root of [p] in the open interval [(a, b)]; the intervals are
   pairwise disjoint.  A rational root may still be reported as an interval
   when [rational_roots_bound] is exceeded (see [isolate]); an irrational
   root is always an interval.  [p] identically zero raises
   [Invalid_argument]. *)
open Core

(** coefficients by degree: [p.(i)] is the coefficient of [x^i] *)
type poly = Q.t array

type root = Exact of Q.t | Interval of Q.t * Q.t

let trim (p : poly) : poly =
  let n = ref (Array.length p) in
  while !n > 0 && Q.equal p.(!n - 1) Q.zero do
    decr n
  done;
  Array.sub p ~pos:0 ~len:!n

let degree p = Array.length (trim p) - 1
let is_zero p = Array.is_empty (trim p)

let eval (p : poly) x =
  Array.fold_right p ~init:Q.zero ~f:(fun c acc -> Q.add c (Q.mul acc x))

let derivative (p : poly) : poly =
  if Array.length p <= 1 then [||]
  else Array.init (Array.length p - 1) ~f:(fun i -> Q.mul (Q.of_int (i + 1)) p.(i + 1))

let sub (p : poly) (q : poly) : poly =
  let n = Int.max (Array.length p) (Array.length q) in
  let get a i = if i < Array.length a then a.(i) else Q.zero in
  trim (Array.init n ~f:(fun i -> Q.sub (get p i) (get q i)))

let mul (p : poly) (q : poly) : poly =
  let p = trim p and q = trim q in
  if Array.is_empty p || Array.is_empty q then [||]
  else (
    let r = Array.create ~len:(Array.length p + Array.length q - 1) Q.zero in
    Array.iteri p ~f:(fun i a ->
        Array.iteri q ~f:(fun j b -> r.(i + j) <- Q.add r.(i + j) (Q.mul a b)));
    r)

(* [divmod p q]: [(s, r)] with [p = s q + r], [degree r < degree q];
   [q] not zero *)
let divmod (p : poly) (q : poly) =
  let q = trim q in
  if Array.is_empty q then invalid_arg "RootIsolation.divmod: division by zero";
  let dq = Array.length q - 1 and lq = q.(Array.length q - 1) in
  let r = Array.copy (trim p) in
  let dr = ref (Array.length r - 1) in
  let s = Array.create ~len:(Int.max 0 (!dr - dq + 1)) Q.zero in
  while !dr >= dq do
    let c = Q.div r.(!dr) lq in
    s.(!dr - dq) <- c;
    for i = 0 to dq do
      r.(!dr - dq + i) <- Q.sub r.(!dr - dq + i) (Q.mul c q.(i))
    done;
    r.(!dr) <- Q.zero;
    decr dr;
    while !dr >= 0 && Q.equal r.(!dr) Q.zero do
      decr dr
    done
  done;
  (trim s, trim r)

let monic (p : poly) =
  let p = trim p in
  if Array.is_empty p then p
  else
    let l = p.(Array.length p - 1) in
    Array.map p ~f:(fun c -> Q.div c l)

let rec gcd (p : poly) (q : poly) =
  if is_zero q then monic p else gcd q (snd (divmod p q))

(* the square-free part: the same real roots, each simple *)
let square_free (p : poly) =
  let g = gcd p (derivative p) in
  monic (fst (divmod p g))

(* Sturm's sequence of a square-free [p]: [p, p', -rem(p_{i-1}, p_i), ...] *)
let sturm (p : poly) =
  let rec go acc a b =
    if is_zero b then List.rev acc
    else
      let r = Array.map (snd (divmod a b)) ~f:Q.neg in
      go (b :: acc) b r
  in
  go [ p ] p (derivative p)

let sign_changes seq x =
  let signs =
    List.filter_map seq ~f:(fun q ->
        let s = Q.sign (eval q x) in
        if s = 0 then None else Some s)
  in
  let rec count = function
    | a :: (b :: _ as rest) -> (if a <> b then 1 else 0) + count rest
    | _ -> 0
  in
  count signs

(* Cauchy's bound: every root [r] has [|r| < bound p] *)
let cauchy_bound (p : poly) =
  let p = trim p in
  let n = Array.length p - 1 in
  let l = Q.abs p.(n) in
  let m = ref Q.zero in
  for i = 0 to n - 1 do
    m := Q.max !m (Q.div (Q.abs p.(i)) l)
  done;
  Q.add Q.one !m

(* the positive divisors of [n > 0], or [None] past [limit] candidate
   divisors tried (trial division up to the square root) *)
let divisors ~limit n =
  let n = Z.abs n in
  if Z.gt n (Z.of_int limit) && Z.gt (Z.sqrt n) (Z.of_int limit) then None
  else
    let acc = ref [] in
    let d = ref Z.one in
    while Z.leq (Z.mul !d !d) n do
      if Z.equal (Z.rem n !d) Z.zero then (
        acc := !d :: !acc;
        let e = Z.div n !d in
        if not (Z.equal e !d) then acc := e :: !acc);
      d := Z.succ !d
    done;
    Some !acc

(* [p] scaled to integer coefficients with no common factor *)
let primitive (p : poly) =
  let p = trim p in
  let den = Array.fold p ~init:Z.one ~f:(fun acc c -> Z.lcm acc (Q.den c)) in
  let ints = Array.map p ~f:(fun c -> Z.div (Z.mul (Q.num c) den) (Q.den c)) in
  let g = Array.fold ints ~init:Z.zero ~f:Z.gcd in
  if Z.equal g Z.zero then ints else Array.map ints ~f:(fun c -> Z.div c g)

let rational_roots_bound = 1_000_000

(* [isolate p]: the contract in the header.  A rational root [u/v] in lowest
   terms has [v] dividing the leading coefficient of [p]'s primitive integer
   form (rational root theorem); once an interval holding one root is
   narrower than [1 / l^2] ([l] that coefficient), it contains at most one
   rational of such a denominator per divisor, which is tested exactly.
   When [l] has no divisor list within [rational_roots_bound] trial
   divisions, rational roots are not looked for and stay intervals. *)
let isolate (p : poly) =
  let p = trim p in
  if Array.is_empty p then invalid_arg "RootIsolation.isolate: the zero polynomial";
  if Array.length p = 1 then []
  else
    let q = square_free p in
    let seq = sturm q in
    let count a b = sign_changes seq a - sign_changes seq b in
    let lead = (primitive q).(degree q) in
    let dens = divisors ~limit:rational_roots_bound lead in
    let width_target = Q.make Z.one (Z.mul lead lead) in
    let two = Q.of_int 2 in
    (* a rational root of [q] in [(a, b)], when the interval is narrow enough
       that each admissible denominator leaves at most one candidate *)
    let rational_in a b =
      match dens with
      | None -> None
      | Some dens ->
          if Q.geq (Q.sub b a) width_target then None
          else
            List.find_map dens ~f:(fun v ->
                let u = Z.cdiv (Z.mul (Q.num a) v) (Q.den a) in
                let r = Q.make u v in
                let r = if Q.leq r a then Q.make (Z.succ u) v else r in
                if Q.lt a r && Q.lt r b && Q.equal (eval q r) Q.zero then Some r
                else None)
    in
    (* a split point of [(a, b)] that is not a root: the midpoint, else
       [a + (b - a) k / (k + 1)] for the first [k = 2, 3, ...] that is not
       (there are finitely many roots) *)
    let split a b =
      let rec try_k k =
        let m = Q.add a (Q.div (Q.mul (Q.sub b a) (Q.of_int k)) (Q.of_int (k + 1))) in
        if Q.equal (eval q m) Q.zero then try_k (k + 1) else m
      in
      try_k 1
    in
    (* the roots of [q] in [(a, b)], [a] and [b] not roots *)
    let rec go a b =
      match count a b with
      | 0 -> []
      | 1 -> refine a b
      | _ ->
          let m = split a b in
          go a m @ go m b
    and refine a b =
      (* exactly one root in [(a, b)], [a] and [b] not roots *)
      match rational_in a b with
      | Some r -> [ Exact r ]
      | None -> (
          match dens with
          | Some _ when Q.geq (Q.sub b a) width_target ->
              let m = Q.div (Q.add a b) two in
              if Q.equal (eval q m) Q.zero then [ Exact m ]
              else if count a m = 1 then refine a m
              else refine m b
          | _ -> [ Interval (a, b) ])
    in
    let bd = cauchy_bound q in
    go (Q.neg bd) bd

(* [charpoly a]: [det(mu I - a)] of the square rational matrix [a], monic of
   degree [n], by Faddeev-LeVerrier: [M_1 = I], [c_{n-1} = -tr a];
   [M_k = a M_{k-1} + c_{n-k+1} I], [c_{n-k} = -tr(a M_k) / k].  The roots of
   [det(mu I - a)] are those of [det(a - mu I)]; [a] and its transpose have
   the same characteristic polynomial. *)
let charpoly (a : Q.t array array) : poly =
  let n = Array.length a in
  if Array.exists a ~f:(fun row -> Array.length row <> n) then
    invalid_arg "RootIsolation.charpoly: not a square matrix";
  let matmul x y =
    Array.init n ~f:(fun i ->
        Array.init n ~f:(fun j ->
            let s = ref Q.zero in
            for k = 0 to n - 1 do
              s := Q.add !s (Q.mul x.(i).(k) y.(k).(j))
            done;
            !s))
  in
  let trace x =
    let s = ref Q.zero in
    for i = 0 to n - 1 do
      s := Q.add !s x.(i).(i)
    done;
    !s
  in
  let c = Array.create ~len:(n + 1) Q.zero in
  c.(n) <- Q.one;
  let id = Array.init n ~f:(fun i -> Array.init n ~f:(fun j -> if i = j then Q.one else Q.zero)) in
  let m = ref id in
  for k = 1 to n do
    let am = matmul a !m in
    let ck = Q.div (Q.neg (trace am)) (Q.of_int k) in
    c.(n - k) <- ck;
    m := Array.mapi am ~f:(fun i row -> Array.mapi row ~f:(fun j x -> if i = j then Q.add x ck else x))
  done;
  c

let str_of_root = function
  | Exact r -> Q.to_string r
  | Interval (a, b) -> sprintf "(%s, %s)" (Q.to_string a) (Q.to_string b)
