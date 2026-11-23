(* Factorisation of univariate polynomials over Q into irreducible factors,
   by the Zassenhaus method (Zassenhaus 1969; see von zur Gathen and
   Gerhard, Modern Computer Algebra, ch. 15): factor modulo a small prime p
   (distinct-degree, then equal-degree splitting after Cantor and
   Zassenhaus), lift the factorisation modulo p^k by Hensel's lemma until p^k
   exceeds twice the leading coefficient times Mignotte's bound on the
   coefficients of any factor, and recombine subsets of the lifted factors by
   trial division over Z.

   Everything is exact.  Arithmetic modulo p uses native ints, so p is kept
   below 2^30 and every product of two residues fits in 63 bits. *)

(* ---------------------------------------------------------------------- *)
(* Polynomials over Z/pZ: int arrays, index = degree, normalised (no
   trailing zero; the zero polynomial is [||]), residues in [0, p). *)
module Zp = struct
  let norm a =
    let n = ref (Array.length a) in
    while !n > 0 && a.(!n - 1) = 0 do
      decr n
    done;
    if !n = Array.length a then a else Array.sub a 0 !n

  let deg a = Array.length a - 1
  let md p x = ((x mod p) + p) mod p

  let add p a b =
    let n = max (Array.length a) (Array.length b) in
    norm
      (Array.init n (fun i ->
           let x = if i < Array.length a then a.(i) else 0 in
           let y = if i < Array.length b then b.(i) else 0 in
           (x + y) mod p))

  let sub p a b =
    let n = max (Array.length a) (Array.length b) in
    norm
      (Array.init n (fun i ->
           let x = if i < Array.length a then a.(i) else 0 in
           let y = if i < Array.length b then b.(i) else 0 in
           md p (x - y)))

  let mul p a b =
    if a = [||] || b = [||] then [||]
    else
      let r = Array.make (Array.length a + Array.length b - 1) 0 in
      Array.iteri
        (fun i x ->
          if x <> 0 then
            Array.iteri (fun j y -> r.(i + j) <- (r.(i + j) + (x * y)) mod p) b)
        a;
      norm r

  let scale p c a = norm (Array.map (fun x -> x * c mod p) a)

  (* The inverse of a nonzero residue (p prime). *)
  let inv p x =
    let rec eg a b =
      if b = 0 then (a, 1, 0)
      else
        let g, s, t = eg b (a mod b) in
        (g, t, s - (a / b * t))
    in
    let _, s, _ = eg (md p x) p in
    md p s

  (* [divrem p a b], [b] nonzero: [(q, r)], [a = q*b + r], [deg r < deg b]. *)
  let divrem p a b =
    let db = deg b in
    if db < 0 then raise Division_by_zero;
    let r = Array.copy a in
    let da = deg a in
    if da < db then ([||], a)
    else
      let q = Array.make (da - db + 1) 0 in
      let il = inv p b.(db) in
      for k = da downto db do
        let c = r.(k) * il mod p in
        q.(k - db) <- c;
        if c <> 0 then
          for i = 0 to db do
            r.(k - db + i) <- md p (r.(k - db + i) - (c * b.(i) mod p))
          done
      done;
      (norm q, norm (Array.sub r 0 db))

  let monic p a = if a = [||] then a else scale p (inv p a.(deg a)) a

  let rec gcd p a b =
    if b = [||] then monic p a else gcd p b (snd (divrem p a b))

  (* [ext p a b]: [(g, s, t)] with [s*a + t*b = g = gcd a b] (monic). *)
  let ext p a b =
    let rec go r0 s0 t0 r1 s1 t1 =
      if r1 = [||] then
        let c = inv p r0.(deg r0) in
        (scale p c r0, scale p c s0, scale p c t0)
      else
        let q, r2 = divrem p r0 r1 in
        go r1 s1 t1 r2 (sub p s0 (mul p q s1)) (sub p t0 (mul p q t1))
    in
    go a [| 1 |] [||] b [||] [| 1 |]

  let deriv p a =
    if Array.length a <= 1 then [||]
    else
      norm
        (Array.init (Array.length a - 1) (fun i -> (i + 1) * a.(i + 1) mod p))

  (* [powmod p b e f]: b^e mod f, e >= 0. *)
  let powmod p b e f =
    let rec go acc b e =
      if Z.equal e Z.zero then acc
      else
        let acc = if Z.is_odd e then snd (divrem p (mul p acc b) f) else acc in
        go acc (snd (divrem p (mul p b b) f)) (Z.shift_right e 1)
    in
    go [| 1 |] (snd (divrem p b f)) e

  (* Distinct-degree factorisation of a monic square-free [f]: pairs (g, d)
     with g the product of the irreducible factors of degree d. *)
  let ddf p f =
    let res = ref [] in
    let f = ref f in
    let h = ref [| 0; 1 |] in
    let d = ref 0 in
    while deg !f >= 2 * (!d + 1) do
      incr d;
      h := powmod p !h (Z.of_int p) !f;
      let g = gcd p !f (sub p !h [| 0; 1 |]) in
      if deg g > 0 then (
        res := (g, !d) :: !res;
        f := fst (divrem p !f g);
        h := snd (divrem p !h !f))
    done;
    if deg !f > 0 then res := (!f, deg !f) :: !res;
    !res

  (* Equal-degree splitting (p odd) of a monic square-free [g] whose
     irreducible factors all have degree [d]: the monic irreducible factors.
     Randomised with a fixed seed, so a run is reproducible. *)
  let edf rng p g d =
    let e = Z.(div (sub (pow (of_int p) d) one) (of_int 2)) in
    let rec split g =
      if deg g <= d then [ g ]
      else
        let rec attempt () =
          let a = norm (Array.init (deg g) (fun _ -> Random.State.int rng p)) in
          if deg a < 1 then attempt ()
          else
            let b = sub p (powmod p a e g) [| 1 |] in
            let h = gcd p g b in
            if deg h > 0 && deg h < deg g then h else attempt ()
        in
        let h = attempt () in
        split h @ split (fst (divrem p g h))
    in
    split g

  (* The monic irreducible factors of a monic square-free [f], p odd. *)
  let factor p f =
    let rng = Random.State.make [| p; deg f |] in
    List.concat_map (fun (g, d) -> edf rng p g d) (ddf p f)
end

(* ---------------------------------------------------------------------- *)
(* Polynomials over Z: Z.t arrays, index = degree, normalised. *)
module Zx = struct
  let norm a =
    let n = ref (Array.length a) in
    while !n > 0 && Z.equal a.(!n - 1) Z.zero do
      decr n
    done;
    if !n = Array.length a then a else Array.sub a 0 !n

  let deg a = Array.length a - 1

  let mul a b =
    if a = [||] || b = [||] then [||]
    else
      let r = Array.make (Array.length a + Array.length b - 1) Z.zero in
      Array.iteri
        (fun i x ->
          Array.iteri (fun j y -> r.(i + j) <- Z.add r.(i + j) (Z.mul x y)) b)
        a;
      norm r

  let sub a b =
    let n = max (Array.length a) (Array.length b) in
    norm
      (Array.init n (fun i ->
           let x = if i < Array.length a then a.(i) else Z.zero in
           let y = if i < Array.length b then b.(i) else Z.zero in
           Z.sub x y))

  let content a = Array.fold_left Z.gcd Z.zero a

  (* The primitive part with a positive leading coefficient. *)
  let primpart a =
    if a = [||] then a
    else
      let c = content a in
      let c = if Z.sign a.(deg a) < 0 then Z.neg c else c in
      Array.map (fun x -> Z.divexact x c) a

  (* [div_exact a b]: [Some q] with [a = q*b] over Z, or [None]. *)
  let div_exact a b =
    let db = deg b in
    let r = Array.copy a in
    let da = deg a in
    if da < db then if a = [||] then Some [||] else None
    else
      let q = Array.make (da - db + 1) Z.zero in
      let lb = b.(db) in
      try
        for k = da downto db do
          let c, rm = Z.ediv_rem r.(k) lb in
          if not (Z.equal rm Z.zero) then raise Exit;
          q.(k - db) <- c;
          for i = 0 to db do
            r.(k - db + i) <- Z.sub r.(k - db + i) (Z.mul c b.(i))
          done
        done;
        for i = 0 to db - 1 do
          if not (Z.equal r.(i) Z.zero) then raise Exit
        done;
        Some (norm q)
      with Exit -> None

  let reduce m a = norm (Array.map (fun x -> Z.erem x m) a)

  (* symmetric residues in (-m/2, m/2] *)
  let symmetric m a =
    let h = Z.shift_right m 1 in
    norm
      (Array.map
         (fun x ->
           let r = Z.erem x m in
           if Z.gt r h then Z.sub r m else r)
         a)

  let to_p p a =
    Zp.norm (Array.map (fun x -> Z.to_int (Z.erem x (Z.of_int p))) a)

  let of_p a = norm (Array.map Z.of_int a)
end

(* ---------------------------------------------------------------------- *)
(* Hensel lifting. *)

(* [lift2 p k fk g h]: given [fk] monic modulo m = p^k (coefficients in
   [0, m)) and monic [g], [h] modulo p with [fk = g*h (mod p)] and
   gcd(g, h) = 1 modulo p, the monic [g'], [h'] modulo m (coefficients in
   [0, m)) with [g' = g], [h' = h] modulo p and [fk = g'*h' (mod m)].
   Linear lifting, one power of p per step. *)
let lift2 p k fk g h =
  let _, s, t = Zp.ext p g h in
  let zp = Z.of_int p in
  let g = (* global-ok: local to one call *) ref (Zx.of_p g)
  and h = ref (Zx.of_p h) in
  let pk = (* global-ok: local to one call *) ref zp in
  for _ = 2 to k do
    let next = Z.mul !pk zp in
    let diff = Zx.reduce next (Zx.sub fk (Zx.mul !g !h)) in
    (* every coefficient of diff is divisible by pk *)
    let e =
      Zp.norm
        (Array.map (fun x -> Z.to_int (Z.erem (Z.divexact x !pk) zp)) diff)
    in
    if e <> [||] then (
      let q, a = Zp.divrem p (Zp.mul p e t) (Zx.to_p p !g) in
      let b = Zp.add p (Zp.mul p e s) (Zp.mul p q (Zx.to_p p !h)) in
      let upd x d =
        Zx.reduce next
          (Array.init
             (max (Array.length x) (Array.length d))
             (fun i ->
               let xi = if i < Array.length x then x.(i) else Z.zero in
               let di = if i < Array.length d then Z.of_int d.(i) else Z.zero in
               Z.add xi (Z.mul !pk di)))
      in
      g := upd !g a;
      h := upd !h b);
    pk := next
  done;
  (!g, !h)

(* [lift_all p k fk gs]: the factorisation [fk = prod gs (mod p)] of a monic
   [fk] (mod p^k) into pairwise coprime monic factors, lifted to p^k. *)
let rec lift_all p k fk = function
  | [] -> []
  | [ _ ] -> [ fk ]
  | g :: rest ->
      let h = List.fold_left (Zp.mul p) [| 1 |] rest in
      let g', h' = lift2 p k fk g h in
      g' :: lift_all p k h' rest

(* ---------------------------------------------------------------------- *)

let primes =
  [
    10007;
    10009;
    10037;
    10039;
    10061;
    10067;
    10069;
    10079;
    10091;
    10093;
    10099;
    10103;
    10111;
    10133;
    10139;
    10141;
    10151;
    10159;
    10163;
    10169;
  ]

(* Recombination stops trying subsets beyond this many modular factors and
   returns the remaining product as one factor (then not necessarily
   irreducible); 2^16 trial divisions is far beyond the degrees this library
   meets. *)
let max_modular_factors = 16

exception Too_many_factors

(* [factor_sqfree_z f]: the irreducible factors over Z of a primitive,
   square-free [f] of degree >= 1 with positive leading coefficient, each
   primitive with a positive leading coefficient; their product is [f].
   Raises [Too_many_factors] when recombination would exceed the cap. *)
let factor_sqfree_z f =
  let n = Zx.deg f in
  if n <= 1 then [ f ]
  else
    let lc = f.(n) in
    (* a prime keeping the degree and square-freeness; among the first few
       such, the one with the fewest modular factors *)
    let rec pick acc left = function
      | [] -> List.rev acc
      | _ when left = 0 -> List.rev acc
      | p :: rest ->
          let fp = Zx.to_p p f in
          if Zp.deg fp <> n || Zp.deg (Zp.gcd p fp (Zp.deriv p fp)) > 0 then
            pick acc left rest
          else pick ((p, Zp.factor p (Zp.monic p fp)) :: acc) (left - 1) rest
    in
    let candidates = pick [] 5 primes in
    match candidates with
    | [] ->
        failwith "Factor: no suitable prime (unreachable for square-free input)"
    | c0 :: _ ->
        let p, gs =
          List.fold_left
            (fun (p, gs) (q, hs) ->
              if List.length hs < List.length gs then (q, hs) else (p, gs))
            c0 candidates
        in
        if List.length gs = 1 then [ f ]
        else (
          if List.length gs > max_modular_factors then raise Too_many_factors;
          (* Mignotte: every coefficient of a factor is at most 2^n * ||f||_2 *)
          let norm2 =
            Z.add Z.one
              (Z.sqrt
                 (Array.fold_left (fun a x -> Z.add a (Z.mul x x)) Z.zero f))
          in
          let bound =
            Z.mul (Z.mul (Z.of_int 2) (Z.abs lc)) (Z.shift_left norm2 n)
          in
          let zp = Z.of_int p in
          let k = ref 1 and m = ref zp in
          while Z.leq !m bound do
            incr k;
            m := Z.mul !m zp
          done;
          let m = !m in
          let fk =
            Zx.reduce m (Array.map (fun x -> Z.mul x (Z.invert lc m)) f)
          in
          let lifted = lift_all p !k fk gs in
          (* recombination *)
          let rec choose s xs =
            if s = 0 then [ ([], xs) ]
            else
              match xs with
              | [] -> []
              | x :: rest ->
                  List.map (fun (c, r) -> (x :: c, r)) (choose (s - 1) rest)
                  @ List.map (fun (c, r) -> (c, x :: r)) (choose s rest)
          in
          let rec go s fs f acc =
            if 2 * s > List.length fs then List.rev (f :: acc)
            else
              let lcf = f.(Zx.deg f) in
              let rec try_subsets = function
                | [] -> go (s + 1) fs f acc
                | (sel, rest) :: more -> (
                    let g =
                      Zx.primpart
                        (Zx.symmetric m
                           (List.fold_left
                              (fun a b -> Zx.reduce m (Zx.mul a b))
                              [| Z.erem lcf m |]
                              sel))
                    in
                    match Zx.div_exact f g with
                    | Some q -> go s rest (Zx.primpart q) (g :: acc)
                    | None -> try_subsets more)
              in
              try_subsets (choose s fs)
          in
          go 1 lifted f [])

(* Rational polynomials as Q.t arrays (index = degree, normalised). *)

let primitive_of_q (a : Q.t array) =
  let den = Array.fold_left (fun l q -> Z.lcm l (Q.den q)) Z.one a in
  Zx.primpart
    (Zx.norm
       (Array.map (fun q -> Z.divexact (Z.mul (Q.num q) den) (Q.den q)) a))

let monic_q_of_z (a : Z.t array) =
  let l = a.(Zx.deg a) in
  Array.map (fun x -> Q.make x l) a

(* [irreducible_factors f]: for a square-free rational polynomial of degree
   >= 1, its monic irreducible factors over Q (product = monic f).  When
   recombination would exceed its cap, the factors found so far are
   returned with the unsplit remainder as one more factor -- still a
   factorisation into coprime square-free factors, just not irreducible. *)
let irreducible_factors (f : Q.t array) =
  let z = primitive_of_q f in
  if Zx.deg z <= 0 then []
  else
    match factor_sqfree_z z with
    | fs -> List.map monic_q_of_z fs
    | exception Too_many_factors -> [ monic_q_of_z z ]
