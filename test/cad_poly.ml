(* Property tests for the polynomial layer of the CAD library (Cad.Poly).
   Random polynomials of small degree in up to three variables, each identity
   checked exactly:
     - ring laws and evaluation as a ring homomorphism;
     - the pseudo-remainder identity  lc^k a - prem a b  is divisible by b;
     - exact division inverts multiplication;
     - the subresultant resultant equals the Sylvester determinant;
     - resultants commute with specialisation where leading coefficients
       do not vanish;
     - a common factor makes the resultant zero; the gcd divides both
       arguments and is divided by every common factor built in;
     - the modular coprimality certificate is never given to a pair with a
       common factor of positive degree in the main variable;
     - the square-free part has no repeated factor in its main variable;
     - disc(p) * lc(p) = +- res(p, p').
   Prints one line per property and "DONE <failures>"; exit status 1 if any
   check failed.  Build and run with
     dune build test/cad_poly.exe && ./_build/default/test/cad_poly.exe *)

open Cad

let failures = ref 0
let checks = ref 0

let check name ok detail =
  incr checks;
  if not ok then (
    incr failures;
    Printf.printf "FAIL %s: %s\n%!" name (Lazy.force detail))

let rng = Random.State.make [| 20261107 |]
let rint lo hi = lo + Random.State.int rng (hi - lo + 1)
let rq () = Q.make (Z.of_int (rint (-5) 5)) (Z.of_int (rint 1 3))

(* a random polynomial with level < nvars, degree <= d in each variable,
   about half of the coefficients zero *)
let rec rpoly nvars d =
  if nvars = 0 then if rint 0 2 = 0 then Poly.zero else Poly.const (rq ())
  else
    let v = nvars - 1 in
    let k = rint 0 d in
    Poly.mk v (Array.init (k + 1) (fun _ -> rpoly v d))

let rec rpoly_nz nvars d =
  let p = rpoly nvars d in
  if Poly.is_zero p then rpoly_nz nvars d else p

let s = Poly.to_string
let eqp = Poly.equal

let renv () =
  let vals = Array.init 4 (fun _ -> rq ()) in
  fun v -> vals.(v)

let divides b a =
  match Poly.div_exact a b with
  | _ -> true
  | exception Poly.Not_divisible -> false

let n =
  match Sys.getenv_opt "CAD_POLY_N" with
  | Some s -> int_of_string s
  | None -> 100

let () =
  (* ring laws, evaluation *)
  for _ = 1 to n do
    let p = rpoly 3 2 and q = rpoly 3 2 and r = rpoly 3 2 in
    check "distributivity"
      (eqp (Poly.mul (Poly.add p q) r) (Poly.add (Poly.mul p r) (Poly.mul q r)))
      (lazy (s p ^ " | " ^ s q ^ " | " ^ s r));
    check "sub-self" (Poly.is_zero (Poly.sub p p)) (lazy (s p));
    let env = renv () in
    check "eval-hom"
      (Q.equal
         (Poly.eval env (Poly.mul (Poly.add p q) r))
         (Q.mul (Q.add (Poly.eval env p) (Poly.eval env q)) (Poly.eval env r)))
      (lazy (s p));
    let v = rint 0 2 in
    let c = rq () in
    check "eval-var"
      (Q.equal
         (Poly.eval env (Poly.eval_var v c p))
         (Poly.eval (fun w -> if w = v then c else env w) p))
      (lazy (s p));
    check "coeffs-roundtrip"
      (eqp (Poly.of_coeffs_in v (Poly.coeffs_in v p)) p)
      (lazy (s p))
  done;
  print_endline "ring laws and evaluation: checked";
  (* exact division, pseudo-remainder *)
  for _ = 1 to n do
    let a = rpoly 3 2 and b = rpoly_nz 3 2 in
    check "div-exact"
      (eqp (Poly.div_exact (Poly.mul a b) b) a)
      (lazy (s a ^ " | " ^ s b));
    let v = Poly.level b in
    if v >= 0 then (
      let da = Poly.degree v a and db = Poly.degree v b in
      let r = Poly.prem v a b in
      check "prem-degree" (Poly.degree v r < db) (lazy (s a ^ " | " ^ s b));
      let k = max 0 (da - db + 1) in
      let lhs = Poly.sub (Poly.mul (Poly.pow (Poly.lcoeff_in v b) k) a) r in
      check "prem-identity"
        (da < db || divides b lhs)
        (lazy (s a ^ " | " ^ s b)))
  done;
  print_endline "exact division and pseudo-remainder: checked";
  (* resultant, psc, discriminant *)
  for _ = 1 to n do
    let a = rpoly_nz 3 3 and b = rpoly_nz 3 3 in
    let v = rint 0 2 in
    if Poly.degree v a >= 1 && Poly.degree v b >= 1 then (
      let r1 = Poly.resultant v a b and r2 = Poly.psc_det v a b 0 in
      check "resultant=sylvester" (eqp r1 r2)
        (lazy
          (Printf.sprintf "v=%d a=%s b=%s cohen=%s sylv=%s" v (s a) (s b) (s r1)
             (s r2)));
      (* specialise a variable w <> v where both leading coefficients stay nonzero *)
      let w = (v + 1) mod 3 in
      let c = rq () in
      let la = Poly.eval_var w c (Poly.lcoeff_in v a)
      and lb = Poly.eval_var w c (Poly.lcoeff_in v b) in
      if (not (Poly.is_zero la)) && not (Poly.is_zero lb) then
        check "resultant-specialises"
          (eqp (Poly.eval_var w c r1)
             (Poly.resultant v (Poly.eval_var w c a) (Poly.eval_var w c b)))
          (lazy (Printf.sprintf "v=%d w=%d a=%s b=%s" v w (s a) (s b)));
      let f = rpoly_nz 3 1 in
      if Poly.degree v f >= 1 then
        check "common-factor"
          (Poly.is_zero (Poly.resultant v (Poly.mul a f) (Poly.mul b f)))
          (lazy (s a ^ " | " ^ s b ^ " | " ^ s f));
      let d = Poly.degree v a in
      let disc = Poly.discriminant v a in
      let lhs = Poly.mul disc (Poly.lcoeff_in v a) in
      let res = Poly.resultant v a (Poly.deriv v a) in
      check "discriminant"
        (eqp lhs (if d * (d - 1) / 2 mod 2 = 1 then Poly.neg res else res))
        (lazy (s a)))
  done;
  print_endline "resultant, discriminant: checked";
  (* gcd, square-free part *)
  for _ = 1 to n do
    let a = rpoly_nz 3 2 and b = rpoly_nz 3 2 and f = rpoly_nz 3 1 in
    let af = Poly.mul a f and bf = Poly.mul b f in
    let g = Poly.gcd af bf in
    check "gcd-divides"
      (divides g af && divides g bf)
      (lazy (s af ^ " | " ^ s bf ^ " | " ^ s g));
    check "gcd-maximal" (divides f g)
      (lazy (s af ^ " | " ^ s bf ^ " | g=" ^ s g ^ " f=" ^ s f));
    let p = Poly.mul (Poly.mul f f) a in
    let sq = Poly.sqfree p in
    let v = Poly.level sq in
    check "sqfree-divides"
      (divides sq (Poly.normalize p) || Poly.is_const sq)
      (lazy (s p ^ " -> " ^ s sq));
    check "sqfree-zeroes"
      (divides sq (Poly.mul (Poly.normalize a) (Poly.normalize f))
      || Poly.is_const sq)
      (lazy (s p ^ " -> " ^ s sq));
    if v >= 0 then
      check "sqfree-no-repeat"
        (Poly.degree v (Poly.gcd sq (Poly.deriv v sq)) = 0)
        (lazy (s p ^ " -> " ^ s sq))
  done;
  print_endline "gcd, square-free part: checked";
  (* the modular coprimality certificate that lets [gcd] skip its
     pseudo-remainder sequence: a certified pair has a nonzero resultant in
     its main variable, a pair with a planted common factor of positive
     degree there is never certified, and pairs without one are mostly
     certified (the certificate is useful, not only sound) *)
  let certified = ref 0 and eligible = ref 0 in
  for _ = 1 to n do
    let a = rpoly_nz 3 2 and b = rpoly_nz 3 2 in
    let v = Poly.level a in
    if v >= 0 && Poly.level b = v && Poly.degree v a >= 1 && Poly.degree v b >= 1
    then (
      let res = Poly.resultant v a b in
      if not (Poly.is_zero res) then incr eligible;
      if Poly.coprime_certified v a b then (
        incr certified;
        check "certified-coprime" (not (Poly.is_zero res))
          (lazy (s a ^ " | " ^ s b)));
      let f = rpoly_nz 3 1 in
      if Poly.level f = v && Poly.degree v f >= 1 then
        check "planted-factor-not-certified"
          (not (Poly.coprime_certified v (Poly.mul a f) (Poly.mul b f)))
          (lazy (s a ^ " | " ^ s b ^ " | " ^ s f)))
  done;
  check "certificate-useful" (!certified * 2 >= !eligible)
    (lazy (Printf.sprintf "%d certified of %d coprime" !certified !eligible));
  Printf.printf "coprimality certificate: checked (%d certified of %d coprime pairs)\n"
    !certified !eligible;
  (* the expanded form NraSat hands to Z3: the sum of [NraSat.monomials p]
     is [p] at random rational points, with every coefficient nonzero, every
     exponent positive and no variable twice in one monomial *)
  for _ = 1 to n do
    let p = rpoly 3 3 and env = renv () in
    let ms = Cad.NraSat.monomials p in
    let value =
      List.fold_left
        (fun acc (c, m) ->
          Q.add acc
            (List.fold_left
               (fun acc (v, e) ->
                 let r = ref acc in
                 for _ = 1 to e do r := Q.mul !r (env v) done;
                 !r)
               c m))
        Q.zero ms
    in
    check "monomials-sum" (Q.equal value (Poly.eval env p)) (lazy (s p));
    check "monomials-shape"
      (List.for_all
         (fun (c, m) ->
           (not (Q.equal c Q.zero))
           && List.for_all (fun (_, e) -> e >= 1) m
           && List.length (List.sort_uniq compare (List.map fst m))
              = List.length m)
         ms)
      (lazy (s p))
  done;
  print_endline "NraSat monomials: checked";
  Printf.printf "DONE %d failures of %d checks\n" !failures !checks;
  exit (if !failures = 0 then 0 else 1)
