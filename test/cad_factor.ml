(* Property tests for univariate factorisation over Q (Cad.Factor):
     - the product of the factors is the monic input;
     - known factorisations: x^n - 1 into cyclotomic polynomials (counted by
       the number of divisors of n), products of random irreducible
       quadratics and cubics with a known count;
     - irreducibility of minimal polynomials of sums of square roots
       (Swinnerton-Dyer polynomials of 2 and 3 primes: irreducible over Q,
       yet split into many factors modulo every prime -- the hard case for
       recombination);
     - every factor is irreducible in the sense that factoring it again
       returns it alone.
   Prints a tally and "DONE <failures> failures of <checks> checks"; exit
   status 1 on a failure.  Build and run with
     dune build test/cad_factor.exe && ./_build/default/test/cad_factor.exe *)

open Cad

let failures = ref 0
let checks = ref 0

let check name ok detail =
  incr checks;
  if not ok then (
    incr failures;
    Printf.printf "FAIL %s: %s\n%!" name (Lazy.force detail))

let rng = Random.State.make [| 20261107; 3 |]
let rint lo hi = lo + Random.State.int rng (hi - lo + 1)

(* rational univariate polynomials as Q.t arrays, index = degree *)
let norm a =
  let n = ref (Array.length a) in
  while !n > 0 && Q.equal a.(!n - 1) Q.zero do
    decr n
  done;
  Array.sub a 0 !n

let mul a b =
  if a = [||] || b = [||] then [||]
  else
    let r = Array.make (Array.length a + Array.length b - 1) Q.zero in
    Array.iteri
      (fun i x ->
        Array.iteri (fun j y -> r.(i + j) <- Q.add r.(i + j) (Q.mul x y)) b)
      a;
    norm r

let monic a =
  let l = a.(Array.length a - 1) in
  Array.map (fun x -> Q.div x l) a

let eqp a b = Array.length a = Array.length b && Array.for_all2 Q.equal a b

let str a =
  String.concat " + "
    (List.filter_map
       (fun x -> x)
       (Array.to_list
          (Array.mapi
             (fun i c ->
               if Q.equal c Q.zero then None
               else Some (Printf.sprintf "%s*x^%d" (Q.to_string c) i))
             a)))

let q = Q.of_int
let prod l = List.fold_left mul [| Q.one |] l
let factors f = Factor.irreducible_factors f

let check_product name f =
  let fs = factors f in
  check (name ^ "/product")
    (eqp (prod fs) (monic f))
    (lazy (str f ^ " -> " ^ String.concat " | " (List.map str fs)));
  List.iter
    (fun g ->
      check
        (name ^ "/irreducible-again")
        (List.length (factors g) = 1)
        (lazy (str g)))
    fs;
  fs

(* x^n - 1 has one factor per divisor of n *)
let cyclotomic () =
  for n = 1 to 30 do
    let f =
      Array.init (n + 1) (fun i ->
          if i = 0 then q (-1) else if i = n then Q.one else Q.zero)
    in
    let fs = check_product "cyclotomic" f in
    let divisors =
      List.length
        (List.filter (fun d -> n mod d = 0) (List.init n (fun i -> i + 1)))
    in
    check "cyclotomic/count"
      (List.length fs = divisors)
      (lazy (Printf.sprintf "n=%d: %d factors" n (List.length fs)))
  done

(* (x^2 - a)(x^2 - b)... with non-square a, b: known irreducible quadratics;
   a random cubic x^3 + c x + d is irreducible iff it has no rational root,
   which for monic integer cubics means no integer root dividing d *)
let rec irreducible_quadratic () =
  let a = rint (-30) 30 in
  let is_square n =
    n >= 0
    &&
    let r = int_of_float (sqrt (float n)) in
    r * r = n || (r + 1) * (r + 1) = n
  in
  if is_square a then irreducible_quadratic () else [| q (-a); Q.zero; Q.one |]

let rec irreducible_cubic () =
  let c = rint (-9) 9 and d = rint 1 12 * if rint 0 1 = 0 then 1 else -1 in
  let f x = (x * x * x) + (c * x) + d in
  let has_root =
    List.exists (fun r -> f r = 0) (List.init 25 (fun i -> i - 12))
  in
  if has_root then irreducible_cubic () else [| q d; q c; Q.zero; Q.one |]

let known_products () =
  for _ = 1 to 60 do
    let parts =
      List.init (rint 1 4) (fun _ ->
          if rint 0 1 = 0 then irreducible_quadratic ()
          else irreducible_cubic ())
    in
    (* distinct parts only, so that the product is square-free *)
    let parts =
      List.sort_uniq compare (List.map (fun p -> Array.map Q.to_string p) parts)
    in
    let parts = List.map (Array.map Q.of_string) parts in
    let k = q (rint 1 5) in
    let f = Array.map (fun c -> Q.mul c k) (prod parts) in
    let fs = check_product "known" f in
    check "known/count"
      (List.length fs = List.length parts)
      (lazy
        (str f
        ^ Printf.sprintf ": %d factors, expected %d" (List.length fs)
            (List.length parts)))
  done

(* Swinnerton-Dyer: prod over sign choices of (x - (+-sqrt 2 +- sqrt 3 ...)),
   computed as iterated resultant-free products:
   S2 = x^4 - 10x^2 + 1, S3 (sqrt 2, 3, 5) of degree 8 *)
let swinnerton_dyer () =
  let s2 = [| Q.one; Q.zero; q (-10); Q.zero; Q.one |] in
  let s3 =
    [| q 576; Q.zero; q (-960); Q.zero; q 352; Q.zero; q (-40); Q.zero; Q.one |]
  in
  List.iter
    (fun (name, f) ->
      let fs = check_product name f in
      check (name ^ "/irreducible")
        (List.length fs = 1)
        (lazy (Printf.sprintf "%d factors" (List.length fs))))
    [ ("swinnerton-dyer-2", s2); ("swinnerton-dyer-3", s3) ];
  (* their product with a linear factor: two irreducible pieces plus one *)
  let f = prod [ s2; s3; [| q (-7); Q.one |] ] in
  let fs = check_product "swinnerton-dyer-product" f in
  check "swinnerton-dyer-product/count"
    (List.length fs = 3)
    (lazy (Printf.sprintf "%d factors" (List.length fs)))

(* random square-free polynomials: only the product property *)
let random_polys () =
  for _ = 1 to 200 do
    let d = rint 1 9 in
    let f =
      norm
        (Array.init (d + 1) (fun _ ->
             Q.make (Z.of_int (rint (-6) 6)) (Z.of_int (rint 1 3))))
    in
    if Array.length f >= 2 then
      (* make it square-free by dividing out gcd(f, f') through Ran's helper *)
      let fq = Ran.U.sqfree f in
      if Array.length fq >= 2 then ignore (check_product "random" fq)
  done

let () =
  cyclotomic ();
  print_endline "x^n - 1: checked";
  known_products ();
  print_endline "products of known irreducibles: checked";
  swinnerton_dyer ();
  print_endline "Swinnerton-Dyer polynomials: checked";
  random_polys ();
  print_endline "random polynomials: checked";
  Printf.printf "DONE %d failures of %d checks\n" !failures !checks;
  exit (if !failures = 0 then 0 else 1)
