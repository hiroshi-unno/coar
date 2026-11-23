(* Property tests for the real-algebraic-number layer of the CAD library
   (Cad.Ran), by exact methods only:
     - root isolation: the roots of p are strictly increasing, p vanishes at
       each, and the square-free part of p is nonzero at rationals chosen
       between, below and above them with signs alternating and matching
       the leading coefficient at the ends, which leaves no root out;
     - the roots of a product are the union of the roots of the factors;
     - comparison against known values (sqrt 2 between 1.41 and 1.42);
     - sign of a polynomial at a root: zero for a multiple of a factor,
       and the univariate path agrees with the resultant path used for
       points with several algebraic coordinates;
     - x0 - x1 at two algebraic numbers has the sign of their comparison;
     - lifting: over a rational coordinate it equals root isolation of the
       specialised polynomial; over algebraic coordinates, constructed
       polynomials give their known roots, and every lifted root of a random
       polynomial is a zero of it.
   Prints one line per group and "DONE <failures> failures of <checks>
   checks"; exit status 1 if any check failed.  Build and run with
     dune build test/cad_ran.exe && ./_build/default/test/cad_ran.exe *)

open Cad

let failures = ref 0
let checks = ref 0
let skipped = ref 0

let check name ok detail =
  incr checks;
  if not ok then (
    incr failures;
    Printf.printf "FAIL %s: %s\n%!" name (Lazy.force detail))

let rng = Random.State.make [| 20261108 |]
let rint lo hi = lo + Random.State.int rng (hi - lo + 1)
let rq () = Q.make (Z.of_int (rint (-6) 6)) (Z.of_int (rint 1 3))
let x0 = Poly.var 0
let x1 = Poly.var 1
let c q = Poly.const q
let s = Poly.to_string

(* a random univariate factor in variable v: linear, quadratic x^2 - c, or a
   random cubic *)
let rfactor v =
  let x = Poly.var v in
  match rint 0 2 with
  | 0 -> Poly.sub x (c (rq ()))
  | 1 -> Poly.sub (Poly.mul x x) (c (rq ()))
  | _ ->
      let rec go () =
        let p = Poly.mk v (Array.init 4 (fun _ -> c (rq ()))) in
        if Poly.degree v p < 1 then go () else p
      in
      go ()

let rpoly v =
  List.fold_left Poly.mul Poly.one (List.init (rint 1 3) (fun _ -> rfactor v))

let n =
  match Sys.getenv_opt "CAD_RAN_N" with
  | Some s -> int_of_string s
  | None -> 300

let sgn_rat p q = Q.sign (Poly.eval (fun _ -> q) p)

let check_isolation name p rs =
  let rs = Array.of_list rs in
  let k = Array.length rs in
  for i = 0 to k - 2 do
    check (name ^ "-increasing")
      (Ran.compare rs.(i) rs.(i + 1) < 0)
      (lazy (s p))
  done;
  Array.iter
    (fun r ->
      check (name ^ "-zero")
        (Ran.sign_univariate r p = 0)
        (lazy (s p ^ " at " ^ Ran.to_string r)))
    rs;
  let sq = Poly.sqfree p in
  if Poly.level sq >= 0 then (
    let d = Poly.degree 0 sq in
    let lcs = Q.sign (Poly.lc_rat sq) in
    let samples =
      if k = 0 then [ Q.zero ]
      else
        Ran.below rs.(0)
        :: List.init (k - 1) (fun i -> Ran.between rs.(i) rs.(i + 1))
        @ [ Ran.above rs.(k - 1) ]
    in
    let signs = List.map (sgn_rat sq) samples in
    check
      (name ^ "-samples-nonzero")
      (List.for_all (fun x -> x <> 0) signs)
      (lazy (s p));
    let rec alt = function
      | a :: (b :: _ as t) -> a = -b && alt t
      | _ -> true
    in
    check (name ^ "-alternating") (alt signs) (lazy (s p));
    if k > 0 then (
      check (name ^ "-left-end")
        (List.hd signs = if d mod 2 = 0 then lcs else -lcs)
        (lazy (s p));
      check (name ^ "-right-end") (List.nth signs k = lcs) (lazy (s p)))
    else if d mod 2 = 1 then check (name ^ "-odd-has-root") false (lazy (s p)))

let () =
  let t0 = Unix.gettimeofday () in
  (* known values *)
  (match Ran.roots (Poly.sub (Poly.mul x0 x0) (c (Q.of_int 2))) with
  | [ a; b ] ->
      check "sqrt2-lower"
        (Ran.compare b (Ran.of_q (Q.of_string "141/100")) > 0)
        (lazy "");
      check "sqrt2-upper"
        (Ran.compare b (Ran.of_q (Q.of_string "142/100")) < 0)
        (lazy "");
      check "minus-sqrt2"
        (Ran.compare a (Ran.of_q (Q.of_string "-141/100")) < 0)
        (lazy "");
      check "sqrt2-irrational" (not (Ran.is_rational b)) (lazy "")
  | _ -> check "sqrt2-two-roots" false (lazy ""));
  (* isolation, products *)
  for _ = 1 to n do
    let p = rpoly 0 and q = rpoly 0 in
    let rp = Ran.roots p and rq_ = Ran.roots q in
    check_isolation "isolation" p rp;
    let rpq = Ran.roots (Poly.mul p q) in
    let union = List.sort_uniq Ran.compare (rp @ rq_) in
    check "product-count"
      (List.length rpq = List.length union)
      (lazy (s p ^ " | " ^ s q));
    if List.length rpq = List.length union then
      check "product-union"
        (List.for_all2 Ran.equal rpq union)
        (lazy (s p ^ " | " ^ s q))
  done;
  print_endline "isolation, products, comparison: checked";
  (* signs at roots *)
  for _ = 1 to n do
    let f = rfactor 0 and g = rpoly 0 and q = rpoly 0 in
    let p = Poly.mul f g in
    List.iter
      (fun r ->
        check "multiple-zero"
          (Ran.sign_univariate r (Poly.mul q f) = 0)
          (lazy (s f ^ " | " ^ s q));
        (* univariate path vs resultant path: q(x0) * (1 + x1^2) at (r, beta) *)
        let su = Ran.sign_univariate r q in
        match Ran.roots (rfactor 1) with
        | beta :: _ ->
            let qq = Poly.mul q (Poly.add Poly.one (Poly.mul x1 x1)) in
            let sm = Ran.sign_at [| r; beta |] qq in
            check "uni-vs-multi" (su = sm)
              (lazy
                (Printf.sprintf "%s at %s: %d vs %d" (s q) (Ran.to_string r) su
                   sm))
        | [] -> ())
      (Ran.roots f);
    (* x0 - x1 at two algebraic numbers, times a positive factor *)
    (* single factors: the exact sign at two algebraic coordinates takes a
       resultant whose degree is the product of the defining degrees *)
    let ra = Ran.roots f and rb = Ran.roots (rfactor 1) in
    match (ra, rb) with
    | a :: _, b :: _ ->
        let w =
          Poly.add Poly.one (Poly.add (Poly.mul x0 x0) (Poly.mul x1 x1))
        in
        let e = Ran.compare a b in
        check "difference-sign"
          (Ran.sign_at [| a; b |] (Poly.sub x0 x1) = e)
          (lazy (s p));
        check "difference-sign-weighted"
          (Ran.sign_at [| a; b |] (Poly.mul w (Poly.sub x0 x1)) = e)
          (lazy (s p))
    | _ -> ()
  done;
  print_endline "signs at algebraic points: checked";
  (* lifting *)
  let rbiv () =
    Poly.mk 1
      (Array.init (rint 2 3) (fun _ ->
           Poly.mk 0 (Array.init 2 (fun _ -> c (rq ())))))
  in
  for _ = 1 to n do
    let p = rbiv () in
    let r = rq () in
    (match Ran.lift [| Ran.of_q r |] p with
    | l ->
        let expected = Ran.roots (Poly.eval_var 0 r p) in
        check "lift-rational"
          (List.length l = List.length expected
          && List.for_all2 Ran.equal l expected)
          (lazy (s p ^ " at " ^ Q.to_string r))
    | exception Ran.Nullified ->
        check "lift-rational-nullified"
          (Poly.is_zero (Poly.eval_var 0 r p))
          (lazy (s p)));
    (* one factor only: a lifted root's defining polynomial is a resultant
       whose degree is the product of the degrees, and the exact zero test
       multiplies degrees again *)
    match Ran.roots (rfactor 0) with
    | [] -> ()
    | roots -> (
        let a = List.nth roots (rint 0 (List.length roots - 1)) in
        (* constructed: (x1 - x0)(x1 - c) has roots {a, c}; x1^2 - x0^2 has {-a, a} *)
        let cc = rq () in
        let l =
          Ran.lift [| a |] (Poly.mul (Poly.sub x1 x0) (Poly.sub x1 (c cc)))
        in
        let exp = List.sort_uniq Ran.compare [ a; Ran.of_q cc ] in
        check "lift-constructed-linear"
          (List.length l = List.length exp && List.for_all2 Ran.equal l exp)
          (lazy (Ran.to_string a ^ " , " ^ Q.to_string cc));
        let l2 =
          Ran.lift [| a |] (Poly.sub (Poly.mul x1 x1) (Poly.mul x0 x0))
        in
        check "lift-constructed-square"
          ((List.length l2 = if Ran.sign_univariate a x0 = 0 then 1 else 2)
          && List.for_all
               (fun b ->
                 Ran.equal b a || Ran.sign_at [| a; b |] (Poly.add x1 x0) = 0)
               l2)
          (lazy (Ran.to_string a));
        match Ran.lift [| a |] p with
        | l ->
            let la = Array.of_list l in
            Array.iteri
              (fun i b ->
                check "lift-zero" (Ran.sign_at [| a; b |] p = 0) (lazy (s p));
                if i > 0 then
                  check "lift-increasing"
                    (Ran.compare la.(i - 1) b < 0)
                    (lazy (s p)))
              la
        | exception (Ran.Nullified | Ran.Degenerate) -> incr skipped)
  done;
  print_endline "lifting: checked";
  Printf.printf "%d lifts skipped (nullified or degenerate); %.1f s\n" !skipped
    (Unix.gettimeofday () -. t0);
  Printf.printf "DONE %d failures of %d checks\n" !failures !checks;
  exit (if !failures = 0 then 0 else 1)
