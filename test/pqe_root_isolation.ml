(* Property test of [PolyQEnt.RootIsolation]: exact real-root isolation and
   the characteristic polynomial, on polynomials built from known roots,
   and [negative_point] against a sign oracle on such polynomials.  Each
   row prints "ok" or "BAD <why>"; the last line is the tally, and the exit
   status is 1 when any row is bad.  No solver runs. *)
open Core
module R = PolyQEnt.RootIsolation

let q = Q.of_int
let qq a b = Q.make (Z.of_int a) (Z.of_int b)

(* the product of the linear factors (x - r) and the given extra factors *)
let from_roots rs extra =
  List.fold (List.map rs ~f:(fun r -> [| Q.neg r; Q.one |]) @ extra)
    ~init:[| Q.one |] ~f:R.mul

let x2m2 = [| q (-2); q 0; q 1 |] (* x^2 - 2: roots +-sqrt 2 *)
let x2p1 = [| q 1; q 0; q 1 |] (* x^2 + 1: no real root *)
let fib = [| q (-1); q (-1); q 1 |] (* x^2 - x - 1: the golden ratio *)

let ok = ref 0
let bad = ref 0

let row name f =
  match f () with
  | None ->
      incr ok;
      printf "ok   %s\n" name
  | Some why ->
      incr bad;
      printf "BAD  %s: %s\n" name why
  | exception e ->
      incr bad;
      printf "BAD  %s: raised %s\n" name (Exn.to_string e)

(* the isolation's contract, checked independently of its own Sturm code:
   increasing and disjoint; an exact root evaluates to 0; an interval has
   endpoints that are not roots and contains one root, which the sign of
   the square-free part changing across it witnesses; and the expected
   rational roots are reported exactly, the expected number of roots in all *)
let check p ~exact ~n =
  let roots = R.isolate p in
  let sf = R.square_free p in
  let lo = function R.Exact r -> r | Interval (a, _) -> a in
  let hi = function R.Exact r -> r | Interval (_, b) -> b in
  let rec sorted = function
    | a :: (b :: _ as rest) -> Q.lt (hi a) (lo b) && sorted rest
    | _ -> true
  in
  if List.length roots <> n then
    Some (sprintf "%d roots, expected %d: %s" (List.length roots) n
            (String.concat ~sep:" " (List.map roots ~f:R.str_of_root)))
  else if not (sorted roots) then Some "not increasing and disjoint"
  else
    match
      List.find roots ~f:(function
        | R.Exact r -> not (Q.equal (R.eval p r) Q.zero)
        | Interval (a, b) ->
            Q.equal (R.eval p a) Q.zero || Q.equal (R.eval p b) Q.zero
            || Q.sign (R.eval sf a) * Q.sign (R.eval sf b) >= 0)
    with
    | Some r -> Some ("contract fails at " ^ R.str_of_root r)
    | None -> (
        match
          List.find exact ~f:(fun r ->
              not (List.exists roots ~f:(function R.Exact r' -> Q.equal r r' | _ -> false)))
        with
        | Some r -> Some ("rational root not exact: " ^ Q.to_string r)
        | None -> None)

let in_interval x = function
  | R.Interval (a, b) -> Float.(Q.to_float a < x && x < Q.to_float b)
  | Exact _ -> false

let () =
  row "three integer roots" (fun () ->
      let rs = [ q (-3); q 1; q 4 ] in
      check (from_roots rs []) ~exact:rs ~n:3);
  row "rational roots, scaled" (fun () ->
      let rs = [ qq 1 3; qq (-5) 7; qq 9 2 ] in
      let p = Array.map (from_roots rs []) ~f:(Q.mul (q 42)) in
      check p ~exact:rs ~n:3);
  row "a double root counts once" (fun () ->
      let rs = [ qq 2 5; qq 2 5; q (-1) ] in
      check (from_roots rs []) ~exact:[ qq 2 5; q (-1) ] ~n:2);
  row "close rational roots" (fun () ->
      let rs = [ qq 1000 1001; q 1; qq 1001 1000 ] in
      check (from_roots rs []) ~exact:rs ~n:3);
  row "irrational and rational" (fun () ->
      check (from_roots [ q 0; qq 3 2 ] [ x2m2 ]) ~exact:[ q 0; qq 3 2 ] ~n:4);
  row "no real root" (fun () -> check x2p1 ~exact:[] ~n:0);
  row "a constant has none" (fun () -> check [| q 5 |] ~exact:[] ~n:0);
  row "sqrt 2 isolated around 1.41421" (fun () ->
      match R.isolate x2m2 with
      | [ a; b ] when in_interval (-1.414213562) a && in_interval 1.414213562 b -> None
      | rs -> Some (String.concat ~sep:" " (List.map rs ~f:R.str_of_root)));
  row "Fibonacci: charpoly of [[1,1],[1,0]] is mu^2 - mu - 1" (fun () ->
      let c = R.charpoly [| [| q 1; q 1 |]; [| q 1; q 0 |] |] in
      if Array.equal Q.equal (R.trim c) fib then None
      else Some (String.concat ~sep:" " (Array.to_list (Array.map c ~f:Q.to_string))));
  row "Fibonacci: golden ratio in an interval, no exact root" (fun () ->
      match R.isolate fib with
      | [ a; b ] when in_interval (-0.618034) a && in_interval 1.618034 b -> None
      | rs -> Some (String.concat ~sep:" " (List.map rs ~f:R.str_of_root)));
  row "charpoly of a triangular matrix: its diagonal" (fun () ->
      let a = [| [| qq 1 2; q 7; q 3 |]; [| q 0; q (-2); q 5 |]; [| q 0; q 0; q 3 |] |] in
      check (R.charpoly a) ~exact:[ qq 1 2; q (-2); q 3 ] ~n:3);
  (* Cayley-Hamilton: p(A) = 0 for p = charpoly A, on fixed pseudo-random
     integer matrices (a linear congruential sequence, so reproducible) *)
  let seed = ref 12345 in
  let next () =
    seed := (!seed * 1103515245 + 12345) land 0x3fffffff;
    q ((!seed lsr 8) mod 11 - 5)
  in
  for t = 1 to 20 do
    let n = 1 + (t mod 4) in
    let a = Array.init n ~f:(fun _ -> Array.init n ~f:(fun _ -> next ())) in
    row (sprintf "Cayley-Hamilton, %dx%d matrix #%d" n n t) (fun () ->
        let c = R.charpoly a in
        let matmul x y =
          Array.init n ~f:(fun i -> Array.init n ~f:(fun j ->
              List.fold (List.range 0 n) ~init:Q.zero ~f:(fun s k -> Q.add s (Q.mul x.(i).(k) y.(k).(j)))))
        in
        let id = Array.init n ~f:(fun i -> Array.init n ~f:(fun j -> if i = j then Q.one else Q.zero)) in
        (* Horner on matrices *)
        let pa =
          Array.fold_right c ~init:(Array.make_matrix ~dimx:n ~dimy:n Q.zero) ~f:(fun ck acc ->
              let m = matmul acc a in
              Array.mapi m ~f:(fun i row -> Array.mapi row ~f:(fun j x -> Q.add x (Q.mul ck id.(i).(j)))))
        in
        if Array.for_all pa ~f:(Array.for_all ~f:(Q.equal Q.zero)) then
          (* and the isolation's contract on it, number of roots unknown:
             compare with the count of sign changes on a fine grid is not
             exact, so only the contract is checked, with n as the bound *)
          let roots = R.isolate c in
          if List.length roots > n then Some "more roots than the degree"
          else check c ~exact:[] ~n:(List.length roots)
        else Some "p(A) <> 0")
  done;
  (* [R.negative_point p lo hi] against an oracle that does not use Sturm
     sequences: on a polynomial built from known rational roots, [p] keeps one
     sign between consecutive roots, so it is negative somewhere on [[lo, hi]]
     iff it is negative at [lo], at [hi] (or beyond every root and [lo] when
     [hi] is open), or at the midpoint of two consecutive points of
     [{lo, hi} u (roots in [lo, hi])].  A [Some x] must lie in the interval
     with [p(x) < 0]. *)
  let neg_oracle p roots lo hi =
    let inside r = Q.geq r lo && match hi with None -> true | Some h -> Q.leq r h in
    let far = List.fold roots ~init:(Q.add lo Q.one) ~f:(fun m r -> Q.max m (Q.add r Q.one)) in
    let pts =
      List.dedup_and_sort ~compare:Q.compare
        ((lo :: (match hi with Some h -> [ h ] | None -> [ far ])) @ List.filter roots ~f:inside)
    in
    let rec mids = function a :: (b :: _ as rest) -> Q.div (Q.add a b) (q 2) :: mids rest | _ -> [] in
    List.exists (pts @ mids pts) ~f:(fun x -> Q.lt (R.eval p x) Q.zero)
  in
  let neg_row name p roots lo hi =
    row name (fun () ->
        let empty = match hi with Some h -> Q.lt h lo | None -> false in
        let want = (not empty) && neg_oracle p roots lo hi in
        match R.negative_point p lo hi with
        | None -> if want then Some "None, but p < 0 somewhere" else None
        | Some x ->
            if not want then Some (sprintf "Some %s, but p >= 0 on the interval" (Q.to_string x))
            else if Q.lt x lo || (match hi with Some h -> Q.gt x h | None -> false) then
              Some (sprintf "point %s outside the interval" (Q.to_string x))
            else if Q.geq (R.eval p x) Q.zero then Some (sprintf "p(%s) >= 0" (Q.to_string x))
            else None)
  in
  let scale c p = Array.map p ~f:(Q.mul c) in
  neg_row "negative_point: (x-1)^2 touches 0 on [0, 2]" (from_roots [ q 1; q 1 ] []) [ q 1 ] (q 0) (Some (q 2));
  neg_row "negative_point: negative only on (1, 1 + 2^-200)"
    (from_roots [ q 1; Q.add Q.one (Q.make Z.one (Z.shift_left Z.one 200)) ] [])
    [ q 1; Q.add Q.one (Q.make Z.one (Z.shift_left Z.one 200)) ] (q 0) (Some (q 2));
  neg_row "negative_point: x^2 - 2 on [0, 1]" x2m2 [] (q 0) (Some (q 1));
  neg_row "negative_point: x^2 - 2 on [3/2, oo)" x2m2 [] (qq 3 2) None;
  neg_row "negative_point: x^2 - 2 on [1, 141/100]" x2m2 [] (q 1) (Some (qq 141 100));
  neg_row "negative_point: x^2 + 1 on [-5, oo)" x2p1 [] (q (-5)) None;
  neg_row "negative_point: -(x^2 + 1) on [7, 7]" (scale (q (-1)) x2p1) [] (q 7) (Some (q 7));
  neg_row "negative_point: x - 3 on [3, 3] (zero, not negative)" (from_roots [ q 3 ] []) [ q 3 ] (q 3) (Some (q 3));
  neg_row "negative_point: 3 - x on [0, oo) (negative only far right)" (scale (q (-1)) (from_roots [ q 3 ] [])) [ q 3 ] (q 0) None;
  neg_row "negative_point: the zero polynomial" [| q 0; q 0 |] [] (q 0) (Some (q 1));
  neg_row "negative_point: constant -3" [| q (-3) |] [] (q 2) None;
  neg_row "negative_point: empty interval" [| q (-3) |] [] (q 2) (Some (q 1));
  neg_row "negative_point: 2^10000 (x - 1000)(x - 1000 - 2^-500) on [0, oo)"
    (scale (Q.of_bigint (Z.shift_left Z.one 10000))
       (from_roots [ q 1000; Q.add (q 1000) (Q.make Z.one (Z.shift_left Z.one 500)) ] []))
    [ q 1000; Q.add (q 1000) (Q.make Z.one (Z.shift_left Z.one 500)) ] (q 0) None;
  (* fixed pseudo-random products of (x - r)^m with rational roots, a sign and a
     scale of up to 3000 bits, some with a factor x^2 + 1 *)
  let seed = ref 20261126 in
  let rnd n =
    seed := (!seed * 1103515245 + 12345) land 0x3fffffff;
    (!seed lsr 8) mod n
  in
  for t = 1 to 300 do
    let nr = rnd 5 in
    let roots = List.init nr ~f:(fun _ -> qq (rnd 41 - 20) (1 + rnd 4)) in
    let mult = List.concat_map roots ~f:(fun r -> List.init (1 + rnd 2) ~f:(fun _ -> r)) in
    let extra = if rnd 4 = 0 then [ x2p1 ] else [] in
    let c = Q.mul (if rnd 2 = 0 then Q.one else Q.minus_one) (if t mod 5 = 0 then Q.make (Z.shift_left Z.one (rnd 3000)) (Z.of_int (1 + rnd 7)) else Q.one) in
    let p = scale c (from_roots mult extra) in
    let lo = qq (rnd 41 - 20) (1 + rnd 3) in
    let hi = if rnd 3 = 0 then None else Some (Q.add lo (qq (rnd 30 - 2) (1 + rnd 3))) in
    neg_row (sprintf "negative_point: random product #%d" t) p roots lo hi
  done;
  printf "%d passed, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
