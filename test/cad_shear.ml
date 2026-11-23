(* The coordinates of a plane decomposition (Cad.Decomp.plane_coords) on the
   2-variable decomposition of 25 polynomials that a stochastic Horn reading
   asked for (a race with a linear density: shifts of a cubic in
   x1 - x0/4, lines in x0, x1 and x1 - x0/4, quadratics in x0).
     - checks: the chosen change's [down] and [up] are inverse to each other;
       it is chosen at all on these polynomials; and its decomposition, read
       back in the given coordinates, is adapted to them: at random rational
       points x, every polynomial has at x the sign its transformed
       polynomial has at the sample of the cell of up(x);
     - with the argument "time" (or "time-orig", "time-chosen"), also the
       decomposition's time in the given and in the chosen coordinates
       (seconds, wall clock); with "defect", the decomposition of the
       untransformed polynomials is checked as if transformed, which must
       fail (the test's own sensitivity).
   And the two-form change of the first two of three coordinates
   (Cad.Decomp.pair_coords) on a set of its target shape: chosen, inverse,
   and adapted to the polynomials at 200 random points of R^3.
   Prints one line per failure or timing and "DONE <failures> failures of
   <checks> checks"; exit status 1 on a failure.  Build and run with
     dune build test/cad_shear.exe && ./_build/default/test/cad_shear.exe *)

open Cad

(* ---- a reader for [Poly.to_string]'s output ---- *)
let parse s =
  let n = String.length s in
  let i = ref 0 in
  let peek () =
    while !i < n && s.[!i] = ' ' do
      incr i
    done;
    if !i < n then Some s.[!i] else None
  in
  let expect ch =
    match peek () with
    | Some c when c = ch -> incr i
    | _ -> failwith (Printf.sprintf "parse: expected %c at %d in %s" ch !i s)
  in
  let int () =
    let st = !i in
    while !i < n && s.[!i] >= '0' && s.[!i] <= '9' do
      incr i
    done;
    int_of_string (String.sub s st (!i - st))
  in
  let rec expr () =
    let t = term () in
    match peek () with
    | Some '+' ->
        incr i;
        Poly.add t (expr ())
    | _ -> t
  and term () =
    let f = factor () in
    match peek () with
    | Some '*' ->
        incr i;
        Poly.mul f (term ())
    | _ -> f
  and factor () =
    match peek () with
    | Some '(' ->
        incr i;
        let e = expr () in
        expect ')';
        e
    | Some 'x' ->
        incr i;
        let v = int () in
        let k =
          match peek () with
          | Some '^' ->
              incr i;
              int ()
          | _ -> 1
        in
        Poly.pow (Poly.var v) k
    | Some ('-' | '0' .. '9') ->
        let st = !i in
        incr i;
        while !i < n && (s.[!i] = '/' || (s.[!i] >= '0' && s.[!i] <= '9')) do
          incr i
        done;
        Poly.const (Q.of_string (String.sub s st (!i - st)))
    | _ -> failwith (Printf.sprintf "parse: unexpected at %d in %s" !i s)
  in
  let e = expr () in
  if peek () <> None then failwith ("parse: trailing input in " ^ s);
  e

let dump =
  [
    "x1 + (-1/4*x0 + -1/2)";
    "x0 + -2";
    "x0";
    "x1 + -1";
    "x1 + (-1/4*x0 + -5/4)";
    "x1 + (-1/4*x0 + -1)";
    "x0 + 1";
    "x1";
    "x1 + (-1/4*x0)";
    "x1 + (-1/4*x0 + -1/4)";
    "x0 + -3";
    "x1^3 + (-3/4*x0 + -3)*x1^2 + (3/16*x0^2 + 3/2*x0 + 45/16)*x1 + \
     (-1/64*x0^3 + -45/64*x0 + -31/32)";
    "x0^2 + -1";
    "x1^3 + (-3/4*x0)*x1^2";
    "(x0^2 + -1)*x1 + (-1/12*x0^3 + 1/4*x0 + 1/6)";
    "x1^3 + (-3/4*x0)*x1^2 + (3/16*x0^2)*x1 + (-1/64*x0^3)";
    "x1 + (-1/4*x0 + -1/6)";
    "x1^3 + (-3/4*x0 + -3)*x1^2 + (3/16*x0^2 + 3/2*x0 + 45/16)*x1 + \
     (-1/64*x0^3 + -3/16*x0^2 + -45/64*x0 + -31/32)";
    "x1^3 + (-3/4*x0 + -3)*x1^2 + (3/16*x0^2 + 3/2*x0 + 45/16)*x1 + \
     (-1/64*x0^3 + -45/64*x0 + -25/32)";
    "x0^2";
    "x1^3 + (-3/4*x0)*x1^2 + -3/16";
    "(x0^2 + -1)*x1 + (-1/12*x0^3 + 1/4*x0 + 7/6)";
    "x1^3 + (-3/4*x0)*x1^2 + (3/16*x0^2)*x1 + (-1/64*x0^3 + -3/16)";
    "x1 + (-1/4*x0 + -7/6)";
    "x1^3 + (-3/4*x0 + -3)*x1^2 + (3/16*x0^2 + 3/2*x0 + 45/16)*x1 + \
     (-1/64*x0^3 + -3/16*x0^2 + -45/64*x0 + -25/32)";
  ]

let failures = ref 0
let checks = ref 0

let check name ok detail =
  incr checks;
  if not ok then (
    incr failures;
    Printf.printf "FAIL %s: %s\n%!" name (Lazy.force detail))

let now () = Unix.gettimeofday ()

let timed name ps =
  let t0 = now () in
  let cad = Decomp.make 2 ps in
  Printf.printf "%s: make %.2fs, %d level-0 cells, %d top cells\n%!" name
    (now () -. t0)
    (Array.length cad.Decomp.cells)
    (List.length (Decomp.leaves cad))

let () =
  let mode = if Array.length Sys.argv > 1 then Sys.argv.(1) else "" in
  let ps = List.map parse dump in
  List.iter2
    (fun s p ->
      check "reader round trip"
        (Poly.equal (parse (Poly.to_string p)) p)
        (lazy s))
    dump ps;
  let t0 = now () in
  let chosen = Decomp.plane_coords ps in
  Printf.printf "choice: %.2fs\n%!" (now () -. t0);
  check "a change is chosen" (Option.is_some chosen) (lazy "none");
  (match chosen with
  | None -> ()
  | Some k ->
      Printf.printf "chosen: z0 = %s, z1 = %s\n%!"
        (Poly.to_string k.Decomp.up.(0))
        (Poly.to_string k.Decomp.up.(1));
      let down p = Decomp.compose (fun v -> k.Decomp.down.(v)) p
      and up p = Decomp.compose (fun v -> k.Decomp.up.(v)) p in
      for v = 0 to 1 do
        check "down (up x) = x"
          (Poly.equal (down (up (Poly.var v))) (Poly.var v))
          (lazy (string_of_int v));
        check "up (down z) = z"
          (Poly.equal (up (down (Poly.var v))) (Poly.var v))
          (lazy (string_of_int v))
      done;
      let qs = List.map down ps in
      if mode = "time" || mode = "time-chosen" then timed "chosen" qs;
      if mode = "time" || mode = "time-orig" then timed "given" ps;
      (* "defect": the decomposition of the untransformed polynomials, read
         as if it were the transformed one -- the checks must fail *)
      let cad = Decomp.make 2 (if mode = "defect" then ps else qs) in
      let rng = Random.State.make [| 20261113 |] in
      let rq () =
        Q.make
          (Z.of_int (Random.State.int rng 81 - 40))
          (Z.of_int (1 + Random.State.int rng 8))
      in
      for _ = 1 to 300 do
        let xpt = [| rq (); rq () |] in
        let env v = xpt.(v) in
        let zpt = Array.map (fun l -> Poly.eval env l) k.Decomp.up in
        let c = Decomp.locate cad zpt in
        List.iter2
          (fun p q ->
            check "sign at x = sign at the sample of the cell of up(x)"
              (Q.sign (Poly.eval env p) = Ran.sign_at c.Decomp.sample q)
              (lazy
                (Printf.sprintf "%s at (%s, %s)" (Poly.to_string p)
                   (Q.to_string xpt.(0))
                   (Q.to_string xpt.(1)))))
          ps qs;
        check "the cell's formula holds at up(x)"
          (Formula.eval_q (fun v -> zpt.(v)) c.Decomp.formula)
          (lazy "")
      done);
  (* The two-form change of the first two coordinates
     (Cad.Decomp.pair_coords) on a three-variable set of its target shape:
     two families of parallel lines in (x0, x1), slopes -9 and -1/9, a
     product of one line of each, and three polynomials in x2 over them;
     the same checks as above, at random rational points of R^3. *)
  let x0 = Poly.var 0 and x1 = Poly.var 1 and x2 = Poly.var 2 in
  let qc a = Poly.const (Q.of_string a) in
  let line c k = Poly.add x1 (Poly.add (Poly.mul (qc c) x0) (qc k)) in
  let fam_a = List.map (line "9") [ "-1"; "-3"; "-7"; "-12"; "2" ]
  and fam_b = List.map (line "1/9") [ "-1/2"; "-2"; "1"; "-5"; "3" ] in
  let ps3 =
    fam_a @ fam_b
    @ [
        Poly.mul (line "9" "-4") (line "1/9" "-3");
        Poly.add x2 (Poly.add (Poly.mul (qc "1/2") x1) (qc "-1"));
        Poly.add x2 (Poly.add (Poly.mul (qc "-1/3") x0) (qc "2"));
        Poly.sub x2 (qc "1/5");
      ]
  in
  (match Decomp.pair_coords 3 ps3 with
  | None -> check "pair_coords: a change is chosen" false (lazy "none")
  | Some k ->
      incr checks;
      Printf.printf "pair_coords chosen: z0 = %s, z1 = %s\n%!"
        (Poly.to_string k.Decomp.up.(0))
        (Poly.to_string k.Decomp.up.(1));
      let down p = Decomp.compose (fun v -> k.Decomp.down.(v)) p
      and up p = Decomp.compose (fun v -> k.Decomp.up.(v)) p in
      for v = 0 to 2 do
        check "pair_coords: down (up x) = x"
          (Poly.equal (down (up (Poly.var v))) (Poly.var v))
          (lazy (string_of_int v));
        check "pair_coords: up (down z) = z"
          (Poly.equal (up (down (Poly.var v))) (Poly.var v))
          (lazy (string_of_int v))
      done;
      let qs = List.map down ps3 in
      let cad = Decomp.make 3 (if mode = "defect" then ps3 else qs) in
      Printf.printf "pair_coords: %d top cells in the chosen coordinates\n%!"
        (List.length (Decomp.leaves cad));
      let rng = Random.State.make [| 20261114 |] in
      let rq () =
        Q.make
          (Z.of_int (Random.State.int rng 81 - 40))
          (Z.of_int (1 + Random.State.int rng 8))
      in
      for _ = 1 to 200 do
        let xpt = [| rq (); rq (); rq () |] in
        let env v = xpt.(v) in
        let zpt = Array.map (fun l -> Poly.eval env l) k.Decomp.up in
        let c = Decomp.locate cad zpt in
        List.iter2
          (fun p q ->
            check "pair_coords: sign at x = sign at the sample of the cell of up(x)"
              (Q.sign (Poly.eval env p) = Ran.sign_at c.Decomp.sample q)
              (lazy (Poly.to_string p)))
          ps3 qs
      done);
  Printf.printf "DONE %d failures of %d checks\n" !failures !checks;
  exit (if !failures = 0 then 0 else 1)
