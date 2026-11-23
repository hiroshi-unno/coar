(* Property tests for the CAD library's cell layer (Cad.Decomp, Cad.Formula):
     - every cell's formula holds at its own sample;
     - partition and exactness: a random rational point is located in the CAD
       by lifting at the point itself, and exactly the formula of that cell
       holds there (a formula describing a superset or a subset of its cell
       shows up as an overlap or a gap);
     - sign invariance: every input polynomial has the same sign at the point
       as at the sample of its cell;
     - a cell whose description needs the derivative stage: for
       f = (y+1)(y-1/2)(y-x-2) around M = (-2/5, 9/20) the cell formula
       holds exactly at the points located in M's cell;
     - the formula-adapted CAD of Example 8 of Lin, Su, Jiang and Unno
       (SAT 2026) covers exactly the three regions the paper lists;
     - reading a value variable's boundaries: for
       0 < x <= 10, x <= y <= 10, 20 t = x + y in the order x < t < y, the
       projection onto (x, t) has lower boundary x/10 and upper boundary
       (x+10)/20 over the base cells inside (0, 10).
   Prints one line per property and "DONE <failures> failures of <checks>
   checks"; exit status 1 if any check failed.  Build and run with
     dune build test/cad_cells.exe && ./_build/default/test/cad_cells.exe *)

open Cad

let failures = ref 0
let checks = ref 0
let skipped = ref 0

let check name ok detail =
  incr checks;
  if not ok then (
    incr failures;
    Printf.printf "FAIL %s: %s\n%!" name (Lazy.force detail))

let rng = Random.State.make [| 20261107; 3 |]
let rint lo hi = lo + Random.State.int rng (hi - lo + 1)
let rq () = Q.make (Z.of_int (rint (-4) 4)) (Z.of_int (rint 1 2))
let x v = Poly.var v
let c n = Poly.of_int n
let cq a b = Poly.const (Q.of_ints a b)
let ( +: ) = Poly.add
let ( -: ) = Poly.sub
let ( *: ) = Poly.mul

(* a random polynomial in variables < nvars with degree <= d in each *)
let rec rpoly nvars d =
  if nvars = 0 then if rint 0 2 = 0 then Poly.zero else Poly.const (rq ())
  else
    let v = nvars - 1 in
    Poly.mk v (Array.init (rint 0 d + 1) (fun _ -> rpoly v d))

let path_str c =
  String.concat "." (Array.to_list (Array.map string_of_int c.Decomp.path))

let same_cell a b = a.Decomp.path = b.Decomp.path

(* the partition, exactness and sign-invariance checks at a rational point *)
let check_point name cad leaves inputs (pt : Q.t array) =
  let env v = pt.(v) in
  let c = Decomp.locate cad pt in
  let ptstr = String.concat "," (Array.to_list (Array.map Q.to_string pt)) in
  check (name ^ "/own-formula")
    (Formula.eval_q env c.Decomp.formula)
    (lazy
      (Printf.sprintf "point %s cell %s formula %s" ptstr (path_str c)
         (Formula.to_string c.formula)));
  let holding =
    List.filter (fun l -> Formula.eval_q env l.Decomp.formula) leaves
  in
  check (name ^ "/exactly-one")
    (List.length holding = 1)
    (lazy
      (Printf.sprintf "point %s: %d cells hold (%s)" ptstr (List.length holding)
         (String.concat " " (List.map path_str holding))));
  List.iter
    (fun p ->
      check (name ^ "/sign-invariant")
        (Q.sign (Poly.eval env p) = Ran.sign_at c.sample p)
        (lazy
          (Printf.sprintf "point %s cell %s poly %s" ptstr (path_str c)
             (Poly.to_string p))))
    inputs

(* Random inputs: degree <= 3 in one variable, <= 2 in each of two, and
   multilinear in three (up to two polynomials each). *)
let rpoly_case nvars =
  match nvars with 1 -> rpoly 1 3 | 2 -> rpoly 2 2 | _ -> rpoly 3 1

let random_cases n =
  for _ = 1 to n do
    let nvars = rint 1 3 in
    let k = rint 1 2 in
    let inputs =
      List.filter
        (fun p -> not (Poly.is_const p))
        (List.init k (fun _ -> rpoly_case nvars))
    in
    let t0 = Sys.time () in
    let verbose = Sys.getenv_opt "CAD_CELLS_VERBOSE" <> None in
    if verbose then
      Printf.eprintf "start nvars=%d inputs=[%s]\n%!" nvars
        (String.concat "; " (List.map Poly.to_string inputs));
    match Decomp.make nvars inputs with
    | exception Decomp.Degenerate_lift -> incr skipped
    | cad ->
        if verbose then
          Printf.eprintf "case nvars=%d inputs=[%s] basis=%d cad %.2fs\n%!"
            nvars
            (String.concat "; " (List.map Poly.to_string inputs))
            (Array.fold_left (fun a l -> a + List.length l) 0 cad.Decomp.basis)
            (Sys.time () -. t0);
        let leaves = Decomp.leaves cad in
        (* every cell's formula at its own (algebraic) sample costs zero
           certifications; at most 300 cells per case, evenly strided *)
        let nl = List.length leaves in
        let stride = max 1 (nl / 300) in
        List.iteri
          (fun i l ->
            if i mod stride = 0 then
              check "random/sample-holds"
                (Formula.eval_at l.Decomp.sample l.formula)
                (lazy (path_str l ^ " " ^ Formula.to_string l.formula)))
          leaves;
        (* rational samples hit sections; random points mostly sectors *)
        List.iter
          (fun l ->
            if Array.for_all Ran.is_rational l.Decomp.sample then
              let pt = Array.map (fun a -> fst (Ran.bounds a)) l.sample in
              check_point "random-sample" cad leaves inputs pt)
          leaves;
        for _ = 1 to 15 do
          check_point "random" cad leaves inputs
            (Array.init nvars (fun _ -> rq ()))
        done
  done

let derivative_stage () =
  (* variables x = 0, y = 1 *)
  let f = (x 1 +: c 1) *: (x 1 -: cq 1 2) *: (x 1 -: x 0 -: c 2) in
  let cad = Decomp.make 2 [ f ] in
  let leaves = Decomp.leaves cad in
  let m = [| Q.of_ints (-2) 5; Q.of_ints 9 20 |] in
  let cm = Decomp.locate cad m in
  check "derivative/M-in-cell"
    (Formula.eval_q (fun v -> m.(v)) cm.Decomp.formula)
    (lazy (Formula.to_string cm.formula));
  for i = 0 to 25 do
    for j = 0 to 15 do
      (* x across (-3/2, 1), y across (-1, 1/2) *)
      let px =
        Q.add (Q.of_ints (-3) 2) (Q.mul (Q.of_ints i 25) (Q.of_ints 5 2))
      in
      let py = Q.add (Q.of_int (-1)) (Q.mul (Q.of_ints j 15) (Q.of_ints 3 2)) in
      let pt = [| px; py |] in
      let inside = same_cell (Decomp.locate cad pt) cm in
      check "derivative/iff"
        (inside = Formula.eval_q (fun v -> pt.(v)) cm.formula)
        (lazy
          (Printf.sprintf "(%s, %s) located %b" (Q.to_string px)
             (Q.to_string py) inside));
      check_point "derivative" cad leaves [ f ] pt
    done
  done

let lsju26_example8 () =
  (* x = 0, y = 1, z = 2; the matrix with the domains folded in *)
  let ge p = Formula.atom p Formula.Ge and gt p = Formula.atom p Formula.Gt in
  let le p = Formula.atom p Formula.Le and lt p = Formula.atom p Formula.Lt in
  let cond = ge (x 1 -: x 0) in
  let phi =
    Formula.and_
      [
        ge (x 0);
        ge (x 1);
        le (x 1 -: c 10);
        ge (x 2);
        le (x 2 -: c 20);
        Formula.or_
          [
            Formula.and_ [ cond; ge (x 0 +: x 1 -: x 2) ];
            Formula.and_ [ Formula.not_ cond; ge (x 2 -: x 0) ];
          ];
      ]
  in
  let paper =
    Formula.or_
      [
        Formula.and_
          [
            gt (x 0);
            le (x 0 -: c 10);
            ge (x 1 -: x 0);
            le (x 1 -: c 10);
            ge (x 2);
            le (x 2 -: x 0 -: x 1);
          ];
        Formula.and_
          [
            gt (x 0);
            le (x 0 -: c 10);
            ge (x 1);
            lt (x 1 -: x 0);
            ge (x 2 -: x 0);
            le (x 2 -: c 20);
          ];
        Formula.and_
          [
            gt (x 0 -: c 10);
            le (x 0 -: c 20);
            ge (x 1);
            le (x 1 -: c 10);
            ge (x 2 -: x 0);
            le (x 2 -: c 20);
          ];
      ]
  in
  let cad, sat = Decomp.of_formula 3 phi in
  let leaves = Decomp.leaves cad in
  let inputs = Formula.polys phi in
  for _ = 1 to 400 do
    let r lo hi = Q.make (Z.of_int (rint (lo * 2) (hi * 2))) (Z.of_int 2) in
    let pt = [| r 1 25; r (-2) 12; r (-2) 22 |] in
    let env v = pt.(v) in
    let l = Decomp.locate cad pt in
    let in_sat = List.exists (same_cell l) sat in
    check "example8/region"
      (in_sat = Formula.eval_q env paper)
      (lazy
        (Printf.sprintf "(%s) sat-cell %b"
           (String.concat "," (Array.to_list (Array.map Q.to_string pt)))
           in_sat));
    check "example8/formula" (in_sat = Formula.eval_q env phi) (lazy "phi");
    check_point "example8" cad leaves inputs pt
  done

let theta_reading () =
  (* x = 0, t = 1, y = 2 *)
  let f =
    Formula.and_
      [
        Formula.atom (x 0) Formula.Gt;
        Formula.atom (x 0 -: c 10) Formula.Le;
        Formula.atom (x 2 -: x 0) Formula.Ge;
        Formula.atom (x 2 -: c 10) Formula.Le;
        Formula.atom ((c 20 *: x 1) -: x 0 -: x 2) Formula.Eq;
      ]
  in
  let cad, sat = Decomp.of_formula 3 f in
  let groups = Decomp.projection cad 1 sat in
  let value_at s = function
    | Decomp.Root (q, j) -> (
        match List.nth_opt (Ran.lift [| Ran.of_q s |] q) j with
        | Some r -> Some r
        | None -> None)
    | _ -> None
  in
  let seen = ref 0 in
  List.iter
    (fun (base, slabs) ->
      match base with
      | Some b when Ran.is_rational b.Decomp.sample.(0) ->
          let s = fst (Ran.bounds b.sample.(0)) in
          if Q.gt s Q.zero && Q.lt s (Q.of_int 10) then (
            incr seen;
            let lo, lo_att = Decomp.lower_reading slabs
            and hi, hi_att = Decomp.upper_reading slabs in
            let ok v e =
              match v with Some r -> Ran.equal r (Ran.of_q e) | None -> false
            in
            check "theta/lower"
              (lo_att && ok (value_at s lo) (Q.div s (Q.of_int 10)))
              (lazy (Q.to_string s ^ " " ^ Decomp.string_of_bound lo));
            check "theta/upper"
              (hi_att
              && ok (value_at s hi)
                   (Q.div (Q.add s (Q.of_int 10)) (Q.of_int 20)))
              (lazy (Q.to_string s ^ " " ^ Decomp.string_of_bound hi)))
      | _ -> ())
    groups;
  check "theta/base-cells-seen" (!seen >= 1)
    (lazy "no base cell inside (0, 10)")

(* A pair of quadratics in two variables (17 basis members, 259 cells):
   a regression for the cost of signs at points with two algebraic
   coordinates, which took about a minute while the zero test squared-freed
   a degree-50 resultant and defining polynomials were not minimal. *)
let slow_case () =
  let p1 =
    Poly.mk 1
      [|
        (c 4 *: x 0 *: x 0) -: x 0 +: c 4;
        c 3 *: x 0;
        (x 0 *: x 0) +: x 0 -: c 2;
      |]
  in
  let p2 = Poly.mk 1 [| c 2 -: (cq 1 2 *: x 0 *: x 0); c 1 -: x 0 |] in
  let t0 = Sys.time () in
  let cad = Decomp.make 2 [ p1; p2 ] in
  let leaves = Decomp.leaves cad in
  for _ = 1 to 20 do
    check_point "slow" cad leaves [ p1; p2 ] [| rq (); rq () |]
  done;
  Printf.printf "slow case: %d cells, %.1f s\n%!" (List.length leaves)
    (Sys.time () -. t0)

(* A three-variable pair whose lifting passes through points with three
   algebraic coordinates; checked at random points like the random cases
   ([CAD_CELLS_DEBUG3=1] prints the basis and times the construction only). *)
let three_variable_pair () =
  let p1 = Poly.mk 2 [| x 1 +: x 0; x 1 |] in
  let p2 =
    Poly.mk 2 [| ((c 4 *: x 0) -: c 3) *: x 1; (c (-2) *: x 1) -: x 0 +: c 2 |]
  in
  let t0 = Sys.time () in
  let cad = Decomp.make 3 [ p1; p2 ] in
  let leaves = Decomp.leaves cad in
  for _ = 1 to 20 do
    check_point "three-variable" cad leaves [ p1; p2 ] [| rq (); rq (); rq () |]
  done;
  Printf.printf "three-variable pair: %d cells, %.1f s\n%!" (List.length leaves)
    (Sys.time () -. t0)

let debug3 () =
  let p1 = Poly.mk 2 [| x 1 +: x 0; x 1 |] in
  let p2 =
    Poly.mk 2 [| ((c 4 *: x 0) -: c 3) *: x 1; (c (-2) *: x 1) -: x 0 +: c 2 |]
  in
  let t0 = Sys.time () in
  let b = Decomp.basis 3 [ p1; p2 ] in
  Printf.printf "basis %.2fs sizes %d %d %d\n%!"
    (Sys.time () -. t0)
    (List.length b.(0))
    (List.length b.(1))
    (List.length b.(2));
  Array.iteri
    (fun v l ->
      List.iter (fun q -> Printf.printf "  L%d: %s\n%!" v (Poly.to_string q)) l)
    b;
  let t0 = Sys.time () in
  let cad = Decomp.make 3 [ p1; p2 ] in
  Printf.printf "make %.2fs cells %d\n%!"
    (Sys.time () -. t0)
    (List.length (Decomp.leaves cad))

let n =
  match Sys.getenv_opt "CAD_CELLS_N" with
  | Some s -> int_of_string s
  | None -> 200

let () =
  if Sys.getenv_opt "CAD_CELLS_DEBUG3" <> None then (
    debug3 ();
    exit 0);
  random_cases n;
  Printf.printf "random cell sets: checked (%d skipped as undecided lifts)\n%!"
    !skipped;
  derivative_stage ();
  print_endline "derivative-stage cell: checked";
  lsju26_example8 ();
  print_endline "LSJU26 Example 8: checked";
  theta_reading ();
  print_endline "value-variable boundaries: checked";
  slow_case ();
  three_variable_pair ();
  Printf.printf "DONE %d failures of %d checks\n" !failures !checks;
  exit (if !failures = 0 then 0 else 1)
