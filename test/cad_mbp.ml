(* Property tests for single-cell model-based projection (Cad.SingleCell):
     (1) the model satisfies the projection;
     (2) the projection implies (exists eliminated. phi): in a decomposition
         adapted to phi and to the projection, every cell where the
         projection holds lies over a kept-variable cell of which some cell
         satisfies phi;
     (3) finite image: for random models of one fixed phi, every projection
         equals the projection at the sample of the cell (of a decomposition
         adapted to phi and to every projection found) that contains the
         model, so the projections are among finitely many;
     (4) the cell around M = (-2/5, 9/20) for f = (y+1)(y-1/2)(y-x-2) > 0,
         whose exact description needs derivatives: the projection holds at
         M, implies f > 0, lies inside the cylinder x > -3/2, -1 < y < 1/2,
         and has a nonempty y-fibre over every x where its x-part holds;
     (5) the call request y = x + w, 0 <= w <= 1/4, x = 0, t >= 1/8 at the
         model y = w = t = 1/8, x = 0, keeping (y, t): the projection is
         0 < y < 1/4 with t = 1/8;
     (6) covering: [cover] is equivalent to the projection read off a full
         decomposition (the union of the kept-variable cells under the cells
         satisfying phi), checked cell by cell on a decomposition adapted to
         both.
   Prints one line per property and "DONE <failures> failures of <checks>
   checks"; exit status 1 if any check failed.  Build and run with
     dune build test/cad_mbp.exe && ./_build/default/test/cad_mbp.exe *)

open Cad

let failures = ref 0
let checks = ref 0
let skipped = ref 0

let check name ok detail =
  incr checks;
  if not ok then (
    incr failures;
    Printf.printf "FAIL %s: %s\n%!" name (Lazy.force detail))

let rng = Random.State.make [| 20261107; 11 |]
let rint lo hi = lo + Random.State.int rng (hi - lo + 1)
let rq () = Q.make (Z.of_int (rint (-6) 6)) (Z.of_int (rint 1 3))
let x v = Poly.var v
let c n = Poly.of_int n
let cq a b = Poly.const (Q.of_ints a b)
let ( +: ) = Poly.add
let ( -: ) = Poly.sub
let ( *: ) = Poly.mul
let fs = Formula.to_string

let tr msg =
  if Sys.getenv_opt "CAD_MBP_TRACE" <> None then
    Printf.printf "    %s at %.1f s\n%!" msg (Sys.time ())

let ncases =
  match Sys.getenv_opt "CAD_MBP_N" with Some s -> int_of_string s | None -> 40

let per_formula = 4

(* the kept-variable prefix of a cell's path *)
let prefix (cell : Decomp.cell) k = Array.to_list (Array.sub cell.path 0 k)

(* (2): psi implies (exists nkeep..n-1. phi), checked on a decomposition
   adapted to both *)
let implies_projection ~nvars ~nkeep phi psi =
  let cad = Decomp.make nvars (Formula.polys phi @ Formula.polys psi) in
  let leaves = Decomp.leaves cad in
  let good =
    List.filter_map
      (fun (l : Decomp.cell) ->
        if Formula.eval_at l.sample phi then Some (prefix l nkeep) else None)
      leaves
  in
  List.for_all
    (fun (l : Decomp.cell) ->
      (not (Formula.eval_at l.sample psi)) || List.mem (prefix l nkeep) good)
    leaves

(* a random small formula: a conjunction/disjunction of sign conditions on
   random polynomials of degree <= 2 in [nvars] variables *)
(* In three variables the polynomials are kept sparse (linear in each
   variable, the coefficient of the top variable linear in one lower
   variable only): denser random inputs make the full decompositions the
   checks build, not the projection under test, take minutes. *)
let rpoly nvars =
  if nvars >= 3 then
    let lin v = Poly.add (Poly.scale (rq ()) (x v)) (Poly.const (rq ())) in
    Poly.add
      (Poly.mul (lin (rint 0 1)) (x 2))
      (Poly.add (Poly.scale (rq ()) (x 1)) (lin 0))
  else
    let rec go v =
      if v < 0 then Poly.const (rq ())
      else
        let k = rint 0 (if v = nvars - 1 then 2 else 1) in
        Poly.mk v (Array.init (k + 1) (fun _ -> go (v - 1)))
    in
    go (nvars - 1)

let rrel () =
  match rint 0 3 with
  | 0 -> Formula.Lt
  | 1 -> Formula.Le
  | 2 -> Formula.Gt
  | _ -> Formula.Ne

let rformula nvars =
  let n_atoms = if nvars >= 3 then rint 1 2 else rint 1 3 in
  let atoms =
    List.init n_atoms (fun _ -> Formula.atom (rpoly nvars) (rrel ()))
  in
  if rint 0 2 = 0 then Formula.or_ atoms else Formula.and_ atoms

let () =
  (* (1), (2), (3) on random formulas *)
  for i = 1 to ncases do
    if Sys.getenv_opt "CAD_MBP_TRACE" <> None then
      Printf.printf "case %d at %.1f s\n%!" i (Sys.time ());
    let nvars = rint 2 3 in
    let nkeep = rint 1 (nvars - 1) in
    let phi = rformula nvars in
    if Sys.getenv_opt "CAD_MBP_TRACE" <> None then
      Printf.printf "  n=%d k=%d phi=%s\n%!" nvars nkeep (fs phi);
    match Decomp.of_formula nvars phi with
    | exception Decomp.Degenerate_lift -> incr skipped
    | _, [] -> ()
    | _, sat_cells -> (
        let cache = SingleCell.new_cache () in
        try
          (* at most [per_formula] satisfying cells, evenly spaced, and the
             implication checked once per distinct projection *)
          let k = List.length sat_cells in
          let stride = max 1 (k / per_formula) in
          let picked = List.filteri (fun i _ -> i mod stride = 0) sat_cells in
          let seen = ref [] in
          let psis =
            List.map
              (fun (cl : Decomp.cell) ->
                tr "mbp";
                let psi = SingleCell.mbp ~cache ~nkeep phi cl.sample in
                tr ("psi " ^ fs psi);
                check "model-satisfies"
                  (Formula.eval_at cl.sample psi)
                  (lazy (fs phi ^ " | " ^ fs psi));
                if not (List.mem (fs psi) !seen) then (
                  seen := fs psi :: !seen;
                  check "implies-projection"
                    (implies_projection ~nvars ~nkeep phi psi)
                    (lazy (fs phi ^ " | " ^ fs psi)));
                psi)
              picked
          in
          (* every implicant occurring at a satisfying cell, so that the
             finite-image decomposition below accounts for every basis *)
          let psis =
            psis
            @ List.filter_map
                (fun (cl : Decomp.cell) ->
                  if List.memq cl picked then None
                  else Some (SingleCell.mbp ~cache ~nkeep phi cl.sample))
                sat_cells
          in
          (* (3): random rational models *)
          tr "finite-image cad";
          let cad =
            Decomp.make nvars
              (Formula.polys phi @ List.concat_map Formula.polys psis)
          in
          for _ = 1 to 20 do
            let pt = Array.init nvars (fun _ -> rq ()) in
            let rpt = Array.map Ran.of_q pt in
            if Formula.eval_at rpt phi then (
              let psi = SingleCell.mbp ~cache ~nkeep phi rpt in
              let cell = Decomp.locate cad pt in
              let psi' = SingleCell.mbp ~cache ~nkeep phi cell.sample in
              check "finite-image"
                (fs psi = fs psi')
                (lazy (fs phi ^ " | " ^ fs psi ^ " vs " ^ fs psi'));
              check "model-satisfies-random" (Formula.eval_at rpt psi)
                (lazy (fs phi ^ " | " ^ fs psi)))
          done
        with Decomp.Degenerate_lift -> incr skipped)
  done;
  Printf.printf "random formulas (contract, finite image): checked (%.1f s)\n%!"
    (Sys.time ());
  (* (4) the derivative-stage cell *)
  let xv = x 0 and yv = x 1 in
  let f = (yv +: c 1) *: (yv -: cq 1 2) *: (yv -: xv -: c 2) in
  let phi = Formula.atom f Formula.Gt in
  let m = [| Ran.of_q (Q.of_ints (-2) 5); Ran.of_q (Q.of_ints 9 20) |] in
  let psi = SingleCell.mbp ~nkeep:2 phi m in
  check "thom-model" (Formula.eval_at m psi) (lazy (fs psi));
  let psi0 = SingleCell.mbp ~nkeep:1 phi m in
  for i = -40 to 40 do
    let xq = Q.of_ints i 10 in
    if Formula.eval_q (fun _ -> xq) psi0 then (
      let found = ref false in
      for j = -60 to 60 do
        let yq = Q.of_ints j 40 in
        let env v = if v = 0 then xq else yq in
        if Formula.eval_q env psi then (
          found := true;
          check "thom-implies-f"
            (Q.sign (Poly.eval env f) > 0)
            (lazy (Q.to_string xq ^ "," ^ Q.to_string yq));
          check "thom-inside-cylinder"
            (Q.gt xq (Q.of_ints (-3) 2)
            && Q.gt yq Q.minus_one
            && Q.lt yq (Q.of_ints 1 2))
            (lazy (Q.to_string xq ^ "," ^ Q.to_string yq)))
      done;
      check "thom-fibre-nonempty" !found
        (lazy (Q.to_string xq ^ " | " ^ fs psi)))
  done;
  check "thom-x-part-at-model"
    (Formula.eval_q (fun _ -> Q.of_ints (-2) 5) psi0)
    (lazy (fs psi0));
  Printf.printf "derivative-stage cell: checked (%.1f s)\n%!" (Sys.time ());
  (* (5) the call request: variables y=0, t=1, x=2, w=3 *)
  let y = x 0 and t = x 1 and xx = x 2 and w = x 3 in
  let phi =
    Formula.and_
      [
        Formula.atom (y -: xx -: w) Formula.Eq;
        Formula.atom w Formula.Ge;
        Formula.atom (w -: cq 1 4) Formula.Le;
        Formula.atom xx Formula.Eq;
        Formula.atom (t -: cq 1 8) Formula.Ge;
      ]
  in
  let e = Ran.of_q (Q.of_ints 1 8) in
  let m = [| e; e; Ran.of_q Q.zero; e |] in
  let psi = SingleCell.mbp ~nkeep:2 phi m in
  let at yq tq = Formula.eval_q (fun v -> if v = 0 then yq else tq) psi in
  let eighth = Q.of_ints 1 8 in
  for j = -8 to 16 do
    let yq = Q.of_ints j 32 in
    let inside = Q.gt yq Q.zero && Q.lt yq (Q.of_ints 1 4) in
    check "request-interval"
      (at yq eighth = inside)
      (lazy (Q.to_string yq ^ " | " ^ fs psi))
  done;
  check "request-tau-section"
    ((not (at (Q.of_ints 1 16) (Q.of_ints 1 4)))
    && not (at (Q.of_ints 1 16) Q.zero))
    (lazy (fs psi));
  Printf.printf "call request: checked (%.1f s)\n%!" (Sys.time ());
  (* (6) covering against the projection of a full decomposition *)
  for _ = 1 to max 1 (ncases / 3) do
    let nvars = rint 2 3 in
    let nkeep = rint 1 (nvars - 1) in
    let phi = rformula nvars in
    try
      let cov = SingleCell.cover ~nvars ~nkeep phi in
      let cad = Decomp.make nvars (Formula.polys phi @ Formula.polys cov) in
      let leaves = Decomp.leaves cad in
      let good =
        List.filter_map
          (fun (l : Decomp.cell) ->
            if Formula.eval_at l.sample phi then Some (prefix l nkeep) else None)
          leaves
      in
      List.iter
        (fun (l : Decomp.cell) ->
          check "cover-equivalent"
            (Formula.eval_at l.sample cov = List.mem (prefix l nkeep) good)
            (lazy (fs phi ^ " | " ^ fs cov)))
        leaves
    with Decomp.Degenerate_lift -> incr skipped
  done;
  Printf.printf "covering: checked (%.1f s)\n%!" (Sys.time ());
  Printf.printf "skipped (degenerate lifts): %d\n" !skipped;
  Printf.printf "DONE %d failures of %d checks\n" !failures !checks;
  exit (if !failures = 0 then 0 else 1)
