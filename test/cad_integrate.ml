(* Tests for root terms and per-sector integration in the CAD library
   (Cad.RootTerm):
     - the antiderivative identity d/dx_k (antiderivative_k p) = p;
     - Example 9 of Lin, Su, Jiang and Unno (SAT 2026): eliminating
       z ~ U(0, 20) from ite(y >= x, x + y >= z, x <= z) over x >= 0,
       y in [0, 10] gives (x + y)/20 where y >= x and 1 - x/20 where y < x;
     - random pieces and cells: the sum over the sectors of a base cell inside
       the support of a density equals the integral over the whole support
       computed directly (a polynomial or rational function of the base
       variable), checked exactly at the base cell's sample, for a constant
       density on [0, 1], the density 2 x_1 on [0, 1], and the parametric
       uniform density 1/(x_0 + 1) on [0, x_0 + 1];
     - refusals: a denominator or an atom depending on the integration
       variable raises Not_polynomial_in;
     - the graph formula of a term with a quadratic root atom holds exactly
       at the term's value and the right root.
   Prints a tally and "DONE <failures> failures of <checks> checks"; exit
   status 1 on a failure.  Build and run with
     dune build test/cad_integrate.exe && ./_build/default/test/cad_integrate.exe *)

open Cad

let failures = ref 0
let checks = ref 0

let check name ok detail =
  incr checks;
  if not ok then (
    incr failures;
    Printf.printf "FAIL %s: %s\n%!" name (Lazy.force detail))

let rng = Random.State.make [| 20261107; 9 |]
let rint lo hi = lo + Random.State.int rng (hi - lo + 1)
let rq () = Q.make (Z.of_int (rint (-4) 4)) (Z.of_int (rint 1 2))
let x v = Poly.var v
let c n = Poly.of_int n
let cq a b = Poly.const (Q.make (Z.of_int a) (Z.of_int b))
let ( +: ) = Poly.add
let ( -: ) = Poly.sub
let ( *: ) = Poly.mul

let rec rpoly nvars d =
  if nvars = 0 then if rint 0 2 = 0 then Poly.zero else Poly.const (rq ())
  else
    let v = nvars - 1 in
    Poly.mk v (Array.init (rint 0 d + 1) (fun _ -> rpoly v d))

let antiderivatives () =
  for _ = 1 to 200 do
    let p = rpoly 3 3 in
    let k = rint 0 2 in
    check "antiderivative"
      (Poly.equal (Poly.deriv k (RootTerm.antiderivative k p)) p)
      (lazy (Poly.to_string p))
  done

(* the sectors (in variable m) over [base] that lie in [keep] *)
let sectors cad m base keep =
  List.filter
    (fun (s : Decomp.slab) -> (not s.section) && keep s.cell)
    (Decomp.slabs cad m base)

let nonlinear_bounds = ref 0

let integrate_sectors cad m base keep ~density piece =
  List.fold_left
    (fun acc (s : Decomp.slab) ->
      List.iter
        (function
          | Decomp.Root (q, _) when Poly.degree m q >= 2 ->
              incr nonlinear_bounds
          | _ -> ())
        [ s.lo; s.hi ];
      RootTerm.add acc
        (RootTerm.integrate ~var:m
           ~lo:(RootTerm.bound_of_decomp m s.lo)
           ~hi:(RootTerm.bound_of_decomp m s.hi)
           ~density piece))
    (RootTerm.zero piece.RootTerm.nvars)
    (sectors cad m base keep)

let example9 () =
  let ge a b = Formula.atom (a -: b) Formula.Ge in
  let lt a b = Formula.atom (a -: b) Formula.Lt in
  let phi =
    Formula.and_
      [
        ge (x 0) (c 0);
        ge (x 1) (c 0);
        ge (c 10) (x 1);
        ge (x 2) (c 0);
        ge (c 20) (x 2);
        Formula.or_
          [
            Formula.and_ [ ge (x 1) (x 0); ge (x 0 +: x 1) (x 2) ];
            Formula.and_ [ lt (x 1) (x 0); ge (x 2) (x 0) ];
          ];
      ]
  in
  let cad, sat = Decomp.of_formula 3 phi in
  let is_sat (cell : Decomp.cell) =
    List.exists (fun (l : Decomp.cell) -> l.path = cell.path) sat
  in
  let parents =
    List.sort_uniq compare
      (List.map (fun (l : Decomp.cell) -> Array.sub l.path 0 2) sat)
  in
  let density = RootTerm.const 3 (Q.make Z.one (Z.of_int 20)) in
  let one = RootTerm.const 3 Q.one in
  let n_checked = ref 0 in
  List.iter
    (fun ppath ->
      let parent = Decomp.cell_at cad ppath in
      let piece = integrate_sectors cad 2 (Some parent) is_sat ~density one in
      let pt = Array.append parent.sample [| Ran.of_q Q.zero |] in
      let y_ge_x = Ran.compare parent.sample.(1) parent.sample.(0) >= 0 in
      let expected =
        if y_ge_x then
          RootTerm.of_poly 3
            (Poly.scale (Q.make Z.one (Z.of_int 20)) (x 0 +: x 1))
        else
          RootTerm.of_poly 3
            (c 1 -: Poly.scale (Q.make Z.one (Z.of_int 20)) (x 0))
      in
      (* a parent whose z-fibre is a single point carries no mass; skip it *)
      if sectors cad 2 (Some parent) is_sat <> [] then (
        incr n_checked;
        check "example9"
          (RootTerm.equal_at pt piece expected)
          (lazy
            (Printf.sprintf "at (%s, %s): %s"
               (Ran.to_string parent.sample.(0))
               (Ran.to_string parent.sample.(1))
               (RootTerm.to_string piece)))))
    parents;
  check "example9/nonempty" (!n_checked > 3) (lazy (string_of_int !n_checked))

(* Per sector, without telescoping across sectors (which would hide a wrong
   interior boundary), at a rational base sample: (1) every root atom of a
   boundary has, at the sample, the value of the neighbouring section cell's
   sample (found by lifting, independently of the atom's index); (2) the
   integral equals F(s, u) - F(s, l), F an antiderivative of piece * density,
   with u, l taken from those section samples (as the atom's coordinate when
   the boundary is an atom, else appended). *)
let per_sector_ok cad base_cell ~dens_num ~dens_den piece_poly inside =
  let sl = Array.of_list (Decomp.slabs cad 1 (Some base_cell)) in
  let s0 = base_cell.Decomp.sample.(0) in
  let big = RootTerm.antiderivative 1 (Poly.mul piece_poly dens_num) in
  let ok = ref true and n = ref 0 in
  if Ran.is_rational s0 then
    Array.iteri
      (fun k (sb : Decomp.slab) ->
        if
          (not sb.section) && inside sb.cell && k > 0 && k < Array.length sl - 1
        then (
          let l = sl.(k - 1).cell.sample.(1)
          and u = sl.(k + 1).cell.sample.(1) in
          let t =
            RootTerm.integrate ~var:1
              ~lo:(RootTerm.bound_of_decomp 1 sb.lo)
              ~hi:(RootTerm.bound_of_decomp 1 sb.hi)
              ~density:
                RootTerm.
                  { nvars = 2; atoms = [||]; num = dens_num; den = dens_den }
              (RootTerm.of_poly 2 piece_poly)
          in
          let base = [| s0; Ran.of_q Q.zero |] in
          let ext = RootTerm.extend t base in
          let extra = ref [] in
          (* the coordinate standing for a boundary value *)
          let coord value bound =
            match RootTerm.bound_of_decomp 1 bound with
            | RootTerm.At_root a -> (
                let rec find i =
                  if i = Array.length t.atoms then None
                  else if RootTerm.atom_equal t.atoms.(i) a then Some i
                  else find (i + 1)
                in
                match find 0 with
                | Some i ->
                    if not (Ran.equal ext.(2 + i) value) then ok := false;
                    2 + i
                | None ->
                    extra := !extra @ [ value ];
                    Array.length ext + List.length !extra - 1)
            | _ -> assert false
          in
          let iu = coord u sb.hi in
          let il = coord l sb.lo in
          let pt = Array.append ext (Array.of_list !extra) in
          let e =
            Poly.sub
              (Poly.subst 1 (Poly.var iu) big)
              (Poly.subst 1 (Poly.var il) big)
          in
          let diff = Poly.sub (Poly.mul t.num dens_den) (Poly.mul e t.den) in
          incr n;
          if Ran.sign_at pt diff <> 0 then ok := false))
      sl;
  (!ok, !n)

let sectors_checked = ref 0

(* direct integral over the support [0, hi] of piece * density: num/den *)
let direct piece_poly dens_num dens_den hi =
  let big = RootTerm.antiderivative 1 (Poly.mul piece_poly dens_num) in
  RootTerm.
    {
      nvars = 2;
      atoms = [||];
      num = Poly.sub (Poly.subst 1 hi big) (Poly.subst 1 Poly.zero big);
      den = dens_den;
    }

let random_cells () =
  let kinds = [| `Unit; `Linear; `Param |] in
  let n_checked = ref 0 in
  for _ = 1 to 120 do
    let kind = kinds.(rint 0 2) in
    let hi = match kind with `Param -> x 0 +: c 1 | _ -> c 1 in
    let dens_num, dens_den =
      match kind with
      | `Unit -> (c 1, c 1)
      | `Linear -> (c 2 *: x 1, c 1)
      | `Param -> (c 1, x 0 +: c 1)
    in
    let density =
      RootTerm.{ nvars = 2; atoms = [||]; num = dens_num; den = dens_den }
    in
    let piece_poly = rpoly 2 2 in
    let piece = RootTerm.of_poly 2 piece_poly in
    let others = List.init (rint 1 2) (fun _ -> rpoly 2 2) in
    let others = List.filter (fun p -> Poly.level p = 1) others in
    let support = [ x 1; x 1 -: hi ] in
    match Decomp.make 2 (support @ others @ [ x 0 +: c 1 ]) with
    | exception Decomp.Degenerate_lift -> ()
    | cad ->
        Array.iter
          (fun (base : Decomp.cell) ->
            let s0 = base.sample.(0) in
            (* positive-measure support: hi(s0) > 0 *)
            if Ran.sign_at [| s0 |] hi > 0 then
              let inside (cell : Decomp.cell) =
                Ran.sign_at cell.sample (x 1) > 0
                && Ran.sign_at cell.sample (x 1 -: hi) < 0
              in
              match
                integrate_sectors cad 1 (Some base) inside ~density piece
              with
              | exception RootTerm.Not_polynomial_in _ ->
                  check "random/unexpected-refusal" false
                    (lazy (Poly.to_string piece_poly))
              | got ->
                  let ok, n =
                    per_sector_ok cad base ~dens_num ~dens_den piece_poly inside
                  in
                  sectors_checked := !sectors_checked + n;
                  check "random/per-sector" ok
                    (lazy
                      (Printf.sprintf "x0=%s piece=%s" (Ran.to_string s0)
                         (Poly.to_string piece_poly)));
                  let expected = direct piece_poly dens_num dens_den hi in
                  incr n_checked;
                  check "random/sum-of-sectors"
                    (RootTerm.equal_at [| s0; Ran.of_q Q.zero |] got expected)
                    (lazy
                      (Printf.sprintf "x0=%s piece=%s got=%s" (Ran.to_string s0)
                         (Poly.to_string piece_poly)
                         (RootTerm.to_string got))))
          cad.cells
  done;
  check "random/nonempty" (!n_checked > 100) (lazy (string_of_int !n_checked));
  Printf.printf
    "random: %d base cells, %d sectors checked one by one, %d boundaries of \
     degree >= 2\n"
    !n_checked !sectors_checked !nonlinear_bounds

let refusals () =
  let lo = RootTerm.At_root { q = x 1; var = 1; index = 0 } in
  let hi = RootTerm.At_root { q = x 1 -: c 1; var = 1; index = 0 } in
  let density = RootTerm.const 3 Q.one in
  let bad_den =
    RootTerm.{ nvars = 3; atoms = [||]; num = c 1; den = x 1 +: c 2 }
  in
  check "refuse/denominator"
    (match RootTerm.integrate ~var:1 ~lo ~hi ~density bad_den with
    | exception RootTerm.Not_polynomial_in 1 -> true
    | _ -> false)
    (lazy "accepted");
  let bad_atom =
    RootTerm.
      {
        nvars = 3;
        atoms = [| { q = (x 2 *: x 2) -: x 1; var = 2; index = 1 } |];
        num = x 3;
        den = c 1;
      }
  in
  check "refuse/atom-above"
    (match RootTerm.integrate ~var:1 ~lo ~hi ~density bad_atom with
    | exception RootTerm.Not_polynomial_in 1 -> true
    | _ -> false)
    (lazy "accepted")

let graph () =
  (* t = y^2 + x0 with y = root_1 of x1^2 - 2 x0 in x1, i.e. sqrt(2 x0);
     at x0 = 2: y = 2, t = 6 *)
  let a = RootTerm.{ q = (x 1 *: x 1) -: (c 2 *: x 0); var = 1; index = 1 } in
  let t =
    RootTerm.
      { nvars = 2; atoms = [| a |]; num = (x 2 *: x 2) +: x 0; den = c 1 }
  in
  let base = [| Ran.of_q (Q.of_int 2); Ran.of_q Q.zero |] in
  let g = RootTerm.graph ~theta:2 ~aux_base:3 ~base_sample:base t in
  let at th y =
    Formula.eval_at
      [|
        Ran.of_q (Q.of_int 2);
        Ran.of_q Q.zero;
        Ran.of_q (Q.of_int th);
        Ran.of_q (Q.of_int y);
      |]
      g
  in
  check "graph/value" (at 6 2) (lazy (Formula.to_string g));
  check "graph/other-value" (not (at 5 2)) (lazy (Formula.to_string g));
  check "graph/other-root" (not (at 6 (-2))) (lazy (Formula.to_string g));
  check "graph/sign"
    (RootTerm.sign_minus base t (Q.of_int 6) = 0)
    (lazy (RootTerm.to_string t));
  ignore cq

let () =
  antiderivatives ();
  print_endline "antiderivatives: checked";
  example9 ();
  print_endline "LSJU26 Example 9: checked";
  random_cells ();
  print_endline "random pieces over cells: checked";
  refusals ();
  print_endline "refusals: checked";
  graph ();
  print_endline "graph formula: checked";
  Printf.printf "DONE %d failures of %d checks\n" !failures !checks;
  exit (if !failures = 0 then 0 else 1)
