(* Property test of the water-level budget's contract
   (MuCyc.StochasticHornSearch.split_level): where the level acts (the upper
   integral Ihi above the cap C) the budget D -- the lower reading of the
   graph split_level returns -- lies between L and U and integrates against
   the draw's density to exactly C; elsewhere it is U.  Checked exactly
   (graphs compared by Cad.NraSat) on hand-made draws with uniform and
   non-uniform densities, on x in [0, 1].

   STOCHASTIC_HORN_LEVEL_DENSITY_UNMOVED=1 (the integral weighted by the
   density at the level instead of the draw, the defect the integral's
   comment describes) must fail on every non-uniform instance.

   Build and run with
     dune build test/stochastic_horn_level_budget.exe && ./_build/default/test/stochastic_horn_level_budget.exe
   Expected output ends with "DONE 0 failures of N checks"; exit status 1 on
   a failure. *)

open Cad
module H = MuCyc.StochasticHornSearch

let failures = ref 0
let checks = ref 0

let check name ok =
  incr checks;
  if not ok then (
    incr failures;
    Printf.printf "FAIL %s\n%!" name)

let q = Q.of_string
let v = Poly.var
let c x = Poly.const (q x)
let rc x : H.rat = { num = c x; den = Poly.one }
let le p = Formula.atom p Formula.Le
let gt p = Formula.atom p Formula.Gt
let ge p = Formula.atom p Formula.Ge

let unsat ~nvars f =
  match NraSat.sat ~nvars f with
  | NraSat.Unsat -> true
  | NraSat.Sat _ -> false
  | exception NraSat.Unknown _ -> false

(* x = variable 0, z = variable 1, tau = variable 2 *)
let run name (r : H.rnd) ~(u1 : H.pw) ~(l1 : H.pw) ~(cap : H.pw) =
  let dom = Formula.and_ [ ge (v 0); le (Poly.sub (v 0) Poly.one) ] in
  match H.integrate ~n:1 r u1 with
  | exception (H.Unknown _ | Decomp.Degenerate_lift) -> check (name ^ ": Ihi computed") false
  | ihi -> (
      match H.split_level ~n:1 r ~l1 ~u1 ~ihi ~c:cap with
      | exception (H.Unknown _ | Decomp.Degenerate_lift) -> check (name ^ ": level computed") false
      | None -> check (name ^ ": level computed") false
      | Some g -> (
          match H.read ~upper:false ~nd:2 ~nv:3 g with
          | exception (H.Unknown _ | Decomp.Degenerate_lift) -> check (name ^ ": budget read") false
          | d -> (
              (* between L and U *)
              let gd = H.graph ~tau:2 d in
              let below_u =
                List.for_all
                  (fun (pu, (u : H.rat)) ->
                    unsat ~nvars:3
                      (Formula.and_ [ dom; gd; pu; Formula.atom (Poly.sub (Poly.mul (v 2) u.den) u.num) Formula.Gt ]))
                  u1
              and above_l =
                List.for_all
                  (fun (pl, (l : H.rat)) ->
                    unsat ~nvars:3
                      (Formula.and_ [ dom; gd; pl; Formula.atom (Poly.sub (Poly.mul (v 2) l.den) l.num) Formula.Lt ]))
                  l1
              in
              check (name ^ ": L <= D <= U") (below_u && above_l);
              (* integral C where Ihi > C *)
              match H.integrate ~n:1 r d with
              | exception (H.Unknown _ | Decomp.Degenerate_lift) -> check (name ^ ": budget integrated") false
              | id ->
                  let act =
                    Formula.or_
                      (List.concat_map
                         (fun (ph, hi) ->
                           List.map (fun (pc, cc) -> Formula.and_ [ ph; pc; H.rat_cmp hi Formula.Gt cc ]) cap)
                         ihi)
                  in
                  let differs =
                    Formula.or_
                      (List.concat_map
                         (fun (pi, ri) ->
                           List.map
                             (fun (pc, cc) -> Formula.and_ [ pi; pc; Formula.not_ (H.rat_cmp ri Formula.Eq cc) ])
                             cap)
                         id)
                  in
                  check (name ^ ": integral of the budget is C where the level acts")
                    (unsat ~nvars:1 (Formula.and_ [ dom; act; differs ])))))

let () =
  let uniform = { H.lo = Q.zero; hi = Q.one; density = Poly.one } in
  (* density 2z on [0, 1], in the draw's variable z = 1 *)
  let linear = { H.lo = Q.zero; hi = Q.one; density = Poly.scale (q "2") (v 1) } in
  let zlo = le (Poly.sub (v 1) (c "1/2")) and zhi = gt (Poly.sub (v 1) (c "1/2")) in
  let two (a : H.rat) (b : H.rat) : H.pw = [ (zlo, a); (zhi, b) ] in
  let zero = two (rc "0") (rc "0") in
  List.iter
    (fun (dn, r) ->
      run (dn ^ ", walk point") r ~u1:(two (rc "1") (rc "1/5")) ~l1:zero ~cap:[ (Formula.True, rc "2/5") ];
      run (dn ^ ", one bound") r ~u1:[ (Formula.True, rc "1") ] ~l1:[ (Formula.True, rc "0") ]
        ~cap:[ (Formula.True, rc "1/3") ];
      run (dn ^ ", witnesses") r ~u1:(two (rc "1") (rc "1/5")) ~l1:(two (rc "1/2") (rc "1/10"))
        ~cap:[ (Formula.True, rc "2/5") ];
      run (dn ^ ", linear cap") r ~u1:(two (rc "1") (rc "1/5")) ~l1:zero
        ~cap:[ (Formula.True, { num = Poly.add (Poly.scale (q "1/4") (v 0)) (c "1/5"); den = Poly.one }) ])
    [ ("uniform", uniform); ("density 2z", linear) ];
  Printf.printf "DONE %d failures of %d checks\n" !failures !checks;
  exit (if !failures = 0 then 0 else 1)
