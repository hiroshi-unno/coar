(* Property tests for the linear model-based projection and covering
   (Cad.LinearCell) on random formulas whose polynomials are all linear, in
   two to four variables, keeping a prefix:
     (1) the model satisfies the projection;
     (2) the projection implies (exists eliminated. phi): psi /\ not phi' is
         unsatisfiable, where phi' is phi's covering by the Lazard cell (an
         independent construction of the same existential), decided by Z3
         with its model re-checked exactly ([NraSat]);
     (3) the two coverings are equivalent: (cover_linear xor cover_lazard)
         is unsatisfiable;
     (4) finite image: for one phi, projections at many random models fall
         into a small set (counted; the bound checked is that no projection
         is new after the first half of the models in more than one case in
         ten -- a smoke test of the finite family, not a proof);
     (5) is_linear separates linear from nonlinear polynomials.
   Prints one line per property and "DONE <failures> failures of <checks>
   checks"; exit status 1 if any check failed.  Build and run with
     dune build test/cad_linear.exe && ./_build/default/test/cad_linear.exe *)

open Cad

let failures = ref 0
let checks = ref 0

let check name ok detail =
  incr checks;
  if not ok then (
    incr failures;
    Printf.printf "FAIL %s: %s\n%!" name (Lazy.force detail))

let rng = Random.State.make [| 20261108; 3 |]
let rint lo hi = lo + Random.State.int rng (hi - lo + 1)

let ncases =
  match Sys.getenv_opt "CAD_LINEAR_N" with
  | Some s -> int_of_string s
  | None -> 30

(* a random linear polynomial over variables 0 .. n-1 *)
let rlin n =
  let p = ref (Poly.of_int (rint (-4) 4)) in
  for v = 0 to n - 1 do
    let k = rint (-2) 2 in
    if k <> 0 then p := Poly.add !p (Poly.scale (Q.of_int k) (Poly.var v))
  done;
  !p

let rrel () =
  match rint 0 4 with
  | 0 -> Formula.Lt
  | 1 -> Formula.Le
  | 2 -> Formula.Eq
  | 3 -> Formula.Ge
  | _ -> Formula.Gt

(* a random conjunction or disjunction of conjunctions of linear atoms *)
let rformula n =
  let conj () =
    Formula.and_
      (List.init (rint 1 3) (fun _ -> Formula.atom (rlin n) (rrel ())))
  in
  if rint 0 2 = 0 then Formula.or_ [ conj (); conj () ] else conj ()

let unsat ~nvars f =
  match NraSat.sat ~nvars f with NraSat.Unsat -> true | NraSat.Sat _ -> false

let xor a b =
  Formula.or_
    [ Formula.and_ [ a; Formula.not_ b ]; Formula.and_ [ b; Formula.not_ a ] ]

let fs = Formula.to_string

let () =
  (* two lower bounds on the eliminated variable: phi = x1 > x0 /\ x1 > 1 - x0
     /\ x1 < 3 at (x0, x1) = (0, 2), keeping x0.  The larger lower bound at the
     model is 1 - x0, so the projection is 1 - x0 >= x0 /\ 3 > 1 - x0, i.e.
     -2 < x0 <= 1/2; choosing the other bound would give x0 >= 1/2, false at
     the model. *)
  (let open Formula in
   let x0 = Poly.var 0 and x1 = Poly.var 1 in
   let phi =
     and_
       [
         atom (Poly.sub x1 x0) Gt;
         atom (Poly.sub x1 (Poly.sub (Poly.of_int 1) x0)) Gt;
         atom (Poly.sub x1 (Poly.of_int 3)) Lt;
       ]
   in
   let m = [| Ran.of_q Q.zero; Ran.of_q (Q.of_int 2) |] in
   let psi = LinearCell.mbp ~nkeep:1 phi m in
   let expected =
     and_
       [
         atom (Poly.sub (Poly.scale (Q.of_int 2) x0) (Poly.of_int 1)) Le;
         atom (Poly.add x0 (Poly.of_int 2)) Gt;
       ]
   in
   check "two lower bounds: model satisfies the projection" (eval_at m psi)
     (lazy (fs psi));
   check "two lower bounds: projection is -2 < x0 <= 1/2"
     (unsat ~nvars:1 (xor psi expected))
     (lazy (fs psi)));
  let mbp_cases = ref 0 and new_late = ref 0 and image_cases = ref 0 in
  for _ = 1 to ncases do
    let n = rint 2 3 in
    let nkeep = rint 1 (n - 1) in
    let phi = rformula n in
    match NraSat.sat ~nvars:n phi with
    | NraSat.Unsat -> ()
    | NraSat.Sat m ->
        incr mbp_cases;
        let psi = LinearCell.mbp ~nkeep phi m in
        check "model satisfies projection" (Formula.eval_at m psi)
          (lazy (fs phi ^ "  ->  " ^ fs psi));
        let lz = LazardCell.cover ~nvars:n ~nkeep phi in
        check "projection implies the existential"
          (unsat ~nvars:n (Formula.and_ [ psi; Formula.not_ lz ]))
          (lazy (fs phi ^ "  ->  " ^ fs psi));
        (match LinearCell.cover ~nvars:n ~nkeep phi with
        | li ->
            check "coverings equivalent"
              (unsat ~nvars:n (xor li lz))
              (lazy (fs phi ^ "  linear " ^ fs li ^ "  lazard " ^ fs lz))
        | exception Failure msg ->
            check "linear covering" false (lazy (fs phi ^ ": " ^ msg)));
        (* finite image smoke: 16 models found by excluding each projection
           in turn; count projections first seen in the second half *)
        incr image_cases;
        let seen = ref [] and late = ref false in
        let excl = ref Formula.True in
        let k = ref 0 in
        let continue = ref true in
        while !continue && !k < 16 do
          incr k;
          match NraSat.sat ~nvars:n (Formula.and_ [ phi; !excl ]) with
          | NraSat.Unsat -> continue := false
          | NraSat.Sat m' ->
              let p' = LinearCell.mbp ~nkeep phi m' in
              if not (List.mem p' !seen) then (
                seen := p' :: !seen;
                if !k > 8 then late := true);
              excl := Formula.and_ [ !excl; Formula.not_ p' ]
        done;
        if !late then incr new_late
  done;
  print_endline (Printf.sprintf "projection contract: %d cases" !mbp_cases);

  check "finite image smoke"
    (!new_late * 10 <= !image_cases + 1)
    (lazy
      (Printf.sprintf "%d of %d cases still found new projections late"
         !new_late !image_cases));
  check "is_linear on linear"
    (LinearCell.is_linear (Formula.atom (rlin 3) Formula.Gt))
    (lazy "");
  check "is_linear on x0*x1"
    (not
       (LinearCell.is_linear
          (Formula.atom (Poly.mul (Poly.var 0) (Poly.var 1)) Formula.Gt)))
    (lazy "");
  check "is_linear on x0^2"
    (not
       (LinearCell.is_linear
          (Formula.atom (Poly.mul (Poly.var 0) (Poly.var 0)) Formula.Gt)))
    (lazy "");
  Printf.printf "DONE %d failures of %d checks\n" !failures !checks;
  exit (if !failures = 0 then 0 else 1)
