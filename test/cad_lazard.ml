(* Tests of the levelwise single cell on Lazard's projection
   (Cad.LazardCell):
     T1-T5  five worked traces with known cells, descriptions and
            projections (two-variable circle, three lines, line and circle,
            a hyperbola whose leading coefficient vanishes at the sample, and
            a polynomial nullified over the sample in three variables), in
            default mode as stated, then checked in conservative mode by the
            self-checks below;
     C1     the sample lies in every interval;
     C2     every input polynomial has the sample's sign at points of the
            cell drawn level by level with exact algebraic arithmetic;
     C3     the description is exact: on fibres over sampled base points,
            membership by the interval and by the sign conditions agree at
            every root of the description's polynomials, between them and
            beyond them;
     C4     determinism;
     C5     the projection: the model satisfies it, points of the cell
            satisfy the formula, and the projection implies the existential
            on a decomposition adapted to both;
     diff   the same contract for SingleCell's projection on the same
            (phi, M), and the two coverings equivalent, with the number of
            disjuncts each covering needed;
     Z      a factor kept whole by the factoriser beside a monomial factor
            of the level's variable: the monomial is split off, so the
            Lazard projection does not refuse with Zero_requirement "tc",
            and both projections meet the contract there.
   Prints one line per group and "DONE <failures> failures of <checks>
   checks"; exit status 1 if any check failed.  Build and run with
     dune build test/cad_lazard.exe && ./_build/default/test/cad_lazard.exe *)

open Cad

let failures = ref 0
let checks = ref 0
let skipped = ref 0

let check name ok detail =
  incr checks;
  if not ok then (
    incr failures;
    Printf.printf "FAIL %s: %s\n%!" name (Lazy.force detail))

let rng = Random.State.make [| 20261107; 41 |]
let rint lo hi = lo + Random.State.int rng (hi - lo + 1)
let rq () = Q.make (Z.of_int (rint (-6) 6)) (Z.of_int (rint 1 3))
let x v = Poly.var v
let c n = Poly.of_int n
let ( +: ) = Poly.add
let ( -: ) = Poly.sub
let ( *: ) = Poly.mul
let fs = Formula.to_string
let q a b = Ran.of_q (Q.of_ints a b)

let ncases =
  match Sys.getenv_opt "CAD_LAZARD_N" with
  | Some s -> int_of_string s
  | None -> 30

(* a sign condition up to a positive factor: (normalised polynomial, sign
   times the sign of the factor removed) *)
let canon (g, sg) =
  let l = Poly.lc_rat g in
  (Poly.normalize g, sg * Q.sign l)

let set_of l =
  List.sort_uniq compare
    (List.map (fun (g, s) -> (Poly.to_string g, s)) (List.map canon l))

let atoms_of f =
  let rec go = function
    | Formula.True -> []
    | Formula.Atom (p, rel) ->
        let s =
          match rel with
          | Formula.Lt -> -1
          | Formula.Eq -> 0
          | Formula.Gt -> 1
          | _ -> 9
        in
        [ (p, s) ]
    | Formula.And fs -> List.concat_map go fs
    | f -> [ (Poly.zero, 99 + String.length (fs f)) ]
  in
  set_of (go f)

let show l =
  String.concat "; " (List.map (fun (g, s) -> Printf.sprintf "%s:%d" g s) l)

let bound_eq (b : LazardCell.bound option) exp =
  match (b, exp) with
  | None, None -> true
  | Some b, Some (p, k) ->
      Poly.equal (Poly.normalize b.poly) (Poly.normalize p) && b.index = k
  | _ -> false

let interval_ok (iv : LazardCell.interval) exp =
  match (iv, exp) with
  | LazardCell.Section b, `Sec (p, k) -> bound_eq (Some b) (Some (p, k))
  | LazardCell.Sector (lo, hi), `Sct (elo, ehi) ->
      bound_eq lo elo && bound_eq hi ehi
  | _ -> false

let trace name ?(describe = true) ps s exps =
  let out = LazardCell.cell ~describe ~conservative:false ps s in
  List.iteri
    (fun v (iv, d) ->
      check
        (Printf.sprintf "%s level %d interval" name v)
        (interval_ok out.(v).interval iv)
        (lazy "unexpected interval");
      match d with
      | None -> ()
      | Some d ->
          let got = set_of out.(v).descr and want = set_of d in
          check
            (Printf.sprintf "%s level %d description" name v)
            (got = want)
            (lazy (Printf.sprintf "got %s want %s" (show got) (show want))))
    exps

let proj name phi m nkeep want =
  let psi = LazardCell.mbp ~conservative:false ~nkeep phi m in
  let got = atoms_of psi and want = set_of want in
  check (name ^ " projection") (got = want)
    (lazy (Printf.sprintf "got %s want %s" (show got) (show want)))

(* ---- sampling a cell level by level ---- *)

let roots_at alpha p =
  try Some (Ran.lift alpha p) with Ran.Nullified | Ran.Degenerate -> None

let bound_at alpha (b : LazardCell.bound) =
  match roots_at alpha b.poly with
  | Some rs when List.length rs >= b.index -> Some (List.nth rs (b.index - 1))
  | _ -> None

(* values of the level's variable inside the interval over alpha; None when
   the bound cannot be computed there (counted as a failure by callers) *)
let values_in alpha (iv : LazardCell.interval) =
  match iv with
  | LazardCell.Section b -> Option.map (fun r -> [ r ]) (bound_at alpha b)
  | LazardCell.Sector (lo, hi) -> (
      let lo = Option.map (bound_at alpha) lo
      and hi = Option.map (bound_at alpha) hi in
      match (lo, hi) with
      | Some None, _ | _, Some None -> None
      | None, None -> Some [ Ran.of_q Q.zero; Ran.of_q (rq ()) ]
      | Some (Some l), None ->
          let a = Ran.above l in
          Some [ Ran.of_q a; Ran.of_q (Q.add a (Q.of_int 3)) ]
      | None, Some (Some h) ->
          let b = Ran.below h in
          Some [ Ran.of_q b; Ran.of_q (Q.sub b (Q.of_int 2)) ]
      | Some (Some l), Some (Some h) ->
          let m = Ran.between l h in
          let m2 = Ran.between l (Ran.of_q m) in
          Some [ Ran.of_q m; Ran.of_q m2 ])

(* full points of the cell, at most [cap]; [bad] is called when a fibre
   cannot be computed (a defect of the cell: its boundary is not defined
   there) *)
let points out n cap bad =
  let acc = ref [] in
  let rec go v alpha =
    if List.length !acc >= cap then ()
    else if v = n then acc := Array.of_list (List.rev alpha) :: !acc
    else
      let a = Array.of_list (List.rev alpha) in
      match values_in a out.(v).LazardCell.interval with
      | None -> bad v a
      | Some vs -> List.iter (fun b -> go (v + 1) (b :: alpha)) vs
  in
  go 0 [];
  !acc

(* the base points (prefixes of length v) of the cell, up to [cap] *)
let prefixes out v cap bad =
  let pts = points (Array.sub out 0 v) v cap bad in
  if v = 0 then [ [||] ] else pts

let in_interval alpha (iv : LazardCell.interval) b =
  match iv with
  | LazardCell.Section bd -> (
      match bound_at alpha bd with
      | Some r -> Some (Ran.equal r b)
      | None -> None)
  | LazardCell.Sector (lo, hi) -> (
      let side f = function
        | None -> Some true
        | Some bd -> Option.map f (bound_at alpha bd)
      in
      match
        ( side (fun r -> Ran.compare r b < 0) lo,
          side (fun r -> Ran.compare b r < 0) hi )
      with
      | Some x, Some y -> Some (x && y)
      | _ -> None)

let selfcheck name ps s out =
  let n = Array.length s in
  (* C1 *)
  for v = 0 to n - 1 do
    match in_interval (Array.sub s 0 v) out.(v).LazardCell.interval s.(v) with
    | Some true -> incr checks
    | _ -> check (name ^ " C1") false (lazy (Printf.sprintf "level %d" v))
  done;
  let bad v _ =
    check (name ^ " fibre") false (lazy (Printf.sprintf "level %d" v))
  in
  (* C2 *)
  List.iter
    (fun pt ->
      List.iter
        (fun p ->
          check (name ^ " C2")
            (Ran.sign_at pt p = Ran.sign_at s p)
            (lazy (Printf.sprintf "%s changes sign" (Poly.to_string p))))
        ps)
    (points out n 12 bad);
  (* C3 *)
  for v = 0 to n - 1 do
    let lvl = out.(v) in
    List.iter
      (fun alpha ->
        let cand =
          List.concat_map
            (fun (g, _) -> Option.value ~default:[] (roots_at alpha g))
            lvl.descr
        in
        let cand = List.sort_uniq Ran.compare cand in
        let extra =
          match cand with
          | [] -> [ Ran.of_q Q.zero ]
          | first :: _ ->
              let rec mids = function
                | a :: (b :: _ as rest) ->
                    Ran.of_q (Ran.between a b) :: mids rest
                | _ -> []
              in
              let last = List.nth cand (List.length cand - 1) in
              Ran.of_q (Ran.below first)
              :: Ran.of_q (Ran.above last)
              :: mids cand
        in
        List.iter
          (fun b ->
            let pt = Array.append alpha [| b |] in
            let in_d =
              List.for_all (fun (g, sg) -> Ran.sign_at pt g = sg) lvl.descr
            in
            match in_interval alpha lvl.interval b with
            | None -> bad v alpha
            | Some in_i ->
                check (name ^ " C3") (in_i = in_d)
                  (lazy
                    (Printf.sprintf "level %d: interval %b description %b at %s"
                       v in_i in_d (Ran.to_string b))))
          (cand @ extra))
      (prefixes out v 4 bad)
  done

(* ---- random inputs ---- *)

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

let prefix (cell : Decomp.cell) k = Array.to_list (Array.sub cell.path 0 k)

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

let n_disjuncts = function
  | Formula.False -> 0
  | Formula.Or l -> List.length l
  | _ -> 1

let equivalent ~nvars a b =
  let cad = Decomp.make nvars (Formula.polys a @ Formula.polys b) in
  List.for_all
    (fun (l : Decomp.cell) ->
      Formula.eval_at l.sample a = Formula.eval_at l.sample b)
    (Decomp.leaves cad)

(* the multivariate factoriser on products with known factors *)
let factor_checks () =
  let cases =
    [
      ((x 0 +: x 1) *: (x 0 -: x 1), 2);
      ((x 0 *: x 0) +: (x 1 *: x 1), 1);
      ((x 1 *: x 2) -: x 0, 1);
      ((x 0 +: x 1 +: c 1) *: ((x 0 *: x 1) -: c 2) *: (x 2 -: x 0), 3);
      ((x 0 +: x 1) *: (x 0 +: x 1) *: x 1, 2);
      ((c 4 *: x 0 *: x 0) -: (c 9 *: x 1 *: x 1 *: x 1 *: x 1), 2);
      (* the main variable as a factor: substituted alone it is y^27, past
         the recombination bound, unless it is split off first *)
      (x 3 *: (x 0 +: x 1 +: x 2 +: x 3), 2);
      (x 3 *: x 3 *: x 1 *: (x 0 +: x 1 +: x 2 +: x 3), 3);
      (x 2 *: x 0 *: ((x 2 *: x 2) +: (x 1 *: x 0) +: c 1), 3);
    ]
  in
  List.iter
    (fun (p, k) ->
      let r = Mfactor.factors p in
      check "factor count"
        (List.length r.factors = k && r.certified)
        (lazy
          (Printf.sprintf "%s: %d factors" (Poly.to_string p)
             (List.length r.factors)));
      let prod = List.fold_left Poly.mul Poly.one r.factors in
      check "factor product"
        (Poly.equal (Poly.normalize prod) (Poly.normalize (Poly.sqfree p)))
        (lazy (Poly.to_string p)))
    cases

let () =
  factor_checks ();
  (* T1 *)
  let p1 = (x 1 *: x 1) +: (x 0 *: x 0) -: c 1 in
  let s1 = [| q 0 1; q 0 1 |] in
  trace "T1" ~describe:false [ p1 ] s1
    [
      (`Sct (Some (x 0 +: c 1, 1), Some (x 0 -: c 1, 1)), None);
      (`Sct (Some (p1, 1), Some (p1, 2)), None);
    ];
  trace "T1d" [ p1 ] s1
    [
      ( `Sct (Some (x 0 +: c 1, 1), Some (x 0 -: c 1, 1)),
        Some [ (x 0 +: c 1, 1); (x 0 -: c 1, -1) ] );
      (`Sec (x 1, 1), Some [ (x 1, 0) ]);
    ];
  proj "T1"
    (Formula.atom p1 Formula.Lt)
    s1 1
    [ (x 0 +: c 1, 1); (x 0 -: c 1, -1) ];
  (* T2 *)
  let l2 = x 1 -: x 0 -: c 3 in
  let s2 = [| q 0 1; q 1 2 |] in
  trace "T2"
    [ x 1; x 1 -: c 1; l2 ]
    s2
    [
      (`Sct (Some (x 0 +: c 2, 1), None), Some [ (x 0 +: c 2, 1) ]);
      ( `Sct (Some (x 1, 1), Some (x 1 -: c 1, 1)),
        Some [ (x 1, 1); (x 1 -: c 1, -1) ] );
    ];
  proj "T2"
    (Formula.and_
       [
         Formula.atom (x 1) Formula.Gt;
         Formula.atom (x 1 -: c 1) Formula.Lt;
         Formula.atom l2 Formula.Lt;
       ])
    s2 1
    [ (x 0 +: c 2, 1) ];
  (* T3 *)
  let a3 = x 1 -: x 0 and b3 = (x 1 *: x 1) +: (x 0 *: x 0) -: c 1 in
  let h3 = (c 2 *: x 0 *: x 0) -: c 1 in
  let s3 = [| q 1 4; q 1 4 |] in
  trace "T3" ~describe:false [ a3; b3 ] s3
    [ (`Sct (Some (h3, 1), Some (h3, 2)), None); (`Sec (a3, 1), None) ];
  trace "T3d" [ a3; b3 ] s3
    [
      ( `Sct (Some (x 0, 1), Some (h3, 2)),
        Some [ (x 0, 1); (h3, -1); (c 4 *: x 0, 1) ] );
      (`Sec (a3, 1), Some [ (a3, 0) ]);
    ];
  proj "T3"
    (Formula.and_ [ Formula.atom a3 Formula.Eq; Formula.atom b3 Formula.Lt ])
    s3 1
    [ (x 0, 1); (h3, -1) ];
  (* T4 *)
  let p4 = (x 0 *: x 1) -: c 1 in
  let s4 = [| q 0 1; q 5 1 |] in
  trace "T4" [ p4 ] s4
    [ (`Sec (x 0, 1), Some [ (x 0, 0) ]); (`Sct (None, None), Some []) ];
  proj "T4" (Formula.atom p4 Formula.Lt) s4 1 [ (x 0, 0) ];
  (* T5 *)
  let p5 = (x 1 *: x 2) -: x 0 in
  let s5 = [| q 0 1; q 0 1; q 1 1 |] in
  trace "T5" [ p5 ] s5
    [
      (`Sec (x 0, 1), Some [ (x 0, 0) ]);
      (`Sec (x 1, 1), Some [ (x 1, 0) ]);
      (`Sct (None, None), Some []);
    ];
  proj "T5" (Formula.atom p5 Formula.Eq) s5 2 [ (x 0, 0); (x 1, 0) ];
  (* the traces in conservative mode, by the self-checks *)
  List.iter
    (fun (name, ps, s) ->
      let out = LazardCell.cell ps s in
      selfcheck (name ^ "c") ps s out)
    [
      ("T1", [ p1 ], s1);
      ("T2", [ x 1; x 1 -: c 1; l2 ], s2);
      ("T3", [ a3; b3 ], s3);
      ("T4", [ p4 ], s4);
      ("T5", [ p5 ], s5);
    ];
  print_endline "traces T1-T5: checked";
  (* C1-C4 on random polynomial sets and samples *)
  for _ = 1 to ncases do
    let nvars = rint 2 3 in
    let ps = List.init (rint 1 3) (fun _ -> rpoly nvars) in
    let ps = List.filter (fun p -> not (Poly.is_const p)) ps in
    let s =
      Array.init nvars (fun _ ->
          if rint 0 3 = 0 then Ran.of_q (Q.of_int (rint (-1) 1))
          else Ran.of_q (rq ()))
    in
    (* sometimes put the sample on a root of the top polynomial *)
    let s =
      match ps with
      | p :: _ when rint 0 1 = 0 && Poly.level p = nvars - 1 -> (
          match roots_at (Array.sub s 0 (nvars - 1)) p with
          | Some (r :: _) -> Array.append (Array.sub s 0 (nvars - 1)) [| r |]
          | _ -> s)
      | _ -> s
    in
    let ps = List.concat_map (fun p -> (Mfactor.factors p).factors) ps in
    match LazardCell.cell ps s with
    | exception Ran.Degenerate -> incr skipped
    | out ->
        selfcheck "random" ps s out;
        let out2 = LazardCell.cell ps s in
        check "C4"
          (Array.for_all2
             (fun (a : LazardCell.level_out) (b : LazardCell.level_out) ->
               set_of a.descr = set_of b.descr)
             out out2)
          (lazy "two runs differ")
  done;
  print_endline "C1-C4 on random inputs: checked";
  (* C5 and the differential check with SingleCell *)
  let rounds_l = ref 0 and rounds_s = ref 0 and covers = ref 0 in
  for _ = 1 to ncases do
    let nvars = if rint 0 3 = 0 then 3 else 2 in
    let nkeep = rint 1 (nvars - 1) in
    let phi = rformula nvars in
    match Decomp.of_formula nvars phi with
    | exception Decomp.Degenerate_lift -> incr skipped
    | _, [] -> ()
    | _, sat -> (
        try
          let picked =
            List.filteri (fun i _ -> i mod max 1 (List.length sat / 3) = 0) sat
          in
          List.iter
            (fun (cl : Decomp.cell) ->
              let m = cl.sample in
              let psi = LazardCell.mbp ~nkeep phi m in
              check "C5 model"
                (Formula.eval_at (Array.sub m 0 nkeep) psi)
                (lazy (fs psi));
              check "C5 implies"
                (implies_projection ~nvars ~nkeep phi psi)
                (lazy (Printf.sprintf "phi %s psi %s" (fs phi) (fs psi)));
              let imp = SingleCell.implicant phi m in
              let out = LazardCell.cell (List.map fst imp) m in
              let bad v _ =
                check "C5 fibre" false (lazy (Printf.sprintf "level %d" v))
              in
              List.iter
                (fun pt ->
                  check "C5 cell in phi" (Formula.eval_at pt phi)
                    (lazy (fs phi));
                  check "C5 cell in psi"
                    (Formula.eval_at (Array.sub pt 0 nkeep) psi)
                    (lazy (fs psi)))
                (points out nvars 8 bad);
              let psi_s = SingleCell.mbp ~nkeep phi m in
              check "diff single model"
                (Formula.eval_at (Array.sub m 0 nkeep) psi_s)
                (lazy (fs psi_s)))
            picked;
          if nvars = 2 then (
            let cl = LazardCell.cover ~nvars ~nkeep phi in
            let cs = SingleCell.cover ~nvars ~nkeep phi in
            incr covers;
            rounds_l := !rounds_l + n_disjuncts cl;
            rounds_s := !rounds_s + n_disjuncts cs;
            check "diff covers equivalent"
              (equivalent ~nvars:nkeep cl cs)
              (lazy
                (Printf.sprintf "phi %s: %s vs %s" (fs phi) (fs cl) (fs cs))))
        with Ran.Degenerate | Decomp.Degenerate_lift -> incr skipped)
  done;
  Printf.printf
    "C5 and SingleCell differential: checked; coverings of %d formulas: %d \
     disjuncts (Lazard) vs %d (SingleCell)\n"
    !covers !rounds_l !rounds_s;
  Printf.printf "factorisation certified throughout: %b; skipped: %d\n"
    !(LazardCell.certified ())
    !skipped;
  (* Z: a factor the factoriser gives up on.  p = x3 (x3^7 + x0 + x1 + x2 + 1)
     has four variables; x3 is split off as a monomial factor, and the rest,
     of degree 7 in x3, is past the Kronecker route's substituted-degree
     bound, so it is kept whole and the result is uncertified (run last: the
     certified flag never goes back to true).  The factor kept whole is not
     divisible by x3, so its trailing coefficient in x3 is nonzero and the
     Lazard cell does not refuse with Zero_requirement "tc" (it did when x3
     was kept inside the unsplit factor); both projections meet the
     projection contract at the same model. *)
  (let rest = (x 3 *: x 3 *: x 3 *: x 3 *: x 3 *: x 3 *: x 3)
              +: x 0 +: x 1 +: x 2 +: c 1 in
   let p = x 3 *: rest in
   let phi = Formula.atom p Formula.Gt in
   let m = [| q 0 1; q 0 1; q 0 1; q 1 1 |] in
   let nkeep = 3 in
   let r = Mfactor.factors p in
   check "Z factor kept whole" (not r.certified) (lazy (Poly.to_string p));
   check "Z monomial split off"
     (List.length r.factors = 2
     && List.exists (Poly.equal (x 3)) r.factors
     && List.exists (Poly.equal (Poly.normalize rest)) r.factors)
     (lazy (String.concat "; " (List.map Poly.to_string r.factors)));
   (match LazardCell.mbp ~nkeep phi m with
    | psi ->
        check "Z lazard model" (Formula.eval_at (Array.sub m 0 nkeep) psi)
          (lazy (fs psi));
        check "Z lazard implies"
          (implies_projection ~nvars:4 ~nkeep phi psi)
          (lazy (fs psi));
        Printf.printf "Z (uncertified factor, Lazard projection): %s\n" (fs psi)
    | exception LazardCell.Zero_requirement what ->
        check "Z lazard does not refuse" false (lazy what));
   check "Z uncertified flag" (not !(LazardCell.certified ()))
     (lazy "certified flag still true");
   let psi = SingleCell.mbp ~nkeep phi m in
   check "Z fallback model" (Formula.eval_at (Array.sub m 0 nkeep) psi)
     (lazy (fs psi));
   check "Z fallback implies"
     (implies_projection ~nvars:4 ~nkeep phi psi)
     (lazy (fs psi));
   Printf.printf "Z (uncertified factor, fallback projection): %s\n" (fs psi));
  Printf.printf "DONE %d failures of %d checks\n" !failures !checks;
  exit (if !failures = 0 then 0 else 1)
