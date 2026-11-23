(* End-to-end checks of MuCyc's CAD elimination engine for stochastic SMT
   (MuCyc.SsmtCad) on formulas whose exact value is known:
     - Lin, Su, Jiang and Unno (SAT 2026), Example 8 (value 2/3, through the
       intermediate expressions of their Examples 9-11);
     - their Example 7: a universal domain depending on a random variable
       (value 1) against a constant one (value 0);
     - a single draw against a constant event (3/5), a sum of two draws
       (Pr(x + y <= 1) = 1/2), an existential choice before a draw
       (sup_y Pr(z >= y) over y in [1/2, 1] = 1/2), a parametric support
       (x ~ U(0,1), y ~ U(0, 1 + x), Pr(y <= 1) = 2 ln 2 - 1 is not
       semialgebraic: the engine must decline, not answer), an irrational
       value (sqrt 2 / 2, printed as a root of its minimal polynomial), the
       strict threshold comparison on the boundary, and the value mode's
       exact printing of every rational value above;
     - and, for the stochastic Horn search that shares this CAD library,
       the reading of a bound linear in its value variable under each way
       of covering the domain (a decomposition adapted to every polynomial,
       one adapted to the polynomials asked, single cells and sign
       conditions around sample points) against the full decomposition's
       reading, on five small formulas, upper and lower; and the readings
       over the plane done in other coordinates (four invertible linear
       maps, the pieces mapped back) against the same, with a check that a
       map whose inverse is wrong is caught.
   Prints one line per case and "DONE <failures> failures of <checks>
   checks"; exit status 1 on a failure.  Build and run with
     dune build test/ssmt_cad.exe && ./_build/default/test/ssmt_cad.exe *)

module S = MuCyc.SsmtCad
module P = Cad.Poly
module F = Cad.Formula

let failures = ref 0
let checks = ref 0

let check name ok detail =
  incr checks;
  if ok then Printf.printf "ok   %s\n%!" name
  else (
    incr failures;
    Printf.printf "FAIL %s: %s\n%!" name detail)

let x i = P.var i
let c q = P.const (Q.of_string q)
let ( -: ) = P.sub
let ( +: ) = P.add
let ge a b = F.atom (a -: b) F.Ge
let le a b = F.atom (a -: b) F.Le

(* [expect name p v]: the engine's value of [p] is exactly [v]. *)
let expect name (p : S.problem) v =
  let n = Array.length p.quants in
  match S.value p with
  | t ->
      let s = S.compare_value n t (Q.of_string v) in
      check name (s = 0)
        (Printf.sprintf "value %s, sign of value - %s is %d"
           (Cad.RootTerm.to_string t) v s);
      (* the value mode prints the same rational *)
      let printed = S.exact_string n t in
      check (name ^ ", printed")
        (Q.equal (Q.of_string printed) (Q.of_string v))
        ("printed " ^ printed)
  | exception S.Declined r -> check name false ("declined: " ^ r)

let expect_declined name (p : S.problem) =
  match S.value p with
  | t -> check name false ("answered " ^ Cad.RootTerm.to_string t)
  | exception S.Declined _ -> check name true ""

let () =
  (* Example 8: exists x in [0, oo). forall y in [0, 10]. z ~ U(0, 20).
     ite(y >= x, x + y >= z, x <= z); value 2/3 *)
  let ex8 =
    {
      S.quants = [| S.Exists; S.Forall; S.Random (c "0", c "20") |];
      matrix =
        F.and_
          [
            ge (x 0) (c "0");
            F.imply
              (F.and_ [ ge (x 1) (c "0"); le (x 1) (c "10") ])
              (F.or_
                 [
                   F.and_ [ ge (x 1) (x 0); ge (x 0 +: x 1) (x 2) ];
                   F.and_ [ F.not_ (ge (x 1) (x 0)); le (x 0) (x 2) ];
                 ]);
          ];
    }
  in
  expect "LSJU26 Example 8 = 2/3" ex8 "2/3";
  (* Example 7 *)
  let ex7a =
    {
      S.quants = [| S.Random (c "0", c "1"); S.Forall |];
      matrix =
        F.imply (F.and_ [ ge (x 1) (c "0"); le (x 1) (x 0) ]) (ge (x 0) (x 1));
    }
  in
  expect "LSJU26 Example 7, dependent domain = 1" ex7a "1";
  let ex7b =
    {
      S.quants = [| S.Random (c "0", c "1"); S.Forall |];
      matrix =
        F.imply (F.and_ [ ge (x 1) (c "0"); le (x 1) (c "1") ]) (ge (x 0) (x 1));
    }
  in
  expect "LSJU26 Example 7, constant domain = 0" ex7b "0";
  expect "constant event 3/5"
    { S.quants = [| S.Random (c "0", c "5") |]; matrix = le (x 0) (c "3") }
    "3/5";
  expect "sum of two draws"
    {
      S.quants = [| S.Random (c "0", c "1"); S.Random (c "0", c "1") |];
      matrix = le (x 0 +: x 1) (c "1");
    }
    "1/2";
  expect "exists before a draw"
    {
      S.quants = [| S.Exists; S.Random (c "0", c "1") |];
      matrix = F.and_ [ ge (x 0) (c "1/2"); le (x 0) (c "1"); ge (x 1) (x 0) ];
    }
    "1/2";
  expect_declined "parametric support with a logarithmic value is declined"
    {
      S.quants = [| S.Random (c "0", c "1"); S.Random (c "0", c "1" +: x 0) |];
      matrix = le (x 1) (c "1");
    };
  (* an irrational value: x is forced to 1/sqrt 2, and Pr(z <= x) = sqrt 2 / 2;
     the value mode prints it as a root of its minimal polynomial *)
  let irr =
    {
      S.quants = [| S.Exists; S.Random (c "0", c "1") |];
      matrix =
        F.and_
          [
            F.atom (P.mul (x 0) (x 0) -: c "1/2") F.Eq;
            ge (x 0) (c "0");
            le (x 1) (x 0);
          ];
    }
  in
  (match S.value irr with
  | t ->
      let printed = S.exact_string 2 t in
      let above = S.compare_value 2 t (Q.of_string "7071/10000") > 0
      and below = S.compare_value 2 t (Q.of_string "7072/10000") < 0 in
      let starts_root =
        String.length printed > 5 && String.sub printed 0 5 = "root("
      in
      check "sqrt 2 / 2 is printed as a root"
        (above && below && starts_root)
        ("printed " ^ printed)
  | exception S.Declined r -> check "sqrt 2 / 2 is printed as a root" false r);
  (* the threshold is strict: value 3/5 against 3/5 is not exceeded *)
  let p =
    { S.quants = [| S.Random (c "0", c "5") |]; matrix = le (x 0) (c "3") }
  in
  let t = S.value p in
  check "strict threshold at the value"
    (S.compare_value 1 t (Q.of_string "3/5") = 0)
    "";
  check "below the value" (S.compare_value 1 t (Q.of_string "59/100") > 0) "";
  check "above the value" (S.compare_value 1 t (Q.of_string "61/100") < 0) "";
  (* The reading of a bound by its value variable's linearity
     (MuCyc.StochasticHornSearch.read_tau_linear), under each covering of
     the domain -- a decomposition adapted to every polynomial, one adapted to
     the polynomials asked, single cells around samples, sign conditions at
     samples -- is the full decomposition's function: the graphs are
     compared both ways by Cad.NraSat. *)
  let module H = MuCyc.StochasticHornSearch in
  let unsat nvars f =
    match Cad.NraSat.sat ~nvars f with
    | Cad.NraSat.Unsat -> true
    | _ -> false
    | exception Cad.NraSat.Unknown _ -> false
  in
  let lt a b = F.atom (a -: b) F.Lt and gt a b = F.atom (a -: b) F.Gt in
  let ( *: ) = P.mul in
  let readings =
    [
      (* two roots whose order changes with the domain point *)
      ("min of two roots", 2, F.and_ [ le (x 2) (x 0); le (x 2) (c "1" -: x 1) ]);
      (* a tau-free atom false on part of the domain: the atom after it is
         asked only where it holds *)
      ( "guarded root",
        2,
        F.and_ [ gt (x 0) (c "1/2"); le ((x 2 *: x 1) -: x 0) (c "0") ] );
      ( "coefficient of tau changing sign, constant threshold",
        2,
        F.or_
          [
            F.and_ [ ge ((x 2 *: x 0) -: x 1) (c "0"); ge (x 2) (c "3/10") ];
            lt (x 0 *: x 0) (x 1);
          ] );
      ("one variable, a quadratic bound", 1, ge (x 1) (x 0 *: x 0));
      ( "one variable, a disjunction of bounds",
        1,
        F.or_
          [ le (x 1) (x 0); F.and_ [ ge (x 1) (c "1/2"); lt (x 0) (c "0") ] ] );
    ]
  in
  List.iter
    (fun (name, nd, phi) ->
      List.iter
        (fun upper ->
          let full = H.read_by_decomposition ~upper ~nd ~nv:(nd + 1) phi in
          let gf = H.graph ~tau:nd full in
          List.iter
            (fun (covering, cname) ->
              let saved = !(H.domain_covering ()) in
              H.domain_covering () := covering;
              (* the smaller decomposition at every size *)
              H.relevant_above () := 0;
              let lin =
                H.read_tau_linear ~upper ~nd
                  (F.and_ [ phi; le (c "0") (x nd); le (x nd) (c "1") ])
              in
              H.domain_covering () := saved;
              H.relevant_above () := 32;
              let label =
                Printf.sprintf "reading %s (%s), %s" name
                  (if upper then "upper" else "lower")
                  cname
              in
              match lin with
              | None -> check label false "declined"
              | Some lin ->
                  let gl = H.graph ~tau:nd lin in
                  check label
                    (unsat (nd + 1) (F.and_ [ gl; F.not_ gf ])
                    && unsat (nd + 1) (F.and_ [ gf; F.not_ gl ]))
                    "not the full decomposition's function")
            [
              (`Decomposition, "decomposition");
              (`Relevant, "polynomials asked");
              (`Cells, "single cells");
              (`Signs, "sign conditions");
            ])
        [ true; false ])
    readings;
  (* The same readings over the plane done in other coordinates
     (MuCyc.StochasticHornSearch.reading_coords_force): the formula is read
     in z = A x and its pieces mapped back, which must give the full
     decomposition's function for every invertible A.  A map whose [down] is
     not the inverse of its [up] must be caught (the test's own
     sensitivity). *)
  let linear a b c' d =
    (* z0 = a x0 + b x1, z1 = c' x0 + d x1 *)
    let q s = P.const (Q.of_string s) in
    let det =
      Q.sub
        (Q.mul (Q.of_string a) (Q.of_string d))
        (Q.mul (Q.of_string b) (Q.of_string c'))
    in
    let qd s = P.const (Q.div (Q.of_string s) det) in
    let ( +: ) = P.add in
    {
      Cad.Decomp.up =
        [| (q a *: x 0) +: (q b *: x 1); (q c' *: x 0) +: (q d *: x 1) |];
      down =
        [|
          (qd d *: x 0) +: (P.neg (qd b) *: x 1);
          (P.neg (qd c') *: x 0) +: (qd a *: x 1);
        |];
    }
  in
  let maps =
    [
      ("swap", linear "0" "1" "1" "0");
      ("shear (x0, x1 - x0/4)", linear "1" "0" "-1/4" "1");
      ("shear (x1 - x0/4, x0)", linear "-1/4" "1" "1" "0");
      ("(2 x0 + x1, x0 - x1)", linear "2" "1" "1" "-1");
    ]
  in
  let read_in k ~upper phi =
    H.reading_coords_force () := Some k;
    let r =
      H.read_tau_linear ~upper ~nd:2
        (F.and_ [ phi; le (c "0") (x 2); le (x 2) (c "1") ])
    in
    H.reading_coords_force () := None;
    r
  in
  let same full lin =
    let gf = H.graph ~tau:2 full and gl = H.graph ~tau:2 lin in
    unsat 3 (F.and_ [ gl; F.not_ gf ]) && unsat 3 (F.and_ [ gf; F.not_ gl ])
  in
  List.iter
    (fun (name, nd, phi) ->
      if nd = 2 then
        List.iter
          (fun upper ->
            let full = H.read_by_decomposition ~upper ~nd ~nv:(nd + 1) phi in
            List.iter
              (fun (mname, k) ->
                let label =
                  Printf.sprintf "reading %s (%s) in coordinates %s" name
                    (if upper then "upper" else "lower")
                    mname
                in
                match read_in k ~upper phi with
                | None -> check label false "declined"
                | Some lin ->
                    check label (same full lin)
                      "not the full decomposition's function")
              maps)
          [ true; false ])
    readings;
  (* the sensitivity check, on a reading whose function the broken map
     moves: up(x) = (x0, x1 - x0/4) with down the identity reads phi at
     (x0, x1 - x0/4) instead of at x *)
  (let phi = F.and_ [ le (x 2) (x 0); le (x 2) (c "1" -: x 1) ] in
   let full = H.read_by_decomposition ~upper:true ~nd:2 ~nv:3 phi in
   let broken =
     { (snd (List.nth maps 1)) with Cad.Decomp.down = [| x 0; x 1 |] }
   in
   match read_in broken ~upper:true phi with
   | None ->
       check "a non-inverse change of coordinates is caught" false "declined"
   | Some lin ->
       check "a non-inverse change of coordinates is caught"
         (not (same full lin))
         "the broken map read the same function");
  Printf.printf "DONE %d failures of %d checks\n" !failures !checks;
  exit (if !failures = 0 then 0 else 1)
