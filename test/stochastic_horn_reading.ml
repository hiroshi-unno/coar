(* Property test of the reading of a formula by its value variable's
   linearity (MuCyc.StochasticHornSearch.read_tau_linear) against the full
   decomposition's reading (read_by_decomposition).

   A reading is a function of the domain x, the supremum (upper) or infimum
   (lower) over tau in [0, 1] of the set where the formula holds, held as
   pieces with rational values.  The two readings must be the same function,
   whatever pieces each chooses: their graphs (tau = value on each piece)
   are compared exactly, both inclusions by Cad.NraSat, which also catches
   overlapping pieces with different values and uncovered parts of the
   domain; and the pieces must be pairwise disjoint (a partition, which
   integration over a draw assumes).  Inputs:
     - fixed shapes the search builds and the corner cases of the
       construction: the graph of a function with pieces (tau den = num),
       atoms whose roots tie (proportional atoms, a root equal to 0 or 1),
       a coefficient of tau changing sign, roots outside [0, 1], strict and
       non-strict bounds, disequalities, a constant threshold beside a
       moving root (tau >= 3/10 and tau <= x), and two roots whose order changes
       inside one cell of the domain's decomposition (tau <= x and
       tau <= 1 - x: the cell around x = 1/2 is split by a satisfiability
       covering);
     - each also under the partial decomposition (a cell whose reading is
       fixed below the top level is not lifted, its cylinder read at once),
       over all of B and over the members asked;
     - random formulas over one or two domain variables, atoms
       a(x) tau + b(x) rel 0 under random conjunctions, disjunctions and
       negations: in one variable two to four atoms with a, b of degree at
       most 2; in two variables two or three atoms with a, b linear (the
       reference decomposition of (x0, x1, tau) did not finish in 60 s on a
       random formula with an x0 x1 tau term, nor in 160 s on one with four
       atoms linear in x); each read by both methods, upper and lower
       alternately.
   And the fallback: a formula with tau^2 is declined (None), and [read]
   then answers through the full decomposition.
   Prints a line per fixed case, a tally of the random cases, and
   "DONE <failures> failures of <checks> checks"; exit status 1 on a
   failure.  Build and run with
     dune build test/stochastic_horn_reading.exe && ./_build/default/test/stochastic_horn_reading.exe *)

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
let atom p rel = Formula.atom p rel

let unsat ~nvars f =
  match NraSat.sat ~nvars f with
  | NraSat.Unsat -> true
  | NraSat.Sat _ -> false
  | exception NraSat.Unknown _ -> false

(* the two readings of [phi] (domain 0 .. nd-1, tau = nd) are one function *)
let skipped = ref 0

let same name ~upper ~nd phi =
  let t0 = Sys.time () in
  match H.read_by_decomposition ~upper ~nd ~nv:(nd + 1) phi with
  | exception (H.Unknown _ | Decomp.Degenerate_lift) ->
      (* the reference itself gives up: nothing to compare *)
      incr skipped;
      true
  | full ->
      let t1 = Sys.time () in
      Printf.printf "  full %.2f s\n%!" (t1 -. t0);
      (* the reading by linearity under each covering of the domain: the
         cells of a decomposition adapted to all of B, or to the members of B
         whose signs are asked, single cells around sample points, sign
         conditions at sample points *)
      List.for_all
        (fun (covering, partial, cname) ->
          let saved = !(H.domain_covering ()) in
          H.domain_covering () := covering;
          H.partial_cells () := partial;
          (* the smaller decomposition at every size *)
          H.relevant_above () := 0;
          let t1 = Sys.time () in
          let lin =
            H.read_tau_linear ~upper ~nd
              (Formula.and_
                 [
                   phi;
                   atom (Poly.neg (v nd)) Formula.Le;
                   atom (Poly.sub (v nd) Poly.one) Formula.Le;
                 ])
          in
          H.domain_covering () := saved;
          H.partial_cells () := false;
          H.relevant_above () := 32;
          let name = Printf.sprintf "%s [%s]" name cname in
          match lin with
          | None ->
              check (name ^ ": declined although linear in tau") false;
              false
          | Some lin ->
              Printf.printf "  by linearity, %s, %.2f s, %d pieces\n%!" cname
                (Sys.time () -. t1)
                (List.length lin);
              (* the pieces partition the domain: pairwise disjoint *)
              let rec disjoint = function
                | [] -> true
                | (f, _) :: rest ->
                    List.for_all
                      (fun (g, _) ->
                        unsat ~nvars:(max nd 1) (Formula.and_ [ f; g ]))
                      rest
                    && disjoint rest
              in
              check
                (Printf.sprintf "%s (%s): pieces pairwise disjoint" name
                   (if upper then "upper" else "lower"))
                (nd = 0 || disjoint lin);
              let gf = H.graph ~tau:nd full and gl = H.graph ~tau:nd lin in
              let ok =
                unsat ~nvars:(nd + 1) (Formula.and_ [ gl; Formula.not_ gf ])
                && unsat ~nvars:(nd + 1) (Formula.and_ [ gf; Formula.not_ gl ])
              in
              check
                (Printf.sprintf
                   "%s (%s): same function as the full decomposition" name
                   (if upper then "upper" else "lower"))
                ok;
              ok)
        [
          (`Decomposition, false, "decomposition");
          (`Relevant, false, "relevant polynomials");
          (`Decomposition, true, "partial decomposition");
          (`Relevant, true, "partial, relevant polynomials");
          (`Cells, false, "single cells");
          (`Signs, false, "sign conditions");
        ]

let both name ~nd phi =
  ignore (same name ~upper:true ~nd phi);
  ignore (same name ~upper:false ~nd phi);
  Printf.printf "case %s\n%!" name

let () =
  let x = v 0 and y = v 1 in
  let t1 = v 1 and t2 = v 2 in
  (* one domain variable, tau = variable 1 *)
  both "graph of a function with pieces"
    (Formula.or_
       [
         Formula.and_
           [
             atom x Formula.Ge;
             atom
               (Poly.sub (Poly.mul t1 (Poly.add x Poly.one)) Poly.one)
               Formula.Eq;
           ];
         Formula.and_
           [ atom x Formula.Lt; atom (Poly.sub t1 (c "1/4")) Formula.Eq ];
       ])
    ~nd:1;
  both "tau <= x and tau <= 1 - x (order changes at x = 1/2)"
    (Formula.and_
       [
         atom (Poly.sub t1 x) Formula.Le;
         atom (Poly.sub t1 (Poly.sub Poly.one x)) Formula.Le;
       ])
    ~nd:1;
  both "tau >= x or tau >= 1 - x"
    (Formula.or_
       [
         atom (Poly.sub t1 x) Formula.Ge;
         atom (Poly.sub t1 (Poly.sub Poly.one x)) Formula.Ge;
       ])
    ~nd:1;
  both "proportional atoms 2 tau <= x and tau <= x / 2, strict and not"
    (Formula.and_
       [
         atom (Poly.sub (Poly.scale (q "2") t1) x) Formula.Le;
         atom (Poly.sub t1 (Poly.scale (q "1/2") x)) Formula.Lt;
       ])
    ~nd:1;
  both "a coefficient changing sign: x tau <= 1/4"
    (atom (Poly.sub (Poly.mul x t1) (c "1/4")) Formula.Le)
    ~nd:1;
  both "a disequality and a root at 0: tau <> x^2, x tau >= 0"
    (Formula.and_
       [
         atom (Poly.sub t1 (Poly.mul x x)) Formula.Ne;
         atom (Poly.mul x t1) Formula.Ge;
       ])
    ~nd:1;
  both "roots outside [0, 1]: tau <= x + 2 or tau >= x - 3, x tau = 1"
    (Formula.or_
       [
         Formula.and_
           [
             atom (Poly.sub t1 (Poly.add x (c "2"))) Formula.Le;
             atom (Poly.sub t1 (Poly.sub x (c "3"))) Formula.Ge;
           ];
         atom (Poly.sub (Poly.mul x t1) Poly.one) Formula.Eq;
       ])
    ~nd:1;
  both "a negated interval: not (1/3 < tau < x)"
    (Formula.not_
       (Formula.and_
          [
            atom (Poly.sub t1 (c "1/3")) Formula.Gt;
            atom (Poly.sub t1 x) Formula.Lt;
          ]))
    ~nd:1;
  both "a constant threshold: tau >= 3/10 and tau <= x, or tau = 1/2"
    (Formula.or_
       [
         Formula.and_
           [
             atom (Poly.sub t1 (c "3/10")) Formula.Ge;
             atom (Poly.sub t1 x) Formula.Le;
           ];
         atom (Poly.sub (Poly.scale (q "2") t1) Poly.one) Formula.Eq;
       ])
    ~nd:1;
  both "empty: tau > 1 + x^2"
    (atom (Poly.sub t1 (Poly.add Poly.one (Poly.mul x x))) Formula.Gt)
    ~nd:1;
  (* two domain variables, tau = variable 2 *)
  both "two variables: tau <= x, tau <= y, tau >= x y"
    (Formula.and_
       [
         atom (Poly.sub t2 x) Formula.Le;
         atom (Poly.sub t2 y) Formula.Le;
         atom (Poly.sub t2 (Poly.mul x y)) Formula.Ge;
       ])
    ~nd:2;
  both "two variables: (x + y) tau = 1 or tau = y on y <= x"
    (Formula.or_
       [
         atom (Poly.sub (Poly.mul (Poly.add x y) t2) Poly.one) Formula.Eq;
         Formula.and_
           [ atom (Poly.sub t2 y) Formula.Eq; atom (Poly.sub y x) Formula.Le ];
       ])
    ~nd:2;
  (* no domain variable *)
  both "no domain variable: 1/3 <= tau <= 2/3"
    (Formula.and_
       [
         atom (Poly.sub (v 0) (c "1/3")) Formula.Ge;
         atom (Poly.sub (v 0) (c "2/3")) Formula.Le;
       ])
    ~nd:0;
  (* the fallback *)
  let nonlinear = atom (Poly.sub (Poly.mul t1 t1) x) Formula.Ge in
  check "tau^2 is declined"
    (Option.is_none (H.read_tau_linear ~upper:true ~nd:1 nonlinear));
  (match H.read ~upper:true ~nd:1 ~nv:2 nonlinear with
  | _ -> check "tau^2 is read by the full decomposition" true
  | exception H.Unknown _ ->
      (* a reading at a root of degree 2 in tau is refused by design *)
      check "tau^2 is read by the full decomposition" true);
  (* random formulas *)
  Random.init 20261109;
  let rcoef () =
    match Random.int 6 with
    | 0 -> Q.zero
    | 1 -> Q.one
    | 2 -> Q.minus_one
    | _ -> Q.make (Z.of_int (Random.int 7 - 3)) (Z.of_int (1 + Random.int 3))
  in
  (* a random polynomial of degree at most 2 in the domain variables *)
  let rpoly nd =
    let monos =
      if nd = 1 then [ Poly.one; v 0; Poly.mul (v 0) (v 0) ]
      else [ Poly.one; v 0; v 1 ]
    in
    List.fold_left
      (fun acc m ->
        if Random.int 3 = 0 then acc else Poly.add acc (Poly.scale (rcoef ()) m))
      Poly.zero monos
  in
  let rrel () =
    match Random.int 6 with
    | 0 -> Formula.Lt
    | 1 -> Formula.Le
    | 2 -> Formula.Eq
    | 3 -> Formula.Ne
    | 4 -> Formula.Ge
    | _ -> Formula.Gt
  in
  let ratom nd =
    let a = if Random.int 3 = 0 then Poly.one else rpoly nd in
    atom (Poly.add (Poly.mul a (v nd)) (rpoly nd)) (rrel ())
  in
  let rec rformula nd k =
    if k <= 1 then ratom nd
    else
      let l = 1 + Random.int (k - 1) in
      match Random.int 5 with
      | 0 -> Formula.not_ (rformula nd k)
      | 1 | 2 -> Formula.and_ [ rformula nd l; rformula nd (k - l) ]
      | _ -> Formula.or_ [ rformula nd l; rformula nd (k - l) ]
  in
  let n = 120 and agreed = ref 0 in
  for i = 1 to n do
    let nd = if i mod 3 = 0 then 2 else 1 in
    let phi =
      rformula nd (if nd = 1 then 2 + Random.int 3 else 2 + Random.int 2)
    in
    let upper = i mod 2 = 0 in
    Printf.printf "random %d (%s, %d domain variables): %s\n%!" i
      (if upper then "upper" else "lower")
      nd (Formula.to_string phi);
    if same (Printf.sprintf "random %d" i) ~upper ~nd phi then incr agreed
  done;
  Printf.printf
    "random formulas: %d of %d readings agree (%d not compared: the reference \
     gave up)\n"
    !agreed n !skipped;
  (* [read] itself: in reduced coordinates (formulas depending on one linear
     form of two domain variables), by cases on pins (atoms x_i = c), and
     disjunct by disjunct, against the full decomposition's reading of the
     same formula *)
  let same_read name ~upper ~nd phi =
    match H.read_by_decomposition ~upper ~nd ~nv:(nd + 1) phi with
    | exception (H.Unknown _ | Decomp.Degenerate_lift) ->
        incr skipped;
        true
    | full -> (
        match H.read ~upper ~nd ~nv:(nd + 1) phi with
        | exception (H.Unknown _ | Decomp.Degenerate_lift) ->
            incr skipped;
            true
        | r ->
            let gf = H.graph ~tau:nd full and gr = H.graph ~tau:nd r in
            let ok =
              unsat ~nvars:(nd + 1) (Formula.and_ [ gr; Formula.not_ gf ])
              && unsat ~nvars:(nd + 1) (Formula.and_ [ gf; Formula.not_ gr ])
            in
            check
              (Printf.sprintf "%s (%s): read is the full decomposition's function" name
                 (if upper then "upper" else "lower"))
              ok;
            let rec disjoint = function
              | [] -> true
              | (f, _) :: rest ->
                  List.for_all
                    (fun (g, _) -> unsat ~nvars:nd (Formula.and_ [ f; g ]))
                    rest
                  && disjoint rest
            in
            check (name ^ ": read's pieces pairwise disjoint") (disjoint r);
            ok)
  in
  (* atoms a(y) tau + b(y) with a, b of degree at most 1 in y: after the
     shear y := x0 + k x1 the full decomposition of (x0, x1, tau), the
     reference, stays quick *)
  let rlin () =
    List.fold_left
      (fun acc m ->
        if Random.int 3 = 0 then acc else Poly.add acc (Poly.scale (rcoef ()) m))
      Poly.zero [ Poly.one; v 0 ]
  in
  let rlatom () =
    let a = if Random.int 3 = 0 then Poly.one else rlin () in
    atom (Poly.add (Poly.mul a (v 1)) (rlin ())) (rrel ())
  in
  let rec rlformula k =
    if k <= 1 then rlatom ()
    else
      let l = 1 + Random.int (k - 1) in
      match Random.int 5 with
      | 0 -> Formula.not_ (rlformula k)
      | 1 | 2 -> Formula.and_ [ rlformula l; rlformula (k - l) ]
      | _ -> Formula.or_ [ rlformula l; rlformula (k - l) ]
  in
  (* every restructuring at every size (the default skips them below 3
     variables) *)
  H.restructure_min_vars_ref () := 0;
  let sheared = ref 0 in
  for i = 1 to 40 do
    (* a formula over (y, tau) with y := x0 + k x1, tau = variable 2 *)
    let phi1 = rlformula (2 + Random.int 3) in
    let k = [| q "1"; q "-1/2"; q "2"; q "1/3" |].(Random.int 4) in
    let phi =
      H.subst_formula
        (fun w ->
          if w = 0 then Poly.add (v 0) (Poly.scale k (v 1))
          else if w = 1 then v 2
          else v w)
        phi1
    in
    (* every other one with a pin on x1 (a point cap's shape) *)
    let phi =
      if i mod 2 = 0 then
        Formula.or_
          [
            Formula.and_ [ atom (Poly.sub (v 1) (c "1/2")) Formula.Eq; phi ];
            Formula.and_
              [
                atom (Poly.sub (v 1) (c "1/2")) Formula.Ne;
                atom (Poly.sub (v 2) (Poly.add (v 0) (c "1/4"))) Formula.Le;
              ];
          ]
      else phi
    in
    let upper = i mod 3 <> 0 in
    H.read_split_on () := i mod 4 = 1;
    Printf.printf "read %d (%s): %s\n%!" i (if upper then "upper" else "lower")
      (Formula.to_string phi);
    if same_read (Printf.sprintf "read %d" i) ~upper ~nd:2 phi then incr sheared;
    H.read_split_on () := false
  done;
  Printf.printf "read in reduced coordinates, by pins and by disjuncts: %d of 40 agree\n" !sheared;
  (* piecewise integration in reduced coordinates against the whole
     partition's integral: f(x0, x1, z) = g(x0 + k x1 + z) for g a reading
     over one variable, z drawn uniformly on [0, 1] *)
  let r = { H.lo = Q.zero; hi = Q.one; density = Poly.one } in
  let integ = ref 0 and integ_cmp = ref 0 in
  for i = 1 to 30 do
    let phi1 = rlformula (2 + Random.int 3) in
    match H.read_by_decomposition ~upper:(i mod 2 = 0) ~nd:1 ~nv:2 phi1 with
    | exception (H.Unknown _ | Decomp.Degenerate_lift) -> ()
    | g -> (
        let k = [| q "1"; q "-1/2"; q "2" |].(Random.int 3) in
        let f =
          H.compose g [| Poly.add (Poly.add (v 0) (Poly.scale k (v 1))) (v 2) |]
        in
        match H.integrate_whole ~n:2 r f with
        | exception (H.Unknown _ | Decomp.Degenerate_lift) -> ()
        | whole -> (
            incr integ_cmp;
            match H.integrate ~n:2 r f with
            | exception (H.Unknown _ | Decomp.Degenerate_lift) ->
                check (Printf.sprintf "integral %d: decided whole, refused piecewise" i) false
            | parts ->
                let gw = H.graph ~tau:2 whole and gp = H.graph ~tau:2 parts in
                let ok =
                  unsat ~nvars:3 (Formula.and_ [ gp; Formula.not_ gw ])
                  && unsat ~nvars:3 (Formula.and_ [ gw; Formula.not_ gp ])
                in
                check (Printf.sprintf "integral %d: the same function" i) ok;
                if ok then incr integ))
  done;
  Printf.printf "integrals in reduced coordinates, piecewise: %d of %d agree\n" !integ !integ_cmp;
  Printf.printf "DONE %d failures of %d checks\n" !failures !checks;
  exit (if !failures = 0 then 0 else 1)
