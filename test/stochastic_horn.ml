(* Tests of the exact NRA satisfiability layer (Cad.NraSat) and of property-
   directed reachability for stochastic Horn clauses without randomized
   quantifiers (MuCyc.StochasticHornSearch), on systems whose answers are
   known by hand:
     - NraSat: an algebraic model (x^2 = 2) read back exactly and re-checked;
       an unsatisfiable formula; [pin] pins exactly one point;
     - P(x) = ite(x >= 1, top, exists w. ite(0 <= w <= 1/4, P(x + w), bot)):
       from 0 the adversary reaches x >= 1 in four steps, value 1, so
       P(0) <= 1/2 is refuted;
     - Q(x) = ite(x >= 1, bot, Q(x + 1)): never fails, value 0, so
       Q(0) <= 0 is proved (the frames become equal);
     - a conjunction of two indicator children (the paper's example needs
       values strictly between 0 and 1, i.e. a randomized quantifier):
       [x >= 1/2] /\ [x < 1/2] is 0, so R(1/4) <= 3/10 is proved;
       [x >= 1/2] /\ [x >= 1/2] is 1 at 3/4, so R(3/4) <= 3/10 is refuted;
     - randomized quantifiers, each true bound proved and a false one
       refuted: a fair coin (value 1/2, proved at exactly 1/2), the
       paper's budget example (9/20; 11/20 with the second branch at 3/10),
       its continuous-shift example (2/5 from x = 1/4), a polynomial
       density 2z (3/4).
     - the weakest interpolant computed three ways (covering the
       existential over the cap's value variable, reading the cap's lower
       boundary, linear elimination of that variable) is one set, checked
       against the covering in both directions on caps of the shapes the
       search builds;
     - a call to a zero-valued predicate beside an equality recursion is
       proved with fresh constant-bounded calls tightened, and not within
       depth 4 without;
     - pieces of a reading rewritten as unions of cubes denote the same
       function (and the same integral over a draw) as the unions of cells
       they replace, and are not larger.
     - the exact query shortcuts (pins, one variable by roots, linear
       elimination; downward-closed bound formulas; a many-piece violation
       check asked piece by piece) agree with Z3 on random formulas.
     - a partition merged by value with each class written compactly (as the
       union of its members or the complement of the others) keeps every
       class's set;
     - "the graph of f lies below the cap" answered by the readings (f <= c
       piece by piece) is never contradicted by the query over (x, tau, tau');
     - the certificate report of a valid answer: none unless asked for and
       none on an invalid answer; one piece for a predicate of no
       arguments; on a one-argument system, an upper bound by frame closure
       and a lower bound by a witness, whose summary lines count the lines
       printed above them.

     - a closed rectangle minus an open box (the one-box closure of learnt
       zero lemmas) is the union of its pieces, whose interiors are
       disjoint (both up to edges).
     - with the end tangents, a walk whose excess vanishes inside a piece is
       proved by one affine piece, and never below its value.
     - every region the closure of learnt zero lemmas answers is closed
       under one step, by sampling (and the sampler rejects an open one).
     - the set where a body's one-step value exceeds a partition, built
       without forming the minimum's partition, is the one the value's
       partition gives, point by point and in its emptiness.
     - template lemmas (MuCyc.StochasticHornTemplate) prove chains of 10,
       500 and 10^6 states without unfolding them, and never a false bound.
   The solving checks run under both single-cell constructions (the
   levelwise Lazard cell and the full-decomposition cell), which must give
   the same answers; each run's time is printed.
   Prints a tally and "DONE <failures> failures of <checks> checks"; exit
   status 1 on a failure.  Build and run with
     dune build test/stochastic_horn.exe && ./_build/default/test/stochastic_horn.exe *)

open Cad
module H = MuCyc.StochasticHornSearch

let failures = ref 0
let checks = ref 0

let check name ok =
  incr checks;
  if not ok then (
    incr failures;
    Printf.printf "FAIL %s\n%!" name)
  else Printf.printf "ok   %s\n%!" name

let q = Q.of_string
let v = Poly.var
let c x = Poly.const (q x)
let ge a b = Formula.atom (Poly.sub a b) Formula.Ge
let le a b = Formula.atom (Poly.sub a b) Formula.Le

let () =
  (* NraSat *)
  let x2 = Formula.atom (Poly.sub (Poly.mul (v 0) (v 0)) (c "2")) Formula.Eq in
  (match NraSat.sat ~nvars:1 (Formula.and_ [ x2; ge (v 0) (c "0") ]) with
  | NraSat.Sat m ->
      check "sqrt 2 read back" (not (Ran.is_rational m.(0)));
      check "sqrt 2 between 1 and 2"
        (Ran.compare m.(0) (Ran.of_q Q.one) > 0
        && Ran.compare m.(0) (Ran.of_q (q "2")) < 0);
      let pinned = Formula.and_ [ NraSat.pin 0 m.(0); ge (v 0) (c "1.5") ] in
      check "pin excludes other points"
        (match NraSat.sat ~nvars:1 pinned with
        | NraSat.Unsat -> true
        | _ -> false)
  | NraSat.Unsat -> check "sqrt 2 sat" false);
  check "x^2 = -1 unsat"
    (match
       NraSat.sat ~nvars:1
         (Formula.atom (Poly.add (Poly.mul (v 0) (v 0)) Poly.one) Formula.Eq)
     with
    | NraSat.Unsat -> true
    | _ -> false);
  let solves _tag =
    (* P(x) = ite(x >= 1, top, exists w. ite(0 <= w <= 1/4, P(x + w), bot)) *)
    let shifts =
      {
        H.names = [| "P" |];
        arity = [| 1 |];
        bodies =
          [|
            H.BIte
              ( ge (v 0) (c "1"),
                H.BTop,
                H.BExists
                  (H.BIte
                     ( Formula.and_ [ le (c "0") (v 1); le (v 1) (c "1/4") ],
                       H.BCall (0, [| Poly.add (v 0) (v 1) |]),
                       H.BBot )) );
          |];
      }
    in
    (match
       H.solve shifts ~init:0 ~s0:[| Q.zero |] ~p:(q "1/2") ~max_depth:8
     with
    | H.Refuted _ -> check "adversarial shifts: P(0) <= 1/2 refuted" true
    | H.Proved _ ->
        check "adversarial shifts: P(0) <= 1/2 refuted (got proved)" false
    | H.Gave_up r ->
        check
          ("adversarial shifts: P(0) <= 1/2 refuted (gave up: " ^ r ^ ")")
          false);
    (* Q(x) = ite(x >= 1, bot, Q(x + 1)) *)
    let safe =
      {
        H.names = [| "Q" |];
        arity = [| 1 |];
        bodies =
          [|
            H.BIte
              ( ge (v 0) (c "1"),
                H.BBot,
                H.BCall (0, [| Poly.add (v 0) Poly.one |]) );
          |];
      }
    in
    (match H.solve safe ~init:0 ~s0:[| Q.zero |] ~p:Q.zero ~max_depth:8 with
    | H.Proved _ -> check "never fails: Q(0) <= 0 proved" true
    | H.Refuted _ -> check "never fails: Q(0) <= 0 proved (got refuted)" false
    | H.Gave_up r ->
        check ("never fails: Q(0) <= 0 proved (gave up: " ^ r ^ ")") false);
    (* conjunction: min(V1, V2) over x, cap 3/10 everywhere *)
    (* conjunction: the paper's example needs values in (0, 1), which only a
       randomized quantifier makes, so the Rnd-free test uses 0/1-valued
       children: [x >= 1/2] /\ [x < 1/2] is 0 everywhere (proved below 3/10),
       [x >= 1/2] /\ [x >= 1/2] is 1 at 3/4 (refuted) *)
    let conj v1 v2 =
      { H.names = [| "R" |]; arity = [| 1 |]; bodies = [| H.BAnd (v1, v2) |] }
    in
    let half = c "1/2" in
    let ind_ge = H.BIte (ge (v 0) half, H.BTop, H.BBot)
    and ind_lt = H.BIte (ge (v 0) half, H.BBot, H.BTop) in
    (match
       H.solve (conj ind_ge ind_lt) ~init:0
         ~s0:[| q "1/4" |]
         ~p:(q "3/10") ~max_depth:4
     with
    | H.Proved _ ->
        check "conjunction of complementary indicators: R(1/4) <= 3/10 proved"
          true
    | H.Refuted _ -> check "conjunction: proved (got refuted)" false
    | H.Gave_up r -> check ("conjunction: proved (gave up: " ^ r ^ ")") false);
    (match
       H.solve (conj ind_ge ind_ge) ~init:0
         ~s0:[| q "3/4" |]
         ~p:(q "3/10") ~max_depth:4
     with
    | H.Refuted _ ->
        check "conjunction of equal indicators at 3/4: R <= 3/10 refuted" true
    | H.Proved _ -> check "conjunction refuted (got proved)" false
    | H.Gave_up r -> check ("conjunction refuted (gave up: " ^ r ^ ")") false);
    ()
  in
  List.iter
    (fun (impl, tag) ->
      H.cell_impl () := impl;
      let t0 = Unix.gettimeofday () in
      solves tag;
      Printf.printf "cell %s: %.2f s\n%!" tag (Unix.gettimeofday () -. t0))
    [ (H.Lazard, "lazard"); (H.Full_cad, "full-cad") ];
  let half = c "1/2" in
  (* randomized quantifiers *)
  let u01 = { H.lo = Q.zero; hi = Q.one; density = Poly.one } in
  let coin d k w = H.BRnd (u01, H.BIte (le (v d) (c w), H.BTop, H.BBot)) |> k in
  let expect name sys ~init ~s0 ~p ~proved =
    let t0 = Unix.gettimeofday () in
    let r = H.solve sys ~init ~s0 ~p:(q p) ~max_depth:12 in
    let dt = Unix.gettimeofday () -. t0 in
    match (r, proved) with
    | H.Proved _, true | H.Refuted _, false ->
        check (Printf.sprintf "%s (%.1f s)" name dt) true
    | H.Proved _, false -> check (name ^ " (got proved)") false
    | H.Refuted _, true -> check (name ^ " (got refuted)") false
    | H.Gave_up why, _ -> check (name ^ " (gave up: " ^ why ^ ")") false
  in
  let nullary body =
    { H.names = [| "S" |]; arity = [| 0 |]; bodies = [| body |] }
  in
  (* Rnd u ~ U(0,1). [u <= 1/2]: value 1/2 *)
  let fair = nullary (coin 0 Fun.id "1/2") in
  expect "fair coin: S <= 1/2 proved (equality)" fair ~init:0 ~s0:[||] ~p:"1/2"
    ~proved:true;
  expect "fair coin: S <= 2/5 refuted" fair ~init:0 ~s0:[||] ~p:"2/5"
    ~proved:false;
  (* the paper's budget example (its Section 2.2): a fair coin between a
     branch of value 4/5 and one of value 1/10, expectation 9/20 <= 1/2;
     with 3/10 in place of 1/10 the expectation is 11/20 > 1/2 *)
  let budget b =
    nullary
      (H.BRnd (u01, H.BIte (le (v 0) half, coin 1 Fun.id "4/5", coin 1 Fun.id b)))
  in
  expect "budget example: 4/5 and 1/10, <= 1/2 proved" (budget "1/10") ~init:0
    ~s0:[||] ~p:"1/2" ~proved:true;
  expect "budget example: 4/5 and 3/10, <= 1/2 refuted" (budget "3/10") ~init:0
    ~s0:[||] ~p:"1/2" ~proved:false;
  (* the paper's continuous-draw example: from x = 1/4 a uniform shift z in
     (0, 1) leads to y = x + z, where the value is 1 for y >= 1 and 1/5
     otherwise: 3/4 * 1/5 + 1/4 = 2/5 *)
  let shift =
    {
      H.names = [| "Q"; "R" |];
      arity = [| 1; 1 |];
      bodies =
        [|
          H.BRnd (u01, H.BCall (1, [| Poly.add (v 0) (v 1) |]));
          H.BIte (ge (v 0) (c "1"), H.BTop, coin 1 Fun.id "1/5");
        |];
    }
  in
  expect "continuous shift: Q(1/4) <= 1/2 proved" shift ~init:0
    ~s0:[| q "1/4" |]
    ~p:"1/2" ~proved:true;
  expect "continuous shift: Q(1/4) <= 3/10 refuted" shift ~init:0
    ~s0:[| q "1/4" |]
    ~p:"3/10" ~proved:false;
  (* a polynomial density 2z on [0, 1]: Pr(z >= 1/2) = 3/4 *)
  let poly_density =
    nullary
      (H.BRnd
         ( { H.lo = Q.zero; hi = Q.one; density = Poly.scale (q "2") (v 0) },
           H.BIte (ge (v 0) half, H.BTop, H.BBot) ))
  in
  expect "density 2z: S <= 4/5 proved" poly_density ~init:0 ~s0:[||] ~p:"4/5"
    ~proved:true;
  expect "density 2z: S <= 7/10 refuted" poly_density ~init:0 ~s0:[||] ~p:"7/10"
    ~proved:false;
  (* integer states: the front end relaxes them to reals; a proof carries
     over to the integers, and a refutation does when the relaxed system
     reaches only integer states from the query's point (one ground point,
     integer arguments built from integer parameters only); otherwise it is
     answered unknown *)
  let countdown bound =
    Printf.sprintf
      "P 2 <= %s\n\
       s.t.\n\
       P (x : int) : real =mu\n\
      \  if x <= 0 then 1.0\n\
      \  else (rnd u in [0.0, 1.0]. if u <= 0.5 then P (x - 1) else 0.0);\n"
      bound
  in
  let qfl_of text =
    match QFL.Util.from_string ~print:(fun _ -> ()) text with
    | Ok [ problem ] -> problem
    | Ok _ -> failwith "one problem expected"
    | Error e -> failwith (Core.Error.to_string_hum e)
  in
  check "integer countdown P(2) <= 3/10 (value 1/4): proved after relaxation"
    (match
       H.solve_qfl ~itp:H.Weakest ~max_depth:12 (qfl_of (countdown "0.3"))
     with
    | QFL.Problem.Valid -> true
    | _ -> false);
  check
    "integer countdown P(2) <= 1/5 (value 1/4): refuted, and from the integer \
     point 2 the relaxed system reaches only integer states: invalid"
    (match H.solve_qfl ~max_depth:12 (qfl_of (countdown "0.2")) with
    | QFL.Problem.Invalid -> true
    | _ -> false);
  (* a recursion F = F/4 + 1/4 + 0 (least solution 1/3) asked at exactly
     1/3: under the weakest interpolant it is proved at depth 2 once a fresh
     node's bound is lowered to its one-step bound before a budget is split;
     with every fresh node at bound 1 the budget starved the recursive branch
     (caps 3/11, 41/129, ... below 1/3), the older frames were refined to
     those caps and no two adjacent frames ever compared equal.  The mutation
     check: with [tighten:false] the same query gives up at the depth bound. *)
  let conditioned bound =
    Printf.sprintf
      "F <= %s\ns.t.\nF : real =mu rnd u in [0.0, 1.0]. if u <= 0.25 then F else if u <= 0.5 then 1.0 else 0.0;\n"
      bound
  in
  (* reachable-point evaluation (MuCyc.StochasticHornPoints): a chain of ten
     integer states, failure 1/10 per step, value 1 - (9/10)^10 = 0.65132...
     at (0, 0).  With the search limited to depth 1, which decides neither
     query, the evaluation proves the bound 0.66 and refutes 0.65; without it
     neither is answered (the mutation check of the hook).  A maximum that
     can stay in a cycle (M = max(M, 1/2), least value 1/2, greatest 1)
     keeps the iteration from above at 1; M <= 3/5 is proved by the
     optimistic candidate (the iterate from below raised by 1/16, checked to
     be a pre-fixed point), and M <= 2/5 is refuted from below.  A condition
     quadratic in the draw is declined by the points evaluation; the search
     behind it then integrates u * u <= 1/4 by splitting u^2 - 1/4 into its
     linear factors, so Q = 1/2 is refuted against 0.1 and never proved. *)
  let points =
    MuCyc.StochasticHornPoints.solve ~shape:false ~max_points:10_000
      ~max_updates:1_000_000
  in
  let chain bound =
    Printf.sprintf
      "P 0 0 <= %s\n\
       s.t.\n\
       P (c : int) (g : int) : real requires 0 <= c, c <= 10, 0 <= g, g <= 1 =mu\n\
      \  if (g = 1) then 1.0 else (if (c < 10) then (rnd u in [0.0, 1.0]. if u <= 0.1 then P c 1 else P (c + 1) g) else 0.0);\n"
      bound
  in
  let answer ?points ~max_depth text =
    H.solve_qfl ?points ~max_depth (qfl_of text)
  in
  check "points: chain P(0, 0) <= 0.66 (value 0.6513) proved by the upper side"
    (answer ~points ~max_depth:1 (chain "0.66") = QFL.Problem.Valid);
  check "points: chain P(0, 0) <= 0.65 refuted by the lower side"
    (answer ~points ~max_depth:1 (chain "0.65") = QFL.Problem.Invalid);
  check "points off: neither chain query is answered at depth 1"
    (answer ~max_depth:1 (chain "0.66") <> QFL.Problem.Valid
    && answer ~max_depth:1 (chain "0.65") <> QFL.Problem.Invalid);
  let stay bound =
    Printf.sprintf "M <= %s\ns.t.\nM : real =mu max M 0.5;\n" bound
  in
  check "points: M = max(M, 1/2) <= 2/5 refuted"
    (answer ~points ~max_depth:1 (stay "0.4") = QFL.Problem.Invalid);
  check
    "points: M = max(M, 1/2) <= 3/5 proved by an optimistic candidate (iteration \
     from above alone stays at 1)"
    (answer ~points ~max_depth:1 (stay "0.6") = QFL.Problem.Valid);
  (* a chain whose value 2^-80 (from x = 80) lies below the 2^-64 grid of the
     iterations: both sides stall (0 from below, 2^-64 from above), and the
     exact solution of the chain decides 8e-25 < 2^-80 < 9e-25 both ways *)
  let halving bound =
    Printf.sprintf
      "H 80 <= %s\ns.t.\nH (x : int) : real requires 0 <= x, x <= 80 =mu\n\
      \  if x = 0 then 1.0 else (rnd u in [0.0, 1.0]. if u <= 0.5 then H (x - 1) else 0.0);\n"
      bound
  in
  check "points: H(80) = 2^-80 <= 9e-25 proved by the exact solution of the chain"
    (answer ~points ~max_depth:1 (halving "0.0000000000000000000000009")
    = QFL.Problem.Valid);
  check "points: H(80) = 2^-80 <= 8e-25 refuted by the exact solution of the chain"
    (answer ~points ~max_depth:1 (halving "0.0000000000000000000000008")
    = QFL.Problem.Invalid);
  check "points: a condition quadratic in the draw is declined, and Q = 1/2 <= 0.1 is never proved"
    (answer ~points ~max_depth:1
       "Q <= 0.1\ns.t.\nQ : real =mu rnd u in [0.0, 1.0]. if u * u <= 0.25 then 1.0 else 0.0;\n"
     <> QFL.Problem.Valid);
  check "points: the factor split refutes Q = 1/2 <= 0.1 (u * u <= 1/4 integrated as u <= 1/2)"
    (answer ~points ~max_depth:1
       "Q <= 0.1\ns.t.\nQ : real =mu rnd u in [0.0, 1.0]. if u * u <= 0.25 then 1.0 else 0.0;\n"
     = QFL.Problem.Invalid);
  (* template lemmas (MuCyc.StochasticHornTemplate): a piecewise-affine
     inductive bound proposed by a linear program over counterexamples to
     induction and admitted after an exact check.  The chain of ten states
     (value 0.6513 at (0, 0)) is proved at 0.9 within depth 3 (an affine bound
     reads 1 there, so it needs pieces), which the search alone does not
     reach; a long
     chain (10^6 states, failure 10^-7 per step, value 1 - (1 - 10^-7)^10^6 =
     0.0952) at 0.15, whose frames would need a million unfoldings; a chain of
     500 states at 0.45 (value 0.3935, an affine bound reads 0.5 there) needs
     pieces, and is proved within depth 4 (attempts with 1, 2, 4, 8 pieces).
     A false bound (the ten-state chain at 0.6) is never proved: the mutation
     check of the exact inductiveness check (accepting the program's first
     coefficients unchecked proves it).  Lower templates (under a ranking
     function that bounds the chains of applications) refute the 500-state
     chain at 0.3 within depth 3 and never at 0.4. *)
  let template =
    MuCyc.StochasticHornTemplate.generaliser ~work_share:0 ~work_first:0 ~limit_ends:false ~mixed:false ~regions:false ~query_cut:false ~query_cut_negated:false ~query_box:false ~sup_draws:false ~region_ends:false ~exceed_check:false ~max_pieces:32 ~rounds:40
      ~lower:false
  in
  let template_lower =
    MuCyc.StochasticHornTemplate.generaliser ~work_share:0 ~work_first:0 ~limit_ends:false ~mixed:false ~regions:false ~query_cut:false ~query_cut_negated:false ~query_box:false ~sup_draws:false ~region_ends:false ~exceed_check:false ~max_pieces:32 ~rounds:40
      ~lower:true
  in
  let long_chain ~n ~q bound =
    Printf.sprintf
      "P 0 0 <= %s\n\
       s.t.\n\
       P (c : int) (g : int) : real requires 0 <= c, c <= %s, 0 <= g, g <= 1 =mu\n\
      \  if (g = 1) then 1.0 else (if (c < %s) then (rnd u in [0.0, 1.0]. if u <= %s then P c 1 else P (c + 1) g) else 0.0);\n"
      bound n n q
  in
  let timed_answer name ?template ~max_depth text =
    let t0 = Unix.gettimeofday () in
    let a = H.solve_qfl ?template ~max_depth (qfl_of text) in
    Printf.printf "     %s: %s in %.2f s\n%!" name (QFL.Problem.str_of_solution a)
      (Unix.gettimeofday () -. t0);
    a
  in
  check "template: chain P(0, 0) <= 0.9 (value 0.6513) proved within depth 3"
    (timed_answer "chain 0.9" ~template ~max_depth:3 (chain "0.9")
    = QFL.Problem.Valid);
  check "template off: chain P(0, 0) <= 0.9 not proved within depth 3"
    (timed_answer "chain 0.9, off" ~max_depth:3 (chain "0.9")
    <> QFL.Problem.Valid);
  check "template: chain P(0, 0) <= 0.6 (value 0.6513) never proved"
    (timed_answer "chain 0.6" ~template ~max_depth:4 (chain "0.6")
    <> QFL.Problem.Valid);
  check "template: a chain of 10^6 states P(0, 0) <= 0.15 (value 0.0952) proved"
    (timed_answer "long chain 0.15" ~template ~max_depth:2
       (long_chain ~n:"1000000" ~q:"0.0000001" "0.15")
    = QFL.Problem.Valid);
  check "lower template: a chain of 500 states P(0, 0) <= 0.3 (value 0.3935) refuted within depth 3"
    (timed_answer "chain 500 0.3, lower" ~template:template_lower ~max_depth:3
       (long_chain ~n:"500" ~q:"0.001" "0.3")
    = QFL.Problem.Invalid);
  check "lower template: a chain of 500 states P(0, 0) <= 0.4 (value 0.3935) never refuted"
    (timed_answer "chain 500 0.4, lower" ~template:template_lower ~max_depth:3
       (long_chain ~n:"500" ~q:"0.001" "0.4")
    <> QFL.Problem.Invalid);
  check
    "lower template: M = max(M, 1/2) <= 3/5 never refuted (M = 1 is below its \
     one-step value, but no ranking function bounds the chains of M)"
    (timed_answer "stay 0.6, lower" ~template:template_lower ~max_depth:3
       (stay "0.6")
    <> QFL.Problem.Invalid);
  (* the same lower attempt asked directly (the run above is answered by an
     upper template first): without the ranking check it would answer the
     greatest fixed point M = 1 as a witness *)
  check "lower template attempt on M = max(M, 1/2) at 3/5: no witness"
    (let sys, _, q = H.of_qfl (qfl_of (stay "0.6")) in
     match q.H.point with
     | None -> false
     | Some (s0, p) -> (
         match
           MuCyc.StochasticHornTemplate.attempt
             ~side:MuCyc.StochasticHornTemplate.Lower sys ~init:q.H.init ~s0 ~p
             ~cap:q.H.cap ~pieces:1 ~rounds:10
         with
         | None -> true
         | Some _ -> false));
  (* template lemmas over regions (stochastic_horn_template_regions): a draw
     whose body applies the predicate at the drawn values is read by exact
     integration over the regions its conditions cut out of the draws' box.
     (1) The integral itself: with densities 2u and 2 - 2v on [0, 1],
     Pr(u + v <= t) = (2/3) t^3 - (1/6) t^4 for t in [0, 1], and
     Pr(u + v >= 5/4) = 117/512.  (2) The partition: for random formulas f
     over linear atoms in (u, v), the integrals over [cases f] and over
     [cases (not f)] add up to the whole mass 1 (an overlap or a gap of the
     disjoint conjunctions breaks it).  (3) The planar draw-until-exit loop
     (exact value 7/55) is proved at 7/55 with the field on and not with it
     off, and a bound below the value (7/56) is never proved. *)
  let module T = MuCyc.StochasticHornTemplate in
  let dens = Poly.mul (Poly.scale (q "2") (v 0)) (Poly.sub (c "2") (Poly.scale (q "2") (v 1))) in
  let box = [ v 0; Poly.sub (c "1") (v 0); v 1; Poly.sub (c "1") (v 1) ] in
  let mass cons = T.integrate_region (cons @ box) [ 1; 0 ] dens in
  let sum_le t = Poly.sub (c t) (Poly.add (v 0) (v 1)) in
  check "template regions: Pr(u + v <= t) = 2/3 t^3 - 1/6 t^4 at t = 1/4, 1/2, 3/4, 1"
    (List.for_all
       (fun t ->
         let tq = q t in
         let want = Q.sub (Q.mul (q "2/3") (Q.mul tq (Q.mul tq tq)))
                      (Q.mul (q "1/6") (Q.mul (Q.mul tq tq) (Q.mul tq tq))) in
         Q.equal (mass [ sum_le t ]) want)
       [ "1/4"; "1/2"; "3/4"; "1" ]);
  check "template regions: Pr(u + v >= 5/4) = 117/512"
    (Q.equal (mass [ Poly.sub (Poly.add (v 0) (v 1)) (c "5/4") ]) (q "117/512"));
  let part_ok = ref true in
  let rnd = Random.State.make [| 20261113 |] in
  let ri lo hi = lo + Random.State.int rnd (hi - lo + 1) in
  let ratom () =
    let p = Poly.add (Poly.add (Poly.scale (Q.of_int (ri (-3) 3)) (v 0))
                        (Poly.scale (Q.of_int (ri (-3) 3)) (v 1)))
              (Poly.const (Q.of_ints (ri (-4) 4) 4)) in
    Formula.atom p (match ri 0 3 with 0 -> Formula.Le | 1 -> Formula.Lt | 2 -> Formula.Ge | _ -> Formula.Gt)
  in
  let rec rform d =
    if d = 0 then ratom ()
    else match ri 0 3 with
      | 0 -> Formula.and_ [ rform (d - 1); rform (d - 1) ]
      | 1 -> Formula.or_ [ rform (d - 1); rform (d - 1); rform (d - 1) ]
      | 2 -> Formula.not_ (rform (d - 1))
      | _ -> ratom ()
  in
  for _ = 1 to 200 do
    let f = rform 3 in
    let total pos = List.fold_left (fun acc cj -> Q.add acc (mass cj)) Q.zero (T.cases ~pos f) in
    if not (Q.equal (Q.add (total true) (total false)) Q.one) then part_ok := false
  done;
  check "template regions: the cases of f and of not f partition the draws' mass (200 random formulas)" !part_ok;
  let template_regions =
    MuCyc.StochasticHornTemplate.generaliser ~work_share:0 ~work_first:0 ~limit_ends:false ~mixed:false ~regions:true ~query_cut:false ~query_cut_negated:false ~query_box:false ~sup_draws:false ~region_ends:false ~exceed_check:false ~max_pieces:32 ~rounds:40 ~lower:false
  in
  let draw_exit bound =
    Printf.sprintf
      "P 0.25 0.5 <= %s\ns.t.\nP (x : real) (y : real) : real =mu\n\
      \  if x + y <= 0.5 then 1.0 else if x + y >= 1.0 then 0.0\n\
      \  else (rnd u in [0.0, 1.0] ~ (2.0 * u). rnd v in [0.0, 1.0] ~ (2.0 - 2.0 * v). P u v);\n"
      bound
  in
  (* These three run each in a fresh domain, i.e. with a fresh Z3 context, as
     a run of the solver on this one query does.  Why: the template's
     candidates come from the models of its counterexample queries, and Z3's
     nlsat breaks variable-order ties differently from one context state to
     the next, so the models -- and whether 40 rounds find the lemma at depth
     2 -- depend on every query the earlier checks of this executable asked
     in the same context.  Asked in the shared context, the proof at 7/55 came
     and went with unrelated changes to earlier checks; the answer printed
     below for the shared context is a note, not a check. *)
  let fresh f = Domain.join (Domain.spawn f) in
  ignore
    (timed_answer "draw exit 7/55, regions, shared context (note only)"
       ~template:template_regions ~max_depth:2 (draw_exit "7.0 / 55.0"));
  check "template regions: draw-until-exit P(1/4, 1/2) <= 7/55 (the value) proved within depth 2"
    (fresh (fun () ->
         timed_answer "draw exit 7/55, regions" ~template:template_regions ~max_depth:2
           (draw_exit "7.0 / 55.0"))
    = QFL.Problem.Valid);
  check "template regions off: draw-until-exit at 7/55 not proved within depth 2"
    (fresh (fun () ->
         timed_answer "draw exit 7/55, off" ~template ~max_depth:2 (draw_exit "7.0 / 55.0"))
    <> QFL.Problem.Valid);
  check "template regions: draw-until-exit at 7/56 (below the value) never proved"
    (fresh (fun () ->
         timed_answer "draw exit 7/56, regions" ~template:template_regions ~max_depth:2
           (draw_exit "7.0 / 56.0"))
    <> QFL.Problem.Valid);
  (* the query cut (stochastic_horn_template_query_cut): a walk with drift
     -1/2 cut after 21 rounds, failing when the cut is reached.  The cell
     t <= 20 bounds the counter on one side only, so without the cut it is one
     piece, and no single clamped affine function is inductive there (at
     t -> -infinity its zero crossing meets draws that continue).  With the
     cut, 1 on t < 0 and clamp((x + t/2 + 5/2) / (25/2)) on 0 <= t <= 20 is
     inductive and reads 9/25 at (0, 2): the bound 1/2 is proved within depth
     2, and not without the cut.  The bound 0 (the value is positive) is
     never proved. *)
  let template_cut =
    MuCyc.StochasticHornTemplate.generaliser ~work_share:0 ~work_first:0 ~limit_ends:false ~mixed:false ~regions:true ~query_cut:true ~query_cut_negated:false ~query_box:false ~sup_draws:false ~region_ends:false ~exceed_check:false ~max_pieces:32
      ~rounds:40 ~lower:false
  in
  let cut_walk bound =
    Printf.sprintf
      "W 0.0 2.0 <= %s\ns.t.\nW (t : real) (x : real) : real =mu\n\
      \  if t <= 20.0 then (rnd z in [-2.0, 1.0]. if x + z <= 0.0 then 0.0 else W (t + 1.0) (x + z))\n\
      \  else 1.0;\n"
      bound
  in
  check "template query cut: walk cut after 21 rounds W(0, 2) <= 1/2 proved within depth 2"
    (timed_answer "cut walk 1/2, cut" ~template:template_cut ~max_depth:2 (cut_walk "0.5")
    = QFL.Problem.Valid);
  check "template query cut off: walk cut after 21 rounds at 1/2 not proved within depth 2"
    (timed_answer "cut walk 1/2, off" ~template:template_regions ~max_depth:2
       (cut_walk "0.5") <> QFL.Problem.Valid);
  (* the same walk with the guard stated as an else branch: the cell that
     continues is not (t > 20), which bounds the counter only when the query
     cut reads negated conditions (stochastic_horn_template_query_cut_negated);
     with it the walk is proved as above, without it the cell has no bound
     for the cut and the bound is not proved. *)
  let template_cut_negated =
    MuCyc.StochasticHornTemplate.generaliser ~work_share:0 ~work_first:0 ~limit_ends:false ~mixed:false ~regions:true ~query_cut:true ~query_cut_negated:true ~query_box:false ~sup_draws:false ~region_ends:false ~exceed_check:false ~max_pieces:32
      ~rounds:40 ~lower:false
  in
  let cut_walk_else bound =
    Printf.sprintf
      "W 0.0 2.0 <= %s\ns.t.\nW (t : real) (x : real) : real =mu\n\
      \  if t > 20.0 then 1.0\n\
      \  else (rnd z in [-2.0, 1.0]. if x + z <= 0.0 then 0.0 else W (t + 1.0) (x + z));\n"
      bound
  in
  check "template query cut, negated: else-branch walk W(0, 2) <= 1/2 proved within depth 2"
    (timed_answer "cut walk else 1/2, negated" ~template:template_cut_negated ~max_depth:2
       (cut_walk_else "0.5") = QFL.Problem.Valid);
  check "template query cut, not negated: else-branch walk at 1/2 not proved within depth 2"
    (timed_answer "cut walk else 1/2, cut" ~template:template_cut ~max_depth:2
       (cut_walk_else "0.5") <> QFL.Problem.Valid);
  check "template query cut: walk cut after 21 rounds at 0 (below the value) never proved"
    (timed_answer "cut walk 0, cut" ~template:template_cut ~max_depth:2 (cut_walk "0.0")
    <> QFL.Problem.Valid);
  (* mixed arguments (stochastic_horn_template_mixed): a symmetric walk
     W(x + z), z uniform on [-1, 1], absorbed at x <= 0 (value 1) and x >= 4
     (value 0).  The argument mixes the state and the drawn value, so the
     template declines the body without the field and reads it with the
     field.  An affine 1 - b x on 0 < x < 4 with 3/20 < b <= 1/5 is a
     supermartingale bounding W(2) below 7/10, yet within depth 2 (and in a
     60 s run) the attempts end with no lemma: the counterexample at x
     below 1 asks a + b (1 - x) / 2 >= 1 of the piece a - b x, the program
     answers with a just below 1, and the next counterexample is closer to
     x = 1, where the step stops reaching x <= 0; the limit a >= 1 is never
     added (x = 1 is inside the piece, so the piece-end limits do not
     apply).  So only soundness
     is checked: 2/5, below the value (about 1/2), is never proved; the
     answers at 7/10 are printed as notes. *)
  let template_mixed =
    MuCyc.StochasticHornTemplate.generaliser ~work_share:0 ~work_first:0 ~limit_ends:false ~mixed:true ~regions:true ~query_cut:false ~query_cut_negated:false ~query_box:false ~sup_draws:false ~region_ends:false ~exceed_check:false ~max_pieces:32
      ~rounds:40 ~lower:false
  in
  let mixed_walk bound =
    Printf.sprintf
      "W 2.0 <= %s\ns.t.\nW (x : real) : real =mu\n\
      \  if x <= 0.0 then 1.0 else if x >= 4.0 then 0.0\n\
      \  else (rnd z in [-1.0, 1.0]. W (x + z));\n"
      bound
  in
  ignore
    (timed_answer "mixed walk 7/10, regions without mixed (note only)" ~template:template_regions
       ~max_depth:2 (mixed_walk "0.7"));
  ignore
    (timed_answer "mixed walk 7/10, mixed (note only)" ~template:template_mixed ~max_depth:2
       (mixed_walk "0.7"));
  check "template mixed: symmetric walk at 2/5 (below the value) never proved"
    (timed_answer "mixed walk 2/5, mixed" ~template:template_mixed ~max_depth:2 (mixed_walk "0.4")
    <> QFL.Problem.Valid);
  (* the same walk with the end tangents (limit_ends with region_ends): at
     the end x = 1 of the counterexample's piece of F(G) the excess vanishes
     for every coefficient, and its derivative toward the counterexample,
     (a - 1)/2 >= 0, is the constraint the point constraints only approach;
     with it the 1-piece attempt finds 1 - x/5 (a 60 s run of main.exe:
     proved in 0.1 s at 3/5 and at 7/10, none in 60 s without it).  2/5 is
     still never proved. *)
  let template_tangent =
    MuCyc.StochasticHornTemplate.generaliser ~work_share:0 ~work_first:0 ~limit_ends:true ~mixed:true ~regions:true ~query_cut:false ~query_cut_negated:false ~query_box:false ~sup_draws:false ~region_ends:true ~exceed_check:false ~max_pieces:32
      ~rounds:40 ~lower:false
  in
  check "template end tangents: symmetric walk W(2) <= 7/10 proved within depth 2"
    (timed_answer "mixed walk 7/10, tangents" ~template:template_tangent ~max_depth:2 (mixed_walk "0.7")
    = QFL.Problem.Valid);
  check "template end tangents: symmetric walk at 2/5 (below the value) never proved"
    (timed_answer "mixed walk 2/5, tangents" ~template:template_tangent ~max_depth:2 (mixed_walk "0.4")
    <> QFL.Problem.Valid);
  (* A supremum below a draw (the adversarial ruin walk: an adversary pushes
     x up by w in [0, 1/4] on heads, x falls by 1/4 on tails; value
     (floor(4x) + 1)/5 on [0, 1), so 1/5 at 0).  The affine lemma
     1/5 + 4/5 x is inductive and tight both at the query and where
     x + 1/4 reaches the failure set.  Without [sup_draws] the template
     declines the body (the supremum's variable is taken for a drawn one);
     with it but without [region_ends] the counterexamples approach x = 3/4
     from above and 40 rounds never reach the lemma; with both the lemma is
     found at depth 1.  The bound below the value (19/100) is never proved
     (the exact check decides). *)
  let ruin bound =
    Printf.sprintf
      "P 0.0 <= %s\ns.t.\nP (x : real) : real =mu\n\
      \  if x >= 1.0 then 1.0 else if x < 0.0 then 0.0\n\
      \  else (rnd u in [0.0, 1.0]. if u <= 0.5 then (sup w. if 0.0 <= w and w <= 0.25 then P (x + w) else 0.0) else P (x - 0.25));\n"
      bound
  in
  let template_sup ~region_ends =
    MuCyc.StochasticHornTemplate.generaliser ~work_share:0 ~work_first:0 ~limit_ends:false ~mixed:false ~regions:true ~query_cut:false ~query_cut_negated:false ~query_box:false ~sup_draws:true ~region_ends ~exceed_check:false
      ~max_pieces:32 ~rounds:40 ~lower:false
  in
  check "template sup_draws + region_ends: ruin walk P(0) <= 1/5 (the value) proved within depth 1"
    (fresh (fun () ->
         timed_answer "ruin 1/5, sup_draws + region_ends"
           ~template:(template_sup ~region_ends:true) ~max_depth:1 (ruin "1.0 / 5.0"))
    = QFL.Problem.Valid);
  check "template sup_draws without region_ends: ruin walk at 1/5 not proved within depth 1"
    (fresh (fun () ->
         timed_answer "ruin 1/5, sup_draws only"
           ~template:(template_sup ~region_ends:false) ~max_depth:1 (ruin "1.0 / 5.0"))
    <> QFL.Problem.Valid);
  check "template regions without sup_draws: ruin walk at 1/5 not proved within depth 1"
    (fresh (fun () ->
         timed_answer "ruin 1/5, regions only" ~template:template_regions ~max_depth:1
           (ruin "1.0 / 5.0"))
    <> QFL.Problem.Valid);
  check "template sup_draws + region_ends: ruin walk at 19/100 (below the value) never proved"
    (fresh (fun () ->
         timed_answer "ruin 19/100, sup_draws + region_ends"
           ~template:(template_sup ~region_ends:true) ~max_depth:1 (ruin "19.0 / 100.0"))
    <> QFL.Problem.Valid);
  (* the work share of template attempts: with a first allowance the first
     attempt fits in, the lemma is found at depth 1 as without a share; with
     no first allowance and a share far below the search's work at depth 1,
     no attempt is made, so nothing is proved within depth 1 (a share that
     were ignored would prove it) *)
  let template_share ~work_share ~work_first =
    MuCyc.StochasticHornTemplate.generaliser ~work_share ~work_first ~limit_ends:false ~mixed:false ~regions:true ~query_cut:false ~query_cut_negated:false ~query_box:false ~sup_draws:true
      ~region_ends:true ~exceed_check:false ~max_pieces:32 ~rounds:40 ~lower:false
  in
  check "template work share with a first allowance: ruin walk P(0) <= 1/5 proved within depth 1"
    (fresh (fun () ->
         timed_answer "ruin 1/5, work share, first allowance"
           ~template:(template_share ~work_share:1 ~work_first:1_000_000) ~max_depth:1 (ruin "1.0 / 5.0"))
    = QFL.Problem.Valid);
  check "template work share without a first allowance: ruin walk at 1/5 not proved within depth 1"
    (fresh (fun () ->
         timed_answer "ruin 1/5, work share, no first allowance"
           ~template:(template_share ~work_share:1_000_000 ~work_first:0) ~max_depth:1 (ruin "1.0 / 5.0"))
    <> QFL.Problem.Valid);
  (* the same two questions with the check by exceed sets: the lemma is
     still found at depth 1 and the bound below the value still never
     proved *)
  let template_exceed =
    MuCyc.StochasticHornTemplate.generaliser ~work_share:0 ~work_first:0 ~limit_ends:false ~mixed:false ~regions:true ~query_cut:false ~query_cut_negated:false ~query_box:false ~sup_draws:true
      ~region_ends:true ~exceed_check:true ~max_pieces:32 ~rounds:40 ~lower:false
  in
  check "template check by exceed sets: ruin walk P(0) <= 1/5 proved within depth 1"
    (fresh (fun () ->
         timed_answer "ruin 1/5, exceed check" ~template:template_exceed ~max_depth:1 (ruin "1.0 / 5.0"))
    = QFL.Problem.Valid);
  check "template check by exceed sets: ruin walk at 19/100 never proved"
    (fresh (fun () ->
         timed_answer "ruin 19/100, exceed check" ~template:template_exceed ~max_depth:1
           (ruin "19.0 / 100.0"))
    <> QFL.Problem.Valid);
  (* limit constraints at exclusive piece ends (limit_ends): x moves up by
     1/2 when a uniform draw falls below x + w, w in [0, 1/8] chosen by an
     adversary, and down by 1/2 otherwise; value 21/61 at 1/4, attained with
     equality, and 56/61 at 3/4.  Whether the 4-piece attempt with the
     check by exceed sets and region ends finds the tight lemma within its
     40 rounds varies from run to run (without limit constraints it was
     found once and missed once; with them it was missed; in the solver
     it is the 16-piece attempt with them that proves the file), so only
     soundness is checked here: with or without the limit constraints the
     bound 17/50 below the value is never proved. *)
  let boost bound =
    Printf.sprintf
      "P 0.25 <= %s\ns.t.\nP (x : real) : real =mu\n\
      \  if x >= 1.0 then 1.0 else if x < 0.0 then 0.0\n\
      \  else (sup w. if 0.0 <= w and w <= 0.125 then (rnd u in [0.0, 1.0]. if u <= x + w then P (x + 0.5) else P (x - 0.5)) else 0.0);\n"
      bound
  in
  let boost_attempt ~limit_ends bound =
    let t0 = Unix.gettimeofday () in
    let sys, _, q = H.of_qfl (qfl_of (boost bound)) in
    let r =
      match q.H.point with
      | None -> false
      | Some (s0, p) -> (
          match
            MuCyc.StochasticHornTemplate.attempt ~regions:true ~sup_draws:true
              ~region_ends:true ~exceed_check:true ~limit_ends sys ~init:q.H.init
              ~s0 ~p ~cap:q.H.cap ~pieces:4 ~rounds:40
          with
          | Some (H.Proved _) -> true
          | _ -> false)
    in
    Printf.printf "     boost %s, limit_ends %b: %s in %.2f s\n%!" bound limit_ends
      (if r then "proved" else "not proved") (Unix.gettimeofday () -. t0);
    r
  in
  check "template: P(1/4) <= 17/50 (below the value) never proved"
    (not (fresh (fun () -> boost_attempt ~limit_ends:false "17.0 / 50.0")));
  check "template limit_ends: P(1/4) <= 17/50 (below the value) never proved"
    (not (fresh (fun () -> boost_attempt ~limit_ends:true "17.0 / 50.0")));
  (* [exceed] against [step_body]: random bodies over one state variable x
     with suprema -- sup w. if 0 <= w <= c then a else 0, w the next
     variable -- conditionals on x, minima, maxima, constants and calls of one
     predicate at x + c or x + w, the predicate read as a random partition of
     [0, 4]-thresholds (constant and linear values in [0, 1]) and f a random
     such partition: the union of the exceed parts is satisfiable exactly
     when the one-step value (the suprema eliminated) is not below f *)
  (let st = Random.State.make [| 20261114; 7 |] in
   let q4 () = Q.of_ints (Random.State.int st 17) 4 in
   let unit () = Q.of_ints (Random.State.int st 5) 4 in
   let x0 = v 0 in
   let partition () =
     let a = q4 () and b = q4 () in
     let t1 = Q.min a b and t2 = Q.max a b in
     let value () =
       if Random.State.bool st then
         (* a + k x on [t1, t2) stays in [0, 1] for k in {0, 1/16}, a <= 3/4 *)
         { H.num = Poly.add (Poly.scale (Q.of_ints (Random.State.int st 2) 16) x0)
                     (Poly.const (Q.of_ints (Random.State.int st 4) 4)); H.den = Poly.one }
       else H.rconst (unit ())
     in
     [
       (Formula.atom (Poly.sub x0 (Poly.const t1)) Formula.Lt, H.rconst (unit ()));
       (Formula.and_ [ Formula.atom (Poly.sub x0 (Poly.const t1)) Formula.Ge; Formula.atom (Poly.sub x0 (Poly.const t2)) Formula.Lt ], value ());
       (Formula.atom (Poly.sub x0 (Poly.const t2)) Formula.Ge, H.rconst (unit ()));
     ]
   in
   let rec body dom d =
     match if d = 0 then Random.State.int st 3 else Random.State.int st 7 with
     | 0 -> H.BTop
     | 1 -> H.BBot
     | 2 ->
         let shift = Poly.const (Q.of_ints (Random.State.int st 5 - 2) 2) in
         let arg = if dom > 1 && Random.State.bool st then Poly.add x0 (v (dom - 1)) else Poly.add x0 shift in
         H.BCall (0, [| arg |])
     | 3 -> H.BIte (Formula.atom (Poly.sub x0 (Poly.const (q4 ()))) Formula.Ge, body dom (d - 1), body dom (d - 1))
     | 4 -> H.BAnd (body dom (d - 1), body dom (d - 1))
     | 5 -> H.BOr (body dom (d - 1), body dom (d - 1))
     | _ ->
         let w = v dom in
         H.BExists
           (H.BIte
              ( Formula.and_ [ Formula.atom w Formula.Ge; Formula.atom (Poly.sub w (Poly.const (Q.of_ints (1 + Random.State.int st 4) 4))) Formula.Le ],
                body (dom + 1) (d - 1),
                H.BBot ))
   in
   let ok = ref true and nonempty = ref 0 and empty = ref 0 and undecided = ref 0 in
   for _ = 1 to 60 do
     let gz = [| partition () |] and f = partition () and b = body 1 3 in
     match MuCyc.StochasticHornTemplate.step_body gz 1 b with
     | exception H.Unknown _ -> incr undecided
     | value ->
         let parts = MuCyc.StochasticHornTemplate.exceed gz 1 b f in
         let above =
           List.exists (fun (_, _, chi, k) -> H.satisfiable ~site:"test" ~nvars:k chi) parts
         in
         if above then incr nonempty else incr empty;
         if not (Bool.equal above (not (H.pw_leq ~nvars:1 value f))) then ok := false
   done;
   check
     (Printf.sprintf "template exceed sets: nonempty exactly where the one-step value is not below f (%d empty, %d not, %d undecided, of 60)" !empty !nonempty !undecided)
     (!ok && !empty > 0 && !nonempty > 0));
  (* the shape test of the reachable-point exploration: a counter argument
     raised by one along a cycle that no guard of a call reads makes the
     reachable points infinite, and the exploration declines at the first
     pumped point instead of at the point cap (asked with a cap of ten
     million, which the plain exploration would take minutes to reach); a
     counter a guard bounds is explored to its end.  The mutation check:
     without [shape] the same exploration declines only at the cap. *)
  let explore_decline ?(shape = true) ~max_points text =
    let sys, _, q = H.of_qfl (qfl_of text) in
    match q.H.point with
    | None -> Some "no point query"
    | Some (s0, _) -> (
        match
          MuCyc.StochasticHornPoints.explore ~shape sys ~init:q.H.init ~s0
            ~max_points
        with
        | t -> if t.MuCyc.StochasticHornPoints.count > 0 then None else Some "empty"
        | exception MuCyc.StochasticHornPoints.Decline r -> Some r)
  in
  let starts p r = String.length r >= String.length p && String.sub r 0 (String.length p) = p in
  let scored =
    "F 0.0 <= 0.1\ns.t.\nF (m : real) : real =mu rnd u in [0.0, 1.0].\n\
    \  if u <= 0.75 then F (m + 1.0) else if u <= 0.875 then (if m + 1.0 = 1.0 then 1.0 else 0.0) else 0.0;\n"
  in
  let bits =
    "X 0.0 1.0 1.0 <= 0.5\ns.t.\nX (m : real) (b1 : real) (b2 : real) : real =mu\n\
    \  if b1 >= 1.0 or b2 >= 1.0 then 0.25 * X (m + 1.0) 0.0 0.0 + 0.25 * X (m + 1.0) 0.0 1.0 + 0.25 * X (m + 1.0) 1.0 0.0 + 0.25 * 1.0 else 0.0;\n"
  in
  let bounded =
    "F 0.0 <= 0.1\ns.t.\nF (m : real) : real =mu if m <= 5.0 then (rnd u in [0.0, 1.0]. if u <= 0.5 then F (m + 1.0) else 0.0) else 1.0;\n"
  in
  check "points shape: a counter in a scored event (F(m + 1), m read only by a call-free condition) declines as infinite"
    (match explore_decline ~max_points:10_000_000 scored with
     | Some r -> starts "infinitely many reachable points" r
     | None -> false);
  check "points shape: a counter beside guarded bits declines as infinite"
    (match explore_decline ~max_points:10_000_000 bits with
     | Some r -> starts "infinitely many reachable points" r
     | None -> false);
  check "points shape: a counter a guard bounds is explored to its end"
    (explore_decline ~max_points:10_000_000 bounded = None);
  check "points shape off: the scored chain declines only at the cap"
    (match explore_decline ~shape:false ~max_points:1_000 scored with
     | Some r -> starts "more than 1000 reachable points" r
     | None -> false);
  check "template: a chain of 500 states P(0, 0) <= 0.45 (value 0.3935) proved with pieces"
    (timed_answer "chain 500 0.45" ~template ~max_depth:4
       (long_chain ~n:"500" ~q:"0.001" "0.45")
    = QFL.Problem.Valid);
  check "conditioned coin F <= 1/3 (equality, weakest leaf): proved"
    (match
       H.solve_qfl ~itp:H.Weakest ~max_depth:12 (qfl_of (conditioned "1.0 / 3.0"))
     with
    | QFL.Problem.Valid -> true
    | _ -> false);
  check "conditioned coin F <= 1/3 without tightening: not proved within depth 6"
    (match
       H.solve_qfl ~itp:H.Weakest ~tighten:false ~max_depth:6
         (qfl_of (conditioned "1.0 / 3.0"))
     with
    | QFL.Problem.Valid -> false
    | _ -> true);
  check "conditioned coin F <= 3/10: refuted"
    (match H.solve_qfl ~itp:H.Weakest ~max_depth:12 (qfl_of (conditioned "0.3")) with
    | QFL.Problem.Invalid -> true
    | _ -> false);
  (* the certificate report ([~certificate:true], read by
     [certificate_lines]): nothing is pending without it or on an answer
     other than valid; the coin's proof is a closed frame trace over one
     predicate of no arguments, whose bound is one value, so one piece *)
  ignore (H.certificate_lines ());
  let prefix = "[stochastic-horn certificate] " in
  let starts p s =
    String.length s >= String.length p && String.sub s 0 (String.length p) = p
  in
  let last l = List.nth l (List.length l - 1) in
  check "certificate: none pending when not asked for"
    (match
       H.solve_qfl ~itp:H.Weakest ~max_depth:12 (qfl_of (conditioned "1.0 / 3.0"))
     with
    | QFL.Problem.Valid -> H.certificate_lines () = []
    | _ -> false);
  check "certificate: none pending on an invalid answer"
    (match
       H.solve_qfl ~certificate:true ~itp:H.Weakest ~max_depth:12
         (qfl_of (conditioned "0.3"))
     with
    | QFL.Problem.Invalid -> H.certificate_lines () = []
    | _ -> false);
  check
    "certificate: conditioned coin F <= 1/3 by frame closure, one predicate, \
     one piece"
    (match
       H.solve_qfl ~certificate:true ~itp:H.Weakest ~max_depth:12
         (qfl_of (conditioned "1.0 / 3.0"))
     with
    | QFL.Problem.Valid -> (
        match H.certificate_lines () with
        | first :: _ as ls ->
            starts (prefix ^ "route=frame_closure run=main ") first
            && last ls = prefix ^ "preds=1 pieces=1 max_pieces_per_pred=1"
            && H.certificate_lines () = []
        | [] -> false)
    | _ -> false);
  (* [consistent ls]: the summary line is last and counts the predicate
     lines and the piece lines printed above it, and every piece line ends
     with its SMT-LIB guard and value *)
  let consistent ls =
    let per_pred =
      List.filter_map
        (fun l ->
          if starts (prefix ^ "pred=") l then
            Scanf.sscanf_opt
              (String.sub l (String.length prefix)
                 (String.length l - String.length prefix))
              "pred=%s arity=%d pieces=%d" (fun _ _ p -> p)
          else None)
        ls
    in
    let pieces = List.filter (starts (prefix ^ "  [")) ls in
    let piece_lines = List.length pieces in
    (* each piece also carries its guard and value as SMT-LIB terms *)
    let has_smt l =
      match String.split_on_char '\t' l with
      | [ _; g; v ] -> starts "smt_guard=" g && starts "smt_value=" v
      | _ -> false
    in
    let total = List.fold_left ( + ) 0 per_pred in
    let most = List.fold_left max 0 per_pred in
    Printf.printf "  certificate:\n    %s\n%!" (String.concat "\n    " ls);
    ls <> []
    && last ls
       = Printf.sprintf "%spreds=%d pieces=%d max_pieces_per_pred=%d" prefix
           (List.length per_pred) total most
    && total = piece_lines && total >= 1
    && List.for_all has_smt pieces
  in
  (* P(x) = if x >= 1 then 1 else 1/2 P(x + 1/2) on x >= 0 (value 1/4 at
     0): an upper bound by frame closure, and a lower bound by a witness
     (one function, over P's argument) *)
  let stepping_cert query =
    qfl_of
      (query
     ^ "\n\
        s.t.\n\
        P (x : real) : real requires x >= 0.0 =mu\n\
       \  if x >= 1.0 then 1.0 else 0.5 * P (x + 0.5);\n")
  in
  check "certificate: P(0) <= 3/10 by frame closure; the summary counts the lines"
    (match
       H.solve_qfl ~certificate:true ~itp:H.Weakest ~max_depth:12
         (stepping_cert "P 0.0 <= 0.3")
     with
    | QFL.Problem.Valid ->
        let ls = H.certificate_lines () in
        starts (prefix ^ "route=frame_closure run=main ") (List.hd ls)
        && consistent ls
    | _ -> false);
  check "certificate: P(0) >= 1/5 by a witness over one predicate"
    (match
       H.solve_qfl ~certificate:true ~itp:H.Weakest ~max_depth:12
         (stepping_cert "P 0.0 >= 0.2")
     with
    | QFL.Problem.Valid ->
        let ls = H.certificate_lines () in
        starts (prefix ^ "route=witness run=") (List.hd ls)
        && consistent ls
        && starts (prefix ^ "preds=1 ") (last ls)
    | _ -> false);
  check
    "integer countdown over the region 2 <= n <= 3 refuted: a region over \
     integer parameters relaxes to real points, answered unknown"
    (match
       H.solve_qfl ~max_depth:12
         (qfl_of
            "forall (n : int). (n >= 2 and n <= 3) => P n <= 0.2\n\
             s.t.\n\
             P (x : int) : real =mu\n\
            \  if x <= 0 then 1.0\n\
            \  else (rnd u in [0.0, 1.0]. if u <= 0.5 then P (x - 1) else 0.0);\n")
     with
    | QFL.Problem.Unknown -> true
    | _ -> false
    | exception Common.Refusal.Refused _ -> false);
  (* the widened front end: argument domains, lower bounds, regions and
     scaled constants; each a proved, a refuted and an undecided-by-design
     case *)
  let verdict name text expected =
    check name
      (match H.solve_qfl ~itp:H.Weakest ~max_depth:12 (qfl_of text) with
      | v -> v = expected
      | exception Common.Refusal.Refused _ -> false)
  in
  (* P(x) = if x >= 1 then 1 else 1/2 P(x + 1/2) on x >= 0: P(0) = 1/4; the
     domain is invariant from 0, so both readings agree there *)
  let stepping query =
    query
    ^ "\n\
       s.t.\n\
       P (x : real) : real requires x >= 0.0 =mu\n\
      \  if x >= 1.0 then 1.0 else 0.5 * P (x + 0.5);\n"
  in
  verdict "domain: P(0) <= 3/10 (value 1/4) proved" (stepping "P 0.0 <= 0.3")
    QFL.Problem.Valid;
  verdict "domain: P(0) <= 1/5 refuted, confirmed with 0 off the domain"
    (stepping "P 0.0 <= 0.2") QFL.Problem.Invalid;
  (* P(x) = 1/2 P(x - 1) on x >= 0 leaves the domain: 1 outside it gives 1/2
     at 0, 0 outside gives 0, so a refutation cannot be confirmed *)
  verdict
    "domain: a refutation that depends on the off-domain reading is unknown"
    "P 0.0 <= 0.25\n\
     s.t.\n\
     P (x : real) : real requires x >= 0.0 =mu 0.5 * P (x - 1.0);\n"
    QFL.Problem.Unknown;
  verdict "lower bound: P(0) >= 1/5 (value 1/4) proved by a witness"
    (stepping "P 0.0 >= 0.2") QFL.Problem.Valid;
  verdict "lower bound: P(0) > 3/10 refuted by an upper bound"
    (stepping "P 0.0 > 0.3") QFL.Problem.Invalid;
  verdict
    "lower bound: P(0) >= 1/4, the value itself, reached at depth 3, proved"
    (stepping "P 0.0 >= 0.25") QFL.Problem.Valid;
  (* Q = Q/2 + 1/4 has least solution 1/2, reached only in the limit *)
  verdict
    "lower bound: Q >= 1/2 (value 1/2, reached only in the limit) is not \
     decided"
    "Q >= 0.5\ns.t.\nQ : real =mu 0.5 * Q + 0.25;\n" QFL.Problem.Unknown;
  verdict "lower bound: Q >= 2/5 (value 1/2) proved by a witness"
    "Q >= 0.4\ns.t.\nQ : real =mu 0.5 * Q + 0.25;\n" QFL.Problem.Valid;
  (* R = 1/2 R + 3/2 has least solution 3: scaled by 1/3 *)
  let scaled query = query ^ "\ns.t.\nR : real =mu 0.5 * R + 0.5 * 3.0;\n" in
  verdict "scaled constants: R >= 5/2 (value 3) proved" (scaled "R >= 2.5")
    QFL.Problem.Valid;
  verdict "scaled constants: R <= 29/10 refuted" (scaled "R <= 2.9")
    QFL.Problem.Invalid;
  verdict "scaled constants: R <= 3 holds at the scale's end"
    (scaled "R <= 3.0") QFL.Problem.Valid;
  (* over a region: P(x) on [0, 1/2] is 1/4 below 1/2 and 1/2 at 1/2 *)
  let region bound =
    Printf.sprintf
      "forall (x : real). x >= 0.0 /\\ x <= 0.5 => P x <= %s\n\
       s.t.\n\
       P (x : real) : real =mu\n\
      \  if x >= 1.0 then 1.0 else 0.5 * P (x + 0.5);\n"
      bound
  in
  verdict "region: P <= 3/5 on [0, 1/2] proved" (region "0.6") QFL.Problem.Valid;
  verdict "region: P <= 2/5 on [0, 1/2] refuted (at 1/2)" (region "0.4")
    QFL.Problem.Invalid;
  verdict "region: a negative bound refutes at once" (region "-0.1")
    QFL.Problem.Invalid;
  (* The weakest interpolant must be the same set whichever way the cap's
     value variable is eliminated (covering, reading, linear elimination):
     both inclusions against the covering are checked exactly, on caps of the
     shapes the search asks -- a point cap, the graph of a piecewise budget
     with a rational piece, a parametric linear boundary, a strict boundary,
     two variables, an equality whose coefficient changes sign, a
     disequality -- and on one whose lower boundary is a root of degree 2 in
     tau, where reading and elimination decline and the covering answers. *)
  let x0 = v 0 and x1 = v 1 in
  let lt a b = Formula.atom (Poly.sub a b) Formula.Lt in
  let eq a b = Formula.atom (Poly.sub a b) Formula.Eq in
  let weakest_all name q ~n =
    let run how =
      H.FormulaTbl.reset H.weakest_memo;
      H.weakest_by () := how;
      H.weakest_itp q ~n
    in
    let by_cover = run H.By_covering in
    let others =
      [ ("reading", run H.By_reading); ("elimination", run H.By_elimination) ]
    in
    H.weakest_by () := H.By_elimination;
    H.FormulaTbl.reset H.weakest_memo;
    let unsat f =
      match NraSat.sat ~nvars:(n + 1) f with NraSat.Unsat -> true | _ -> false
    in
    List.iter
      (fun (how, chi) ->
        check
          (Printf.sprintf "weakest interpolant by %s = by covering: %s" how name)
          (unsat (Formula.and_ [ chi; Formula.not_ by_cover ])
          && unsat (Formula.and_ [ by_cover; Formula.not_ chi ])))
      others
  in
  weakest_all "point cap x = 1/2, tau >= 3/10"
    (Formula.and_ [ eq x0 (c "1/2"); ge (v 1) (c "3/10") ])
    ~n:1;
  weakest_all "graph cap, tau (x + 1) = 1 on x >= 0, tau = 1/4 below"
    (Formula.or_
       [
         Formula.and_
           [ ge x0 (c "0"); eq (Poly.mul (v 1) (Poly.add x0 Poly.one)) Poly.one ];
         Formula.and_ [ lt x0 (c "0"); eq (v 1) (c "1/4") ];
       ])
    ~n:1;
  weakest_all "parametric boundary 2 tau >= x on 0 <= x <= 1"
    (Formula.and_
       [ ge x0 (c "0"); le x0 (c "1"); ge (Poly.scale (q "2") (v 1)) x0 ])
    ~n:1;
  weakest_all "strict boundary tau > 1/3 + x/3 on x <= 1"
    (Formula.and_
       [
         le x0 (c "1");
         Formula.atom
           (Poly.sub (v 1) (Poly.add (c "1/3") (Poly.scale (q "1/3") x0)))
           Formula.Gt;
       ])
    ~n:1;
  weakest_all "two variables, tau >= x0 + x1 on x0 <= x1"
    (Formula.and_ [ le x0 x1; ge (v 2) (Poly.add x0 x1) ])
    ~n:2;
  weakest_all "an equality x tau = 1/4 whose coefficient changes sign"
    (eq (Poly.mul x0 (v 1)) (c "1/4"))
    ~n:1;
  weakest_all "a coefficient x - 1/2 on tau: tau (x - 1/2) <= x/4, x >= -1"
    (Formula.and_
       [
         ge x0 (c "-1");
         le (Poly.mul (Poly.sub x0 (c "1/2")) (v 1)) (Poly.scale (q "1/4") x0);
       ])
    ~n:1;
  weakest_all "a disequality: not (tau = 1/2) and tau >= x"
    (Formula.and_ [ Formula.not_ (eq (v 1) (c "1/2")); ge (v 1) x0 ])
    ~n:1;
  weakest_all "a root of degree 2: tau^2 >= x on x >= 0 (only the covering)"
    (Formula.and_ [ ge x0 (c "0"); ge (Poly.mul (v 1) (v 1)) x0 ])
    ~n:1;
  check "linear elimination declines tau^2"
    (Option.is_none (H.exists_linear ~var:1 (ge (Poly.mul (v 1) (v 1)) x0)));
  (* Pieces rewritten as unions of cubes ([group_cells]) must denote the same
     function as the unions of cells they replace: the graphs of the two
     readings (and of their integrals over a draw) are compared exactly in
     both directions, on readings with several pieces of equal value. *)
  let same_function name ~nd (a : H.pw) (b : H.pw) =
    let ga = H.graph ~tau:nd a and gb = H.graph ~tau:nd b in
    let unsat f =
      match NraSat.sat ~nvars:(nd + 1) f with NraSat.Unsat -> true | _ -> false
    in
    check name
      (unsat (Formula.and_ [ ga; Formula.not_ gb ])
      && unsat (Formula.and_ [ gb; Formula.not_ ga ]))
  in
  let read_both name ~upper ~nd phi =
    H.simplify_pieces () := false;
    let plain = H.read ~upper ~nd ~nv:(nd + 1) phi in
    H.simplify_pieces () := true;
    let cubes = H.read ~upper ~nd ~nv:(nd + 1) phi in
    same_function ("pieces as cubes, same reading: " ^ name) ~nd plain cubes;
    check
      ("pieces as cubes are not larger: " ^ name)
      (List.length cubes <= List.length plain
      && String.length (Formula.to_string (H.graph ~tau:nd cubes))
         <= String.length (Formula.to_string (H.graph ~tau:nd plain)));
    (plain, cubes)
  in
  (* steps of 1/4, 1/2, 1/4 in x on [0, 3), 0 elsewhere: equal values on
     separated intervals *)
  let steps =
    Formula.or_
      [
        Formula.and_ [ ge x0 (c "0"); lt x0 (c "1"); le (v 1) (c "1/4") ];
        Formula.and_ [ ge x0 (c "1"); lt x0 (c "2"); le (v 1) (c "1/2") ];
        Formula.and_ [ ge x0 (c "2"); lt x0 (c "3"); le (v 1) (c "1/4") ];
      ]
  in
  ignore (read_both "steps in one variable" ~upper:true ~nd:1 steps);
  (* two variables: tau <= x0 / 2 above the diagonal, tau <= 1/3 below, and
     a strip where the value is 1 *)
  let two =
    Formula.or_
      [
        Formula.and_ [ ge x1 x0; ge x0 (c "0"); le (Poly.scale (q "2") (v 2)) x0 ];
        Formula.and_ [ lt x1 x0; le (v 2) (c "1/3") ];
        Formula.and_ [ ge x1 (c "2"); le x1 (c "3") ];
      ]
  in
  ignore (read_both "two variables, upper" ~upper:true ~nd:2 two);
  ignore (read_both "two variables, lower" ~upper:false ~nd:2 two);
  (* the integral over a uniform draw z in [0, 1] of a function of (x, z)
     with equal values on separated regions *)
  let uz = { H.lo = Q.zero; hi = Q.one; density = Poly.one } in
  let fz =
    Formula.or_
      [
        Formula.and_ [ le x1 (c "1/2"); le (v 2) (c "1/4") ];
        Formula.and_ [ ge x1 (c "1/2"); ge x0 (c "1"); le (v 2) (c "3/4") ];
        Formula.and_ [ ge x1 (c "1/2"); lt x0 (c "1"); le (v 2) (c "1/4") ];
      ]
  in
  let plain, cubes = read_both "a function of (x, z)" ~upper:true ~nd:2 fz in
  H.simplify_pieces () := false;
  let ip = H.integrate ~n:1 uz plain in
  H.simplify_pieces () := true;
  let ic = H.integrate ~n:1 uz cubes in
  same_function "pieces as cubes, same integral" ~nd:1 ip ic;
  (* A predicate whose value is 0 (Y = Y) called beside a recursion whose
     value is exactly the bound: X(x, y) = X(y, y)/3 + X(y, x)/3 + Y/3 for
     x <> y, 1 on the diagonal, X(0, 1) = 1/2 (Feng et al. 2023, Ex. 30).
     With fresh calls to a constant-bounded callee tightened, the weakest
     leaf proves X(0, 1) <= 1/2; without, Y keeps a share of every budget and
     the bound is not proved within depth 4. *)
  let zero_call =
    "X 0.0 1.0 <= 0.5\n\
     s.t.\n\
     X (x : real) (y : real) : real =mu\n\
    \  if x != y then (1.0 / 3.0) * X y y + (1.0 / 3.0) * X y x + (1.0 / \
     3.0) * Y else 1.0;\n\
     Y : real =mu Y;\n"
  in
  (match H.solve_qfl ~itp:H.Weakest ~max_depth:12 (qfl_of zero_call) with
  | QFL.Problem.Valid ->
      check "a call to a zero-valued predicate: X(0, 1) <= 1/2 proved" true
  | _ -> check "a call to a zero-valued predicate: X(0, 1) <= 1/2 proved" false);
  (match
     H.solve_qfl ~itp:H.Weakest ~constant_calls:false ~max_depth:4
       (qfl_of zero_call)
   with
  | QFL.Problem.Valid ->
      check "without constant calls tightened: not proved within depth 4" false
  | _ -> check "without constant calls tightened: not proved within depth 4" true);
  (* The query's shape as a candidate inductive bound: a contraction
     x' = x/2 + 2 + n (n uniform on [-1/10, 1/10]) keeps [0, 10] for every
     noise, so P is 0 there; with the query region inside, P <= 1/2 on it is
     proved at depth 1 with [query_lemma]; with the region reaching below 0
     (where P is 1) the candidate is not inductive and the answer is never
     valid. *)
  let contraction lo =
    Printf.sprintf
      "Init <= 0.5\n\
       s.t.\n\
       Init : real =mu sup y. if %s <= y and y <= 2.0 then P y else 0.0;\n\
       P (x : real) : real =mu\n\
      \  if x < 0.0 or x > 10.0 then 1.0\n\
      \  else (rnd n in [-0.1, 0.1]. P (0.5 * x + 2.0 + n));\n"
      lo
  in
  (match
     H.solve_qfl ~max_depth:1 ~query_lemma_on:true ~box_integrate_on:true
       (qfl_of (contraction "1.0"))
   with
  | QFL.Problem.Valid -> check "query lemma: a contraction's safe region proved at depth 1" true
  | _ -> check "query lemma: a contraction's safe region proved at depth 1" false);
  (match
     H.solve_qfl ~max_depth:2 ~query_lemma_on:true ~box_integrate_on:true
       (qfl_of (contraction "-1.0"))
   with
  | QFL.Problem.Valid -> check "query lemma: a region reaching the failure set is not proved" false
  | _ -> check "query lemma: a region reaching the failure set is not proved" true);
  (* The exact query shortcuts against Z3 on random formulas: [satisfiable]
     (pins, one variable by roots, two or three variables by linear
     elimination) gives Z3's yes/no answer; [down_closed] holds of every
     weakest interpolant and of a graph formula never; [find_violation] on a
     cap of many pieces (asked piece by piece) agrees with the one query of
     the whole disjunction, and its model satisfies the whole query. *)
  let rnd = Random.State.make [| 20261111 |] in
  let rq () = Q.of_ints (Random.State.int rnd 9 - 4) (1 + Random.State.int rnd 3) in
  let rlin vars =
    List.fold_left
      (fun acc i -> Poly.add acc (Poly.scale (rq ()) (v i)))
      (Poly.const (rq ())) vars
  in
  let rrel () =
    match Random.State.int rnd 5 with
    | 0 -> Formula.Lt | 1 -> Formula.Le | 2 -> Formula.Gt | 3 -> Formula.Ge
    | _ -> Formula.Eq
  in
  let ratom vars =
    let p = rlin vars in
    let p =
      if Random.State.int rnd 3 = 0 then Poly.mul p (rlin [ List.hd vars ]) else p
    in
    Formula.atom p (rrel ())
  in
  let rec rform vars d =
    if d = 0 then ratom vars
    else
      match Random.State.int rnd 3 with
      | 0 -> Formula.and_ [ rform vars (d - 1); rform vars (d - 1) ]
      | 1 -> Formula.or_ [ rform vars (d - 1); rform vars (d - 1) ]
      | _ -> ratom vars
  in
  let z3_sat nvars f =
    match NraSat.sat ~nvars f with NraSat.Sat _ -> Some true | NraSat.Unsat -> Some false
    | exception NraSat.Unknown _ -> None
  in
  let agree = ref 0 and differ = ref 0 in
  for k = 0 to 239 do
    let nv = 1 + (k mod 3) in
    let vars = List.init nv Fun.id in
    let f = Formula.and_ [ rform vars 3; rform vars 2 ] in
    let f =
      if k mod 4 = 0 then
        Formula.and_ [ Formula.atom (Poly.sub (v 0) (c "1/2")) Formula.Eq; f ]
      else f
    in
    match z3_sat nv f with
    | None -> ()
    | Some b ->
        if H.satisfiable ~site:"test" ~nvars:nv f = b then incr agree
        else (
          incr differ;
          Printf.printf "  differs: %s\n" (Formula.to_string f))
  done;
  check
    (Printf.sprintf "shortcuts: satisfiable agrees with Z3 on %d random formulas" !agree)
    (!differ = 0 && !agree > 200);
  let dc_ok = ref true in
  for _ = 1 to 20 do
    (* a cap over (x, tau): tau >= linear pieces of x on a random region *)
    let cap =
      Formula.and_
        [ rform [ 0 ] 2; Formula.atom (Poly.sub (v 1) (rlin [ 0 ])) Formula.Ge ]
    in
    let chi = H.weakest_itp cap ~n:1 in
    let t = Formula.and_ [ Formula.atom (Poly.sub (v 1) (rlin [ 0 ])) Formula.Eq;
                           le (c "0") (v 1); le (v 1) (c "1") ] in
    if not (H.down_closed chi ~n:1) then dc_ok := false;
    (match z3_sat 3 (Formula.and_ [ H.rename (fun w -> if w = 1 then 2 else w) chi;
                                   le (c "0") (v 1); le (v 1) (v 2); le (v 2) (c "1");
                                   Formula.not_ chi ]) with
     | Some true -> dc_ok := false | _ -> ());
    match z3_sat 2 t with
    | Some true -> if H.down_closed t ~n:1 then dc_ok := false
    | _ -> ()
  done;
  check "shortcuts: weakest interpolants downward closed, graphs not" !dc_ok;
  let fv_ok = ref true in
  for j = 0 to 29 do
    (* a bound over (x, tau) and a cap of 20 pieces x in [i/10, (i+1)/10),
       tau = r_i: random values for j >= 20; for j < 20 the value 1 (never
       violated) except 0 on piece j, so only that piece can be violated *)
    let a = Formula.and_ [ le (c "0") (v 1); le (v 1) (rlin [ 0 ]); le (v 1) (c "1") ] in
    let value i =
      if j >= 20 then Poly.const (Q.abs (rq ()))
      else if i = j then c "0" else c "1"
    in
    let pieces =
      List.init 20 (fun i ->
          Formula.and_
            [ le (c (Printf.sprintf "%d/10" i)) (v 0);
              Formula.atom (Poly.sub (v 0) (c (Printf.sprintf "%d/10" (i + 1)))) Formula.Lt;
              Formula.atom (Poly.sub (v 1) (value i)) Formula.Eq ])
    in
    let cap = Formula.or_ pieces in
    let whole =
      Formula.and_
        [ a; H.rename (fun w -> if w = 1 then 2 else w) cap;
          le (c "0") (v 2); Formula.atom (Poly.sub (v 2) (v 1)) Formula.Lt; le (v 1) (c "1") ]
    in
    match (H.find_violation a ~na:2 cap ~n:1, z3_sat 3 whole) with
    | Some m, Some true -> if not (Formula.eval_at m whole) then fv_ok := false
    | None, Some false -> ()
    | _, None -> ()
    | _ -> fv_ok := false
  done;
  check "shortcuts: a many-piece violation check asked piece by piece agrees with the whole" !fv_ok;
  (* a partition's pieces merged by value and written compactly: every
     class denotes the union of its members, whether written as that union
     or as the complement of the other pieces; partitions of the line and
     of the plane (products of two partitions, as the budget split builds),
     values repeated across pieces *)
  (let unsat nvars f =
     match NraSat.sat ~nvars f with NraSat.Unsat -> true | _ -> false
   in
   let equiv nvars a b =
     unsat nvars (Formula.and_ [ a; Formula.not_ b ])
     && unsat nvars (Formula.and_ [ b; Formula.not_ a ])
   in
   let line var cuts =
     (* x < c0, x = c0, c0 < x < c1, ..., x > c_last *)
     let x = v var in
     let rec go prev = function
       | [] -> [ (match prev with None -> Formula.True | Some p -> Formula.atom (Poly.sub x (c p)) Formula.Gt) ]
       | k :: rest ->
           let below = Formula.atom (Poly.sub x (c k)) Formula.Lt in
           let lo = match prev with None -> Formula.True | Some p -> Formula.atom (Poly.sub x (c p)) Formula.Gt in
           Formula.and_ [ lo; below ] :: Formula.atom (Poly.sub x (c k)) Formula.Eq :: go (Some k) rest
     in
     go None cuts
   in
   let value k = { H.num = Poly.const (Q.of_ints (k mod 3) 2); den = Poly.one } in
   let classes_ok name nvars (f : H.pw) =
     let g = H.pw_group_compact f in
     let ok =
       List.for_all
         (fun (phi, (r : H.rat)) ->
           let members =
             List.filter_map
               (fun (psi, (s : H.rat)) ->
                 if Poly.equal r.num s.num && Poly.equal r.den s.den then Some psi else None)
               f
           in
           equiv nvars phi (Formula.or_ members))
         g
     in
     check (name ^ ": every compacted class is the union of its members") ok;
     check (name ^ ": at most one class per value") (List.length g <= 3)
   in
   let l1 = line 0 [ "0"; "1"; "2"; "3" ] in
   classes_ok "compact classes, line" 1 (List.mapi (fun k phi -> (phi, value k)) l1);
   let l2 = line 1 [ "0"; "1/2" ] in
   let prod = List.concat_map (fun a -> List.map (fun b -> Formula.and_ [ a; b ]) l2) l1 in
   classes_ok "compact classes, plane" 2 (List.mapi (fun k phi -> (phi, value (k * 7))) prod);
   (* a class whose union is large and whose complement is small takes the
      complement *)
   let big = List.mapi (fun k phi -> (phi, if k = 0 then value 1 else value 0)) prod in
   let g = H.pw_group_compact big in
   classes_ok "compact classes, one small class" 2 big;
   check "compact classes: the large class is written as a complement"
     (List.exists (fun (phi, _) -> match phi with Formula.Not _ -> true | _ -> false) g));
  (* the readings' answer to "is the graph of f below the cap": whenever
     f <= c holds piece by piece ([pw_leq]), the query over (x, tau, tau')
     finds no violation; on partitions of the line with values in [0, 1],
     the cap given as the graph of c (its lower reading is c) *)
  (let st = Random.State.make [| 20261113 |] in
   let cuts = [ "0"; "1/3"; "1"; "2" ] in
   let pieces () =
     let x = v 0 in
     let rec go prev = function
       | [] -> [ (match prev with None -> Formula.True | Some p -> Formula.atom (Poly.sub x (c p)) Formula.Gt) ]
       | k :: rest ->
           let lo = match prev with None -> Formula.True | Some p -> Formula.atom (Poly.sub x (c p)) Formula.Gt in
           Formula.and_ [ lo; Formula.atom (Poly.sub x (c k)) Formula.Lt ]
           :: Formula.atom (Poly.sub x (c k)) Formula.Eq :: go (Some k) rest
     in
     go None cuts
   in
   let rand_pw () : H.pw =
     List.map
       (fun phi ->
         let k = Random.State.int st 5 in
         (* constants and a linear piece, values in [0, 1] on [0, 2] *)
         let r =
           if Random.State.bool st then { H.num = Poly.const (Q.of_ints k 4); den = Poly.one }
           else { H.num = Poly.add (Poly.const (Q.of_ints k 8)) (Poly.scale (Q.of_ints 1 8) (v 0)); den = Poly.one }
         in
         (Formula.and_ [ phi; Formula.atom (v 0) Formula.Ge; Formula.atom (Poly.sub (v 0) (c "2")) Formula.Le ], r))
       (pieces ())
     @ [ (Formula.or_ [ Formula.atom (v 0) Formula.Lt; Formula.atom (Poly.sub (v 0) (c "2")) Formula.Gt ],
          { H.num = Poly.const (Q.of_ints 1 2); den = Poly.one }) ]
   in
   let agree = ref true and decided = ref 0 in
   let one : H.pw = [ (Formula.True, { H.num = Poly.one; den = Poly.one }) ] in
   for k = 1 to 40 do
     (* every other cap is 1 everywhere, which every f in [0, 1] lies below *)
     let f = rand_pw () and cp = if k mod 2 = 0 then one else rand_pw () in
     if H.pw_leq ~nvars:1 f cp then (
       incr decided;
       if H.find_violation (H.graph ~tau:1 f) ~na:2 (H.graph ~tau:1 cp) ~n:1 <> None then agree := false)
   done;
   check "below the cap by readings: never a violation the query finds" !agree;
   check "below the cap by readings: some instances decided by the readings" (!decided > 0));
  (* the coarsening of an interpolant by joins of disjuncts: the result
     contains the interpolant (chi => coarse) and stays inconsistent with the
     region above the cap; a join that would meet that region is not taken
     (the disjuncts are kept as they were) *)
  (let unsat2 f = match NraSat.sat ~nvars:2 f with NraSat.Unsat -> true | _ -> false in
   let x = v 0 and y = v 1 in
   let cube1 = Formula.and_ [ ge x (c "0"); le x (c "1"); le y (c "1") ]
   and cube2 = Formula.and_ [ ge x (c "1"); le x (c "2"); le y (c "1") ] in
   let chi = Formula.or_ [ cube1; cube2 ] in
   let b = Formula.atom (Poly.sub y (c "2")) Formula.Gt in
   let coarse = H.coarsen_merge chi b ~nvars:2 ~budget:10 in
   check "coarsen: chi => coarse" (unsat2 (Formula.and_ [ chi; Formula.not_ coarse ]));
   check "coarsen: coarse /\\ above-cap unsat" (unsat2 (Formula.and_ [ coarse; b ]));
   check "coarsen: the join is taken (y <= 1 at x = 5)"
     (Formula.eval_at [| Ran.of_q (q "5"); Ran.of_q (q "0") |] coarse);
   let cube3 = Formula.and_ [ le x (c "0"); le y (c "1") ]
   and cube4 = Formula.and_ [ ge x (c "2"); le y (c "1") ] in
   let chi' = Formula.or_ [ cube3; cube4 ] in
   let b' = Formula.and_ [ ge x (c "1/2"); le x (c "3/2"); le y (c "0") ] in
   let coarse' = H.coarsen_merge chi' b' ~nvars:2 ~budget:10 in
   check "coarsen fallback: coarse /\\ above-cap unsat" (unsat2 (Formula.and_ [ coarse'; b' ]));
   check "coarsen fallback: the original kept"
     (unsat2 (Formula.and_ [ chi'; Formula.not_ coarse' ])
     && unsat2 (Formula.and_ [ coarse'; Formula.not_ chi' ]));
   (* with the value variable (x2): two pieces of different values are
      joined over their shared region by the disjunction of their value
      conditions, below a cap of 3/4 there *)
   let unsat3 f = match NraSat.sat ~nvars:3 f with NraSat.Unsat -> true | _ -> false in
   let t = v 2 in
   let p1 = Formula.and_ [ le x (c "1"); le y (c "1"); le t (c "1/4") ]
   and p2 = Formula.and_ [ ge x (c "1"); le y (c "1"); le t (c "1/2") ] in
   let chit = Formula.or_ [ p1; p2 ] in
   let bt = Formula.and_ [ le y (c "1"); Formula.atom (Poly.sub t (c "3/4")) Formula.Gt ] in
   let coarset = H.coarsen_merge ~tau:2 chit bt ~nvars:3 ~budget:10 in
   check "coarsen tau: chi => coarse" (unsat3 (Formula.and_ [ chit; Formula.not_ coarset ]));
   check "coarsen tau: coarse /\\ above-cap unsat" (unsat3 (Formula.and_ [ coarset; bt ]));
   check "coarsen tau: the join is taken (value 1/2 at x = 0)"
     (Formula.eval_at [| Ran.of_q (q "0"); Ran.of_q (q "0"); Ran.of_q (q "2/5") |] coarset);
   (* rounding the value parts up to a ladder: a quadratic piece
      0 <= t <= x^2/4 on 0 <= x <= 1 (maximum 1/4) is rounded to t <= 1/4
      with ladder 8 (the least level above it), contains the piece and stays
      below a cap of 1/2; against a cap of 1/5 the rounding is refused and
      the piece kept *)
   let pq = Formula.and_ [ ge x (c "0"); le x (c "1"); ge t (c "0");
                           le t (Poly.scale (q "1/4") (Poly.mul x x)) ] in
   let bq = Formula.atom (Poly.sub t (c "1/2")) Formula.Gt in
   let rq, nq = H.round_values ~tau:2 pq bq ~nvars:3 ~ladder:8 in
   check "round: one cube rounded" (nq = 1);
   check "round: chi => rounded" (unsat3 (Formula.and_ [ pq; Formula.not_ rq ]));
   check "round: rounded /\\ above-cap unsat" (unsat3 (Formula.and_ [ rq; bq ]));
   check "round: the level is 1/4 (t = 1/4 at x = 0 taken, t = 3/10 not)"
     (Formula.eval_at [| Ran.of_q (q "0"); Ran.of_q (q "0"); Ran.of_q (q "1/4") |] rq
     && not (Formula.eval_at [| Ran.of_q (q "0"); Ran.of_q (q "0"); Ran.of_q (q "3/10") |] rq));
   (* with a box grid: the region 0 <= x <= 1, x^2 <= 1/2 (y free) becomes
      the box 0 <= x <= 3/4 on the grid 1/4 (sqrt(1/2) ~ 0.707), y left
      unbounded *)
   let pb = Formula.and_ [ pq; le (Poly.mul x x) (c "1/2") ] in
   let rb, nb = H.round_values ~box_grid:4 ~tau:2 pb bq ~nvars:3 ~ladder:8 in
   check "box: one cube rounded" (nb = 1);
   check "box: chi => boxed" (unsat3 (Formula.and_ [ pb; Formula.not_ rb ]));
   check "box: boxed /\\ above-cap unsat" (unsat3 (Formula.and_ [ rb; bq ]));
   check "box: x = 3/4 in, x = 4/5 out, y = 100 in"
     (Formula.eval_at [| Ran.of_q (q "3/4"); Ran.of_q (q "100"); Ran.of_q (q "0") |] rb
     && not (Formula.eval_at [| Ran.of_q (q "4/5"); Ran.of_q (q "0"); Ran.of_q (q "0") |] rb));
   (* two neighbouring boxes of one level are merged into their union *)
   let cell lo hi = Formula.and_ [ ge x (c lo); le x (c hi); ge y (c "0"); le y (c "1"); ge t (c "0"); le t (c "1/8") ] in
   let rm, _ = H.round_values ~box_grid:4 ~tau:2 (Formula.or_ [ cell "0" "1/2"; cell "1/2" "1" ]) bq ~nvars:3 ~ladder:8 in
   check "box merge: one disjunct" (match rm with Formula.Or _ -> false | _ -> true);
   check "box merge: contains both" (unsat3 (Formula.and_ [ Formula.or_ [ cell "0" "1/2"; cell "1/2" "1" ]; Formula.not_ rm ]));
   let bq' = Formula.atom (Poly.sub t (c "1/5")) Formula.Gt in
   let rq', nq' = H.round_values ~tau:2 pq bq' ~nvars:3 ~ladder:8 in
   check "round fallback: nothing rounded, the piece kept"
     (nq' = 0 && unsat3 (Formula.and_ [ rq'; Formula.not_ pq ]) && unsat3 (Formula.and_ [ pq; Formula.not_ rq' ]));
   (* random: cubes of interval constraints on a grid, each inconsistent with
      a random box above; the coarsening is always a superset and still
      disjoint from the box *)
   let st = Random.State.make [| 1113 |] in
   let ok = ref true in
   for _ = 1 to 30 do
     let rnd () = Q.of_ints (Random.State.int st 8) 2 in
     let box lo hi = Formula.and_ [ ge x (Poly.const lo); le x (Poly.const hi) ] in
     let bx = rnd () in
     let bad = Formula.and_ [ box bx (Q.add bx Q.one); ge y (c "1") ] in
     let cubes =
       List.filter_map
         (fun _ ->
           let lo = rnd () in
           let cube =
             Formula.and_ [ box lo (Q.add lo (q "1/2")); le y (c (if Random.State.bool st then "1/2" else "2")) ]
           in
           if unsat2 (Formula.and_ [ cube; bad ]) then Some cube else None)
         (List.init 6 Fun.id)
     in
     if List.length cubes >= 2 then (
       let chi = Formula.or_ cubes in
       let coarse = H.coarsen_merge chi bad ~nvars:2 ~budget:20 in
       if not (unsat2 (Formula.and_ [ chi; Formula.not_ coarse ]) && unsat2 (Formula.and_ [ coarse; bad ]))
       then ok := false)
   done;
   check "coarsen random: superset, still below the cap" !ok);
  (* closed-form integration of axis-aligned partitions against the
     decomposition: random partitions of the plane into a grid of boxes with
     constant values, integrated along one coordinate with a shift c z, z
     uniform, then the result along the other coordinate (values linear in
     the first); the two results agree at random points (boundaries
     included), and each is a partition there (exactly one piece holds) *)
  (let st = Random.State.make [| 20261113; 2 |] in
   let eval_pw (f : H.pw) env =
     match List.filter (fun (phi, _) -> Formula.eval_q env phi) f with
     | [ (_, r) ] -> Some (Q.div (Poly.eval env r.H.num) (Poly.eval env r.H.den))
     | _ -> None
   in
   let ok = ref true and fired = ref 0 in
   for trial = 1 to 12 do
     let cuts () =
       List.sort_uniq Q.compare (List.init (1 + Random.State.int st 3) (fun _ -> Q.of_ints (Random.State.int st 9) 4))
     in
     let cx = cuts () and cy = cuts () in
     let ivs cs =
       let rec go lo = function
         | [] -> [ (lo, None) ]
         | t :: rest -> (lo, Some t) :: go (Some t) rest
       in
       go None cs
     in
     let ivf w (lo, hi) =
       Formula.and_
         ((match lo with None -> [] | Some t -> [ Formula.atom (Poly.sub (Poly.var w) (Poly.const t)) Formula.Ge ])
         @ match hi with None -> [] | Some t -> [ Formula.atom (Poly.sub (Poly.var w) (Poly.const t)) Formula.Lt ])
     in
     let h =
       List.concat_map
         (fun ix ->
           List.map
             (fun iy ->
               ( Formula.and_ [ ivf 0 ix; ivf 1 iy ],
                 { H.num = Poly.const (Q.of_ints (Random.State.int st 5) 4); den = Poly.one } ))
             (ivs cy))
         (ivs cx)
     in
     let r = { H.lo = Q.of_ints (-1) 5; hi = Q.of_ints 1 5; density = Poly.const (Q.of_ints 5 2) } in
     let c = if trial mod 2 = 0 then Q.one else Q.of_ints (-3) 2 in
     let by_cad j g =
       let shift = Array.init 2 (fun i -> if i = j then Poly.add (Poly.var i) (Poly.scale c (Poly.var 2)) else Poly.var i) in
       H.integrate ~n:2 r (H.compose g shift)
     in
     match H.box_shift_integrate ~m:2 h 1 c r with
     | None -> ok := false
     | Some g1 -> (
         incr fired;
         let e1 = by_cad 1 h in
         let g2 = H.box_shift_integrate ~m:2 g1 0 c r in
         let e2 = by_cad 0 e1 in
         for _ = 1 to 40 do
           let pt = [| Q.of_ints (Random.State.int st 41 - 10) 8; Q.of_ints (Random.State.int st 41 - 10) 8 |] in
           let env w = pt.(w) in
           let agree a b =
             match (eval_pw a env, eval_pw b env) with Some x, Some y -> Q.equal x y | _ -> false
           in
           if not (agree g1 e1) then ok := false;
           match g2 with Some g2 -> if not (agree g2 e2) then ok := false | None -> ok := false
         done)
   done;
   check (Printf.sprintf "box integration agrees with the decomposition (%d of 12 fired)" !fired) !ok);
  (* inner boxes of unions of random triangles-with-a-box (a slanted facet
     and axis bounds): every box returned lies inside the union *)
  (let st = Random.State.make [| 20261113; 3 |] in
   let ok = ref true and found = ref 0 in
   for _ = 1 to 20 do
     let rq k = Q.of_ints (Random.State.int st k) 4 in
     let cube () =
       let a = Q.add Q.one (rq 4) and b = rq 8 in
       Formula.and_
         [
           Formula.atom (Poly.sub (Poly.var 0) (Poly.const (rq 4))) Formula.Ge;
           Formula.atom (Poly.sub (Poly.var 0) (Poly.const (Q.add (rq 4) (Q.of_int 2)))) Formula.Le;
           Formula.atom (Poly.sub (Poly.var 1) (Poly.const (Q.of_int 4))) Formula.Le;
           Formula.atom (Poly.sub (Poly.add (Poly.var 1) (Poly.scale a (Poly.var 0))) (Poly.const b)) Formula.Ge;
         ]
     in
     let z = Formula.or_ [ cube (); cube () ] in
     match H.inner_boxes ~nvars:2 ~grid:8 z with
     | None -> ()
     | Some bx ->
         incr found;
         (match NraSat.sat ~nvars:2 (Formula.and_ [ bx; Formula.not_ z ]) with
         | NraSat.Unsat -> ()
         | _ -> ok := false)
   done;
   check (Printf.sprintf "inner boxes lie inside the zero set (%d of 20 found)" !found) (!ok && !found > 0));
  (* a closed rectangle minus an open box, as the one-box closure of the
     learnt zero lemmas writes its region: on random rectangles and boxes
     (quarter coordinates in [0, 4]), at every point of the 1/8 grid
     shifted by 1/16 (so on no edge: the pieces agree with the difference
     up to edges, a set of measure zero), "in the rectangle and not in the
     open box" holds exactly when the point lies in some piece, and no point
     lies inside two pieces *)
  (let st = Random.State.make [| 20261114; 1 |] in
   let ok = ref true and cut = ref 0 in
   let r4 () = Q.of_ints (Random.State.int st 17) 4 in
   let pair () = let a = r4 () and b = r4 () in if Q.equal a b then (a, Q.add a (Q.of_ints 1 4)) else (Q.min a b, Q.max a b) in
   for _ = 1 to 200 do
     let a0, b0 = pair () and a1, b1 = pair () and l0, h0 = pair () and l1, h1 = pair () in
     let ps = H.rect_minus_box (l0, h0, l1, h1) (a0, b0, a1, b1) in
     if List.length ps > 1 then incr cut;
     for i = 0 to 40 do
       for k = 0 to 40 do
         let x = Q.of_ints ((2 * i) + 1) 16 and y = Q.of_ints ((2 * k) + 1) 16 in
         let inr = Q.leq a0 x && Q.leq x b0 && Q.leq a1 y && Q.leq y b1 in
         let inbox = Q.lt l0 x && Q.lt x h0 && Q.lt l1 y && Q.lt y h1 in
         let inp (x0, y0, x1, y1) = Q.leq x0 x && Q.leq x y0 && Q.leq x1 y && Q.leq y y1 in
         let strict (x0, y0, x1, y1) = Q.lt x0 x && Q.lt x y0 && Q.lt x1 y && Q.lt y y1 in
         if not (Bool.equal (inr && not inbox) (List.exists inp ps)) then ok := false;
         if List.length (List.filter strict ps) > 1 then ok := false
       done
     done
   done;
   check (Printf.sprintf "a rectangle minus an open box is the union of its pieces (%d of 200 cut)" !cut) (!ok && !cut > 0));
  (* the closure of learnt zero lemmas ([learnt_zero_closure]) against its
     contract, checked by sampling rather than by the procedure's own query:
     P(x, y) steps to P(x - z, y), z uniform on [0, 1], is 0 at x <= 0 and 1
     at x + y >= 6, so on the random unions of boxes given (quarter
     coordinates, x in [-1, 4.25], y in [0, 1.25]: below the line x + y = 6;
     half the boxes start at x = -1, since the loop reads a call outside S as
     1 even where the callee's own body is 0, so only a region reaching
     below x = 0 can close), every step from a point of S with x > 0 must
     stay in S or reach x <= 0.  At every point of the 1/32 grid shifted by 1/64 (on
     no edge of a region the loop writes) that lies in S with x > 0, and for
     four step lengths off that grid, the successor must lie in S or at
     x <= 0; a counterexample there has a neighbourhood of positive measure
     outside S, so it would refute closure.  The same sampler must reject
     a region known not to be closed (a box away from x = 0), or it checks
     nothing. *)
  (let sys, _, _ =
     H.of_qfl
       (qfl_of
          "P 1.0 0.5 <= 0.5\ns.t.\nP (x : real) (y : real) : real =mu\n\
          \  if x + y >= 6.0 then 1.0 else if x <= 0.0 then 0.0\n\
          \  else (rnd z in [0.0, 1.0]. P (x - z) y);\n")
   in
   let closed_by_sampling s =
     let ok = ref true in
     for i = -64 to 5 * 32 do
       for k = 0 to 48 do
         let x = Q.of_ints ((2 * i) + 1) 64 and y = Q.of_ints ((2 * k) + 1) 64 in
         let inside x = Formula.eval_q (fun w -> if w = 0 then x else y) s in
         if Q.gt x Q.zero && inside x then
           List.iter
             (fun z ->
               let x' = Q.sub x z in
               if not (Q.leq x' Q.zero || inside x') then ok := false)
             [ Q.of_ints 1 7; Q.of_ints 3 7; Q.of_ints 5 7; Q.of_ints 13 14 ]
       done
     done;
     !ok
   in
   let box a0 b0 a1 b1 =
     Formula.and_ [ ge (v 0) (Poly.const a0); le (v 0) (Poly.const b0); ge (v 1) (Poly.const a1); le (v 1) (Poly.const b1) ]
   in
   let sampler_rejects = not (closed_by_sampling (box (q "2") (q "3") (q "0") (q "1"))) in
   let st = Random.State.make [| 20261122 |] in
   let r4 n = Q.of_ints (Random.State.int st (n + 1)) 4 in
   let ok = ref true and answered = ref 0 in
   for _ = 1 to 12 do
     let one () =
       let a0 = if Random.State.bool st then Q.minus_one else r4 12 and a1 = r4 2 in
       box a0 (Q.add a0 (Q.add (Q.of_ints 1 4) (r4 4))) a1 (Q.add a1 (Q.add (Q.of_ints 1 4) (r4 2)))
     in
     let cubes = List.init (1 + Random.State.int st 3) (fun _ -> one ()) in
     match H.learnt_zero_closure sys 0 cubes with
     | [] -> ()
     | regions ->
         incr answered;
         List.iter (fun s -> if not (closed_by_sampling s) then ok := false) regions
   done;
   check
     (Printf.sprintf "learnt zero closure: every region answered is closed under the step (%d of 12 answered)" !answered)
     (sampler_rejects && !ok && !answered > 0));

  (* [group_cells] (packed sign vectors) against [group_cells_reference] (the
     list-based expansion it replaced): the same output, formula for formula,
     on random sign vectors -- distinct vectors over up to 70 basis
     polynomials (more than two packed words), two to four values, some
     holes; the expansion reads only the signs, so they need not be
     realisable *)
  let gc_rnd = Random.State.make [| 20261113 |] in
  let gc_same = ref true in
  for trial = 0 to 59 do
    let n = 1 + Random.State.int gc_rnd 70 in
    let polys = Array.init n (fun j -> Poly.sub (v 0) (Poly.const (Q.of_int j))) in
    let ncells = 2 + Random.State.int gc_rnd 300 in
    let seen = Hashtbl.create 64 in
    let vec () =
      let rec go k =
        let sg = Array.init n (fun _ -> Random.State.int gc_rnd 3 - 1) in
        if Hashtbl.mem seen sg && k < 20 then go (k + 1)
        else (Hashtbl.replace seen sg (); sg)
      in
      go 0
    in
    let cell_formula sg =
      Formula.and_ (Array.to_list (Array.mapi (fun j s -> Formula.atom polys.(j) (Formula.rel_of_sign s)) sg))
    in
    let nvals = 2 + Random.State.int gc_rnd 3 in
    let cells =
      List.init ncells (fun _ ->
          ( cell_formula (vec ()),
            { H.num = Poly.const (Q.of_int (Random.State.int gc_rnd nvals)); H.den = Poly.const Q.one } ))
    in
    let holes = List.init (if trial mod 3 = 0 then Random.State.int gc_rnd 5 else 0) (fun _ -> cell_formula (vec ())) in
    let a = H.group_cells ~holes cells and b = H.group_cells_reference ~holes cells in
    if not (List.length a = List.length b
            && List.for_all2 (fun (fa, ra) (fb, rb) -> Stdlib.( = ) fa fb && H.rat_equal ra rb) a b)
    then gc_same := false
  done;
  check "pieces as cubes: the packed expansion gives the reference's output on 60 random sign-vector inputs" !gc_same;
  (* the query lemma's one-step comparison: [body_gt] (the set where a
     body's value exceeds a partition f, built without the minimum's
     partition) against [body_value] read point by point.  Random bodies over
     one variable -- constants, calls of one predicate at x + c, conditionals
     on x >= t, minima and maxima, up to depth 3 -- with the predicate read as
     a random partition of [0, 4]-thresholds (constant and linear values) and
     a random partition f; at every point of a 1/8 grid shifted by 1/16 a
     point lies in some formula of [body_gt] exactly when the value exceeds f
     there, and [body_gt] is empty exactly when [pw_leq] holds of the
     partition [body_value] builds *)
  (let st = Random.State.make [| 20261114; 2 |] in
   let q4 () = Q.of_ints (Random.State.int st 17) 4 in
   let x0 = v 0 in
   let partition ~linear =
     let a = q4 () and b = q4 () in
     let t1 = Q.min a b and t2 = Q.max a b in
     let value () =
       if linear && Random.State.bool st then
         { H.num = Poly.add (Poly.scale (Q.of_ints (Random.State.int st 3) 8) x0) (Poly.const (q4 ())); H.den = Poly.one }
       else H.rconst (Q.of_ints (Random.State.int st 5) 4)
     in
     [
       (Formula.atom (Poly.sub x0 (Poly.const t1)) Formula.Lt, value ());
       (Formula.and_ [ Formula.atom (Poly.sub x0 (Poly.const t1)) Formula.Ge; Formula.atom (Poly.sub x0 (Poly.const t2)) Formula.Lt ], value ());
       (Formula.atom (Poly.sub x0 (Poly.const t2)) Formula.Ge, value ());
     ]
   in
   let rec body d =
     match if d = 0 then Random.State.int st 3 else Random.State.int st 6 with
     | 0 -> H.BTop
     | 1 -> H.BBot
     | 2 -> H.BCall (0, [| Poly.add x0 (Poly.const (Q.of_ints (Random.State.int st 5 - 2) 2)) |])
     | 3 -> H.BIte (Formula.atom (Poly.sub x0 (Poly.const (q4 ()))) Formula.Ge, body (d - 1), body (d - 1))
     | 4 -> H.BAnd (body (d - 1), body (d - 1))
     | _ -> H.BOr (body (d - 1), body (d - 1))
   in
   let value_at (f : H.pw) x =
     match List.find_opt (fun (phi, _) -> Formula.eval_q (fun _ -> x) phi) f with
     | Some (_, r) -> Some (Q.div (Poly.eval (fun _ -> x) r.H.num) (Poly.eval (fun _ -> x) r.H.den))
     | None -> None
   in
   let ok = ref true and nonempty = ref 0 and empty = ref 0 in
   for _ = 1 to 60 do
     let gz = [| partition ~linear:true |] and f = partition ~linear:true and b = body 3 in
     let gt = H.body_gt gz 1 b f and bv = H.body_value gz 1 b in
     if gt = [] then incr empty else incr nonempty;
     if not (Bool.equal (gt = []) (H.pw_leq ~nvars:1 bv f)) then ok := false;
     for i = -8 to 40 do
       let x = Q.of_ints ((2 * i) + 1) 16 in
       match (value_at bv x, value_at f x) with
       | Some a, Some c ->
           if not (Bool.equal (List.exists (Formula.eval_q (fun _ -> x)) gt) (Q.gt a c)) then ok := false
       | _ -> ok := false
     done
   done;
   check
     (Printf.sprintf "query lemma: the set above f by body_gt is the one body_value gives (%d empty, %d not, of 60)" !empty !nonempty)
     (!ok && !empty > 0 && !nonempty > 0));
  (* the integral over the faces of a linear arrangement is the
     decomposition's function: random partitions of (x0, x1, z) by linear
     atoms (some in z, some not), random values linear in (x0, x1, z), a
     uniform or a linear density; both integrals evaluated at grid points,
     many of them on the arrangement's lower-dimensional faces *)
  (let st = Random.State.make [| 20261128; 7 |] in
   let ri k = Random.State.int st (2 * k + 1) - k in
   let lin ~z =
     Poly.add
       (Poly.add (Poly.scale (Q.of_int (ri 2)) (Poly.var 0)) (Poly.scale (Q.of_int (ri 2)) (Poly.var 1)))
       (Poly.add
          (if z then Poly.scale (Q.of_int (1 + Random.State.int st 2) |> fun c -> if Random.State.bool st then c else Q.neg c) (Poly.var 2) else Poly.zero)
          (Poly.const (Q.of_ints (ri 4) 4)))
   in
   let atom () =
     let p = lin ~z:(Random.State.int st 3 > 0) in
     let rel = match Random.State.int st 3 with 0 -> Formula.Lt | 1 -> Formula.Le | _ -> Formula.Eq in
     Formula.atom p rel
   in
   let value () =
     { H.num = (if Random.State.bool st then Poly.const (Q.of_ints (Random.State.int st 5) 4) else lin ~z:true); den = Poly.one }
   in
   let eval_pw (f : H.pw) env =
     match List.filter (fun (phi, _) -> Formula.eval_q env phi) f with
     | [ (_, r) ] -> Some (Q.div (Poly.eval env r.H.num) (Poly.eval env r.H.den))
     | _ -> None
   in
   let ok = ref true and fired = ref 0 and points = ref 0 in
   for _ = 1 to 25 do
     let a1 = atom () and a2 = atom () and a3 = atom () in
     let f =
       [
         (a1, value ());
         (Formula.and_ [ Formula.not_ a1; a2 ], value ());
         (Formula.and_ [ Formula.not_ a1; Formula.not_ a2; a3 ], value ());
         (Formula.and_ [ Formula.not_ a1; Formula.not_ a2; Formula.not_ a3 ], value ());
       ]
     in
     let r =
       if Random.State.bool st then { H.lo = Q.zero; hi = Q.one; density = Poly.one }
       else { H.lo = Q.of_int (-1); hi = Q.one; density = Poly.add (Poly.var 2) Poly.one }
     in
     match H.integrate_linear_cells ~n:2 r f with
     | None -> ok := false
     | Some g ->
         incr fired;
         H.integrate_linear_cells_flag () := false;
         let e = H.integrate_whole_given ~n:2 r f in
         for i = -4 to 4 do
           for j = -4 to 4 do
             let pt = [| Q.of_ints i 4; Q.of_ints j 4 |] in
             let env w = pt.(w) in
             incr points;
             match (eval_pw g env, eval_pw e env) with
             | Some x, Some y -> if not (Q.equal x y) then ok := false
             | _ -> ok := false
           done
         done
   done;
   check
     (Printf.sprintf "linear-cell integration agrees with the decomposition (%d of 25 fired, %d points)" !fired !points)
     (!ok && !fired = 25));
  (* the constant-root bracket checks its stand-in on the whole base cell:
     the piece x - z on the sector sqrt 2 < z < x (and x - 1 < z), 0
     elsewhere, under z ~ U[1, 2].  For x in (sqrt 2, 2) the exact integral
     is (x - sqrt 2)^2 / 2.  The lower end sqrt 2 is replaced by a rational
     r0 just above it, which lies in the sector at the base cell's sample but
     not for x in (sqrt 2, r0], where integrating the polynomial from r0 to x
     gives (r0 - x)^2 / 2, far above the exact value: both results must
     bracket the exact value at every point, and still be within 2^-19 of
     it away from sqrt 2 (the cell is split, not refused) *)
  (let x = Poly.var 0 and z = Poly.var 1 in
   let sector =
     Formula.and_
       [
         Formula.atom (Poly.sub (Poly.mul z z) (Poly.const (Q.of_int 2))) Formula.Gt;
         Formula.atom (Poly.sub z x) Formula.Lt;
         Formula.atom (Poly.sub (Poly.sub x z) Poly.one) Formula.Lt;
       ]
   in
   let f =
     [
       (sector, { H.num = Poly.sub x z; den = Poly.one });
       (Formula.not_ sector, { H.num = Poly.zero; den = Poly.one });
     ]
   in
   let r = { H.lo = Q.one; hi = Q.of_int 2; density = Poly.one } in
   let eval_pw (g : H.pw) pt =
     let env _ = pt in
     match List.filter (fun (phi, _) -> Formula.eval_q env phi) g with
     | [ (_, v) ] -> Some (Q.div (Poly.eval env v.H.num) (Poly.eval env v.H.den))
     | _ -> None
   in
   (* sqrt 2 lies in (s_lo, s_hi) *)
   let s_lo = Q.of_string "141421356237/100000000000"
   and s_hi = Q.of_string "141421356238/100000000000" in
   let exact_lo x = if Q.leq x s_hi then Q.zero else Q.div (Q.mul (Q.sub x s_hi) (Q.sub x s_hi)) (Q.of_int 2)
   and exact_hi x = if Q.leq x s_lo then Q.zero else Q.div (Q.mul (Q.sub x s_lo) (Q.sub x s_lo)) (Q.of_int 2) in
   let points =
     List.map Q.of_string
       [ "1"; "6/5"; "707/500"; "7071067812/5000000000"; "14142135625/10000000000"; "1414214/1000000";
         "141422/100000"; "283/200"; "3/2"; "19/10" ]
   in
   let tol = Q.div Q.one (Q.of_int (1 lsl 19)) in
   H.bracket_width () := Some (Q.div Q.one (Q.of_int (1 lsl 20)));
   let run side = try Ok (H.integrate_whole_given ~side ~n:1 r f) with H.Unknown m -> Error m in
   let lower = run `Lower and upper = run `Upper in
   H.bracket_width () := None;
   match (lower, upper) with
   | Ok lower, Ok upper ->
       let bad = ref [] in
       List.iter
         (fun p ->
           match (eval_pw lower p, eval_pw upper p) with
           | Some l, Some u ->
               if Q.gt l (exact_hi p) || Q.lt u (exact_lo p) then bad := Q.to_string p :: !bad;
               if Q.geq p (Q.of_string "3/2")
                  && (Q.lt l (Q.sub (exact_lo p) tol) || Q.gt u (Q.add (exact_hi p) tol))
               then bad := ("loose at " ^ Q.to_string p) :: !bad
           | _ -> bad := ("no value at " ^ Q.to_string p) :: !bad)
         points;
       check
         (Printf.sprintf "bracketed root sector with an x-dependent other end is bounded on both sides at %d points%s"
            (List.length points)
            (if !bad = [] then "" else " (wrong at " ^ String.concat ", " (List.rev !bad) ^ ")"))
         (!bad = [])
   | Error m, _ | _, Error m -> check ("bracketed root sector with an x-dependent other end: refused (" ^ m ^ ")") false);
  (* the seed check's step verdict: a proof step only when the refinement
     succeeded with no previous-frame bound changed *)
  let sv = MuCyc.StochasticHornSearch.seed_step_verdict in
  check "seed verdict: success with the previous frame unchanged is accepted"
    (String.equal (sv ~success:true ~result:"success" ~changed:[]) "ACCEPTED-AS-PROOF");
  check "seed verdict: success with a previous frame changed is not a proof"
    (String.equal (sv ~success:true ~result:"success" ~changed:[ "P" ])
       "NOT A PROOF: previous frame changed (P)");
  check "seed verdict: a failure or unknown is not a proof"
    (String.starts_with ~prefix:"NOT A PROOF"
       (sv ~success:false ~result:"unknown: budget" ~changed:[])
    && String.starts_with ~prefix:"NOT A PROOF" (sv ~success:false ~result:"failure" ~changed:[]));
  Printf.printf "DONE %d failures of %d checks\n" !failures !checks;
  exit (if !failures = 0 then 0 else 1)
