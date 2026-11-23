(* Exact bounded evaluation of stochastic Horn clause systems
   (MuCyc.BoundedEval): the finite-horizon values V_n(s0) = G^n(0)(s0) are
   computed exactly through the CAD elimination of the stochastic SMT engine,
   and a bound P(s0) <= p is refuted at the least n with V_n(s0) > p, never
   proved.  Checks: the values of a coin recursion read from .qhes text, of a
   draw, of max and min, and of the overview example of the stochastic Horn
   clause paper (an adversarial shift w in [0, 1/4] after a fair coin, failure
   at x >= 1: V_n(0) = 0 for n <= 4 and 1/16 from n = 5); the refutation
   depth; a strict bound; a bound equal to the least fixpoint never refuted;
   inputs outside the class declined.  Prints one line per failing check and
   "DONE <failures> failures of <checks> checks"; exit status 1 on a failure.
   Build and run with
     dune build test/bounded_eval.exe && ./_build/default/test/bounded_eval.exe *)

module B = MuCyc.BoundedEval
module P = Cad.Poly
module F = Cad.Formula

let failures = ref 0
let checks = ref 0

let check name ok =
  incr checks;
  Printf.eprintf "checked %s (%.1fs)\n%!" name (Sys.time ());
  if not ok then (
    incr failures;
    Printf.printf "FAIL %s\n%!" name)

let quiet _ = ()

let equals v q =
  match v with
  | `Rat r -> Q.equal r q
  | `Term (n, t) -> MuCyc.SsmtCad.compare_value n t q = 0
  | `Interval _ -> false

let qfl_of text =
  match QFL.Util.from_string ~print:(fun _ -> ()) text with
  | Ok [ q ] -> q
  | Ok _ -> failwith "expected one problem"
  | Error e -> failwith (Core.Error.to_string_hum e)

let of_text text = B.of_qfl (qfl_of text)

let () =
  (* a coin recursion X = 1/2 + X/2: V_n = 1 - 2^-n *)
  let sys, init, s0, _, _ =
    of_text "X <= 0.7\ns.t.\nX : real =mu 0.5 * 1.0 + 0.5 * X;\n"
  in
  check "coin V_1 = 1/2" (equals (B.value_at sys init s0 1) (Q.of_ints 1 2));
  check "coin V_2 = 3/4" (equals (B.value_at sys init s0 2) (Q.of_ints 3 4));
  check "coin V_3 = 7/8" (equals (B.value_at sys init s0 3) (Q.of_ints 7 8));
  check "coin refutes 0.7 at depth 2"
    (B.evaluate ~report:quiet ~max_depth:10 sys init s0 (Q.of_ints 7 10)
       ~strict:false
    = B.Refuted 2);
  check "coin never refutes 1 (the least fixpoint)"
    (match
       B.evaluate ~report:quiet ~max_depth:4 sys init s0 Q.one ~strict:false
     with
    | B.Unknown _ -> true
    | B.Refuted _ -> false);
  (* a draw: unif r. [r <= 1/4] = 1/4 *)
  let sys, init, s0, p, strict =
    of_text
      "X <= 0.2\ns.t.\nX : real =mu unif r. if r <= 0.25 then 1.0 else 0.0;\n"
  in
  check "draw V_1 = 1/4" (equals (B.value_at sys init s0 1) (Q.of_ints 1 4));
  check "draw refutes 0.2"
    (B.evaluate ~report:quiet ~max_depth:3 sys init s0 p ~strict = B.Refuted 1);
  (* max and min of constants *)
  let sys, init, s0, _, _ =
    of_text "X <= 0.9\ns.t.\nX : real =mu max 0.3 0.6;\n"
  in
  check "max(0.3, 0.6) = 3/5"
    (equals (B.value_at sys init s0 1) (Q.of_ints 3 5));
  let sys, init, s0, _, _ =
    of_text "X <= 0.9\ns.t.\nX : real =mu min 0.3 0.6;\n"
  in
  check "min(0.3, 0.6) = 3/10"
    (equals (B.value_at sys init s0 1) (Q.of_ints 3 10));
  (* a strict bound: X < 1/2 with X = 1/2 is refuted, X <= 1/2 is not *)
  let sys, init, s0, p, strict =
    of_text "X < 0.5\ns.t.\nX : real =mu 0.5 * 1.0;\n"
  in
  check "strict bound at the value refuted"
    (B.evaluate ~report:quiet ~max_depth:3 sys init s0 p ~strict = B.Refuted 1);
  check "non-strict bound at the value not refuted"
    (match
       B.evaluate ~report:quiet ~max_depth:3 sys init s0 p ~strict:false
     with
    | B.Unknown _ -> true
    | B.Refuted _ -> false);
  (* the overview example, built directly (the supremum has no syntax on this
     branch's reader): P(x) = ite(x >= 1, 1, rnd u in [0,1]. ite(u <= 1/2,
     sup w. ite(0 <= w <= 1/4, P(x + w), 0), 0)) *)
  let x = P.var 0 and u = P.var 1 and w = P.var 2 in
  let body =
    B.Ite
      ( F.atom (P.sub x P.one) F.Ge,
        B.Const Q.one,
        B.Rnd
          ( P.zero,
            P.one,
            B.Ite
              ( F.atom (P.sub u (P.const (Q.of_ints 1 2))) F.Le,
                B.Sup
                  (B.Ite
                     ( F.and_
                         [
                           F.atom w F.Ge;
                           F.atom (P.sub w (P.const (Q.of_ints 1 4))) F.Le;
                         ],
                       B.Call ("P", [ P.add x w ]),
                       B.Const Q.zero )),
                B.Const Q.zero ) ) )
  in
  let pr = { B.name = "P"; arity = 1; body } in
  let sys = [ pr ] and s0 = [| Q.zero |] in
  check "overview V_4(0) = 0" (equals (B.value_at sys pr s0 4) Q.zero);
  (* depth 5 has 10 quantified variables: about 85 s per evaluation on the
     2026-11-08 host, so these run only with BOUNDED_EVAL_SLOW=1 *)
  if Sys.getenv_opt "BOUNDED_EVAL_SLOW" <> None then begin
    check "overview V_5(0) = 1/16"
      (equals (B.value_at sys pr s0 5) (Q.of_ints 1 16));
    check "overview refutes 1/20 at depth 5"
      (B.evaluate ~report:quiet ~max_depth:6 sys pr s0 (Q.of_ints 1 20)
         ~strict:false
      = B.Refuted 5);
    check "overview never refutes 1/16 (the least fixpoint, equality)"
      (match
         B.evaluate ~report:quiet ~max_depth:5 sys pr s0 (Q.of_ints 1 16)
           ~strict:false
       with
      | B.Unknown _ -> true
      | B.Refuted _ -> false)
  end
  else
    check "overview V_3(0) = 0 and no refutation of 1/20 up to depth 4"
      (equals (B.value_at sys pr s0 3) Q.zero
      &&
      match
        B.evaluate ~report:quiet ~max_depth:4 sys pr s0 (Q.of_ints 1 20)
          ~strict:false
      with
      | B.Unknown _ -> true
      | B.Refuted _ -> false);
  (* integer states: P(x) = [x <= 0] + [x > 0] P(x - 1)/2 from x = 2 has the
     value 1/4, reached at depth 3; the unfolding stays on integers *)
  let countdown bound =
    Printf.sprintf
      "P 2 <= %s\n\
       s.t.\n\
       P (x : int) : real =mu\n\
      \  if x <= 0 then 1.0\n\
      \  else (rnd u in [0.0, 1.0]. if u <= 0.5 then P (x - 1) else 0.0);\n"
      bound
  in
  let sys, init, s0, p, strict = of_text (countdown "0.2") in
  check "integer countdown refutes 1/5 at depth 3"
    (B.evaluate ~report:quiet ~max_depth:5 sys init s0 p ~strict = B.Refuted 3);
  let sys, init, s0, p, strict = of_text (countdown "0.25") in
  check "integer countdown never refutes 1/4 (its value)"
    (match B.evaluate ~report:quiet ~max_depth:5 sys init s0 p ~strict with
    | B.Unknown _ -> true
    | B.Refuted _ -> false);
  check "an integer argument built from a draw is refused"
    (match
       of_text
         "P 2 <= 0.2\n\
          s.t.\n\
          P (x : int) : real =mu\n\
         \  if x <= 0 then 1.0\n\
         \  else (rnd u in [0.0, 1.0]. P (x - 1 + u));\n"
     with
    | exception B.Declined _ -> true
    | exception MuCyc.SsmtCad.Declined _ -> true
    (* the reader's sort check refuses a real draw in an integer argument
       first; the evaluator's integer-closure check is the second line *)
    | exception Common.Refusal.Refused _ -> true
    | _ -> false);
  (* an argument domain is read as 0 off the domain (an under-approximation):
     P(x) requires x >= 0 = 1/2 + P(x - 1)/2 from x = 1 has value 3/4 with the
     domain (P(-1) read as 0), so 0.7 is refuted and 3/4 is not *)
  let dom bound =
    Printf.sprintf
      "P 1.0 <= %s\n\
       s.t.\n\
       P (x : real) : real requires x >= 0.0 =mu 0.5 * 1.0 + 0.5 * P (x - 1.0);\n"
      bound
  in
  let sys, init, s0, p, strict = of_text (dom "0.7") in
  check "domain read as 0 off it: 0.7 refuted at depth 2"
    (B.evaluate ~report:quiet ~max_depth:4 sys init s0 p ~strict = B.Refuted 2);
  let sys, init, s0, p, strict = of_text (dom "0.75") in
  check "domain read as 0 off it: 3/4 not refuted"
    (match B.evaluate ~report:quiet ~max_depth:4 sys init s0 p ~strict with
    | B.Unknown _ -> true
    | B.Refuted _ -> false);
  (* outside the class: declined, never answered *)
  let declined text =
    match of_text text with exception B.Declined _ -> true | _ -> false
  in
  check "weights summing past 1 declined"
    (declined "X <= 0.5\ns.t.\nX : real =mu 0.75 * 1.0 + 0.5 * X;\n");
  check "a constant above 1 declined"
    (declined "X <= 0.5\ns.t.\nX : real =mu 2.0;\n");
  check "a greatest fixpoint declined"
    (declined "X <= 0.5\ns.t.\nX : real =nu 0.5 * X;\n");
  Printf.printf "DONE %d failures of %d checks\n" !failures !checks;
  exit (if !failures = 0 then 0 else 1)
