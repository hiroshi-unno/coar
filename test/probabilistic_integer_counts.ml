(* Compare rational-bound cardinality against independently enumerated integers. *)
open Core
open Ast

let checks = ref 0
let failures = ref 0

let check label lower upper expected =
  incr checks;
  try
    let actual = Generator.number_of_int lower upper in
    if not (Z.equal actual expected) then (
      incr failures;
      if !failures <= 12 then
        printf "FAILED %s: got=%s expected=%s\n" label (Z.to_string actual)
          (Z.to_string expected))
  with exn ->
    incr failures;
    if !failures <= 12 then printf "FAILED %s: %s\n" label (Exn.to_string exn)

let () =
  for a = -12 to 12 do
    for b = 1 to 5 do
      for c = a to 12 do
        for d = 1 to 5 do
          let lower = Q.make (Z.of_int a) (Z.of_int b) in
          let upper = Q.make (Z.of_int c) (Z.of_int d) in
          if Q.leq lower upper then
            let expected =
              List.count (List.range (-13) 14) ~f:(fun i ->
                  Q.leq lower (Q.of_int i) && Q.leq (Q.of_int i) upper)
            in
            check "enumerated rational interval" lower upper (Z.of_int expected)
        done
      done
    done
  done;
  List.iter
    [
      "9007199254740993";
      "-9007199254740994";
      "1000000000000000000000000000000";
      "-1000000000000000000000000000000";
    ] ~f:(fun origin ->
      let z = Z.of_string origin in
      let q = Q.of_bigint z in
      check "large adjacent integers" q (Q.of_bigint (Z.succ z)) (Z.of_int 2);
      check "large fractional endpoints"
        (Q.add q (Q.of_string "1/3"))
        (Q.add q (Q.of_string "5/3"))
        Z.one);
  check "wide machine-overflow interval"
    (Q.of_string "-1000000000000000000000000000000")
    (Q.of_string "1000000000000000000000000000000")
    (Z.of_string "2000000000000000000000000000001");
  let verify label predicate =
    incr checks;
    if not predicate then (
      incr failures;
      printf "FAILED %s\n" label)
  in
  let open Ast.LogicOld in
  let real = T_real.mk_real in
  let zero = real Q.zero and two = real (Q.of_int 2) in
  List.iter
    [
      (Q.zero, Q.one);
      (Q.of_string "1/2", Q.of_string "2/3");
      (Q.of_int 2, Q.of_string "1/3");
    ]
    ~f:(fun (lower, expected) ->
      let e = [ (Set.Poly.singleton (real lower), Set.Poly.singleton two) ] in
      let model = Map.Poly.empty in
      let numerator =
        Value.real_of
          (Evaluator.eval_term (Generator.mk_int_numterm (model, e)))
      in
      let denominator =
        Value.real_of
          (Evaluator.eval_term (Generator.mk_int_denterm model zero two))
      in
      verify "constant symbolic count agrees with independent probability"
        (Q.equal (Q.div numerator denominator) expected);
      verify "numerical count agrees with independent probability"
        (Q.equal (Generator.compute_int (model, e) zero two) expected));
  let variable = Term.mk_var (Ident.Tvar "x") T_real.SReal in
  let model = Map.Poly.singleton (Ident.Tvar "x") zero in
  let refuses f =
    try
      ignore (f ());
      false
    with Generator.Integer_probability_interpolation_unsupported -> true
  in
  verify "variable numerator refuses even when integral at model"
    (refuses (fun () ->
         Generator.mk_int_numterm
           (model, [ (Set.Poly.singleton variable, Set.Poly.singleton two) ])));
  verify "variable denominator refuses even when integral at model"
    (refuses (fun () -> Generator.mk_int_denterm model variable two));
  printf "probabilistic_integer_counts: %d checks, %d failed\n" !checks
    !failures;
  if !failures <> 0 then Stdlib.exit 1
