(* Is cvc5's answer read past the positioned warnings it prints before it?

   cvc5 1.4.2, given a text with no [(set-logic ...)], prints four lines of
   the shape [FILE:1.2: MESSAGE] on standard error before its answer, and the
   answer reader merges standard error into the output.  Pinned in both
   directions: a text with a [set-logic] classifies as it did, a text without
   one now classifies by its answer line rather than as an error, and a line
   that is not a positioned warning is still not skipped.  The second half
   asks the cvc5 in the working directory (run from the repository root, like
   every test that asks cvc5). *)
open Core
module C = Cvc5.Cvc5Validity

let checks = ref 0
let failures = ref 0

let check name condition =
  incr checks;
  if not condition then (
    incr failures;
    eprintf "FAIL: %s\n%!" name)

let warning file =
  List.map
    [
      "No set-logic command was given before this point.";
      "cvc5 will make all theories available.";
      "Consider setting a stricter logic for (likely) better performance.";
      "To suppress this warning in the future use (set-logic ALL).";
    ]
    ~f:(fun m -> sprintf "%s:1.2: %s" file m)

let named o = C.outcome_name o

let expect name ~status lines want =
  let got = C.classify ~status lines in
  check
    (sprintf "%s: %s (got %s)" name (named want) (named got))
    (String.equal (named got) (named want))

let () =
  let w = warning "temp_ladder_cvc5_p3377_0.smt2" in
  (* with a set-logic: as before *)
  expect "unsat alone" ~status:(Some 0) [ "unsat" ] C.Unsat;
  expect "sat alone" ~status:(Some 0) [ "sat" ] C.Sat;
  expect "unknown alone" ~status:(Some 0) [ "unknown" ] C.Unknown;
  expect "unsat with a non-zero exit" ~status:(Some 1) [ "unsat" ] C.Other_error;
  expect "a parse error" ~status:(Some 1)
    [ "(error \"Parse Error: f.smt2:3.7: Symbol 'frobnicate' not declared\")" ]
    C.Parse_error;
  expect "nothing printed" ~status:(Some 0) [] C.No_output;
  (* without a set-logic: the answer after the warning *)
  expect "warning then unsat" ~status:(Some 0) (w @ [ "unsat" ]) C.Unsat;
  expect "warning then sat" ~status:(Some 0) (w @ [ "sat" ]) C.Sat;
  expect "warning then unknown" ~status:(Some 0) (w @ [ "unknown" ]) C.Unknown;
  expect "warning then a parse error" ~status:(Some 1)
    (w @ [ "(error \"Parse Error: f.smt2:3.7: bad\")" ])
    C.Parse_error;
  expect "warning only" ~status:(Some 0) w C.No_output;
  expect "warning then unsat with a non-zero exit" ~status:(Some 1)
    (w @ [ "unsat" ]) C.Other_error;
  (* not positioned warnings: still read as the first line *)
  expect "an unrecognised first line" ~status:(Some 0)
    [ "something else"; "unsat" ] C.Other_error;
  expect "a colon without a position" ~status:(Some 0)
    [ "note: 1.2 is not a position"; "unsat" ] C.Other_error;
  expect "a path with a blank" ~status:(Some 0)
    [ "a b.smt2:1.2: x"; "unsat" ] C.Other_error;
  check "a statistics line is not a positioned warning"
    (not (C.is_location_diagnostic "resource::resourceUnitsUsed = 541"));
  check "an error is not a positioned warning"
    (not (C.is_location_diagnostic "(error \"Parse Error: f.smt2:3.7: bad\")"));
  check "a warning is one" (List.for_all w ~f:C.is_location_diagnostic);
  (* live: the same questions with and without a set-logic *)
  let body_unsat =
    "(declare-const x Int)\n(assert (> x 0))\n(assert (< x 0))\n(check-sat)\n"
  in
  let body_sat = "(declare-const x Int)\n(assert (> x 0))\n(check-sat)\n" in
  let ask name text ~proved ~first =
    let seen = ref "" in
    let p = C.unsat_within ~trace:(fun l -> seen := l) ~ms:10000 text in
    printf "%s: proved=%b first=%s\n" name p !seen;
    check
      (sprintf "%s: proved=%b, first line %s" name proved first)
      (Bool.equal p proved && String.equal !seen first)
  in
  ask "unsat with set-logic" ("(set-logic ALL)\n" ^ body_unsat) ~proved:true
    ~first:"unsat";
  ask "unsat without set-logic" body_unsat ~proved:true ~first:"unsat";
  ask "sat with set-logic" ("(set-logic ALL)\n" ^ body_sat) ~proved:false
    ~first:"sat";
  ask "sat without set-logic" body_sat ~proved:false ~first:"sat";
  printf "cvc5 answer lines: %d checks, %d failures\n%!" !checks !failures;
  if !failures <> 0 then exit 1
