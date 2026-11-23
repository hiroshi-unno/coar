(* Do the TRecS and Bitwuzla wrappers turn every output their tool can print
   into the right answer, and everything else into a refusal rather than a
   verdict or an exception?

   Each case feeds the wrapper's reading function ([TRecS.Solver.
   answer_of_output], [Bitwuzla.Interpolant.answer_of_output]) a fixed output
   text, so no tool runs and nothing here says that the real tool prints
   exactly these words.  The shapes covered are the ones every wrapper must
   survive: each verdict, an error line, empty output, short or truncated
   output, a verdict with a failed exit, and any other text.

   TRecS: a verdict needs a successful exit and the lines it is read from; a
   refutation without its trace is no refutation.

   Bitwuzla: [sat] is "no interpolant" whatever follows (the get-interpolant
   that follows a sat is an error); [unsat] gives an interpolant only when the
   rest reads as one formula over the shared vocabulary -- an error report, a
   truncated text, an empty one, or one naming another symbol is refused.

   Build and run with
     dune build test/wrapper_output_reading.exe && \
       ./_build/default/test/wrapper_output_reading.exe
   Prints one line per failing case, a count, and DONE; exits 1 on a failure. *)

open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let check name expected actual =
  if String.equal expected actual then incr ok
  else (
    incr bad;
    printf "FAIL %s: expected %s, got %s\n" name expected actual)

let trecs name ~exited_ok lines expected =
  let actual =
    match TRecS.Solver.answer_of_output ~exited_ok lines with
    | TRecS.Solver.Verified -> "verified"
    | Refuted cex -> "refuted " ^ cex
    | Unreadable _ -> "unreadable"
    | exception exn -> "exception " ^ Exn.to_string exn
  in
  check ("trecs " ^ name) expected actual

let header = [ "banner"; "version"; "parsed"; "header"; "header" ]

let bitwuzla name ?max_size lines expected =
  let args = [ (Ident.Tvar "x", T_int.SInt); (Ident.Tvar "y", T_int.SInt) ] in
  let actual =
    match Bitwuzla.Interpolant.answer_of_output ?max_size args lines with
    | Bitwuzla.Interpolant.Interpolant _ -> "interpolant"
    | NoInterpolant -> "no-interpolant"
    | Unavailable _ -> "unavailable"
    | exception exn -> "exception " ^ Exn.to_string exn
  in
  check ("bitwuzla " ^ name) expected actual

let () =
  trecs "verified" ~exited_ok:true (header @ [ "S : "; "x"; "trailer" ])
    "verified";
  trecs "refuted" ~exited_ok:true
    (header @ [ "The property is not satisfied."; "x"; "(f,1)(a,0)" ])
    "refuted (f,1)(a,0)";
  trecs "refuted without its trace" ~exited_ok:true
    (header @ [ "The property is not satisfied."; "x" ])
    "unreadable";
  trecs "verified with a failed exit" ~exited_ok:false
    (header @ [ "S : "; "x"; "trailer" ])
    "unreadable";
  trecs "refuted with a failed exit" ~exited_ok:false
    (header @ [ "The property is not satisfied."; "x"; "(f,1)" ])
    "unreadable";
  trecs "parse error" ~exited_ok:true [ "banner"; "version"; "Parse error" ]
    "unreadable";
  trecs "parse error, failed exit" ~exited_ok:false
    [ "banner"; "version"; "Parse error" ]
    "unreadable";
  trecs "empty" ~exited_ok:true [] "unreadable";
  trecs "empty, failed exit (a crash)" ~exited_ok:false [] "unreadable";
  trecs "short" ~exited_ok:true [ "banner"; "version"; "parsed" ] "unreadable";
  trecs "verdict line only, no trailer" ~exited_ok:true (header @ [ "S : " ])
    "unreadable";
  trecs "other text" ~exited_ok:true
    (header @ [ "Fatal error: exception Not_found"; "x"; "y" ])
    "unreadable";
  trecs "empty result line" ~exited_ok:true (header @ [ ""; "x"; "y" ])
    "unreadable";
  bitwuzla "empty" [] "unavailable";
  bitwuzla "sat" [ "sat" ] "no-interpolant";
  bitwuzla "sat, then the get-interpolant error"
    [ "sat"; "(error \"cannot get interpolant if not unsat\")" ]
    "no-interpolant";
  bitwuzla "unsat with an interpolant" [ "unsat"; "(> x 0)" ] "interpolant";
  bitwuzla "unsat with a multi-line interpolant"
    [ "unsat"; "(and (> x 0)"; "     (< y 3))" ]
    "interpolant";
  bitwuzla "unsat without an interpolant" [ "unsat" ] "unavailable";
  bitwuzla "unsat, blank interpolant" [ "unsat"; "  " ] "unavailable";
  bitwuzla "unsat, then an error"
    [ "unsat"; "(error \"interpolation not enabled\")" ]
    "unavailable";
  bitwuzla "unsat, truncated interpolant" [ "unsat"; "(and (> x 0)" ]
    "unavailable";
  bitwuzla "unsat, interpolant outside the vocabulary" [ "unsat"; "(> z 0)" ]
    "unavailable";
  bitwuzla "unsat, interpolant over the size bound" ~max_size:4
    [ "unsat"; "(> x 0)" ] "unavailable";
  bitwuzla "unknown" [ "unknown" ] "unavailable";
  bitwuzla "an error report" [ "(error \"line 3: unknown symbol\")" ]
    "unavailable";
  bitwuzla "other text" [ "Segmentation fault" ] "unavailable";
  printf "%d cases, %d failed\n" (!ok + !bad) !bad;
  if !bad > 0 then exit 1;
  print_endline "DONE"
