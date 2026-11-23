(* Do the external-solver wrappers turn each answer their tool can print into
   the right verdict, and everything else into an error rather than a verdict
   or a crash?

   usage: wrapper_answers.exe ROOT [MAIN_EXE]
   ROOT is the repository root (absolute); MAIN_EXE defaults to
   ROOT/_build/default/main.exe.  Needs main.exe and
   test/external_paths/optimathsat_output.exe built.  Prints one line per
   case, a count, and DONE when every case matches; exits 1 otherwise.

   No real solver runs: each case puts a stand-in that prints a fixed text in
   the working directory ([Stand_in.run]), so this checks the reading of an
   answer, never the answer, and whether the real tool prints exactly these
   words is a separate question.

   hoice: main.exe -c config/solver/hoice.json -p chc on a tracked CHC file.
   Each of HoIce's four verdict words, a warning block before a verdict, and
   outputs that must be errors -- empty output, an error report with and
   without a verdict after it (the failed command may have been an
   assertion), an unrecognised word, and a verdict with a non-zero exit.  An
   error is main.exe's one-line "error:" report with exit 1; a backtrace is a
   crash and fails the case.  HoIce's "unknown" and an empty output used to
   end the run with an uncaught Failure.

   optimathsat: optimathsat_output.exe, which minimises 0 subject to nothing
   and prints "unsat" whenever [OptiMathSAT.Solver.minimize] answers [None].
   "unknown" must be [None], as "unsat" is, and an unrecognised first line an
   error.  OptiMathSAT's "unknown" used to raise Failure "unknown" out of the
   QFL distance check, whose caller reads [None] as the question left
   unsettled.

   The TRecS and HorSat2 wrappers have stand-in checks of their own
   (trecs_output.exe, horsat2_output.exe). *)

let contains s sub =
  let n = String.length s and m = String.length sub in
  let rec go i = i + m <= n && (String.sub s i m = sub || go (i + 1)) in
  go 0

let first_line s =
  match String.index_opt s '\n' with Some i -> String.sub s 0 i | None -> s

let () =
  if Array.length Sys.argv < 2 then (
    prerr_endline "usage: wrapper_answers.exe ROOT [MAIN_EXE]";
    exit 2);
  let root = Sys.argv.(1) in
  let path = Filename.concat root in
  let main =
    if Array.length Sys.argv > 2 then Sys.argv.(2)
    else path "_build/default/main.exe"
  in
  let omt = path "_build/default/test/external_paths/optimathsat_output.exe" in
  let chc = path "benchmarks/CHC/simple/define_fun_rec_sat.smt2" in
  List.iter
    (fun f ->
      if not (Sys.file_exists f) then (
        Printf.printf "missing %s\n" f;
        exit 2))
    [ main; omt; chc ];
  let cases = ref 0 and failures = ref 0 in
  (* the verdict is the first line of standard output; "error" is exit 1 with
     an "error:" line on standard error and no backtrace *)
  let check name ~tool ~output ~code ~expected command =
    let r = Stand_in.run ~tool ~output ~code command in
    let crashed =
      contains r.stderr "Uncaught exception" || contains r.stderr "Fatal error"
    in
    let got =
      if crashed then Printf.sprintf "crash (%s)" r.status
      else if r.status = "exit 1" && contains r.stderr "error:" then "error"
      else first_line r.stdout
    in
    incr cases;
    if got = expected then Printf.printf "ok    %s: %s\n" name expected
    else (
      incr failures;
      Printf.printf "FAIL  %s: expected %s, got %s\n" name expected got)
  in
  let hoice name output ?(code = 0) expected =
    check ("hoice " ^ name) ~tool:"hoice" ~output ~code ~expected
      [| main; "-c"; path "config/solver/hoice.json"; "-p"; "chc"; chc |]
  in
  hoice "sat" "sat\n" "sat";
  hoice "unsat" "unsat\n" "unsat";
  hoice "unknown" "unknown\n" "unknown";
  hoice "timeout" "timeout\n" "timeout";
  hoice "warning-then-unsat" "; |===| Warning:\n; some warning\n; |===|\nunsat\n"
    "unsat";
  hoice "empty" "" "error";
  hoice "error-report" "(error \"\n  parse error\n\")\n" "error";
  hoice "error-then-sat" "(error \"\n  unknown command\n\")\nsat\n" "error";
  hoice "unrecognised" "satisfiable\n" "error";
  hoice "sat-exit-1" "sat\n" ~code:1 "error";
  let omt_case name output expected =
    check ("optimathsat " ^ name) ~tool:"optimathsat.exe" ~output ~code:0
      ~expected [| omt |]
  in
  omt_case "unknown" "unknown\n" "unsat";
  omt_case "unsat" "unsat\n" "unsat";
  omt_case "unrecognised" "maybe\n" "error: maybe";
  Printf.printf "%d of %d cases match\n" (!cases - !failures) !cases;
  if !failures = 0 then print_endline "DONE" else exit 1
