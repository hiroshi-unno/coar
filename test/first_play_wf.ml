(* With MuStrat's [first_play_wf_resynthesis], a ranking refinement whose
   re-synthesis attempts over all the counter-plays of a check fail asks the
   same attempts over the first play alone, before the form with disjoined
   pieces.  Two things are checked.

   1. The gate [MuStrat.Solver.FirstPlayWf.asks], over every combination of
      its inputs, against an independent reference: the first play alone is
      asked exactly when the field and re-synthesis are on, there are a first
      play and a further one, and the build over all the plays declared a
      [WF] copy.  A mutant that ignores the [WF] copies must be told apart.

   2. The fact the field rests on, on a real-valued contraction (a water tank
      whose controller may add 1/10 or not; the regions are those the play
      generalisation builds for one ranked key):
        R1: 0 <= x < 1/10,    y = 1/10 + 0.9635 x   (inflow, below the band)
        R2: 1/10 <= x <= 2/5, y = 0.9635 x          (no inflow, in the band)
        R3: 1/10 <= x <= 2/5, y = 1/10 + 0.9635 x   (inflow, in the band)
      The first play took only inflow moves, so its regions are R1 and R3;
      a further play, found by blocking the first one's exits, took the
      no-inflow move too.  R1 u R2 holds an infinite chain (R1 lifts x into
      the band, R2 walks it back below 1/10 in finitely many steps), so no
      well-founded relation contains all three and a bounded attempt over
      them can only run out of its budget; R1 u R3 is ranked by
      5 - 12 x (each step adds at least 1/10 - 0.0365 * 2/5 > 1/12), and
      PCSat finds a relation for it.  So the attempts over all the plays fail
      and the same attempts over the first play alone succeed.

   Run from the repository root (the configuration names nested files by
   relative path):
     dune build test/first_play_wf.exe && ./_build/default/test/first_play_wf.exe *)

open Core

let ok = ref 0
let bad = ref 0

let report name cond detail =
  if cond then incr ok
  else (
    incr bad;
    printf "VIOLATION %s: %s\n%!" name detail)

(* the gate as specified, written independently of the solver's *)
let reference ~enabled ~resynthesise ~first_plays ~extra_plays ~wf_copies =
  if not enabled then false
  else if not resynthesise then false
  else if first_plays = 0 then false
  else if extra_plays = 0 then false
  else not (wf_copies = 0)

let mutant ~enabled ~resynthesise ~first_plays ~extra_plays ~wf_copies:_ =
  enabled && resynthesise && first_plays > 0 && extra_plays > 0

let check_gate () =
  let differs_from_mutant = ref false in
  List.iter [ false; true ] ~f:(fun enabled ->
      List.iter [ false; true ] ~f:(fun resynthesise ->
          List.iter [ 0; 1 ] ~f:(fun first_plays ->
              List.iter [ 0; 1; 2 ] ~f:(fun extra_plays ->
                  List.iter [ 0; 1; 3 ] ~f:(fun wf_copies ->
                      let got =
                        MuStrat.Solver.FirstPlayWf.asks ~enabled ~resynthesise
                          ~first_plays ~extra_plays ~wf_copies
                      in
                      let want =
                        reference ~enabled ~resynthesise ~first_plays
                          ~extra_plays ~wf_copies
                      in
                      if
                        Bool.( <> ) want
                          (mutant ~enabled ~resynthesise ~first_plays
                             ~extra_plays ~wf_copies)
                      then differs_from_mutant := true;
                      report "gate" (Bool.equal got want)
                        (sprintf
                           "enabled=%b resynthesise=%b first=%d extra=%d \
                            wf=%d: got %b"
                           enabled resynthesise first_plays extra_plays
                           wf_copies got))))));
  report "mutant ignoring WF copies told apart" !differs_from_mutant ""

let problem_of text =
  let file = Filename_unix.temp_file "first_play_wf" ".smt2" in
  Out_channel.write_all file ~data:text;
  let pcsp =
    PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:false file
  in
  Sys_unix.remove file;
  pcsp

let region lo lo_strict hi inflow =
  sprintf
    "(assert (forall ((x Real) (y Real)) (=> (and (%s %s x) (%s x %s) (= y \
     %s)) (W x y))))\n"
    (if lo_strict then "<" else "<=")
    lo
    (if String.equal hi "0.1" then "<" else "<=")
    hi
    (if inflow then "(+ 0.1 (* 0.9635 x))" else "(* 0.9635 x)")

let r1 = region "0.0" false "0.1" true
let r2 = region "0.1" false "0.4" false
let r3 = region "0.1" false "0.4" true
let wrap body =
  "(set-logic HORN)\n(declare-wfp W (Real Real) Bool)\n" ^ body ^ "(check-sat)\n"

let () =
  check_gate ();
  let cfg =
    match
      PCSPSolver.Config.load_ext_file
        (Common.Util.ExtFile.Filename
           (match Sys.get_argv () with
           | [| _; path |] -> path
           | _ -> "./config/solver/pcsat_mustrat.json"))
    with
    | Ok c -> Common.Util.ExtFile.unwrap_or_abort c
    | Error e -> failwith (Error.to_string_hum e)
  in
  let module S = PCSPSolver.Solver.Make (struct
    let config = cfg
  end) in
  let run name budget text =
    let t0 = Time_float.now () in
    let r = S.solve ~timeout:(Some budget) (problem_of text) in
    let secs = Time_float.Span.to_sec (Time_float.diff (Time_float.now ()) t0) in
    let verdict =
      match r with
      | Ok (PCSP.Problem.Sat _, _) -> "sat"
      | Ok (PCSP.Problem.Timeout, _) -> "timeout"
      | Ok (sol, _) -> PCSP.Problem.str_of_sol_with_witness sol
      | Error e -> "error " ^ Error.to_string_hum e
    in
    printf "%s: %s in %.1f s (budget %d s)\n%!" name verdict secs budget;
    verdict
  in
  let v = run "all plays' regions (R1, R2, R3)" 3 (wrap (r1 ^ r2 ^ r3)) in
  report "all plays' regions not solved" (not (String.equal v "sat")) v;
  let v = run "first play's regions (R1, R3)" 60 (wrap (r1 ^ r3)) in
  report "first play's regions solved" (String.equal v "sat") v;
  printf "first_play_wf: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
