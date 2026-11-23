(* Does the re-ask of an undecided MuStrat strategy check with Z3's rule
   transformations on keep its contract: only a win is read from it?

   Checked here:
   - the Spacer configuration refuses [xform_options] unless the solver is
     verdict-only (nothing read back), and refuses an unknown transformation;
   - the shipped re-ask solver ([config/solver/gspacer_inline_verdict.json])
     answers a satisfiable CHC (the query not derivable, a win) with [Sat] and
     an empty map, and an unsatisfiable one (the query derivable, a
     counter-play) with [Unsat None]: no derivation read through the
     transformed rules leaves the solver;
   - [MuStrat.ReaskInline.won], the reading MuStrat applies to the re-ask, is
     true for a win and false for everything else: a counter-play with a
     derivation, an unsatisfiable answer without one, [Unknown], [Timeout], an
     error and an ordinary exception;
   - MuStrat's shipped configuration loads with the re-ask off and its solver
     resolved.

   Build and run from the repository root with
     dune build test/reask_inline.exe && ./_build/default/test/reask_inline.exe *)

open Core

let ok = ref 0
let bad = ref 0

let expect label b =
  if b then (
    incr ok;
    printf "ok   %s\n" label)
  else (
    incr bad;
    printf "FAIL %s\n" label)

let fixture text =
  let file = Filename_unix.temp_file "reask_inline" ".smt2" in
  Out_channel.write_all file ~data:text;
  let pcsp =
    PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:false file
  in
  Sys_unix.remove file;
  pcsp

(* A chain of predicates with linear steps and a nonlinear join, so that the
   transformations have rules to inline.  [bad] decides the goal: [x >= 0]
   holds of every derivable [Q] (not derivable, a win), [x >= 1] does not
   ([Q 0] is derivable, a counter-play). *)
let chc ~bad =
  fixture
    (sprintf
       "(set-logic HORN)\n\
        (declare-fun P (Int) Bool)\n\
        (declare-fun D1 (Int) Bool)\n\
        (declare-fun D2 (Int) Bool)\n\
        (declare-fun Q (Int) Bool)\n\
        (assert (P 0))\n\
        (assert (forall ((x Int)) (=> (and (P x) (< x 10)) (P (+ x 1)))))\n\
        (assert (forall ((x Int)) (=> (>= x 0) (D1 x))))\n\
        (assert (forall ((x Int)) (=> (<= x 20) (D2 x))))\n\
        (assert (forall ((x Int)) (=> (and (P x) (D1 x) (D2 x)) (Q x))))\n\
        (assert (forall ((x Int)) (=> (Q x) (>= x %d))))\n\
        (check-sat)\n"
       (if bad then 1 else 0))

let spacer_of_json obj =
  match SPACER.Config.of_yojson obj with
  | Ok cfg -> SPACER.Config.instantiate_ext_files cfg
  | Error msg -> Or_error.error_string msg

let spacer_file file =
  match Yojson.Safe.from_file file with
  | `List [ `String _; obj ] -> Or_error.ok_exn (spacer_of_json obj)
  | _ -> failwith (file ^ ": not a [name, config] pair")

let () =
  let open Yojson.Safe in
  let cfg fields = `Assoc fields in
  let xf l = ("xform_options", `List (List.map l ~f:(fun s -> `String s))) in
  expect "xform_options without verdict_only refused"
    (Result.is_error (spacer_of_json (cfg [ xf [ "inline_eager" ] ])));
  expect "xform_options with cex_needed refused"
    (Result.is_error
       (spacer_of_json
          (cfg
             [ xf [ "inline_eager" ]; ("verdict_only", `Bool true);
               ("cex_needed", `Bool true) ])));
  expect "xform_options with solution_needed refused"
    (Result.is_error
       (spacer_of_json
          (cfg
             [ xf [ "slice" ]; ("verdict_only", `Bool true);
               ("solution_needed", `Bool true) ])));
  expect "an unknown transformation refused"
    (Result.is_error
       (spacer_of_json (cfg [ xf [ "bogus" ]; ("verdict_only", `Bool true) ])));
  expect "verdict_only with inline_eager accepted"
    (Result.is_ok
       (spacer_of_json
          (cfg [ xf [ "inline_eager" ]; ("verdict_only", `Bool true) ])));
  let module V = SPACER.Solver.Make (struct
    let config = spacer_file "./config/solver/gspacer_inline_verdict.json"
  end) in
  let module C = SPACER.Solver.Make (struct
    let config = spacer_file "./config/solver/gspacer_cex.json"
  end) in
  let win = chc ~bad:false and loss = chc ~bad:true in
  let solve (module S : SPACER.Solver.SolverType) p () =
    Or_error.map (S.solve ~timeout:(Some 20) p) ~f:(fun sol -> (sol, -1))
  in
  let v = (module V : SPACER.Solver.SolverType)
  and c = (module C : SPACER.Solver.SolverType) in
  expect "verdict-only solver: a win is Sat with an empty map"
    (match solve v win () with
    | Ok (PCSP.Problem.Sat m, _) -> Map.Poly.is_empty m
    | _ -> false);
  expect "verdict-only solver: a counter-play is Unsat with no derivation"
    (match solve v loss () with
    | Ok (PCSP.Problem.Unsat None, _) -> true
    | _ -> false);
  expect "control: the ordinary check solver gives the counter-play's derivation"
    (match solve c loss () with
    | Ok (PCSP.Problem.Unsat (Some (PCSP.Problem.Formula _)), _) -> true
    | _ -> false);
  expect "won: the re-ask's win is read" (MuStrat.ReaskInline.won (solve v win));
  expect "won: the re-ask's counter-play is discarded"
    (not (MuStrat.ReaskInline.won (solve v loss)));
  expect "won: a counter-play with a derivation is discarded"
    (not (MuStrat.ReaskInline.won (solve c loss)));
  let stub r () = Ok (r, -1) in
  List.iter
    [
      ("Unsat None", PCSP.Problem.Unsat None);
      ("Unknown", PCSP.Problem.Unknown);
      ("Timeout", PCSP.Problem.Timeout);
    ]
    ~f:(fun (label, r) ->
      expect ("won: " ^ label ^ " is discarded")
        (not (MuStrat.ReaskInline.won (stub r))));
  expect "won: an error is discarded"
    (not (MuStrat.ReaskInline.won (fun () -> Or_error.error_string "e")));
  expect "won: an ordinary exception is discarded"
    (not (MuStrat.ReaskInline.won (fun () -> failwith "conversion")));
  expect "won: a stub win is read"
    (MuStrat.ReaskInline.won (stub (PCSP.Problem.Sat Map.Poly.empty)));
  (match from_file "./config/solver/mustrat.json" with
  | `List [ `String _; obj ] -> (
      match MuStrat.Config.of_yojson obj with
      | Ok cfg -> (
          match MuStrat.Config.instantiate_ext_files cfg with
          | Ok cfg ->
              expect "mustrat.json: the re-ask is off by default"
                (not cfg.reask_undecided_check_inline);
              expect "mustrat.json: the re-ask solver is resolved"
                (match cfg.reask_inline_chc_solver with
                | Common.Util.ExtFile.Instance _ -> true
                | _ -> false)
          | Error e -> expect ("mustrat.json loads: " ^ Error.to_string_hum e) false)
      | Error msg -> expect ("mustrat.json parses: " ^ msg) false)
  | _ -> expect "mustrat.json is a [name, config] pair" false);
  printf "%d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
