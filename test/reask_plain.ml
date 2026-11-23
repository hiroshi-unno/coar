(* Does the re-ask of an undecided MuStrat strategy check of the plain Spacer
   (reask_undecided_check_plain_spacer) keep its contract: a win or a
   counter-play with its derivation is read as the ordinary check's, and
   nothing else is?

   Checked here:
   - the plain Spacer ([config/solver/spacer_cex.json], MuStrat's
     [backup_chc_solver]) and the ordinary check's Spacer
     ([config/solver/gspacer_cex.json]) give the same kind of answer on a
     satisfiable CHC (the query not derivable, a win: [Sat]) and on an
     unsatisfiable one (a counter-play: [Unsat (Some (Formula _))], a
     derivation in the same form);
   - [MuStrat.ReaskInline.answer], the reading MuStrat applies to the re-ask,
     returns the answer for a win and for a counter-play with its derivation,
     and nothing for an unsatisfiable answer without one, [Unknown],
     [Timeout], an error and an ordinary exception;
   - MuStrat's shipped configuration loads with the re-ask off and its
     re-ask solver the plain Spacer.

   Build and run from the repository root with
     dune build test/reask_plain.exe && ./_build/default/test/reask_plain.exe *)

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
  let file = Filename_unix.temp_file "reask_plain" ".smt2" in
  Out_channel.write_all file ~data:text;
  let pcsp =
    PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:false file
  in
  Sys_unix.remove file;
  pcsp

(* A counter loop with a nonlinear join.  [x >= 0] holds of every derivable
   [Q] (a win); [x >= 1] does not ([Q 0] is derivable, a counter-play). *)
let chc ~bad =
  fixture
    (sprintf
       "(set-logic HORN)\n\
        (declare-fun P (Int) Bool)\n\
        (declare-fun D (Int) Bool)\n\
        (declare-fun Q (Int) Bool)\n\
        (assert (P 0))\n\
        (assert (forall ((x Int)) (=> (and (P x) (< x 10)) (P (+ x 1)))))\n\
        (assert (forall ((x Int)) (=> (<= x 20) (D x))))\n\
        (assert (forall ((x Int)) (=> (and (P x) (D x)) (Q x))))\n\
        (assert (forall ((x Int)) (=> (Q x) (>= x %d))))\n\
        (check-sat)\n"
       (if bad then 1 else 0))

let spacer_file file =
  match Yojson.Safe.from_file file with
  | `List [ `String _; obj ] -> (
      match SPACER.Config.of_yojson obj with
      | Ok cfg -> Or_error.ok_exn (SPACER.Config.instantiate_ext_files cfg)
      | Error msg -> failwith msg)
  | _ -> failwith (file ^ ": not a [name, config] pair")

let () =
  let module P = SPACER.Solver.Make (struct
    let config = spacer_file "./config/solver/spacer_cex.json"
  end) in
  let module G = SPACER.Solver.Make (struct
    let config = spacer_file "./config/solver/gspacer_cex.json"
  end) in
  let p = (module P : SPACER.Solver.SolverType)
  and g = (module G : SPACER.Solver.SolverType) in
  let solve (module S : SPACER.Solver.SolverType) chc () =
    Or_error.map (S.solve ~timeout:(Some 20) chc) ~f:(fun sol -> (sol, -1))
  in
  let win = chc ~bad:false and loss = chc ~bad:true in
  let is_win = function Ok (PCSP.Problem.Sat _, _) -> true | _ -> false in
  let is_play = function
    | Ok (PCSP.Problem.Unsat (Some (PCSP.Problem.Formula _)), _) -> true
    | _ -> false
  in
  expect "plain Spacer: a win is Sat" (is_win (solve p win ()));
  expect "global-guidance Spacer: a win is Sat" (is_win (solve g win ()));
  expect "plain Spacer: a counter-play carries its derivation"
    (is_play (solve p loss ()));
  expect "global-guidance Spacer: a counter-play carries its derivation"
    (is_play (solve g loss ()));
  let answer = MuStrat.ReaskInline.answer in
  expect "answer: the re-ask's win is read"
    (match answer (solve p win) with
    | Some (PCSP.Problem.Sat _, _) -> true
    | _ -> false);
  expect "answer: the re-ask's counter-play is read with its derivation"
    (match answer (solve p loss) with
    | Some (PCSP.Problem.Unsat (Some (PCSP.Problem.Formula _)), _) -> true
    | _ -> false);
  let stub r () = Ok (r, -1) in
  List.iter
    [
      ("Unsat None", PCSP.Problem.Unsat None);
      ("Unknown", PCSP.Problem.Unknown);
      ("Timeout", PCSP.Problem.Timeout);
    ]
    ~f:(fun (label, r) ->
      expect ("answer: " ^ label ^ " is discarded")
        (Option.is_none (answer (stub r))));
  expect "answer: an error is discarded"
    (Option.is_none (answer (fun () -> Or_error.error_string "e")));
  expect "answer: an ordinary exception is discarded"
    (Option.is_none (answer (fun () -> failwith "conversion")));
  (match Yojson.Safe.from_file "./config/solver/mustrat.json" with
  | `List [ `String _; obj ] -> (
      match MuStrat.Config.of_yojson obj with
      | Ok cfg -> (
          expect "mustrat.json: the plain re-ask is off"
            (not cfg.reask_undecided_check_plain_spacer);
          match MuStrat.Config.instantiate_ext_files cfg with
          | Ok cfg -> (
              match cfg.backup_chc_solver with
              | Common.Util.ExtFile.Instance (PCSPSolver.Config.SPACER s) ->
                  expect "mustrat.json: the re-ask solver has global guidance off"
                    (not s.enable_global_guidance);
                  expect "mustrat.json: the re-ask solver reads a counterexample"
                    s.cex_needed
              | _ -> expect "mustrat.json: the re-ask solver is Spacer" false)
          | Error e ->
              expect ("mustrat.json instantiates: " ^ Error.to_string_hum e) false)
      | Error msg -> expect ("mustrat.json parses: " ^ msg) false)
  | _ -> expect "mustrat.json: a [name, config] pair" false);
  printf "reask_plain: %d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
