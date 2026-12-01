(* [Common.SequentialPortfolio.run] with a stage that calls [release_next]:
   the next stage must start beside it rather than after it, the first copy
   to end with a definite answer must decide the output, and a copy still
   running beside it must be stopped.  Without a release the stages must
   still run one after another.  Each case runs the portfolio in a fresh
   process of this program ([inner CASE]) and checks its standard output,
   its status and its wall time. *)

let stage_sleep s out =
  Unix.sleepf s;
  print_string out;
  flush stdout;
  exit 0

let inner case =
  let i =
    Common.SequentialPortfolio.run
      ~print:(fun _ -> ())
      [ ("first", None); ("second", None) ]
  in
  match (case, i) with
  (* the first stage releases and then runs long; the second answers *)
  | "released", 0 ->
      Common.SequentialPortfolio.release_next ();
      stage_sleep 30. "unknown\n"
  | "released", _ -> stage_sleep 0.2 "valid,1\n"
  (* the first stage releases and answers; the second runs long *)
  | "first_wins", 0 ->
      Common.SequentialPortfolio.release_next ();
      stage_sleep 0.5 "invalid,1\n"
  | "first_wins", _ -> stage_sleep 30. "valid,1\n"
  (* no release: the second starts after the first ends *)
  | "sequential", 0 -> stage_sleep 1.0 "unknown\n"
  | "sequential", _ -> stage_sleep 0. "valid,2\n"
  | _ -> exit 2

let outer () =
  let run case =
    let t0 = Unix.gettimeofday () in
    let ic =
      Unix.open_process_args_in Sys.executable_name
        [| Sys.executable_name; "inner"; case |]
    in
    let out = In_channel.input_all ic in
    let st = Unix.close_process_in ic in
    (out, st, Unix.gettimeofday () -. t0)
  in
  let check case ~out ~fast ~slow_at_least =
    let got, st, dt = run case in
    let ok =
      got = out
      && st = Unix.WEXITED 0
      && (match fast with Some t -> dt < t | None -> true)
      && dt >= slow_at_least
    in
    if not ok then
      failwith
        (Printf.sprintf "%s: got %S (status %s) in %.2f s, wanted %S" case got
           (match st with
           | Unix.WEXITED c -> string_of_int c
           | WSIGNALED s | WSTOPPED s -> "signal " ^ string_of_int s)
           dt out)
  in
  check "released" ~out:"valid,1\n" ~fast:(Some 10.) ~slow_at_least:0.;
  check "first_wins" ~out:"invalid,1\n" ~fast:(Some 10.) ~slow_at_least:0.;
  check "sequential" ~out:"valid,2\n" ~fast:None ~slow_at_least:1.0;
  print_endline "sequential portfolio release: 3 cases OK"

let () =
  match Sys.argv with
  | [| _; "inner"; case |] -> inner case
  | _ -> outer ()
