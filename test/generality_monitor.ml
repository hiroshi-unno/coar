open Core

module G = PCSatCommon.GeneralityMonitor

let checks = ref 0
let failures = ref 0

let check name condition =
  incr checks;
  if not condition then (
    incr failures;
    eprintf "FAIL: %s\n%!" name)

let capture f =
  let stem = Filename_unix.temp_file "generality_monitor" "" in
  let out_path = stem ^ ".out" in
  let err_path = stem ^ ".err" in
  Sys_unix.remove stem;
  Out_channel.flush stdout;
  Out_channel.flush stderr;
  let saved_out = Caml_unix.dup Caml_unix.stdout in
  let saved_err = Caml_unix.dup Caml_unix.stderr in
  let out_fd =
    Caml_unix.openfile out_path
      [ Caml_unix.O_WRONLY; Caml_unix.O_CREAT; Caml_unix.O_TRUNC ]
      0o600
  in
  let err_fd =
    Caml_unix.openfile err_path
      [ Caml_unix.O_WRONLY; Caml_unix.O_CREAT; Caml_unix.O_TRUNC ]
      0o600
  in
  Exn.protect
    ~f:(fun () ->
      Caml_unix.dup2 out_fd Caml_unix.stdout;
      Caml_unix.dup2 err_fd Caml_unix.stderr;
      f ())
    ~finally:(fun () ->
      Out_channel.flush stdout;
      Out_channel.flush stderr;
      Caml_unix.dup2 saved_out Caml_unix.stdout;
      Caml_unix.dup2 saved_err Caml_unix.stderr;
      List.iter [ saved_out; saved_err; out_fd; err_fd ] ~f:Caml_unix.close);
  let output = In_channel.read_all out_path in
  let error = In_channel.read_all err_path in
  Sys_unix.remove out_path;
  Sys_unix.remove err_path;
  (output, error)

let () =
  if not (Option.equal String.equal (Sys.getenv "COAR_GENERALITY") (Some "1"))
  then
    let env =
      Caml_unix.environment ()
      |> Array.filter ~f:(fun value ->
             not (String.is_prefix value ~prefix:"COAR_GENERALITY="))
      |> fun values -> Array.append values [| "COAR_GENERALITY=1" |]
    in
    Caml_unix.execve Stdlib.Sys.executable_name Stdlib.Sys.argv env

let () =
  G.reset ();
  let workers = 8 in
  let per_worker = 5_000 in
  List.init workers ~f:(fun _ ->
      Domain.spawn (fun () ->
          for _ = 1 to per_worker do
            G.arrive G.Synthesis ~ground:1 ~parametric:2 ~guarded:3
          done))
  |> List.iter ~f:Domain.join;
  let lines = ref [] in
  G.report ~round:1 (fun line -> lines := Lazy.force line :: !lines);
  let expected =
    [ ("ground", workers * per_worker);
      ("parametric", 2 * workers * per_worker);
      ("guarded", 3 * workers * per_worker) ]
  in
  List.iter expected ~f:(fun (name, count) ->
      let line = sprintf "[generality]   synthesis arrive %s = %d" name count in
      if not (List.mem !lines line ~equal:String.equal) then
        failwithf "missing exact report line: %s" line ());
  checks := 3;
  G.reset ();
  G.arrive G.Synthesis ~ground:1 ~parametric:0 ~guarded:0;
  let output, error =
    capture (fun () -> Coordination.Coordinator.report_generality 2)
  in
  check "coordinator report leaves stdout empty" (String.is_empty output);
  check "coordinator report uses stderr"
    (String.is_substring error ~substring:"[generality] round 2");
  printf "%d generality-monitor checks, %d violations\n" !checks !failures;
  if !failures <> 0 then exit 1
