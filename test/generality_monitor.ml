open Core

module G = PCSatCommon.GeneralityMonitor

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
  printf "3 generality-monitor concurrency checks, 0 violations\n"
