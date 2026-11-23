(* Do two sets of QFL files get the same verdicts?

   For every [.qhes] file of GENDIR whose name, less PREFIX and a trailing
   [_sgcl], is the stem of a file of HANDDIR, both are solved with
   [WRAPPER timeout SECS EXE -c CONFIG -p qfl] (WRAPPER a command prefix, such as a
   memory cap, or [env]) under a time limit of SECS seconds (a process
   killed at the limit is [timeout]) and the two verdicts are printed side by
   side, the first line of the solver's output that starts with one of
   [valid], [invalid], [unknown], [timeout]; a run that prints none is
   reported by its exit status and its first line mentioning an error or a
   refusal.  Written to compare the QFL the printer generates from the
   Diabolo SGCL sources ([qfl_print_round_trip.exe --dump]) with the
   hand-adjusted files of benchmarks/QFL/bounds/diabolo, which the generated ones
   may replace.  A verdict is a draw of one run; it is not a count.

   Run from the repository root with
     ./_build/default/test/qfl_verdict_pairs.exe WRAPPER EXE CONFIG SECS GENDIR PREFIX HANDDIR
   e.g. EXE = ./_build/default/main.exe, CONFIG = ./config/solver/muval.json. *)

open Core

let verdict ~exe ~main ~config ~secs file =
  let cmd =
    (* [exe] is a command prefix, unquoted, so that it can be a memory cap's
       wrapper followed by the binary *)
    sprintf "%s timeout -s TERM %d %s -c %s -p qfl %s 2>&1" exe secs
      (Filename.quote main) (Filename.quote config) (Filename.quote file)
  in
  let ic = Core_unix.open_process_in cmd in
  let lines = In_channel.input_lines ic in
  let status = Core_unix.close_process_in ic in
  let is_verdict l =
    List.exists [ "valid"; "invalid"; "unknown"; "timeout" ] ~f:(fun p ->
        String.is_prefix l ~prefix:p)
  in
  match List.find lines ~f:is_verdict with
  | Some l -> List.hd_exn (String.split l ~on:',')
  | None -> (
      match status with
      | Error (`Exit_non_zero 124) -> "timeout"
      | _ ->
          sprintf "none (%s: %s)"
            (Core_unix.Exit_or_signal.to_string_hum status)
            (Option.value ~default:""
               (List.find lines ~f:(fun l ->
                    let l = String.lowercase l in
                    String.is_substring l ~substring:"error"
                    || String.is_substring l ~substring:"refus")))
            |> fun s -> String.prefix s 160)

let () =
  match List.tl_exn (Array.to_list (Sys.get_argv ())) with
  | [ exe; main; config; secs; gendir; prefix; handdir ] ->
      let secs = Int.of_string secs in
      let files =
        Sys_unix.ls_dir gendir
        |> List.filter ~f:(String.is_suffix ~suffix:".qhes")
        |> List.sort ~compare:String.compare
      in
      let same = ref 0 and differ = ref 0 and unpaired = ref 0 in
      List.iter files ~f:(fun g ->
          let stem =
            String.chop_suffix_exn g ~suffix:".qhes"
            |> String.chop_prefix_if_exists ~prefix
            |> String.chop_suffix_if_exists ~suffix:"_sgcl"
          in
          let hand = Filename.concat handdir (stem ^ ".qhes") in
          let vg = verdict ~exe ~main ~config ~secs (Filename.concat gendir g) in
          let vh =
            if Sys_unix.file_exists_exn hand then verdict ~exe ~main ~config ~secs hand
            else "(no file)"
          in
          if String.equal vh "(no file)" then incr unpaired
          else if String.equal vg vh then incr same
          else incr differ;
          printf "%s | generated: %s | hand: %s%s\n%!" stem vg vh
            (if String.equal vg vh then "" else "  <-- differs"));
      printf "qfl verdict pairs: %d same, %d differ, %d unpaired\nDONE\n" !same
        !differ !unpaired
  | _ ->
      eprintf "usage: qfl_verdict_pairs.exe WRAPPER EXE CONFIG SECS GENDIR PREFIX HANDDIR\n";
      exit 2
