(* A sampling profiler for hosts without perf or gdb: with COAR_SAMPLE_PROF
   naming a file, [install] arms ITIMER_PROF (CPU time of the process, every
   10 ms) and the handler records the OCaml call stack of the domain it runs
   on.  The file is rewritten every 200 samples, and once more at exit, in the
   collapsed-stack format of flame graphs: one line per distinct stack, frames
   outermost first separated by ';', then a space and the sample count.

   OCaml runs a signal handler only at a safe point, so a sample is attributed
   to the nearest allocation or poll point, and a domain blocked in C (a Z3
   check) is sampled only when it returns; CPU time spent in C is charged to
   the OCaml frame that called it.  An interval timer is not inherited across
   fork, so a forked copy is not sampled.  Frames come from the debugging
   information of the executable (-g, dune's default).

   Contract: unset, [install] does nothing; set, no computation's result
   changes (the handler only reads the stack and counts). *)

let install () =
  match Stdlib.Sys.getenv_opt "COAR_SAMPLE_PROF" with
  | None | Some "" -> ()
  | Some file ->
      let tbl : (string, int) Stdlib.Hashtbl.t = Stdlib.Hashtbl.create 4096 in
      let n = ref 0 in
      (* COAR_SAMPLE_PROF_DEPTH: how many innermost frames a sample reads
         (default 200); above 200, a stack deeper than 80 frames is recorded as
         its outermost and innermost frames, so that a deep recursion still
         shows its caller *)
      let depth =
        match
          Option.bind (Stdlib.Sys.getenv_opt "COAR_SAMPLE_PROF_DEPTH")
            Stdlib.int_of_string_opt
        with
        | Some d when d > 0 -> d
        | _ -> 200
      in
      let frame slot =
        match Stdlib.Printexc.Slot.name slot with
        | Some name -> Some name
        | None -> (
            match Stdlib.Printexc.Slot.location slot with
            | Some l -> Some (Printf.sprintf "%s:%d" l.filename l.line_number)
            | None -> None)
      in
      let dump () =
        try
          let oc = Stdlib.open_out (file ^ ".tmp") in
          Stdlib.Hashtbl.iter (fun k v -> Printf.fprintf oc "%s %d\n" k v) tbl;
          Stdlib.close_out oc;
          Stdlib.Sys.rename (file ^ ".tmp") file
        with Sys_error _ -> ()
      in
      let pid = Caml_unix.getpid () in
      let handler _ =
        if Caml_unix.getpid () = pid then (
          let cs = Stdlib.Printexc.get_callstack depth in
          let key =
            match Stdlib.Printexc.backtrace_slots cs with
            | None -> "?"
            | Some slots ->
                let frames = Array.to_list slots |> List.filter_map frame |> List.rev in
                let n = List.length frames in
                if depth <= 200 || n <= 80 then String.concat ";" frames
                else
                  (* a deep stack: its 60 outermost frames, a marker, and its
                     15 innermost *)
                  String.concat ";"
                    (List.filteri (fun i _ -> i < 60) frames
                    @ [ "..." ]
                    @ List.filteri (fun i _ -> i >= n - 15) frames)
          in
          let c = Option.value (Stdlib.Hashtbl.find_opt tbl key) ~default:0 in
          Stdlib.Hashtbl.replace tbl key (c + 1);
          incr n;
          if !n mod 200 = 0 then dump ())
      in
      Stdlib.Sys.set_signal Stdlib.Sys.sigprof
        (Stdlib.Sys.Signal_handle handler);
      Stdlib.at_exit dump;
      ignore
        (Caml_unix.setitimer Caml_unix.ITIMER_PROF
           { Caml_unix.it_interval = 0.01; it_value = 0.01 })
