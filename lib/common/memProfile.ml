(* An allocation profile of the live heap, for hosts without memtrace: with
   COAR_MEMPROF naming a file, [install] starts a [Gc.Memprof] profile (every
   domain spawned later joins it) that samples allocations at
   COAR_MEMPROF_RATE samples per word (default 1e-5) and keeps, for each
   sampled block still alive, the innermost frames of the call stack that
   allocated it.  At most every 10 seconds of wall time (checked at a sampled
   allocation) the file is rewritten: the estimated live words of each call
   stack (live samples divided by the rate), largest first, with the total and
   the process's major heap; and one line with the total and the five largest
   is appended to the file with suffix [.hist], so the history of the run
   survives a kill.

   More views are written below the first, because a deep recursion
   (a renaming at formula depth 2,000) fills the innermost frames with one
   cycle of three or four functions and hides the caller:
   - "outer": the stack with every run of a repeated cycle of up to eight
     frames written once with its count, then the innermost 4 and the
     outermost 14 elements of that;
   - "incl": for each function, the estimated live words of the blocks
     allocated while it was anywhere on the stack (a function on the stack
     twice counts once), so that the total under a caller is read directly;
   - "phase": by the allocating domain and the innermost phase of the phase
     account open there (empty when the account is off);
   - "focus": with COAR_MEMPROF_FOCUS a comma-separated list of names, for a
     stack with a frame whose name contains one of them, that name and the
     30 elements of the stack outward from the first such frame.
   The call stack kept is up to COAR_MEMPROF_DEPTH frames (default 200,000).

   Contract: unset, [install] does nothing; set, no computation's result
   changes (the callbacks only read the call stack and count, under a mutex,
   since the callbacks of several domains may run at once). *)

let install () =
  match Stdlib.Sys.getenv_opt "COAR_MEMPROF" with
  | None | Some "" -> ()
  | Some file ->
      let rate =
        match Stdlib.Sys.getenv_opt "COAR_MEMPROF_RATE" with
        | Some s -> ( try float_of_string s with Failure _ -> 1e-5)
        | None -> 1e-5
      in
      let depth =
        match Stdlib.Sys.getenv_opt "COAR_MEMPROF_DEPTH" with
        | Some s -> ( try int_of_string s with Failure _ -> 200_000)
        | None -> 200_000
      in
      let live : (string, int ref) Stdlib.Hashtbl.t = Stdlib.Hashtbl.create 4096 in
      let outer_live : (string, int ref) Stdlib.Hashtbl.t = Stdlib.Hashtbl.create 4096 in
      let incl_live : (string, int ref) Stdlib.Hashtbl.t = Stdlib.Hashtbl.create 4096 in
      let phase_live : (string, int ref) Stdlib.Hashtbl.t = Stdlib.Hashtbl.create 256 in
      let focus_live : (string, int ref) Stdlib.Hashtbl.t = Stdlib.Hashtbl.create 1024 in
      let focus =
        match Stdlib.Sys.getenv_opt "COAR_MEMPROF_FOCUS" with
        | None | Some "" -> []
        | Some s -> List.filter (fun p -> p <> "") (String.split_on_char ',' s)
      in
      let contains s p =
        let n = String.length s and m = String.length p in
        let rec at i = i + m <= n && (String.equal (String.sub s i m) p || at (i + 1)) in
        at 0
      in
      let counter tbl k =
        match Stdlib.Hashtbl.find_opt tbl k with
        | Some c -> c
        | None -> let c = ref 0 in Stdlib.Hashtbl.replace tbl k c; c
      in
      let lock = Stdlib.Mutex.create () in
      let t0 = Unix.gettimeofday () in
      let last = ref t0 in
      let frame slot =
        match Stdlib.Printexc.Slot.name slot with
        | Some name -> Some name
        | None -> (
            match Stdlib.Printexc.Slot.location slot with
            | Some l -> Some (Printf.sprintf "%s:%d" l.filename l.line_number)
            | None -> None)
      in
      let key_of cs =
        match Stdlib.Printexc.backtrace_slots cs with
        | None -> "?"
        | Some slots ->
            (* a run of one frame (a recursion) is written once, with its
               length, so that the callers above a deep recursion are seen *)
            let rec runs acc = function
              | [] -> List.rev acc
              | f :: rest -> (
                  match acc with
                  | (g, n) :: acc' when String.equal f g -> runs ((g, n + 1) :: acc') rest
                  | _ -> runs ((f, 1) :: acc) rest)
            in
            Array.to_list slots |> List.filter_map frame |> runs []
            |> List.filteri (fun i _ -> i < 16)
            |> List.map (fun (f, n) -> if n = 1 then f else Printf.sprintf "%s*%d" f n)
            |> String.concat " < "
      in
      (* the frames of a stack, innermost first, every run of a repeated
         block of 1-8 frames written once as "(f < g)*n" *)
      let compress frames =
        let a = Array.of_list frames in
        let n = Array.length a in
        let same i j len =
          let rec go k = k >= len || (String.equal a.(i + k) a.(j + k) && go (k + 1)) in
          j + len <= n && go 0
        in
        let rec loop i acc =
          if i >= n then List.rev acc
          else
            let rec best p =
              if p > 8 then None
              else if i + (2 * p) <= n && same i (i + p) p then (
                let k = ref 2 in
                while same i (i + (!k * p)) p do incr k done;
                Some (p, !k))
              else best (p + 1)
            in
            match best 1 with
            | Some (p, k) ->
                let block = Array.to_list (Array.sub a i p) |> String.concat " < " in
                loop (i + (p * k)) (Printf.sprintf "(%s)*%d" block k :: acc)
            | None -> loop (i + 1) (a.(i) :: acc)
        in
        loop 0 []
      in
      let outer_key frames =
        let c = compress frames in
        let len = List.length c in
        if len <= 18 then String.concat " < " c
        else
          String.concat " < " (List.filteri (fun i _ -> i < 4) c)
          ^ " < ... < "
          ^ String.concat " < " (List.filteri (fun i _ -> i >= len - 14) c)
      in
      let rows_of tbl =
        let rows = Stdlib.Hashtbl.fold (fun k c acc -> if !c > 0 then (k, !c) :: acc else acc) tbl [] in
        List.sort (fun (_, a) (_, b) -> compare b a) rows
      in
      let dump now =
        let rows = rows_of live in
        let mb c = float_of_int c /. rate *. 8. /. 1e6 in
        let total = List.fold_left (fun a (_, c) -> a + c) 0 rows in
        let heap = (Gc.quick_stat ()).Gc.heap_words * 8 / 1_000_000 in
        (try
           let oc = open_out (file ^ ".tmp") in
           Printf.fprintf oc "t=%.1f live_est_mb=%.0f heap_mb=%d rate=%g\n" (now -. t0) (mb total) heap rate;
           List.iteri (fun i (k, c) -> if i < 60 then Printf.fprintf oc "%.1f MB\t%s\n" (mb c) k) rows;
           Printf.fprintf oc "== outer\n";
           List.iteri (fun i (k, c) -> if i < 60 then Printf.fprintf oc "%.1f MB\t%s\n" (mb c) k)
             (rows_of outer_live);
           Printf.fprintf oc "== incl\n";
           List.iteri (fun i (k, c) -> if i < 120 then Printf.fprintf oc "%.1f MB\t%s\n" (mb c) k)
             (rows_of incl_live);
           Printf.fprintf oc "== phase\n";
           List.iteri (fun i (k, c) -> if i < 60 then Printf.fprintf oc "%.1f MB\t%s\n" (mb c) k)
             (rows_of phase_live);
           Printf.fprintf oc "== focus\n";
           List.iteri (fun i (k, c) -> if i < 60 then Printf.fprintf oc "%.1f MB\t%s\n" (mb c) k)
             (rows_of focus_live);
           close_out oc;
           Sys.rename (file ^ ".tmp") file
         with Sys_error _ -> ());
        try
          let oc = open_out_gen [ Open_append; Open_creat; Open_wronly ] 0o644 (file ^ ".hist") in
          Printf.fprintf oc "t=%.1f live_est_mb=%.0f heap_mb=%d |" (now -. t0) (mb total) heap;
          List.iteri (fun i (k, c) ->
              if i < 5 then
                Printf.fprintf oc " %.0f MB %s |" (mb c)
                  (String.concat " < " (List.filteri (fun j _ -> j < 4) (String.split_on_char '<' k))))
            rows;
          output_char oc '\n';
          close_out oc
        with Sys_error _ -> ()
      in
      (* with COAR_MEMPROF_FULL_MAJOR=SECS, at the first sampled allocation
         at least SECS seconds after the last one, a full major collection,
         and at the first sampled allocation two seconds later (the domains
         run the release callbacks of what it freed at their next poll, never
         inside a callback) every view, cut to 30 rows, appended to the file
         with suffix [_fm.txt]: the blocks counted there are reachable, where
         the views above also count garbage the collector has not yet swept.
         Run from the callbacks, since a domain of its own forbids the
         [fork]s a run makes, and a thread of the main domain stopped getting
         the domain lock after a few minutes on 4SB.  A diagnostic only: the
         collections cost time, never a result. *)
      let fm_secs =
        match Stdlib.Sys.getenv_opt "COAR_MEMPROF_FULL_MAJOR" with
        | None | Some "" -> None
        | Some s -> (
            match float_of_string_opt s with Some x when x > 0. -> Some x | _ -> None)
      in
      let fm_last = ref t0 and fm_due = ref None and fm_busy = Atomic.make false in
      let mb c = float_of_int c /. rate *. 8. /. 1e6 in
      let dump_fm took =
        try
          let oc = open_out_gen [ Open_append; Open_creat; Open_wronly ] 0o644 (file ^ "_fm.txt") in
          let rows = rows_of live in
          let total = List.fold_left (fun a (_, c) -> a + c) 0 rows in
          let heap = (Gc.quick_stat ()).Gc.heap_words * 8 / 1_000_000 in
          Printf.fprintf oc "#### t=%.1f full_major_s=%.1f live_mb=%.0f heap_mb=%d\n"
            (Unix.gettimeofday () -. t0) took (mb total) heap;
          List.iter
            (fun (name, tbl) ->
              Printf.fprintf oc "== %s\n" name;
              List.iteri
                (fun i (k, c) -> if i < 30 then Printf.fprintf oc "%.1f MB\t%s\n" (mb c) k)
                (rows_of tbl))
            [ ("phase", phase_live); ("focus", focus_live); ("incl", incl_live);
              ("outer", outer_live); ("inner", live) ];
          close_out oc
        with Sys_error _ -> ()
      in
      (* called at the start of each sampled allocation's callback, outside
         the lock *)
      let full_major_tick () =
        match fm_secs with
        | None -> ()
        | Some secs ->
            let now = Unix.gettimeofday () in
            (match !fm_due with
            | Some (due, took) when now >= due ->
                Stdlib.Mutex.lock lock;
                if Option.is_some !fm_due then (
                  fm_due := None;
                  dump_fm took);
                Stdlib.Mutex.unlock lock
            | _ -> ());
            if Option.is_none !fm_due && now -. !fm_last >= secs
               && Atomic.compare_and_set fm_busy false true then (
              Gc.full_major ();
              let after = Unix.gettimeofday () in
              fm_last := after;
              fm_due := Some (after +. 2., after -. now);
              Atomic.set fm_busy false)
      in
      let alloc (a : Gc.Memprof.allocation) =
        full_major_tick ();
        let k = key_of a.callstack in
        let frames =
          match Stdlib.Printexc.backtrace_slots a.callstack with
          | None -> []
          | Some slots -> Array.to_list slots |> List.filter_map frame
        in
        let ok = outer_key frames in
        let fs = List.sort_uniq String.compare frames in
        (* the domain and the innermost open phase at the allocation *)
        let pk =
          Printf.sprintf "d%d %s" (Stdlib.Domain.self () :> int) (PhaseTime.current_path ())
        in
        (* the first frame naming a focus pattern and the 30 elements
           outward from it, so that the callers of a named function are seen *)
        let fk =
          let rec find i = function
            | [] -> None
            | f :: rest -> (
                match List.find_opt (contains f) focus with
                | Some p -> Some (i, p)
                | None -> find (i + 1) rest)
          in
          match find 0 frames with
          | None -> None
          | Some (i, p) ->
              let tail = List.filteri (fun j _ -> j >= i) frames in
              Some (p ^ ": " ^ String.concat " < " (List.filteri (fun j _ -> j < 30) (compress tail)))
        in
        Stdlib.Mutex.lock lock;
        let cs = counter live k :: counter outer_live ok :: counter phase_live pk
                 :: (match fk with Some fk -> [ counter focus_live fk ] | None -> [])
                 @ List.map (counter incl_live) fs in
        List.iter (fun c -> c := !c + a.n_samples) cs;
        let now = Unix.gettimeofday () in
        if now -. !last > 10. then (last := now; dump now);
        Stdlib.Mutex.unlock lock;
        Some (cs, a.n_samples)
      in
      let dealloc (cs, n) =
        Stdlib.Mutex.lock lock;
        List.iter (fun c -> c := !c - n) cs;
        Stdlib.Mutex.unlock lock
      in
      ignore
        (Gc.Memprof.start ~sampling_rate:rate ~callstack_size:depth
           {
             Gc.Memprof.alloc_minor = alloc;
             alloc_major = alloc;
             promote = (fun m -> Some m);
             dealloc_minor = dealloc;
             dealloc_major = dealloc;
           }
          : Gc.Memprof.t)
