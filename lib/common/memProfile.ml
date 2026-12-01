(* Every profile-table critical section goes through this operation: an
   exception from stack processing or diagnostic I/O must not leave the
   process-wide profile mutex held. *)
let with_profile_lock = Stdlib.Mutex.protect

(* Counter updates in a Memprof callback are transactional.  In particular,
   an exception after updating only a prefix must not leave that prefix in a
   different state.  The signals used for the process timeouts and break
   paths are blocked while the counters are changing; restoring the previous
   mask is inside the protected region, so a pending exception is caught and
   rolls the prefix back before the callback can lose its tracking token. *)
let profile_async_signals = [ Sys.sigalrm; Sys.sigvtalrm; Sys.sigint ]

let with_counter_deltas ?(after_delta = fun _ -> ()) lock counters delta f =
  let counters = Array.of_list counters in
  with_profile_lock lock (fun () ->
      let old_mask = Unix.sigprocmask Unix.SIG_BLOCK [] in
      let applied = ref 0 in
      let committed = ref false in
      Timer.protect
        ~finally:(fun () ->
          if not !committed then (
            ignore (Unix.sigprocmask Unix.SIG_BLOCK profile_async_signals);
            for i = !applied - 1 downto 0 do
              let counter = counters.(i) in
              counter := !counter - delta
            done;
            ignore (Unix.sigprocmask Unix.SIG_SETMASK old_mask)))
        (fun () ->
          ignore (Unix.sigprocmask Unix.SIG_BLOCK profile_async_signals);
          for i = 0 to Array.length counters - 1 do
            let counter = counters.(i) in
            counter := !counter + delta;
            applied := i + 1;
            after_delta !applied
          done;
          let result = f () in
          ignore (Unix.sigprocmask Unix.SIG_SETMASK old_mask);
          (* No allocation or callback follows this commit point. *)
          committed := true;
          result))

type full_major_state = {
  mutable last : float;
  mutable due : (float * float) option;
  mutable busy : bool;
}

type full_major_admission = Full_major_idle | Full_major_dump of float | Full_major_collect

(* Every read and write of the scheduling state is made under [lock].  The
   caller performs the collection after [Full_major_collect] outside the
   lock, then publishes its result (or cancels ownership) with the operations
   below. *)
let admit_full_major lock state ~secs ~now =
  with_profile_lock lock (fun () ->
      match state.due with
      | Some (due, took) when now >= due ->
          state.due <- None;
          Full_major_dump took
      | _ when (not state.busy) && Option.is_none state.due && now -. state.last >= secs ->
          state.busy <- true;
          Full_major_collect
      | _ -> Full_major_idle)

let publish_full_major lock state ~started ~finished =
  with_profile_lock lock (fun () ->
      state.last <- finished;
      state.due <- Some (finished +. 2., finished -. started);
      state.busy <- false)

let cancel_full_major lock state =
  with_profile_lock lock (fun () -> state.busy <- false)

(* Run a collection after [admit_full_major] returned [Full_major_collect].
   Publication and cancellation use the same lock as admission, and the
   ownership bit is released even when collection or the clock raises. *)
let run_full_major_collection lock state ~started ~now collect =
  let published = ref false in
  Timer.protect
    ~finally:(fun () ->
      if not !published then cancel_full_major lock state)
    (fun () ->
      collect ();
      let finished = now () in
      publish_full_major lock state ~started ~finished;
      published := true)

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
  | Some file0 ->
      (* a forked copy (a raced solver, the explicit search's child) that
         the runtime keeps sampling writes to the file with suffix
         [.pid<its pid>], so that two copies alive at once never rewrite one
         file and each copy's own growth is read apart from the other's.  The
         inherited counts of the parent's blocks stay in the copy's tables
         until the copy frees them. *)
      let pid0 = Unix.getpid () in
      let path () =
        let p = Unix.getpid () in
        if p = pid0 then file0 else Printf.sprintf "%s.pid%d" file0 p
      in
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
        let file = path () in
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
      let fm_state = { last = t0; due = None; busy = false } in
      let mb c = float_of_int c /. rate *. 8. /. 1e6 in
      let dump_fm took =
        let file = path () in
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
            match admit_full_major lock fm_state ~secs ~now with
            | Full_major_idle -> ()
            | Full_major_dump took -> with_profile_lock lock (fun () -> dump_fm took)
            | Full_major_collect ->
                run_full_major_collection lock fm_state ~started:now
                  ~now:Unix.gettimeofday Gc.full_major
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
        let cs =
          with_profile_lock lock (fun () ->
              counter live k :: counter outer_live ok :: counter phase_live pk
              :: (match fk with Some fk -> [ counter focus_live fk ] | None -> [])
              @ List.map (counter incl_live) fs)
        in
        with_counter_deltas lock cs a.n_samples (fun () ->
              let now = Unix.gettimeofday () in
              if now -. !last > 10. then (
                dump now;
                last := now);
              Some (cs, a.n_samples))
      in
      let dealloc (cs, n) =
        with_counter_deltas lock cs (-n) (fun () -> ())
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
