(* The cvc5 process raced with a native floating-point question has one scoped
   owner.  Exercise the production Cvc5Proof API with a finite stand-in: a
   large proof cannot fill a pipe, finish/cancel are repeatable, and an
   exception from the native side still reaps the child. *)
open Core
open Ast.LogicOld
module C = PCSatCommon.Cvc5Proof

let failures = ref 0
let checks = ref 0

let check name cond =
  incr checks;
  if not cond then (
    incr failures;
    eprintf "FAIL %s\n" name)

let write_executable file data =
  Out_channel.write_all file ~data;
  Core_unix.chmod file ~perm:0o755

let wait_for_line file =
  let rec loop left =
    match In_channel.read_lines file with
    | line :: _ -> Int.of_string (String.strip line)
    | [] when left > 0 ->
        Caml_threads.Thread.delay 0.01;
        loop (left - 1)
    | [] -> failwith "stand-in cvc5 did not record its pid"
    | exception Core_unix.Unix_error (Caml_unix.ENOENT, _, _) when left > 0 ->
        Caml_threads.Thread.delay 0.01;
        loop (left - 1)
    | exception Core_unix.Unix_error (Caml_unix.ENOENT, _, _) ->
        failwith "stand-in cvc5 did not record its pid"
  in
  loop 100

let child_is_reaped pid =
  match Core_unix.wait_nohang (`Pid (Pid.of_int pid)) with
  | exception Core_unix.Unix_error (Caml_unix.ECHILD, _, _) -> true
  | None | Some _ -> false

let () =
  let dir = Filename_unix.temp_dir "cvc5_race_lifetime_" "" in
  let tool = Filename.concat dir "cvc5" in
  let pid_log = Filename.concat dir "pid" in
  write_executable tool
    {|#!/bin/sh
echo "$$" > "$COAR_CVC5_RACE_PID_LOG"
case "$COAR_CVC5_RACE_MODE" in
  large)
    printf 'unsat\n'
    yes x | head -c 1048576
    ;;
  delayed)
    sleep 0.05
    printf 'unsat\n'
    ;;
  immediate)
    printf 'unsat\n'
    ;;
  *)
    exec sleep 30
    ;;
esac
|};
  let cwd = Core_unix.getcwd () in
  let old_path = Sys.getenv "PATH" in
  let old_temp = Stdlib.Filename.get_temp_dir_name () in
  let restore () =
    Core_unix.chdir cwd;
    Stdlib.Filename.set_temp_dir_name old_temp;
    Core_unix.putenv ~key:"PATH" ~data:(Option.value old_path ~default:"");
    (try Core_unix.unlink tool with Core_unix.Unix_error _ -> ());
    (try Core_unix.unlink pid_log with Core_unix.Unix_error _ -> ());
    try Core_unix.rmdir dir with Core_unix.Unix_error _ -> ()
  in
  Exn.protect ~finally:restore ~f:(fun () ->
      Core_unix.chdir dir;
      Stdlib.Filename.set_temp_dir_name dir;
      Core_unix.putenv ~key:"PATH"
        ~data:(dir ^ ":" ^ Option.value old_path ~default:"/usr/bin:/bin");
      Core_unix.putenv ~key:"COAR_CVC5_RACE_PID_LOG" ~data:pid_log;
      let phi = Formula.mk_true () in
      let fenv = Map.Poly.empty in
      let run mode f =
        (try Core_unix.unlink pid_log with Core_unix.Unix_error _ -> ());
        Core_unix.putenv ~key:"COAR_CVC5_RACE_MODE" ~data:mode;
        C.with_valid_race ~ms:1000 ~id:None fenv phi f
      in
      let proved0 = Atomic.get C.race_proved in
      run "large" (function
        | None -> check "large proof starts" false
        | Some p ->
            check "large proof finishes" (C.finish p);
            check "finish is idempotent" (C.finish p);
            C.cancel p;
            C.cancel p);
      let large_pid = wait_for_line pid_log in
      check "large proof child reaped" (child_is_reaped large_pid);
      check "one proof counted once" (Atomic.get C.race_proved = proved0 + 1);
      let check_read_interrupt name exn =
        run "immediate" (function
          | None -> check (name ^ " proof starts") false
          | Some p ->
              ignore (wait_for_line pid_log : int);
              let interrupted =
                Exn.protect
                  ~finally:(fun () ->
                    Atomic.set C.reading_claim_hook (fun () -> ()))
                  ~f:(fun () ->
                    Atomic.set C.reading_claim_hook (fun () -> raise exn);
                    match C.finish p with
                    | exception caught when phys_equal caught exn -> true
                    | _ -> false)
              in
              check (name ^ " preserved") interrupted;
              check (name ^ " published a terminal result") (not (C.finish p));
              C.cancel p)
      in
      check_read_interrupt "read Sys.Break" Sys_unix.Break;
      check_read_interrupt "read Timer.Timeout" Common.Timer.Timeout;
      run "sleep" (function
        | None -> check "cancelled proof starts" false
        | Some p ->
            let pid = wait_for_line pid_log in
            C.cancel p;
            C.cancel p;
            check "finish after cancel is false" (not (C.finish p));
            check "cancelled child reaped" (child_is_reaped pid));
      let raised =
        match
          run "sleep" (function
            | None -> check "exception proof starts" false
            | Some _ ->
                ignore (wait_for_line pid_log : int);
                raise Sys_unix.Break)
        with
        | exception Sys_unix.Break -> true
        | () -> false
      in
      let exception_pid = wait_for_line pid_log in
      check "callback exception preserved" raised;
      check "callback exception child reaped" (child_is_reaped exception_pid);
      run "delayed" (function
        | None -> check "concurrent proof starts" false
        | Some p ->
            let result = Atomic.make None in
            let finisher =
              Caml_threads.Thread.create
                (fun () -> Atomic.set result (Some (C.finish p)))
                ()
            in
            let canceller =
              Caml_threads.Thread.create
                (fun () ->
                  Caml_threads.Thread.delay 0.01;
                  C.cancel p)
                ()
            in
            Caml_threads.Thread.join finisher;
            Caml_threads.Thread.join canceller;
            let first = Option.value_exn (Atomic.get result) in
            check "concurrent result is cached" (Bool.equal (C.finish p) first));
      let concurrent_pid = wait_for_line pid_log in
      check "concurrent child reaped" (child_is_reaped concurrent_pid);
      check "race temporary files removed"
        (not
           (List.exists (Sys_unix.ls_dir dir) ~f:(fun name ->
                String.is_prefix name ~prefix:"coar_cvc5_race_"))));
  printf "cvc5 race lifetime: %d checks, %d failures\n" !checks !failures;
  if !failures <> 0 then exit 1
