(* The process-wide act and qualifier-elimination censuses may be reached from
   several solver domains.  Exercise their production entry points together:
   one act name must be printed once, and one canonical qualifier question
   must be recorded once followed by exactly one repeat event per later call.
   The critical sections protecting those tables use [Mutex.protect], because
   the process timer can raise at an allocation inside a table operation; a
   hand-written lock/unlock pair would otherwise remain locked.

     dune build test/census_mutex_lifetime.exe &&
       ./_build/default/test/census_mutex_lifetime.exe *)

open Core
open Ast
open LogicOld

let workers = 8
let calls = 500
let act_name = "census_mutex_lifetime"

let interrupted_by_break f =
  match f () with () -> false | exception Sys_unix.Break -> true

let interrupted_by_timeout f =
  match f () with () -> false | exception Common.Timer.Timeout -> true

let check_exceptional_paths () =
  let act_released =
    interrupted_by_break (fun () ->
        Common.ActCensus.with_lock (fun () -> raise Sys_unix.Break))
  in
  Common.ActCensus.with_lock (fun () -> ());
  let qelim_released =
    interrupted_by_timeout (fun () ->
        Qual.with_qelim_census_lock (fun () -> raise Common.Timer.Timeout))
  in
  Qual.with_qelim_census_lock (fun () -> ());
  (act_released, qelim_released)

let child () =
  Common.PhaseTime.enable ();
  let act_released, qelim_released = check_exceptional_paths () in
  let x = Ident.Tvar "census_x" in
  let params = [ (x, T_int.SInt) ] in
  let tx = Term.mk_var x T_int.SInt in
  let phi = Formula.eq tx (T_int.zero ()) in
  let work () =
    for _ = 1 to calls do
      Common.ActCensus.note act_name;
      Qual.qelim_census_repeat "irb" params phi
    done
  in
  let domains = List.init workers ~f:(fun _ -> Domain.spawn work) in
  List.iter domains ~f:Domain.join;
  printf "exception paths: act=%b qelim=%b\n%!" act_released qelim_released;
  if not (act_released && qelim_released) then exit 1;
  Common.PhaseTime.report ~reason:"test"

let read_all fd =
  let b = Buffer.create 4096 in
  let bytes = Bytes.create 4096 in
  let rec loop () =
    match Caml_unix.read fd bytes 0 (Bytes.length bytes) with
    | 0 -> Buffer.contents b
    | n ->
        Buffer.add_subbytes b bytes ~pos:0 ~len:n;
        loop ()
  in
  loop ()

let count_line lines wanted = List.count lines ~f:(String.equal wanted)

let repeat_count lines =
  List.find_map lines ~f:(fun line ->
      match String.split line ~on:' ' with
      | [ "phase-time:"; "qual-qelim-irb-repeat"; _secs; count ] ->
          Int.of_string_opt count
      | _ -> None)

let parent () =
  let rd, wr = Caml_unix.pipe () in
  let exe = (Sys.get_argv ()).(0) in
  let env =
    Array.filter (Caml_unix.environment ()) ~f:(fun entry ->
        not (String.is_prefix entry ~prefix:"COAR_ACT_CENSUS="))
    |> fun env -> Array.append env [| "COAR_ACT_CENSUS=1" |]
  in
  let pid =
    Caml_unix.create_process_env exe [| exe; "--child" |] env Caml_unix.stdin
      Caml_unix.stdout wr
  in
  Caml_unix.close wr;
  let stderr = read_all rd in
  Caml_unix.close rd;
  let _, status = Caml_unix.waitpid [] pid in
  let lines = String.split_lines stderr in
  let act_lines = count_line lines ("[act-census] " ^ act_name) in
  let expected_repeats = (workers * calls) - 1 in
  let repeats = repeat_count lines in
  let child_ok = match status with Caml_unix.WEXITED 0 -> true | _ -> false in
  let act_ok = act_lines = 1 in
  let repeat_ok = Option.equal Int.equal repeats (Some expected_repeats) in
  printf "child completed: %s\n" (if child_ok then "ok" else "FAIL");
  printf "act census once: %s (%d)\n"
    (if act_ok then "ok" else "FAIL")
    act_lines;
  printf "qelim repeats serialized: %s (%s, expected %d)\n"
    (if repeat_ok then "ok" else "FAIL")
    (Option.value_map repeats ~default:"missing" ~f:Int.to_string)
    expected_repeats;
  printf "3 census mutex checks, %d failures\n"
    (Bool.to_int (not child_ok) + Bool.to_int (not act_ok)
    + Bool.to_int (not repeat_ok));
  if not (child_ok && act_ok && repeat_ok) then exit 1

let () =
  match Array.to_list (Sys.get_argv ()) with
  | [ _; "--child" ] -> child ()
  | [ _ ] -> parent ()
  | _ -> exit 2
