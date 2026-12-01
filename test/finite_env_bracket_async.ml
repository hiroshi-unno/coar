(* Does the finite-instance environment bracket release its ownership when an
   interrupt is raised at the first instruction of its protected callback?

   Both interrupt constructors are raised directly so the check is
   deterministic.  After each one a second acquisition must run, rather than
   returning [None] because the first acquisition leaked ownership. *)

open Core
module P = Preprocessing.Preprocessor

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    printf "FAIL %s\n%!" name)

let raises expected f =
  match f () with _ -> false | exception exn_ -> expected exn_

let acquires_after label exn_ is_expected =
  check (label ^ " escapes")
    (raises is_expected (fun () ->
         P.with_finite_env_bracket (fun () -> raise exn_)));
  check
    (label ^ " releases ownership")
    (Option.value (P.with_finite_env_bracket (fun () -> true)) ~default:false)

let () =
  acquires_after "Sys.Break" Sys_unix.Break (function
    | Sys_unix.Break -> true
    | _ -> false);
  acquires_after "Timer.Timeout" Common.Timer.Timeout (function
    | Common.Timer.Timeout -> true
    | _ -> false);
  printf "finite_env_bracket_async: %d ok, %d failed\n%!" !ok !bad;
  if !bad <> 0 then exit 1
