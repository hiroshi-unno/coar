(* Does a timer budget that ends while a clean-up runs surface as the
   timeout, with the clean-up run to its end?  [Stdlib.Fun.protect] raises any
   exception of its [~finally] wrapped as [Fun.Finally_raised], so an alarm
   that landed in a clean-up came out as [Fun.Finally_raised Timeout]: no
   [| Timeout ->] handler matched it, a [when not (is_async e)] fallback took
   it for an ordinary failure, the run ended with an uncaught exception, and
   the clean-up itself (a solver scope popped, a pooled lease returned) was
   left half done.

   Each trial arms a one-second budget around a body that returns at once and
   a clean-up that computes for about two seconds, so the alarm lands in the
   clean-up, and records what the budget's handler received and whether the
   clean-up reached its end.  [Timer.protect] must give [Timeout] with the
   clean-up finished, also through an intermediate ordinary-failure fallback;
   the control with [Fun.protect] must show the clean-up cut short, which
   shows the trial reaches the case.  Two direct checks pin [is_async] and
   [unwrap_async] on the wrappers. *)
open Core
open Common

let spin secs =
  let t0 = Core_unix.gettimeofday () in
  let r = ref [] in
  while Float.(Core_unix.gettimeofday () - t0 < secs) do
    r := [ Random.int 10 ] :: !r;
    if List.length !r > 1000 then r := []
  done

let trial protect =
  let finished = ref false in
  let res =
    Timer.enable_timeout 1 Fn.id ignore
      (fun () ->
        (* an ordinary-failure fallback between the clean-up and the budget *)
        try
          protect
            ~finally:(fun () ->
              spin 2.0;
              finished := true)
            (fun () -> "returned")
        with e when not (Timer.is_async e) -> "fallback: " ^ Exn.to_string e)
      (fun _ r -> r)
      (fun _ -> function
        | Timer.Timeout -> "timeout" | e -> "other: " ^ Exn.to_string e)
  in
  (res, !finished)

let () =
  let trials = 3 in
  let run name protect =
    List.init trials ~f:(fun _ -> trial protect)
    |> List.map ~f:(fun (r, fin) ->
        printf "%s: %s, clean-up %s\n%!" name r
          (if fin then "finished" else "cut short");
        (r, fin))
  in
  let tree = run "Timer.protect" Timer.protect in
  let ctl =
    run "Fun.protect" (fun ~finally f -> Stdlib.Fun.protect ~finally f)
  in
  let n_ok =
    List.count tree ~f:(fun (r, fin) -> String.equal r "timeout" && fin)
  in
  let n_cut = List.count ctl ~f:(fun (_, fin) -> not fin) in
  let direct =
    Timer.is_async (Stdlib.Fun.Finally_raised Timer.Timeout)
    && Timer.is_async (Base.Exn.Finally (Failure "x", Timer.Timeout))
    && (not (Timer.is_async (Stdlib.Fun.Finally_raised (Failure "x"))))
    && Stdlib.( == )
         (Timer.unwrap_async (Stdlib.Fun.Finally_raised Timer.Timeout))
         Timer.Timeout
  in
  printf
    "Timer.protect: %d of %d trials ended in the timeout, clean-up finished\n"
    n_ok trials;
  printf "Fun.protect (control): %d of %d trials cut the clean-up short\n" n_cut
    trials;
  printf "is_async/unwrap_async on the wrappers: %b\n" direct;
  let ok = n_ok = trials && n_cut >= 1 && direct in
  printf "%s\n" (if ok then "PASS" else "FAIL");
  if not ok then exit 1
