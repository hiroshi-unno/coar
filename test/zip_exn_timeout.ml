(* Does a timer budget that ends while a list is being zipped surface as the
   timeout?  Base's [List.zip_exn] zips inside a handler that catches every
   exception and reports it as a length mismatch, so a [Timeout] raised by the
   alarm's signal handler inside it came out as
   [Invalid_argument "length mismatch in zip_exn: n <> n"].  The tree's
   [List.zip_exn] (from [Common.Ext]) must let the timeout through.

   Each trial arms a one-second budget around a loop that zips two long lists
   (most of the loop's time is inside the zipping, so the alarm lands there)
   and records what the budget's exception handler received.  The control runs
   the same loop with Base's [zip_exn] and is expected to see the length
   mismatch at least once, which shows the trial reaches the case. *)
open Core
open Common
open Common.Ext

let trial zip =
  let l1 = List.init 200_000 ~f:Fn.id in
  let l2 = List.init 200_000 ~f:(fun i -> i + 1) in
  Timer.enable_timeout 1 Fn.id ignore
    (fun () ->
      let rec loop n = if n >= 0 then loop (n + List.length (zip l1 l2)) in
      loop 0;
      "returned")
    (fun _ r -> r)
    (fun _ -> function
      | Timer.Timeout -> "timeout"
      | Invalid_argument msg -> "invalid_argument: " ^ msg
      | e -> "other: " ^ Exn.to_string e)

let () =
  let trials = 4 in
  let run name zip =
    List.init trials ~f:(fun _ -> trial zip)
    |> List.map ~f:(fun r ->
        printf "%s: %s\n%!" name r;
        r)
  in
  let fixed = run "tree zip_exn" List.zip_exn in
  let base = run "Base zip_exn" Base.List.zip_exn in
  let n_fixed_timeout = List.count fixed ~f:(String.equal "timeout") in
  let n_base_mismatch =
    List.count base ~f:(String.is_prefix ~prefix:"invalid_argument")
  in
  printf "tree zip_exn: %d of %d trials ended in the timeout\n" n_fixed_timeout
    trials;
  printf "Base zip_exn (control): %d of %d trials turned it into a mismatch\n"
    n_base_mismatch trials;
  let ok = n_fixed_timeout = trials in
  printf "%s\n" (if ok then "PASS" else "FAIL");
  if not ok then exit 1
