(* Does a timer budget that ends while a list is being traversed surface as the
   timeout?  Base's [List.zip_exn] zips inside a handler that catches every
   exception and reports it as a length mismatch, so a [Timeout] raised by the
   alarm's signal handler inside it came out as
   [Invalid_argument "length mismatch in zip_exn: n <> n"].  The tree's
   [List.zip_exn] (from [Common.Ext]) must let the timeout through.

   Each trial arms a one-second budget around a loop that zips two long lists
   (most of the loop's time is inside the zipping, so the alarm lands there)
   and records what the budget's exception handler received.  The control runs
   the same loop with Base's [zip_exn] and is expected to see the length
   mismatch at least once, which shows the trial reaches the case.

   The split-last trials cover the other production helper used when a
   functional predicate's last argument is separated from its inputs.  The
   control has the old call-site shape: [try Some (rest_last xs) with _ ->
   None].  It turns the alarm into [None], while [rest_last_opt] must let the
   alarm reach the budget handler. *)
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

let split_trial split =
  let xs = List.init 200_000 ~f:Fn.id in
  Timer.enable_timeout 1 Fn.id ignore
    (fun () ->
      let rec loop n =
        match split xs with
        | Some (rest, last) -> loop (n + List.length rest + last)
        | None -> "caught"
      in
      loop 0)
    (fun _ r -> r)
    (fun _ -> function
      | Timer.Timeout -> "timeout" | e -> "other: " ^ Exn.to_string e)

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
  let split_run name split =
    List.init trials ~f:(fun _ -> split_trial split)
    |> List.map ~f:(fun r ->
        printf "%s: %s\n%!" name r;
        r)
  in
  let fixed_split = split_run "tree rest_last_opt" List.rest_last_opt in
  let caught_split =
    split_run "catch-all rest_last (control)" (fun xs ->
        try Some (List.rest_last xs) with _ -> None)
  in
  let n_fixed_split_timeout =
    List.count fixed_split ~f:(String.equal "timeout")
  in
  let n_caught_split = List.count caught_split ~f:(String.equal "caught") in
  let split_shapes =
    Option.is_none (List.rest_last_opt [])
    &&
    match List.rest_last_opt [ 1; 2; 3 ] with
    | Some ([ 1; 2 ], 3) -> true
    | _ -> false
  in
  printf "tree zip_exn: %d of %d trials ended in the timeout\n" n_fixed_timeout
    trials;
  printf "Base zip_exn (control): %d of %d trials turned it into a mismatch\n"
    n_base_mismatch trials;
  printf "tree rest_last_opt: %d of %d trials ended in the timeout\n"
    n_fixed_split_timeout trials;
  printf
    "catch-all rest_last (control): %d of %d trials swallowed the timeout\n"
    n_caught_split trials;
  printf "rest_last_opt empty/nonempty shapes: %s\n"
    (if split_shapes then "ok" else "wrong");
  let ok =
    n_fixed_timeout = trials
    && n_fixed_split_timeout = trials
    && n_caught_split > 0 && split_shapes
  in
  printf "%s\n" (if ok then "PASS" else "FAIL");
  if not ok then exit 1
