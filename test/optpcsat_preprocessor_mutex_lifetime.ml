(* OptPCSat serializes preprocessing because the preprocessing pipeline uses
   shared process state.  An asynchronous exception must release that mutex,
   or the next optimization request blocks forever.  Exercise the helper used
   by the production preprocessor with both asynchronous exceptions that can
   cross the critical section. *)

let check label condition = if not condition then failwith label

let interrupted_by expected f =
  match f () with
  | exception caught when caught == expected -> true
  | _ -> false

let check_interrupt label exn =
  let mutex = Mutex.create () in
  check
    (label ^ " was not propagated")
    (interrupted_by exn (fun () ->
         OptPCSat.Optimizer.with_preprocessor_lock mutex (fun () -> raise exn)));
  check
    (label ^ " left the preprocessor mutex locked")
    (OptPCSat.Optimizer.with_preprocessor_lock mutex (fun () -> 17) = 17)

let () =
  check_interrupt "Sys.Break" Sys.Break;
  check_interrupt "Timer.Timeout" Common.Timer.Timeout;
  print_endline "OptPCSat preprocessor mutex released after interruption"
