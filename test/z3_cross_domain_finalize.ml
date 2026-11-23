(* Does a Z3 context whose OCaml handles live in two domains' heaps survive
   the collector, and do the solver's pooled contexts stay in one domain?

   The OCaml bindings count, per context, the handles that refer to it (the
   context handle itself and every solver, expression, model, ... made in it).
   Each finalizer decrements the count and then, in a separate read, deletes
   the context when it finds the count zero.  Under OCaml 5 each domain sweeps
   its own heap, so the finalizers of handles allocated by two domains run in
   parallel: two finalizers can both decrement and both read zero, and the
   context is deleted twice (glibc: "double free or corruption", or a
   segmentation fault).  A context made in one domain and used in another is
   exactly that case.

   Part 1 (the external defect, reported, never failing the test): in a child
   process, contexts made in a worker domain that stays alive, each with a
   solver made in the main domain, dropped and collected over
   [CROSS_DOMAIN_ROUNDS] rounds of [CROSS_DOMAIN_CONTEXTS] contexts; and a
   control with the solver made in the worker too.  With Z3 5.1.0 the first
   child is killed and the control survives.

   Part 2 (the property the solver relies on): [Z3interface.get_instance] and
   the clean pool hand a pooled context only to the domain that made it, so a
   context's handles never live in two domains' heaps.

   Exit 0 when part 2 holds, 1 when it fails. *)

open Core

let rounds =
  match Sys.getenv "CROSS_DOMAIN_ROUNDS" with
  | Some n -> Int.of_string n
  | None -> 40

let contexts_per_round =
  match Sys.getenv "CROSS_DOMAIN_CONTEXTS" with
  | Some n -> Int.of_string n
  | None -> 30

(* A worker domain that stays alive, so that the contexts it makes stay in
   its heap and are swept by it (a joined domain's heap is adopted by the
   survivors, and then nothing is swept in parallel). *)
type req = Make | Quit

let part1_child ~cross () =
  let req : req option Atomic.t = Atomic.make None in
  let reply : Z3.context list option Atomic.t = Atomic.make None in
  let worker =
    Stdlib.Domain.spawn (fun () ->
        let rec loop () =
          match Atomic.exchange req None with
          | Some Quit -> ()
          | Some Make ->
              Atomic.set reply
                (Some
                   (List.init contexts_per_round ~f:(fun _ ->
                        let ctx = Z3.mk_context [] in
                        (* the control: the solver made here too, so every
                           handle of the context is in this heap *)
                        if not cross then
                          ignore
                            (Sys.opaque_identity (Z3.Solver.mk_solver ctx None));
                        ctx)));
              loop ()
          | None ->
              Stdlib.Domain.cpu_relax ();
              loop ()
        in
        loop ())
  in
  for _ = 1 to rounds do
    Atomic.set req (Some Make);
    let rec wait () =
      match Atomic.exchange reply None with
      | Some cs -> cs
      | None ->
          Stdlib.Domain.cpu_relax ();
          wait ()
    in
    let ctxs = wait () in
    (* one solver per context, made here, in the main domain *)
    if cross then
      List.iter ctxs ~f:(fun ctx ->
          ignore (Sys.opaque_identity (Z3.Solver.mk_solver ctx None)));
    (* both sides dropped: the next full collection sweeps the context
       handles in the worker's heap and the solvers in this one, in parallel *)
    Gc.full_major ()
  done;
  Atomic.set req (Some Quit);
  Stdlib.Domain.join worker;
  Stdlib.exit 0

let part1 ~cross =
  (* in a child process, so that the crash it may provoke is observed
     rather than suffered *)
  match Core_unix.fork () with
  | `In_the_child -> part1_child ~cross ()
  | `In_the_parent pid -> (
      match Core_unix.waitpid pid with
      | Ok () -> `Survived
      | Error (`Signal s) -> `Killed (Signal.to_string s)
      | Error (`Exit_non_zero n) -> `Exit n)

let part2 () =
  let open Z3Smt.Z3interface in
  let failures = ref 0 in
  let check name b =
    if b then printf "ok   %s\n%!" name
    else (
      incr failures;
      printf "FAIL %s\n%!" name)
  in
  let cfg = [ ("model", "true") ] in
  let pool = Hashtbl.Poly.create () in
  let id = Some 4242 in
  (* made and returned by a worker domain *)
  let worker_inst =
    Stdlib.Domain.join
    @@ Stdlib.Domain.spawn (fun () ->
           let inst = get_instance id cfg pool in
           back_instance ~reset:ignore pool id inst;
           inst)
  in
  let main_inst = get_instance id cfg pool in
  check "get_instance does not hand a worker's context to another domain"
    (not (phys_equal main_inst.ctx worker_inst.ctx));
  back_instance ~reset:ignore pool id main_inst;
  let again = get_instance id cfg pool in
  check "get_instance still reuses the domain's own context"
    (phys_equal again.ctx main_inst.ctx);
  back_instance ~reset:ignore pool id again;
  (* the clean pool *)
  set_clean_reset_pool true;
  let worker_clean =
    Stdlib.Domain.join
    @@ Stdlib.Domain.spawn (fun () ->
           let inst = lease_clean_instance ~arith:None id cfg in
           release_clean_instance ~arith:None ~reusable:true id inst;
           inst)
  in
  let main_clean = lease_clean_instance ~arith:None id cfg in
  check "the clean pool does not lease a worker's context to another domain"
    (not (phys_equal main_clean.ctx worker_clean.ctx));
  release_clean_instance ~arith:None ~reusable:true id main_clean;
  let again = lease_clean_instance ~arith:None id cfg in
  check "the clean pool still reuses the domain's own context"
    (phys_equal again.ctx main_clean.ctx);
  set_clean_reset_pool false;
  !failures

let report what = function
  | `Survived -> printf "part 1, %s: survived %d rounds\n%!" what rounds
  | `Killed s -> printf "part 1, %s: child killed by %s\n%!" what s
  | `Exit n -> printf "part 1, %s: child exited %d\n%!" what n

let () =
  report "handles in one domain (control)" (part1 ~cross:false);
  report "handles in two domains (the defect shows when killed)"
    (part1 ~cross:true);
  let f = part2 () in
  printf "part 2: %d failures\n%!" f;
  if f > 0 then Stdlib.exit 1
