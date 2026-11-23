(* Does an exception raised while MaxSMT is solving leave no tracked constraint
   behind where a later question could meet it?

   [max_smt_of] asserts its soft constraints, each tracked by a literal, and
   loops on unsat cores.  It once took its instance from the shared pool and
   reset it only on normal return, so an exception between the assertions and
   the decoding of the model gave back an instance still holding them, and
   the next question asked in it inherited them.  Since then it asks in a
   context of its own that is never returned to the pool, and resets that
   solver on every exit.

   What is held, with an alarm whose handler raises aimed into the solving
   loop ([max_smt_of]'s [inner]) of a pigeonhole MaxSMT query:
   - the exception reaches the caller as raised, from inside [inner] (the
     backtrace says so; an alarm that lands while the context is being made
     tests nothing, so the delay is chosen from measured times, and the run is
     repeated a few times before the aim is reported as missed);
   - the pooled instance for the same id and configuration holds no assertion
     afterwards;
   - a later MaxSMT question on the same id answers as it does alone.
   The result is the exit status. *)
module U = Unix
open Core
open Ast
open Ast.LogicOld
exception Injected

let cfg = [ ("unsat_core", "true") ]

let time f =
  let t0 = U.gettimeofday () in
  let r = f () in
  (r, U.gettimeofday () -. t0)

let () =
  Stdlib.Printexc.record_backtrace true;
  let id = Some 81235 in
  let vars = List.init 8 ~f:(fun i ->
      Term.mk_var (Ident.Tvar ("p_" ^ Int.to_string i)) T_int.SInt) in
  let bounds = List.concat_map vars ~f:(fun x ->
      [Formula.leq (T_int.mk_int Z.zero) x;
       Formula.leq x (T_int.mk_int (Z.of_int 6))]) in
  let distinct = List.concat_mapi vars ~f:(fun i x ->
      List.filter_mapi vars ~f:(fun j y ->
          if i < j then Some (Formula.mk_neg (Formula.eq x y)) else None)) in
  let pigeons = [ Formula.and_of (bounds @ distinct) ] in
  let small = [ Formula.leq (T_int.mk_int Z.zero) (List.hd_exn vars) ] in
  let small_alone = Z3Smt.Z3interface.max_smt_of ~id Map.Poly.empty 1 small in
  (* the context's making, then the whole question uninterrupted *)
  let _, t_make =
    time (fun () -> Z3Smt.Z3interface.max_smt_of ~id Map.Poly.empty 1 small)
  in
  let _, t_all =
    time (fun () -> Z3Smt.Z3interface.max_smt_of ~id Map.Poly.empty 1 pigeons)
  in
  printf "times: small question %.3f s, pigeonhole question %.3f s\n" t_make t_all;
  let attempt k =
    (* past the making of the context, well before the question would end *)
    let delay = Float.max 0.005 (t_make +. ((t_all -. t_make) *. 0.4)) in
    let old = Stdlib.Sys.signal Stdlib.Sys.sigalrm
        (Stdlib.Sys.Signal_handle (fun _ -> raise Injected)) in
    let cancel () =
      ignore (U.setitimer U.ITIMER_REAL {U.it_interval = 0.; it_value = 0.});
      Stdlib.Sys.set_signal Stdlib.Sys.sigalrm old in
    ignore (U.setitimer U.ITIMER_REAL {U.it_interval = 0.; it_value = delay});
    let trace =
      try
        ignore (Z3Smt.Z3interface.max_smt_of ~id Map.Poly.empty 1 pigeons);
        cancel ();
        None
      with
      | Injected ->
          let trace = Stdlib.Printexc.get_backtrace () in
          cancel (); Some trace
      | e -> cancel (); raise e in
    printf "attempt %d: alarm at %.3f s, %s\n" k delay
      (match trace with
       | None -> "the question ended first"
       | Some t when String.is_substring t ~substring:"max_smt_of.inner" ->
           "raised inside the solving loop"
       | Some _ -> "raised outside the solving loop");
    trace
  in
  let rec aim k =
    match attempt k with
    | Some t when String.is_substring t ~substring:"max_smt_of.inner" -> Some t
    | _ when k < 5 -> aim (k + 1)
    | _ -> None
  in
  let inner_trace = aim 1 in
  let ins = Z3Smt.Z3interface.get_instance id cfg Z3Smt.Z3interface.instance_pool in
  let assertions = Z3.Solver.get_assertions ins.solver in
  let small_after = Z3Smt.Z3interface.max_smt_of ~id Map.Poly.empty 1 small in
  let failures = List.filter_opt [
      (if Option.is_none inner_trace then
         Some "no attempt raised inside max_smt_of.inner" else None);
      (if not (List.is_empty assertions) then
         Some (sprintf "the pooled instance holds %d assertion(s)"
                 (List.length assertions)) else None);
      (if Set.length small_after <> Set.length small_alone then
         Some "a later question answers differently from the same question alone"
       else None) ] in
  printf "remaining assertions:%d\n%s" (List.length assertions)
    (Option.value inner_trace ~default:"");
  List.iter failures ~f:(printf "FAIL: %s\n");
  printf "maxsmt_exception: %d failed\n" (List.length failures);
  if not (List.is_empty failures) then exit 1
