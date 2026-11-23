(* A measurement tool, not a check: reads an SMT-LIB file whose assertions are
   the negation of a validity question (the form the ladder's question dump
   writes as [qN_native.smt2]) and asks it in the sequence-axiom form
   ([Z3interface.prove_valid_by_seq_axioms]) and natively in a context of its
   own, REPEAT times each (default 1), with the phase-time account on, so that
   the report at exit says where each ask's time went (encoding, the parts of
   the conversion, the solver).  TIMEOUT=n is the budget in ms (default 1000).

     seqax_build_probe.exe IN *)
open Core
open Ast.LogicOld
module Z3i = Z3Smt.Z3interface

let () =
  match List.tl_exn (Array.to_list (Sys.get_argv ())) with
  | [ inp ] ->
      Common.PhaseTime.enable ();
      let neg =
        Formula.elim_let
        @@ SMT.Smtlib2.from_smt2_file ~print:(fun _ -> ()) ~inline:true inp
      in
      let phi = Formula.negate neg in
      let timeout =
        Option.value_map (Sys.getenv "TIMEOUT") ~default:1000 ~f:Int.of_string
      in
      let repeat =
        Option.value_map (Sys.getenv "REPEAT") ~default:1 ~f:Int.of_string
      in
      printf "size %d\n%!" (Formula.ast_size phi);
      for _ = 1 to repeat do
        let t = Core_unix.gettimeofday () in
        let r =
          Z3i.prove_valid_by_seq_axioms ~timeout ~id:None (get_fenv ()) phi
        in
        printf "axioms: %s in %.2f s\n%!"
          (match r with
          | Z3i.SeqAxProved -> "proved"
          | Z3i.SeqAxNotProved s -> "not proved: " ^ s
          | Z3i.SeqAxDeclined s -> "declined: " ^ s)
          (Core_unix.gettimeofday () -. t);
        let t = Core_unix.gettimeofday () in
        let r =
          Common.PhaseTime.with_phase "native" @@ fun () ->
          Z3i.check_valid ~fresh_solver:true ~timeout:(Some timeout) ~id:None
            (get_fenv ()) phi
        in
        printf "native: %s in %.2f s\n%!"
          (match r with
          | `Valid -> "valid"
          | `Invalid _ -> "invalid"
          | `Unknown s -> "unknown " ^ s
          | `Timeout -> "timeout"
          | _ -> "other")
          (Core_unix.gettimeofday () -. t)
      done
  | _ -> failwith "usage: seqax_build_probe.exe IN"
