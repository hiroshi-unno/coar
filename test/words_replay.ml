(* A measurement tool, not a check: reads an SMT-LIB file whose assertions are
   the negation of a validity question (the form the eliminator's question dump
   writes as [qN_native.smt2]) and runs the words route of the predicate
   eliminator on the question, as [pvar_elim_words_first] asks it, printing one
   line per piece (its size, whether it was proved, the seconds spent building
   forms and asking) and a summary.  The switches the route reads are taken
   from the environment:

     KEEP=1    [SeqInstantiation.words_by_pieces] (every piece tried; the
               residual's size printed) instead of [valid_by_word_forms]
     SKIP=1    [SeqInstantiation.skip_spent_budget_searches] on
     TIMEOUT=n the per-ask budget in ms (default 10000)
     IFACE=1   [Z3interface.set_words_interface] on (the separated form first)
     ARR=1     [Z3interface.set_words_seq_as_arrays] on (the solver's default)

     words_replay.exe IN *)
open Core

open Ast.LogicOld
module Z3i = Z3Smt.Z3interface
module SI = PCSatCommon.SeqInstantiation

let () =
  match List.tl_exn (Array.to_list (Sys.get_argv ())) with
  | [ inp ] ->
      let neg =
        Formula.elim_let
        @@ SMT.Smtlib2.from_smt2_file ~print:(fun _ -> ()) ~inline:true inp
      in
      let phi = Formula.negate neg in
      let timeout =
        Option.value_map (Sys.getenv "TIMEOUT") ~default:10000 ~f:Int.of_string
      in
      SI.skip_spent_budget_searches := Option.is_some (Sys.getenv "SKIP");
      if Option.is_some (Sys.getenv "IFACE") then Z3i.set_words_interface true;
      if Option.is_some (Sys.getenv "ARR") then Z3i.set_words_seq_as_arrays true;
      let asks = ref 0 and ask_secs = ref 0. in
      let t0 = Core_unix.gettimeofday () in
      let note m = printf "%s at %.2f s\n%!" m (Core_unix.gettimeofday () -. t0) in
      let ask c =
        incr asks;
        let t = Core_unix.gettimeofday () in
        let r =
          Z3i.check_valid_by_words ~timeout:(Some timeout) ~id:None (get_fenv ()) c
        in
        let d = Core_unix.gettimeofday () -. t in
        ask_secs := !ask_secs +. d;
        printf "  ask size %d: %s in %.2f s\n%!" (Formula.ast_size c)
          (match r with `Valid -> "valid" | _ -> "not proved")
          d;
        r
      in
      printf "%s: question size %d, reads a word %b\n%!" (Filename.basename inp)
        (Formula.ast_size phi)
        (Z3i.reads_int_as_word phi);
      let outcome =
        if Option.is_some (Sys.getenv "KEEP") then
          match SI.words_by_pieces ~two_rounds_first:true ~note ~ask phi with
          | `Proved -> "PROVED"
          | `Ask_whole -> "none proved"
          | `Rest psi -> sprintf "rest of size %d" (Formula.ast_size psi)
        else if SI.valid_by_word_forms ~two_rounds_first:true ~note ~ask phi then
          "PROVED"
        else "not proved"
      in
      let total = Core_unix.gettimeofday () -. t0 in
      printf "skipped searches: %d\n" !SI.skipped_spent_searches;
      printf "SUMMARY %s: %s, %d asks, %.2f s total, %.2f s asking, %.2f s building\n"
        (Filename.basename inp) outcome !asks total !ask_secs (total -. !ask_secs)
  | _ ->
      eprintf "usage: words_replay.exe IN\n";
      exit 2
