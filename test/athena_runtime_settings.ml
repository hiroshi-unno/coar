(* Linking Athena's rewriting step links Frama-C's kernel and with it the
   library frama-c.init, whose initialisation turns the recording of
   backtraces on and sets the minor heap; CoAR's executable puts both back,
   so that a build with Frama-C runs every other problem as a build without
   it does.  This checks that, linked as main.exe is (dune links both with
   -linkall when Frama-C is in), under three values of OCAMLRUNPARAM: unset,
   "b,s=1M" and "b=0" (see the comment in test/dune).  The expected values
   are the ones a build without Frama-C has: the minor heap the runtime's,
   and backtraces recorded by Base's rule (on unless OCAMLRUNPARAM names
   "b").  Prints one line and exits 1 on a difference. *)
open Core

let () =
  let expected_backtrace, expected_minor =
    match Sys.getenv "OCAMLRUNPARAM" with
    | Some "b,s=1M" -> (true, 1024 * 1024)
    | Some "b=0" -> (false, 262144)
    | None | Some "" -> (true, 262144)
    | Some other ->
        eprintf "unexpected OCAMLRUNPARAM=%s\n" other;
        exit 2
  in
  (* the module that puts the settings back is the one this names *)
  ignore (Athena.P2aEntry.available : bool);
  let backtrace = Stdlib.Printexc.backtrace_status () in
  let minor = (Gc.get ()).minor_heap_size in
  printf "frama-c linked: %b, backtraces recorded: %b (expected %b), minor heap: %d words (expected %d)\n"
    Athena.P2aEntry.available backtrace expected_backtrace minor
    expected_minor;
  if Bool.(backtrace <> expected_backtrace) || minor <> expected_minor then
    exit 1
