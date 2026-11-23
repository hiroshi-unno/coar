(* Running the program at fixed addresses, so that a run is a function of
   its input.

   [ensure ()]: only when the environment variable COAR_FIXED_LAYOUT is set
   (any value; an option, off by default): when the process was started
   with address-space layout randomisation on (Linux), switch it off and
   replace the process by a fresh run of the same executable with the same
   arguments and environment ([execv] of /proc/self/exe); otherwise, or when
   that cannot be done, return and let the run go on as it is.  Called first
   thing in [main], before any thread, domain or child process exists.
   Without the variable it does nothing, so a default run is the process
   its caller started (the same pid, the system's layout).

   Why: Z3's answers to the same query, given the same sequence of earlier
   calls, depend on the addresses its objects land at -- a nonlinear real
   query's model (one of many valid ones) differed from run to run with
   randomised addresses and agreed in every run with fixed ones.  Those
   models steer searches that are built from them (the stochastic Horn
   search projects at them), so the same input took visibly different
   searches run to run: a valid answer at depth 4 in one run, at depth 5 or a
   memory-out in others.  Fixing the addresses changes no answer's meaning
   (every answer of this program is checked or exact regardless of which
   model a solver returns); it makes the run repeatable.  Address
   randomisation is a defence against memory-corruption exploits of a
   process handling hostile input; this program reads its own benchmark
   files.  An option rather than the default because a fixed layout is one
   draw among the layouts: the runs it makes repeatable answered
   differently from default runs on some inputs. *)

external layout_fixed : unit -> bool = "coar_layout_fixed"
external fix_layout_for_exec : unit -> bool = "coar_fix_layout_for_exec"

let ensure () =
  if
    Option.is_some (Sys.getenv_opt "COAR_FIXED_LAYOUT")
    && (not (layout_fixed ()))
    && Sys.file_exists "/proc/self/exe"
    && fix_layout_for_exec ()
  then
    try Unix.execv "/proc/self/exe" Sys.argv
    with Unix.Unix_error _ -> (* the run goes on with the layout it has *) ()
