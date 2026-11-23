(* Counters of the cells this library constructs, for a caller's run report
   (a diagnostic: nothing here is read back by any computation).

   [decomp_cells]: cells of every level built by full cylindrical
   decompositions ([Decomp.make], and so [Decomp.of_formula]), one per
   (cell, level) pair, the root cells included.  [decomps]: such
   decompositions.  [single_cells]: single cells built around a model
   ([LazardCell.cell], [SingleCell.mbp], [LinearCell.mbp]), one per call.

   Per domain, like the callers' own state, so a solve in a parallel domain
   counts only its own cells; [snapshot] and [reset] act on the calling
   domain's counters only.

   [check]: a hook the caller may install per domain ([set_check]), called
   at the start of every cell this library constructs (the two counting
   points below), before the cell's computation begins; it may raise to
   abandon the computation in progress there.  Nothing of this library is
   half-updated at those points (a cell is built from values computed
   before it), so a computation abandoned there leaves no state behind.  The
   default does nothing.  At a cell, [check] runs before [pause_point] (both
   below), so a computation that will be abandoned is not first suspended. *)
type t = {
  mutable decomp_cells : int;
  mutable decomps : int;
  mutable single_cells : int;
}

let key =
  Domain.DLS.new_key (fun () ->
      { decomp_cells = 0; decomps = 0; single_cells = 0 })

let get () = Domain.DLS.get key

(* [pause_hook ()]: the calling domain's hook, called by [pause_point] at
   points where this library may hand the processor to another computation:
   before each cell it builds (a cell of a full decomposition or a single
   cell), at each step of a projection ([Decomp.basis]: each member closed
   under derivatives, each member or pair projected) and at each
   factorisation of a single-cell construction ([LazardCell]).
   Default: a function that does nothing.  A caller that interleaves several
   computations in one domain as effect fibers installs there a function that
   may suspend the current fiber, and restores the previous hook when it is
   done.  At these points the library holds no external solver state open
   (every satisfiability query of [NraSat] is complete when it returns, and
   none is asked inside a projection, a factorisation or a cell
   construction), its mutable state is local to the current call, and its
   lazy values are local to the current call, so a suspension leaves nothing
   half-done that another fiber could see.  The one domain-wide flag a
   suspension can interleave, [LazardCell.certified], only ever goes from true
   to false.  Nothing in this library reads the hook's effect back. *)
let pause_hook_key : (unit -> unit) ref Domain.DLS.key =
  Domain.DLS.new_key (fun () -> ref (fun () -> ()))

let pause_hook () = Domain.DLS.get pause_hook_key
let pause_point () = !(pause_hook ()) ()

let reset () =
  let s = get () in
  s.decomp_cells <- 0;
  s.decomps <- 0;
  s.single_cells <- 0

let snapshot () =
  let s = get () in
  {
    decomp_cells = s.decomp_cells;
    decomps = s.decomps;
    single_cells = s.single_cells;
  }

let check_key : (unit -> unit) ref Domain.DLS.key =
  Domain.DLS.new_key (fun () -> ref (fun () -> ()))

let set_check f = Domain.DLS.get check_key := f
let check () = !(Domain.DLS.get check_key) ()

let decomp_cell () =
  check ();
  pause_point ();
  let s = get () in
  s.decomp_cells <- s.decomp_cells + 1

let decomp () =
  let s = get () in
  s.decomps <- s.decomps + 1

let single_cell () =
  check ();
  pause_point ();
  let s = get () in
  s.single_cells <- s.single_cells + 1
