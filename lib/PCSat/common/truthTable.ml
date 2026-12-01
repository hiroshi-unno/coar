open Core
open Common.Ext
open Ast
open Ast.LogicOld

type table = {
  (* the matrix itself; named apart from the record so that an access does not
     read [table.cells], which says nothing about which is which *)
  mutable cells : (int, Bigarray.int_elt, Bigarray.c_layout) IncrBigArray2.t;
  mutable qarr : Formula.t IncrArray.t;
  mutable aarr : ExAtom.t IncrArray.t;
  qenv : (Formula.t, int) Hashtbl.Poly.t;
  aenv : (ExAtom.t, int) Hashtbl.Poly.t;
  mutable params : sort_env_list;
  mutable qconds :
    ((Formula.t, QualDep.t) Map.Poly.t * Formula.t * Formula.t) option
    IncrArray.t;
      (** per column, a remembered [qdep_cond qdeps qual]: the dependency map
          and the column's qualifier it was computed for (both kept to be
          compared physically) and the result; see [column_cond] *)
}
(** truth table *)

let res_valid = 1
let res_invalid = -1
let res_unknown = 0

let res_encode = function
  | Some true -> res_valid
  | Some false -> res_invalid
  | None -> res_unknown

let str_of_res r =
  if r = res_valid then "T"
  else if r = res_invalid then "F"
  else if r = res_unknown then "_"
  else failwith ""

let create_table ?(def_length = 16) () =
  {
    cells =
      IncrBigArray2.create Bigarray.int Bigarray.c_layout def_length def_length;
    qarr = Array.create ~len:def_length (Formula.mk_true ());
    aarr = Array.create ~len:def_length (ExAtom.mk_true ());
    qenv = Hashtbl.Poly.create ();
    aenv = Hashtbl.Poly.create ();
    params = [];
    qconds = Array.create ~len:def_length None;
  }

let clone_table t =
  {
    params = t.params;
    aenv = Hashtbl.Poly.copy t.aenv;
    qenv = Hashtbl.Poly.copy t.qenv;
    qarr = t.qarr;
    aarr = t.aarr;
    cells = t.cells;
    qconds = Array.copy t.qconds;
  }

let length_of_quals table = Hashtbl.Poly.length table.qenv
let length_of_atoms table = Hashtbl.Poly.length table.aenv

exception Undecided_in_time

(* A budget, in milliseconds, for each validity question [eval_pred_aux] asks
   while it is set ([with_valid_budget]); [None], the default, asks without
   one.  It is held per domain, so a phase that sets it cannot change what a
   parallel domain asks.  A question the solver does not decide within it
   leaves the cell undecided, exactly as an unanswered question does, and is
   not recorded as "not valid" (see [eval_pred_aux]), so a later question
   without a budget can still decide it: only answers can be lost, never a
   cell decided wrongly. *)
let valid_budget_key : int option Domain.DLS.key =
  Domain.DLS.new_key (fun () -> None)

let valid_budget_ms () = Domain.DLS.get valid_budget_key

(* Contract: runs [f] with the budget set to [ms] and restores the previous
   budget on every exit, raising included; [None] leaves the budget as it is. *)
let with_valid_budget ms f =
  match ms with
  | None -> f ()
  | Some _ ->
      let saved = Domain.DLS.get valid_budget_key in
      Domain.DLS.set valid_budget_key ms;
      Exn.protect ~f ~finally:(fun () -> Domain.DLS.set valid_budget_key saved)

(* A resource limit (Z3's [rlimit], a count of its own steps) for each
   validity question the truth tables ask while it is set: the same contract
   as [with_valid_budget] -- a question not decided within it leaves its cell
   undecided and is not recorded -- but a bound that does not depend on the
   machine's load or speed.  With both set, both apply.  [None], the default,
   adds none.  Per domain. *)
let valid_rlimit_key : int option Domain.DLS.key =
  Domain.DLS.new_key (fun () -> None)

let valid_rlimit () = Domain.DLS.get valid_rlimit_key

(* Contract: runs [f] with the resource limit set to [r], restored on every
   exit; [None] leaves it as it is. *)
let with_valid_rlimit r f =
  match r with
  | None -> f ()
  | Some _ ->
      let saved = Domain.DLS.get valid_rlimit_key in
      Domain.DLS.set valid_rlimit_key r;
      Exn.protect ~f ~finally:(fun () -> Domain.DLS.set valid_rlimit_key saved)

(* A budget, in milliseconds, for a refutation of a cell that Z3 left
   undecided within [with_valid_budget]'s budget: cvc5 with model-based
   instantiation looks for a model of the cell's negation, and Z3 confirms it
   with the model pinned ([Cvc5.Cvc5Validity.refute_by_checked_model]); only a
   confirmed model decides the cell "not valid".  [None], the default, asks
   nothing.  Per domain, as the budget is.  Why: on Thrust inputs whose
   universal functions are store chains over a constant array indexed by an
   uninterpreted sort, Z3 answered such cells "unknown" after 18-46 s or not
   at all, and cvc5 found a model of each negation in under 0.3 s. *)
let refuter_ms_key : int option Domain.DLS.key =
  Domain.DLS.new_key (fun () -> None)

let refuter_ms () = Domain.DLS.get refuter_ms_key

(* Contract: runs [f] with the refuter budget set to [ms], restored on every
   exit; [None] leaves it as it is. *)
let with_refuter ms f =
  match ms with
  | None -> f ()
  | Some _ ->
      let saved = Domain.DLS.get refuter_ms_key in
      Domain.DLS.set refuter_ms_key ms;
      Exn.protect ~f ~finally:(fun () -> Domain.DLS.set refuter_ms_key saved)

(* The largest number of instances of one quantified body
   [Ast.FiniteSortExpansion.expand] may build for a cell's validity question
   while it is set ([with_finite_sorts]); [None], the default, asks every
   question as it is.  Per domain.  The rewrite is an equivalence for validity
   on its shape and returns the question unchanged off it, so a cell can be
   decided where it was not and is never decided otherwise than the question
   as given would be if the solver decided it. *)
let finite_sorts_key : int option Domain.DLS.key =
  Domain.DLS.new_key (fun () -> None)

let finite_sorts () = Domain.DLS.get finite_sorts_key

(* Contract: runs [f] with the instance cap set to [n], restored on every
   exit; [None] leaves it as it is. *)
let with_finite_sorts n f =
  match n with
  | None -> f ()
  | Some _ ->
      let saved = Domain.DLS.get finite_sorts_key in
      Domain.DLS.set finite_sorts_key n;
      Exn.protect ~f ~finally:(fun () -> Domain.DLS.set finite_sorts_key saved)

(* Whether [shaped] passes [~svar_free_definitions:true] to
   [Ast.FiniteSortExpansion.expand_why]: a question whose defining context
   holds only definitions whose sorts reach no sort variable, or
   non-recursive definitions the question does not reach
   ([Ast.FiniteSortExpansion.admissible_context]), is expanded instead of
   declined.
   Per domain, [false] by default; set with [with_finite_sorts_svar_free_definitions]. *)
let finite_sorts_svar_free_definitions_key : bool Domain.DLS.key =
  Domain.DLS.new_key (fun () -> false)

(* Contract: runs [f] with the switch set to [b], restored on every exit;
   [false] leaves it as it is. *)
let with_finite_sorts_svar_free_definitions b f =
  if not b then f ()
  else
    let saved = Domain.DLS.get finite_sorts_svar_free_definitions_key in
    Domain.DLS.set finite_sorts_svar_free_definitions_key true;
    Exn.protect ~f ~finally:(fun () ->
        Domain.DLS.set finite_sorts_svar_free_definitions_key saved)

(* the question [is_valid] is asked: [phi] expanded by
   [Ast.FiniteSortExpansion.expand] when [with_finite_sorts] is set and [phi]
   has its shape, [phi] itself otherwise.  The events count both outcomes of
   a question that binds a sort variable, for the phase report. *)
let shaped ~fenv phi =
  match finite_sorts () with
  | None -> phi
  | Some max_instances -> (
      match
        Ast.FiniteSortExpansion.expand_why
          ~svar_free_definitions:
            (Domain.DLS.get finite_sorts_svar_free_definitions_key)
          ~fenv ~max_instances phi
      with
      | `Expanded phi' ->
          Common.PhaseTime.event "tt-finite-sorts-expanded";
          (* the expansions only [svar_free_definitions] admits: a nonempty
             defining context, declined without the switch *)
          if not (Map.Poly.is_empty fenv) then
            Common.PhaseTime.event "tt-finite-sorts-expanded/defining-context";
          phi'
      | `Inapplicable -> phi
      | `Declined why ->
          Common.PhaseTime.event "tt-finite-sorts-declined";
          Common.PhaseTime.event
            ("tt-finite-sorts-declined/"
            ^ List.hd_exn (String.split why ~on:':'));
          (* [COAR_TT_FINITE_DECLINE_LOG=path] (a diagnostic, inert without
             it): each declined question appended to [path] with its reason *)
          (match Sys.getenv "COAR_TT_FINITE_DECLINE_LOG" with
          | Some path when not (String.is_empty path) ->
              Out_channel.with_file path ~append:true ~f:(fun oc ->
                  Out_channel.output_string oc
                    (sprintf ";; declined %s\n%s\n" why (Formula.str_of phi)))
          | _ -> ());
          phi)

(* Whether a cell whose validity question [Z3interface.may_not_return] refuses
   is left undecided instead of asked.  Such a question binds a sequence under
   a quantifier, and Z3's own budget does not hold on it: a labeling phase was
   observed asking one, with no budget, for minutes, when a guard carried a
   law over sequences from the clause it was derived from.  Leaving the cell
   undecided is what an unanswered question does, and the question is not
   recorded, as under a strict deadline.  Process-wide, set from the
   validator's configuration; off, nothing changes. *)
let leave_unreturnable_cells_undecided =
  (* global-ok: fallback for direct truth-table callers outside a validator *)
  ref false

let leave_unreturnable_cells_key =
  Domain.DLS.new_key ~split_from_parent:Fn.id (fun () -> None)

let configured_leave_unreturnable_cells () =
  Domain.DLS.get leave_unreturnable_cells_key

let with_leave_unreturnable_cells enabled f =
  let previous = Domain.DLS.get leave_unreturnable_cells_key in
  Domain.DLS.set leave_unreturnable_cells_key (Some enabled);
  Exn.protect ~f ~finally:(fun () ->
      Domain.DLS.set leave_unreturnable_cells_key previous)

let leave_unreturnable_cells () =
  Option.value (configured_leave_unreturnable_cells ())
    ~default:!leave_unreturnable_cells_undecided

(* Whether a cell whose qualifier applies a defined function (a
   [define-fun-rec], a datatype's size function) is first rewritten by
   [Evaluator.unfold_rec_apps]: every application is replaced by its
   definition's body at its arguments, the recursion following the guards,
   and the rewritten qualifier is used only when no defined function is left
   in it; otherwise the cell is evaluated as before.  The rewriting is an
   equivalence in every model (each step is an instance of the definition's
   equation, see [Evaluator.unfold_rec_apps]), so a cell is decided exactly
   as a solver that settled the question would decide it, never otherwise.
   What it changes is how: at a ground example a qualifier such as
   [length l > 0] or [add2(x, k) = r] needs as many unfoldings as the
   arguments are large, which evaluation does at once, while the validity
   question it replaces is a quantified one for the solver (the definition's
   equation), answered under the query's budget or not at all.  At a
   parametric example a guard reading a parameter stays undecided, the
   rewriting gives up and the cell goes the old way (a value there needs
   induction).  Process-wide, set from PCSat's
   [eval_recursive_qualifiers_ground]; off, nothing changes. *)
let eval_recursive_qualifiers_ground = Atomic.make false

(* Whether a cell that needs induction is left undecided without asking the
   solver.  A cell is skipped when it is parametric and its qualifier, with
   the row's arguments substituted, applies a defined function (a
   [define-fun-rec], a datatype's size function) whose unfolding
   ([Evaluator.unfold_rec_apps_why]) stops at a guard that reads one of the
   example's parameters: the guard decides whether the recursion goes on, so
   the value at every instance of the parameters is a statement about the
   whole recursion, which in general takes induction (for [add2(1, 2 + c0)],
   positive for every [c0 >= 0], it does: z3 and cvc5, the latter with
   [--quant-ind], both fail to decide it in 10 s, and with no budget on a
   cell the question never returns).  Every other cell is evaluated as
   before: a ground one, one whose unfolding completes, one whose unfolding
   gives up for another reason (an unknown function, the fuel, a guard
   reading only variables that are not parameters), and one whose qualifier
   applies no defined function.
   CONTRACT: a skipped cell is [None], which is exactly what an unanswered or
   timed-out question produces, and nothing is recorded for it; so soundness
   is that of a timeout.  What it costs is completeness: a skipped cell that
   the solver would have decided (some do, quickly) stays undecided.  The
   test is structural, not a budget.  Process-wide, set from PCSat's
   [skip_induction_cells]; off, nothing changes. *)
let skip_induction_cells = Atomic.make false

(* A COUNT, NOT A PASS: with [COAR_RECQUAL_CENSUS=1], every cell
   [eval_pred_aux] evaluates whose qualifier, once the row's arguments are
   substituted, applies a function of the function environment (a
   [define-fun-rec], a datatype's size function) is counted, split by whether
   the cell is ground (no free variable in the qualifier or the row's
   condition) or parametric, by whether evaluation alone decided it or the
   solver was asked, and by the outcome; the solver's wall time is summed.
   One line to stderr at exit or, with the phase-time account on, at its
   report (also made on a signal or a hand-over to a forked copy), and a
   snapshot at most once a second (a run killed with neither runs no
   [at_exit], and its last snapshot can predate most of its cells);
   [COAR_RECQUAL_CENSUS=2] also prints every formula of such a cell handed
   to the solver.  Without the variable nothing is walked. *)
module RecQualCensus = struct
  (* evaluated now: a [lazy] forced by two domains at once raises [Lazy.Undefined] *)
  let on =
    Lazy.from_val
      (match Sys.getenv "COAR_RECQUAL_CENSUS" with
      | Some ("1" | "2" | "true" | "yes") -> true
      | _ -> false)

  (* per class (0 ground, 1 parametric), at [8 * class +]: 0 cells; 1 decided
     without the solver; 2 solver asked; 3 of those decided; 4 solver calls;
     5 solver microseconds; 6 cells whose qualifier [unfold_cell] rewrote
     into one applying no defined function; 7 cells left undecided by
     [skip_induction_cells] (counted under "decided without the solver" too,
     since no solver was asked) *)
  let counts = Array.init 16 ~f:(fun _ -> Atomic.make 0)
  let registered = Atomic.make false

  let report () =
    let g i = Atomic.get counts.(i) in
    let line c k =
      sprintf
        "%s cells=%d by_eval=%d solver_asked=%d solver_decided=%d \
         solver_calls=%d solver_ms=%d unfolded=%d skipped=%d"
        k (g (8 * c)) (g ((8 * c) + 1)) (g ((8 * c) + 2))
        (g ((8 * c) + 3)) (g ((8 * c) + 4)) (g ((8 * c) + 5) / 1000)
        (g ((8 * c) + 6)) (g ((8 * c) + 7))
    in
    Stdlib.Printf.eprintf "[recqual-census] pid=%d %s | %s\n%!"
      (Core_unix.getpid () |> Pid.to_int)
      (line 0 "ground") (line 1 "parametric")

  (* a run killed at its budget (or a forked copy killed by its parent) runs no
     [at_exit], so a snapshot is also printed after a cell whenever a second
     has passed since the last one; the last line of a process is its count *)
  let last = Atomic.make 0.

  let snapshot () =
    let now = Common.Clock.now_s () in
    let l = Atomic.get last in
    if Float.(now -. l >= 1.) && Atomic.compare_and_set last l now then report ()

  (* The once-a-second snapshot alone is not the count of a run killed at its
     budget: its last line is whichever snapshot came last, and when every
     cell applying a defined function is evaluated within a second of the
     first one (a run whose later rounds build no such cell), that line is
     the one printed at the first solver question, before any cell had been
     counted -- [cells=0 ... solver_calls=1] although dozens of cells were
     evaluated.  So the count is also printed by the phase-time account's
     report, when that account is on, which every way of ending the process
     makes: a termination signal and a run handed to a forked copy end it
     without running [at_exit].  Printed once: whichever comes first. *)
  let final = Atomic.make false

  let final_report () = if not (Atomic.exchange final true) then report ()

  let register () =
    if not (Atomic.exchange registered true) then (
      Stdlib.at_exit final_report;
      Common.PhaseTime.at_report final_report)

  (* [COAR_RECQUAL_CENSUS=2]: also print each formula handed to the solver *)
  (* evaluated now: a [lazy] forced by two domains at once raises [Lazy.Undefined] *)
  let verbose =
    Lazy.from_val (match Sys.getenv "COAR_RECQUAL_CENSUS" with Some "2" -> true | _ -> false)

  let add i n = ignore (Atomic.fetch_and_add counts.(i) n : int)
end

(* The condition a qualifier's dependencies put on its cells, over the
   predicate's parameters: [true] for a qualifier with no dependency, and the
   simplified dependency formula, with the qualifier's own literal set to
   [true], otherwise.  A function of [qdeps] and [qual] alone -- it does not
   read the atom -- given the process-wide environments and simplifier
   switches, which are set before solving starts. *)
let qdep_cond ~print qdeps qual =
  match Map.Poly.find qdeps qual with
  | None -> Formula.mk_true ()
  | Some qdep ->
      print
      @@ lazy (sprintf "[eval_pred_aux] eval_qdep: %s" (QualDep.str_of qdep));
      let qdep =
        QualDep.map_atom qdep ~f:(function
          | QualDep.LFormula (phi, _) when Stdlib.(phi = qual) ->
              QualDep.mk_atom QualDep.LTrue
          | lit -> QualDep.mk_atom lit)
      in
      Evaluator.simplify @@ QualDep.formula_of qdep

(* [qdep_cond qdeps table.qarr.(qi)], computed once per column rather than
   once per cell: every cell of a column used to recompute it, a dependency
   lookup keyed by a formula and a simplification, although it does not depend
   on the cell's atom.
   Exact: a remembered value is returned only for the same dependency map and
   the same qualifier, both compared physically (a new map or a column slot
   reused for another qualifier misses and recomputes), and a value is
   remembered only when computing it drew no fresh name (the global counter
   unmoved and no replay of names active), so it is the value the per-cell
   computation returns, not merely one equal up to names; when a fresh name
   was drawn every call recomputes, as before. *)
let column_cond ~print (table : table) qdeps qi =
  let qual = table.qarr.(qi) in
  match if qi < Array.length table.qconds then table.qconds.(qi) else None with
  | Some (qdeps', qual', c) when phys_equal qdeps' qdeps && phys_equal qual' qual
    ->
      c
  | _ ->
      let before = Atomic.get Ident.tvar_count in
      let c = qdep_cond ~print qdeps qual in
      if
        (not (Ident.replaying_fresh_names ()))
        && Atomic.get Ident.tvar_count = before
      then
        table.qconds <- IncrArray.auto_set table.qconds qi (Some (qdeps, qual, c));
      c

(* The bound of [asks_for_a_long_sequence], [0] meaning off.  Process-wide, set
   from PCSat's [simplifier.truth_table_long_sequence_bound]. *)
let long_sequence_bound = Atomic.make 0

(* [asks_for_a_long_sequence phi]: the bound [k] of [long_sequence_bound] is
   positive, [phi] has a free sequence-sorted variable, and an integer literal
   of absolute value at least [k] occurs in [phi] (under binders too).

   Why: Z3 (5.1.0, also 5.3.3 and the 5.3.4 nightly) answers a question that
   forces a free sequence to be long by building it one element at a time:
   [len s > N],
   a sequence equal to [seq.extract s N (len s - N)] and a recursive
   definition applied to [s] and to [N] (unfolded [N] times) each take
   seconds at [N = 100] to [1000] and do not return at the thousands a
   counterexample model puts in an example, while memory grows to gigabytes.
   Z3's own budgets do not bound it: on z3 5.1.0 a 3 s [timeout] stopped
   neither [len s > 1000] nor the suffix equality asked after a [push] within
   40 s, and an [rlimit] of 10^6 stopped the first in about a second while
   10^7 and 10^8 did not stop it within 40 s, nor 10^6 the second.  The
   recursive shape does keep both budgets, but a cell is asked with none
   unless a phase sets one.  Such literals come from
   counterexample models, so a cell's question meets them whenever an example
   carries one beside a sequence parameter.  The test reads only the shape:
   it neither asks the solver nor depends on time or load. *)
let asks_for_a_long_sequence ~bound:k phi =
  k > 0
  && SeqLengthForm.has_free_seq_var phi
  &&
  let bound = Z.of_int k in
  let found = ref false in
  Formula.iter_term phi ~f:(function
    | Term.FunApp (T_int.Int n, [], _) when Z.geq (Z.abs n) bound ->
        found := true
    | _ -> ());
  (* counted as the phase event [<phase>/tt-long-sequence-refused], so that a
     phase report says where and how often the refusal acted *)
  if !found then
    Common.PhaseTime.event_here ~in_copy:true "tt-long-sequence-refused";
  !found

(* The bound of [asks_for_a_deep_unfolding], [0] meaning off.  Process-wide,
   set from PCSat's [simplifier.truth_table_deep_unfolding_bound]. *)
let deep_unfolding_bound = Atomic.make 0 (* global-ok: a process-wide config switch, set once at solver start-up from the configuration, as [long_sequence_bound] *)

(* [asks_for_a_deep_unfolding fenv phi]: the bound [k] of
   [deep_unfolding_bound] is positive and [phi] applies a function of [fenv]
   (a [define-fun-rec]) to ground arguments, no variable in them, among which
   an integer literal of absolute value at least [k] occurs.

   Why: Z3 (5.1.0) rewrites an application of a recursive definition whose
   arguments are values when the formula is ASSERTED, unfolding the
   definition along its guards before any check starts, so neither the
   check's timeout nor a resource limit applies: with [:timeout 2000],
   [pow2 100000] for [pow2 n = ite (n <= 0) 1 (2 * pow2 (n - 1))] took 8 s
   and 480 MB, and [pow2 10000000] passed 3 GB in 10 s.  A counterexample
   model puts such literals in an example ([4611686018427387905], that is
   2^62 + 1, was seen), and a cell's question substitutes the example's
   arguments into a qualifier applying the definition, so the question is a
   ground application of depth 2^62: three copies of one Thrust run each grew
   past 2 GB inside [Z3_solver_assert] until the run was killed at 8 GB.  The
   test reads only the shape: it neither asks the solver nor depends on time
   or load; it may select an application whose recursion does not descend on
   the large argument, and then costs a cell Z3 would have decided.  An
   application whose argument still has a variable is not selected: Z3
   unfolds it during the search, step by step, under the check's budget. *)
let asks_for_a_deep_unfolding ~bound:k fenv phi =
  k > 0
  &&
  let bound = Z.of_int k in
  let large_literal t =
    let found = ref false in
    Term.iter_term t ~f:(function
      | Term.FunApp (T_int.Int n, [], _) when Z.geq (Z.abs n) bound ->
          found := true
      | _ -> ());
    !found
  in
  let found =
    Set.exists (Formula.fvar_apps_of phi) ~f:(function
      | Term.FunApp (FVar (f, _, _), ts, _) ->
          Map.Poly.mem fenv f
          && List.for_all ts ~f:(fun t -> Set.is_empty (Term.tvs_of t))
          && List.exists ts ~f:large_literal
      | _ -> false)
  in
  (* counted as the phase event [<phase>/tt-deep-unfolding-refused], so that
     a phase report says where and how often the refusal acted *)
  if found then
    Common.PhaseTime.event_here ~in_copy:true "tt-deep-unfolding-refused";
  found

(* A cell's validity question.  With [SeqLengthForm.enabled] a question over
   free sequence variables is first asked over their lengths and arrays
   ([SeqLengthForm.decide_z3]), whose answer, when it gives one, is the
   answer to the same question; otherwise, and with the switch off, it is
   asked of Z3 as it always was -- except that a question
   [asks_for_a_long_sequence] or [asks_for_a_deep_unfolding] selects (the
   latter before the length form, which may ask Z3 too) is not asked at all
   and raises
   [Undecided_in_time], which [eval_pred_aux] reads as an undecided cell
   without recording any answer for the question.
   CONTRACT of that refusal: the cell becomes [None] ([res_unknown]), exactly
   what a refused or timed-out question produces, so no cell is decided that
   would not have been, and no verdict can change; what it costs is
   completeness, a refused question Z3 would have decided (some are, at
   once, in a fresh context) leaving its cell undecided. *)
(* Whether a cell's validity question that binds an integer existentially
   and reads a sequence by [seq.nth] is asked with that existential's
   instances beside it ([with_int_instances]).  Process-wide, set from PCSat's
   [simplifier.truth_table_int_instances]; off, every question is asked as
   it was. *)
let int_instances = Atomic.make false (* global-ok: a process-wide configuration switch, set once from the configuration before any solve *)

(* [fresh_quantified] of the policy every caller without a policy of its own
   reads ([default_policy]): the synthesizer's truth tables among them.
   Process-wide, set from PCSat's [simplifier.truth_table_fresh_quantified]
   before any solve; off, every cell question is asked in a pooled context. *)
let fresh_quantified_cells = Atomic.make false (* global-ok: a process-wide configuration switch, set once from the configuration before any solve *)

(* [ground_store_ranges] of the [default_policy]; set from PCSat's
   [simplifier.truth_table_ground_store_ranges] before any solve, as
   [fresh_quantified_cells] is. *)
let ground_store_ranges_cells = Atomic.make true (* global-ok: a process-wide configuration switch, set once from the configuration before any solve *)

(* [ematching_off_race] of the [default_policy]; set from PCSat's
   [simplifier.truth_table_ematching_off_race] before any solve, as
   [fresh_quantified_cells] is. *)
let ematching_off_race_cells = Atomic.make false (* global-ok: a process-wide configuration switch, set once from the configuration before any solve *)

(* [free_array_index_sets] of the [default_policy]; set from PCSat's
   [simplifier.truth_table_free_array_index_sets] before any solve, as
   [fresh_quantified_cells] is. *)
let free_array_index_sets_check =
  lazy (Option.is_some (Sys.getenv "COAR_TT_INDEX_SETS_CHECK"))

let free_array_index_sets_cells = Atomic.make false (* global-ok: a process-wide configuration switch, set once from the configuration before any solve *)

(* [fresh_quantified_pool] of the [default_policy]; set from PCSat's
   [simplifier.truth_table_fresh_quantified_pool] before any solve, as
   [fresh_quantified_cells] is. *)
let fresh_quantified_pool_cells = Atomic.make false (* global-ok: a process-wide configuration switch, set once from the configuration before any solve *)

type policy = {
  eval_ground_qualifiers : bool;
  skip_induction : bool;
  seq_length_form : bool;
  instantiate_ints : bool;
  long_sequence : int;
  deep_unfolding : int;
  row_shared_simplify : bool;
      (* [update_with_atom] evaluates a row inside one scope of
         [Evaluator.with_shared_simplify_scope] *)
  fresh_quantified : bool;
      (* [z3_is_valid] asks a quantified question in a Z3 context of its own
         ([fresh_context_quantified_cell]) *)
  ematching_off_race : bool;
      (* such a question is raced against the same question with E-matching
         off ([race_ematching_off]) *)
  fresh_quantified_pool : bool;
      (* such a question's context of its own is a clean pooled one when one
         that declares exactly the definitions the question reaches is
         waiting ([Z3interface.with_clean_reset_pool_keyed]) *)
  ground_store_ranges : bool;
      (* a closed integer quantifier of a cell question whose bound variable
         occurs only in comparisons with numerals and as the index of reads of
         ground arrays is decided by evaluation
         ([Ast.RangePin.decide_ground_store_ranges]) instead of being asked *)
  free_array_index_sets : bool;
      (* a quantified validity question of a cell whose quantifiers are
         positive universals and positive integer existentials over reads of
         free arrays at the bound variable is asked as the quantifier-free
         question of the same validity
         ([Ast.RangePin.free_array_index_sets]) *)
}

(* A solver owns this immutable policy.  The atomics remain only as the
   defaults of direct truth-table callers; production labelers pass their
   solver's policy explicitly, so concurrent solvers cannot overwrite one
   another's choices. *)
let make_policy ?(row_shared_simplify = true) ?(fresh_quantified = false)
    ?(ematching_off_race = false) ?(ground_store_ranges = true)
    ?(free_array_index_sets = false)
    ?(fresh_quantified_pool = false)
    ~eval_ground_qualifiers
    ~skip_induction ~seq_length_form ~instantiate_ints ~long_sequence
    ~deep_unfolding () =
  let positive = function Some k when k > 0 -> k | _ -> 0 in
  {
    eval_ground_qualifiers;
    skip_induction;
    seq_length_form;
    instantiate_ints;
    long_sequence = positive long_sequence;
    deep_unfolding = positive deep_unfolding;
    row_shared_simplify;
    fresh_quantified;
    ematching_off_race;
    fresh_quantified_pool;
    ground_store_ranges;
    free_array_index_sets;
  }

let policy_key : policy option Domain.DLS.key =
  Domain.DLS.new_key ~split_from_parent:Fn.id (fun () -> None)

let with_policy policy f =
  let saved = Domain.DLS.get policy_key in
  Domain.DLS.set policy_key (Some policy);
  Exn.protect ~f ~finally:(fun () -> Domain.DLS.set policy_key saved)

let default_policy () =
  match Domain.DLS.get policy_key with
  | Some policy -> policy
  | None ->
      {
        eval_ground_qualifiers = Atomic.get eval_recursive_qualifiers_ground;
        skip_induction = Atomic.get skip_induction_cells;
        seq_length_form = Atomic.get SeqLengthForm.enabled;
        instantiate_ints = Atomic.get int_instances;
        long_sequence = Atomic.get long_sequence_bound;
        deep_unfolding = Atomic.get deep_unfolding_bound;
        row_shared_simplify = true;
        fresh_quantified = Atomic.get fresh_quantified_cells;
        ematching_off_race = Atomic.get ematching_off_race_cells;
        fresh_quantified_pool = Atomic.get fresh_quantified_pool_cells;
        ground_store_ranges = Atomic.get ground_store_ranges_cells;
        free_array_index_sets = Atomic.get free_array_index_sets_cells;
      }

(* Whether [phi] (in negation normal form) has an existential binding an
   integer that is reached from the root through conjunctions, disjunctions
   and universals alone, and reads a sequence by [seq.nth] anywhere: the
   questions [with_int_instances] rewrites.  Cheap, and it selects every
   question the instantiation can add an instance to. *)
let has_int_existential_over_seq phi =
  let rec reached = function
    | Formula.BinaryOp ((Formula.And | Formula.Or), p, q, _) ->
        reached p || reached q
    | Formula.Bind (Formula.Forall, _, body, _) -> reached body
    | Formula.Bind (Formula.Exists, senv, body, _) ->
        List.exists senv ~f:(fun (_, s) ->
            match s with T_int.SInt -> true | _ -> false)
        || reached body
    | _ -> false
  in
  reached phi
  && not
     @@ Set.is_empty
          (Formula.filtered_terms_of phi ~f:(function
            | Term.FunApp (T_seq.SqNth _, _, _) -> true
            | _ -> false))

(* The node budget of one [with_int_instances] rewrite; a quantifier met
   after it is spent is left without instances, which keeps the rewrite
   exact (the quantifiers stay) and only offers fewer instances. *)
let int_instances_max_nodes = 5000

(* [with_int_instances phi]: with [int_instances] on and [phi] selected by
   [has_int_existential_over_seq], [phi] in negation normal form with its
   positive universals made fresh free variables and every integer
   existential kept beside instances at the positions the body reads
   ([PCSatCommon.SeqInstantiation.instantiate_int ~keep_all]: the units of a
   concatenation read by [seq.nth] at the bound variable, among others);
   otherwise [phi] unchanged.

   CONTRACT, for VALIDITY only: the result is valid exactly when [phi] is.
   Making a positive universal a fresh free variable keeps validity, and each
   instance [body[k := t]] of [exists k. body] implies it, so
   [exists k. body] and [(exists k. body) \/ body[k := t]] are equivalent.
   So a cell is decided by it exactly as by [phi]; what changes is only
   whether the solver finds the answer.  No model of the result's negation is
   a countermodel of [phi] in [phi]'s own variables, and none is read: the
   callers read validity alone.  Any failure of the rewrite asks [phi].

   Why: a parametric example puts a free sequence [d] at the head of a
   concatenation with units ([d ++ [0] ++ [100]]), and a qualifier
   [forall k. 0 < k < len s -> s[k] = k] at it asks whether some [k] breaks
   it.  The answer needs the two positions [len d] and [len d + 1]; Z3 5.1.0
   left the question without them undecided at 60 s on three random seeds and
   answered it in process after 48 and 101 s (one labeling phase spent 150 s
   of its 163 s on two such cells), and decides it with the two instances
   added in 0.02 s. *)
let with_int_instances ~enabled phi =
  if not enabled then phi
  else
    let nnf = Formula.nnf_of phi in
    if not (has_int_existential_over_seq nnf) then phi
    else
      match
        SeqInstantiation.instantiate_int ~keep_all:true
          ~max_nodes:int_instances_max_nodes
          (SeqInstantiation.skolemize_positive_universals nnf)
      with
      | phi' ->
          Common.PhaseTime.event "tt-int-instances";
          phi'
      | exception exn_ when not (Common.Timer.is_async exn_) ->
          Common.PhaseTime.event "tt-int-instances-failed";
          phi

(* [fresh_context_quantified_cell policy phi]: whether a cell's validity
   question is asked in a Z3 context of its own ([Z3interface.is_valid
   ~fresh_solver:true]) rather than in a pooled one: with [policy]'s
   [fresh_quantified], for a question that holds a quantifier.  The question
   and the reading of the answer are the same.  A shape
   [Z3interface.may_not_return] refuses is not kept out: the pooled ask has
   no budget either, so the fresh one is not less likely to return, and the
   question that showed the defect binds a tuple whose sort reaches a
   sequence.  Why: a pooled context has been pushed, and Z3
   then answers a quantified goal with its bare [smt] core and without its
   default preprocessing (see [Z3interface.check_sat]'s [fresh_solver]); a cell
   question over sort variables, sequences and a constant array, asked with no
   budget, ran to the run's 400 s end in a pooled context in the labeller and in
   the synthesizer's constraint generation, and the same question given alone
   to the z3 5.1.0 binary was [unsat] in 0.04 s. *)
let fresh_context_quantified_cell policy phi =
  policy.fresh_quantified && not (Formula.is_quantifier_free phi)

(* The wall-clock time a quantified cell question asked through
   [race_ematching_off] is given before its E-matching-off copy is started.
   It drops no work (the question as asked keeps running, and its answer is
   read whenever it comes); it only decides which questions cost a second
   copy.  The questions the race is for ran for minutes (to the end of 400 s
   runs), and their E-matching-off asks answered in 0.1-0.3 s, so a second
   spent first costs them little, while a question answered within it -- the
   usual cell question -- forks no second copy. *)
let ematching_off_race_delay_ms = 1000

(* No budget of its own for either copy: each lives until the other decides
   (or this process ends), as the in-process ask has no budget. *)
let ematching_off_race_unbounded_ms = 7 * 24 * 3600 * 1000

(* [race_ematching_off ~id fenv phi ~plain] answers a quantified cell
   question [plain ()] (the validity of [phi], read as [Z3interface.is_valid]
   reads it: [true] when proved valid, [false] otherwise), asking it in a forked
   copy and, when that copy has not answered after
   [ematching_off_race_delay_ms], also in a second copy with Z3's E-matching off
   ([Z3interface.with_ematching false], a context of its own).

   CONTRACT: the result is [plain ()]'s answer, except that a proof or a
   refutation from the E-matching-off copy, when it comes first, is read
   instead: [true] for valid, [false] for invalid.  Both are answers to the
   same question (only Z3's instantiation strategy differs: an [unsat] is a
   refutation of the same assertions, a [sat] a model MBQI has checked against
   every quantifier), and [plain] reads them the same way; an undecided
   answer of the E-matching-off copy is never read, and the question as asked
   is then awaited as before.  So the result differs from [plain ()] only
   where [plain ()] would have returned [false] for an undecided question
   (Z3's "unknown") that the other ask proved valid, or would not have
   returned at all.  Nothing is dropped and no answer is cut by a budget:
   neither copy has one (the question as asked had none in process); the
   E-matching-off copy is killed when the question as asked answers first
   or when it is itself undecided, and the question as asked when the
   E-matching-off copy decides.  When no copy can be made (another domain
   runs, the memory budget does not hold it) or this process is itself a
   question copy, [plain ()] is asked here, as without the race; a first copy
   that dies is asked again here.  Every forked copy is killed and reaped
   before this returns or raises.

   Why race and not ask in turn: the in-process ask cannot be read before it
   returns, and Z3 may not return at all, so the question as asked goes to a
   copy too; asking the E-matching-off question first would add its time to
   every cell question it does not decide, and asking it after a budget
   would drop the work done.  Why: on a Thrust input the labeller's quantified
   cell question (universals over sort variables, ownership carriers as nested
   arrays, sequences) ran to the end of a 400 s run in a context of its own,
   and the same question given alone to the z3 5.1.0 binary timed out at 60 s
   with Z3's defaults and was [unsat] with [smt.ematching=false]. *)
let race_ematching_off ~id fenv phi ~plain =
  let ev s = Common.PhaseTime.event ("tt-ematching-off-race/" ^ s) in
  if Atomic.get Common.ForkGuard.in_question_copy then (
    ev "in-copy";
    plain ())
  else
    match
      ForkedQuery.start ~ms:ematching_off_race_unbounded_ms (fun () ->
          Some (plain ()))
    with
    | None ->
        ev "not-forked";
        plain ()
    | Some first ->
        ev "asked";
        let other = ref None in
        Common.Timer.protect
          ~finally:(fun () ->
            ForkedQuery.cancel first;
            Option.iter !other ~f:ForkedQuery.cancel)
        @@ fun () ->
        let as_asked () =
          match ForkedQuery.await first with
          | Some (Some b) -> b
          | _ ->
              ev "lost";
              plain ()
        in
        if
          not
            (List.is_empty
               (ForkedQuery.ready ~ms:(Some ematching_off_race_delay_ms)
                  [ first ]))
        then (
          ev "within-delay";
          as_asked ())
        else
          match
            ForkedQuery.start ~ms:ematching_off_race_unbounded_ms (fun () ->
                Z3Smt.Z3interface.with_ematching false (fun () ->
                    match
                      Z3Smt.Z3interface.decide_valid ~fresh_solver:true ~id
                        fenv phi
                    with
                    | `Valid -> Some true
                    | `Invalid -> Some false
                    | `Undecided _ -> None))
          with
          | None ->
              ev "other-not-forked";
              as_asked ()
          | Some e -> (
              other := Some e;
              ev "started";
              match ForkedQuery.ready ~ms:None [ first; e ] with
              | rs when List.exists rs ~f:(phys_equal first) ->
                  ForkedQuery.cancel e;
                  ev "as-asked-first";
                  as_asked ()
              | _ -> (
                  match ForkedQuery.await e with
                  | Some (Some b) ->
                      ForkedQuery.cancel first;
                      ev (if b then "valid" else "invalid");
                      b
                  | _ ->
                      ev "undecided";
                      as_asked ()))

let z3_is_valid ~policy ~id fenv phi =
  if asks_for_a_deep_unfolding ~bound:policy.deep_unfolding fenv phi then
    raise Undecided_in_time;
  match
    if policy.seq_length_form then
      SeqLengthForm.decide_z3 ~id fenv phi
    else None
  with
  | Some b -> b
  | None ->
      if asks_for_a_long_sequence ~bound:policy.long_sequence phi then
        raise Undecided_in_time
      else
        let phi = with_int_instances ~enabled:policy.instantiate_ints phi in
        if fresh_context_quantified_cell policy phi then (
          Common.PhaseTime.event "tt-fresh-quantified";
          (* under [fresh_quantified_pool] the context of its own may be a
             clean pooled one holding exactly the definitions this question
             reaches, which spares a new context and its share of a forced
             collection; the question is the same *)
          let plain () =
            (if policy.fresh_quantified_pool then
               Z3Smt.Z3interface.with_clean_reset_pool_keyed
             else fun f -> f ())
            @@ fun () ->
            Z3Smt.Z3interface.is_valid ~fresh_solver:true ~id fenv phi
          in
          if policy.ematching_off_race then
            race_ematching_off ~id fenv phi ~plain
          else plain ())
        else Z3Smt.Z3interface.is_valid ~id fenv phi

let z3_check_valid ~policy ~timeout ~id fenv phi =
  if asks_for_a_deep_unfolding ~bound:policy.deep_unfolding fenv phi then
    raise Undecided_in_time;
  match
    if policy.seq_length_form then
      SeqLengthForm.decide_z3 ~timeout ~id fenv phi
    else None
  with
  | Some true -> `Valid
  | Some false -> `Invalid []
  | None ->
      if asks_for_a_long_sequence ~bound:policy.long_sequence phi then
        raise Undecided_in_time
      else
        match
          Z3Smt.Z3interface.check_valid ~timeout ~id fenv
            (with_int_instances ~enabled:policy.instantiate_ints phi)
        with
        (* a countermodel of the rewritten question names its fresh
           variables, not [phi]'s; only the verdict is passed on *)
        | `Invalid _ when policy.instantiate_ints -> `Invalid []
        | r -> r

(* [constructor_coverage_truth phi]: [Some b] when [phi] has one of the shapes
   below and then has the truth value [b] under every model and every
   valuation of its free variables, so that [phi] is valid exactly when
   [b]; [None] (ask the solver) for every other formula.  The shapes, for one
   variable [z] of an inductive datatype [D] (not a codatatype):
     [exists z. L_1 /\ ... /\ L_n], each [L_i] an exclusion
       [z <> C(a_1, ..., a_k)] or [forall ys. z <> C(a_1, ..., a_k)];
     [forall z. E_1 \/ ... \/ E_n], each [E_i] the matching inclusion
       [z = C(as)] or [exists ys. z = C(as)] (the negation of the first shape);
     and the negation of either.
   Each argument [a_j] is either one of the literal's own bound variables
   [ys], each used at most once in the literal, or a term mentioning neither
   [z] nor any of [ys]; anything else (a bound variable under a function, a
   repeated one, a literal over another variable) declines.
   Why the answer is the same in every model: SMT-LIB fixes the domain of an
   inductive datatype to its constructor terms, constructors are injective
   and pairwise distinct, and [Int] and [Real] are infinite in every model.
   Read the first shape as "some value of [D] escapes every exclusion".  An
   exclusion whose arguments are all its own distinct bound variables
   removes every value built by [C] (a nullary [z <> C] is such an exclusion
   with no arguments).  Any other exclusion pins at least one field [j] of
   [C] to the value of a term [a_j] independent of [z] and [ys], so it
   removes only values whose field [j] is that value.  Hence:
   - a constructor that no exclusion removes wholly and that has no fields is
     itself a value escaping every exclusion;
   - one that no exclusion removes wholly and whose fields are all [Int] or
     [Real] has an escaping value: at each field choose a number different
     from the finitely many values pinned there (whatever the free variables
     denote), and constructor injectivity keeps the result apart from every
     instance of every exclusion over [C], and disjointness from those over
     the other constructors;
   - when every constructor is removed wholly, no value escapes, because
     every value of [D] is built by some constructor.
   The first two make the first shape true and the last makes it false, in
   each case independently of the model and the valuation; a constructor with
   a field of another sort that no exclusion removes wholly decides nothing
   (finitely many values of a finite field sort could all be pinned), and
   then the formula declines unless another constructor already escapes.
   Such a cell (a qualifier saying that some value of a datatype avoids a few
   constructor instances) took a pooled Z3 context more than 200 s where the
   same question in a new process answered in 0.02 s, so it is decided here
   before any solver is asked. *)
let constructor_coverage_truth phi =
  let module E = struct
    exception Decline
  end in
  let is_var z = function
    | Term.Var (x, _, _) -> Ident.tvar_equal x z
    | _ -> false
  in
  (* [exclusion z ~bound eq]: [(cons name, all args own distinct bound vars)]
     for an (in)equality [z ~ C(args)] whose other side is a constructor of
     [z]'s datatype, with [bound] the literal's own binder *)
  let exclusion dt z ~bound t1 t2 =
    let cons_side =
      if is_var z t1 then t2 else if is_var z t2 then t1 else raise E.Decline
    in
    match cons_side with
    | Term.FunApp (T_dt.DTCons (name, _, dt'), args, _)
      when String.(Datatype.name_of dt' = Datatype.name_of dt) ->
        let bound_vars = Set.Poly.of_list (List.map bound ~f:fst) in
        let used = ref Set.Poly.empty in
        let all_bound =
          List.fold args ~init:true ~f:(fun acc a ->
              match a with
              | Term.Var (y, _, _) when Set.mem bound_vars y ->
                  if Set.mem !used y then raise E.Decline;
                  used := Set.add !used y;
                  acc
              | _ ->
                  let fv = Term.tvs_of a in
                  if Set.mem fv z || not (Set.is_empty (Set.inter fv bound_vars))
                  then raise E.Decline;
                  false)
        in
        (name, all_bound)
    | _ -> raise E.Decline
  in
  (* the exclusions of one conjunct ([`Neq]) or one disjunct ([`Eq]) *)
  let rec literal dt z polarity ~bound = function
    | Formula.Atom (Atom.App (Predicate.Psym T_bool.Neq, [ t1; t2 ], _), _)
      when Stdlib.(polarity = `Neq) ->
        exclusion dt z ~bound t1 t2
    | Formula.Atom (Atom.App (Predicate.Psym T_bool.Eq, [ t1; t2 ], _), _)
      when Stdlib.(polarity = `Eq) ->
        exclusion dt z ~bound t1 t2
    | Formula.UnaryOp
        (Formula.Not, Formula.Atom (Atom.App (Predicate.Psym T_bool.Eq, [ t1; t2 ], _), _), _)
      when Stdlib.(polarity = `Neq) ->
        exclusion dt z ~bound t1 t2
    | Formula.Bind (Formula.Forall, ys, body, _)
      when Stdlib.(polarity = `Neq) && List.is_empty bound ->
        literal dt z polarity ~bound:ys body
    | Formula.Bind (Formula.Exists, ys, body, _)
      when Stdlib.(polarity = `Eq) && List.is_empty bound ->
        literal dt z polarity ~bound:ys body
    | _ -> raise E.Decline
  in
  let rec flatten op = function
    | Formula.BinaryOp (op', p1, p2, _) when Stdlib.(op = op') ->
        flatten op p1 @ flatten op p2
    | p -> [ p ]
  in
  (* the truth value of [exists z:dt. /\ exclusions] *)
  let escapes dt exclusions =
    let verdicts =
      List.map (Datatype.conses_of dt) ~f:(fun cons ->
          let name = Datatype.name_of_cons cons in
          if
            List.exists exclusions ~f:(fun (n, all_bound) ->
                all_bound && String.(n = name))
          then `Removed
          else if
            List.for_all (Datatype.sorts_of_cons dt cons) ~f:(fun s ->
                Term.is_int_sort s || Term.is_real_sort s)
          then `Escapes
          else `Unknown)
    in
    if List.exists verdicts ~f:(Stdlib.( = ) `Escapes) then Some true
    else if List.for_all verdicts ~f:(Stdlib.( = ) `Removed) then Some false
    else None
  in
  let rec truth = function
    | Formula.UnaryOp (Formula.Not, p, _) -> Option.map (truth p) ~f:not
    | Formula.Bind (Formula.Exists, [ (z, T_dt.SDT dt) ], body, _)
      when Datatype.is_dt dt ->
        escapes dt
          (List.map (flatten Formula.And body)
             ~f:(literal dt z `Neq ~bound:[]))
    | Formula.Bind (Formula.Forall, [ (z, T_dt.SDT dt) ], body, _)
      when Datatype.is_dt dt ->
        Option.map ~f:not
          (escapes dt
             (List.map (flatten Formula.Or body) ~f:(literal dt z `Eq ~bound:[])))
    | _ -> None
  in
  try truth phi with E.Decline -> None

(* [cond_of_qual], when given, must be [qdep_cond ~print qdeps qual]
   ([column_cond] supplies it), and is then used instead of recomputing it. *)
let eval_pred_aux ?cond_of_qual ?policy ~print ~id fenv qdeps (params, qual)
    (param_senv, cond, _sorts, args) =
  let policy = Option.value policy ~default:(default_policy ()) in
  print
  @@ lazy
       (sprintf "[eval_pred_aux] evaluating %s with (%s => %s)"
          (Formula.str_of qual) (Formula.str_of cond)
          (String.concat_map_list ~sep:"," ~f:Term.str_of args));
  let cond' =
    match cond_of_qual with
    | Some c -> c
    | None -> qdep_cond ~print qdeps qual
  in
  (match Sys.getenv "COAR_TT" with
   | Some _ when List.length params <> List.length args ->
       Stdlib.prerr_endline
       @@ Printf.sprintf "[TT] params=%d (%s) args=%d (%s) qual=%s"
            (List.length params)
            (String.concat ~sep:"," (List.map ~f:(fun (x, _) -> Ident.name_of_tvar x) params))
            (List.length args)
            (String.concat_map_list ~sep:"," ~f:Term.str_of args)
            (Formula.str_of qual)
   | _ -> ());
  let sub =
    Map.Poly.of_alist_exn @@ List.zip_exn (List.map ~f:fst params) args
  in
  (* the phase report splits a cell's cost into substitution, range
     expansion and evaluation ([cell-subst], [cell-expand], [cell-eval]) *)
  let phi, cond =
    Common.PhaseTime.with_phase "cell-subst" (fun () ->
        ( Formula.subst sub qual,
          Formula.mk_and cond @@ Formula.subst sub cond' ))
  in
  print @@ lazy (sprintf "[eval_pred_aux] cond: %s" (Formula.str_of cond));
  print @@ lazy (sprintf "[eval_pred_aux] phi: %s" (Formula.str_of phi));
  let census_class =
    if
      Lazy.force RecQualCensus.on
      && not (Set.is_empty (Formula.fvar_apps_of phi))
    then (
      RecQualCensus.register ();
      Some
        (if Set.is_empty (Formula.tvs_of phi) && Set.is_empty (Formula.tvs_of cond)
         then 0
         else 1))
    else None
  in
  let ground_on = policy.eval_ground_qualifiers in
  let skip_on = policy.skip_induction in
  (* [`Skip]: the cell needs induction (see [skip_induction_cells]) *)
  let unfolded =
    if (ground_on || skip_on) && not (Set.is_empty (Formula.fvar_apps_of phi))
    then (
      let t0 = Common.Clock.now_ns () in
      let r = Evaluator.unfold_rec_apps_why phi in
      if Lazy.force RecQualCensus.verbose then
        Stdlib.Printf.eprintf "[recqual-census] unfold %.3f s %s -> %s\n%!"
          (Time_ns.Span.to_sec (Time_ns.diff (Common.Clock.now_ns ()) t0))
          (Formula.str_of phi)
          (match r with
          | Ok p -> Formula.str_of p
          | Error (Evaluator.Stop_at_guard c) -> "stop at guard " ^ Term.str_of c
          | Error Evaluator.Stop_other -> "none");
      match r with
      | Error (Evaluator.Stop_at_guard c)
        when skip_on
             && Set.exists (Term.tvs_of c) ~f:(Map.Poly.mem param_senv) ->
          `Skip
      | Ok phi' when ground_on -> `Unfolded phi'
      | _ -> `As_before)
    else `As_before
  in
  let phi, cond =
    match unfolded with
    | `Unfolded phi' ->
        Option.iter census_class ~f:(fun c -> RecQualCensus.add ((8 * c) + 6) 1);
        ( phi',
          if Set.is_empty (Formula.fvar_apps_of cond) then cond
          else Option.value (Evaluator.unfold_rec_apps cond) ~default:cond )
    | `Skip | `As_before -> (phi, cond)
  in
  (* integer quantifiers over a ground range expanded into their instances
     when configured ([Ast.RangePin.expand_ground], an equivalence) *)
  let phi, cond =
    Common.PhaseTime.with_phase "cell-expand" (fun () ->
        ( Ast.RangePin.expand_ground_configured phi,
          Ast.RangePin.expand_ground_configured cond ))
  in
  let asked = ref false in
  (* With [COAR_TT_ASK_LOG=path] in the environment, each question a cell
     sends to the solver is written to [path] before it is asked (so a run
     stopped inside one leaves that question there) and its seconds are
     appended to [path.tsv] after; a question that took at least
     [COAR_TT_ASK_SLOW_S] seconds (default 1) is also appended whole to
     [path.slow], so a slow question that does return is kept beside the one
     a stopped run leaves in [path]; every solver check the question makes
     is written as SMT-LIB to [path.q_k.smt2] before it is asked, and kept
     as [path.slow_<digest>_k.smt2] when the question was slow; a
     diagnostic, inert without the variable.  [path] is the main domain's
     name: a question asked from domain N writes [path.d<N>] and its
     derived files, and one asked in a forked process adds [.p<pid>]
     ([Z3interface.diag_path]), so the primal and dual tasks solving at once
     keep their own open question rather than overwrite each other's *)
  let ask f phi =
    match Sys.getenv "COAR_TT_ASK_LOG" with
    | Some path when not (String.is_empty path) ->
        let path = Z3Smt.Z3interface.diag_path path in
        let text = Formula.str_of phi in
        let where = Common.PhaseTime.current_path () in
        Out_channel.write_all path ~data:(";; " ^ where ^ "\n" ^ text);
        let t0 = Common.Clock.now_ns () in
        let r =
          Z3Smt.Z3interface.with_query_dump (path ^ ".q") (fun () -> f phi)
        in
        let secs = Time_ns.Span.to_sec (Time_ns.diff (Common.Clock.now_ns ()) t0) in
        let digest = Md5.to_hex (Md5.digest_string text) in
        Out_channel.with_file (path ^ ".tsv") ~append:true ~f:(fun oc ->
            Out_channel.output_string oc
              (sprintf "%.3f\t%d\t%s\t%s\n" secs (String.length text) digest
                 where));
        let slow =
          match Sys.getenv "COAR_TT_ASK_SLOW_S" with
          | Some v -> Option.value (Float.of_string_opt v) ~default:1.
          | None -> 1.
        in
        if Float.(secs >= slow) then (
          Out_channel.with_file (path ^ ".slow") ~append:true ~f:(fun oc ->
              Out_channel.output_string oc
                (sprintf ";; %.3f s %s %s\n%s\n" secs digest where text));
          (* keep the solver's own form of each check it made *)
          List.iter (List.range 0 8) ~f:(fun k ->
              let q = sprintf "%s.q_%d.smt2" path k in
              if Stdlib.Sys.file_exists q then
                Stdlib.Sys.rename q
                  (sprintf "%s.slow_%s_%d.smt2" path digest k)));
        r
    | _ -> (
    match census_class with
    | None -> f phi
    | Some c ->
        asked := true;
        RecQualCensus.add ((8 * c) + 4) 1;
        RecQualCensus.snapshot ();
        if Lazy.force RecQualCensus.verbose then
          Stdlib.Printf.eprintf "[recqual-census] ask %s %s\n%!"
            (if c = 0 then "ground" else "parametric")
            (Formula.str_of phi);
        let t0 = Common.Clock.now_ns () in
        Exn.protect
          ~f:(fun () -> f phi)
          ~finally:(fun () ->
            RecQualCensus.add ((8 * c) + 5)
              (Int.of_float @@ Time_ns.Span.to_us
              @@ Time_ns.diff (Common.Clock.now_ns ()) t0)))
  in
  (* Inside a solve given a strict deadline ([SolveDeadline]) a validity
     question goes to the solver with the time left as its budget, and not at
     all once the deadline has passed: a row is evaluated against every
     qualifier, each question without a budget otherwise, and one labeling
     phase of a nested solve was observed running for minutes past its
     deadline.  A question not asked, or not decided in time, leaves the cell
     undecided ([None]), as an unanswered question does; a ground cell is
     still decided by evaluation.  It is signalled by an exception rather
     than answered "not valid" because the evaluator records every answer in
     a table that outlives the nested solve, and a recorded "not valid" would
     keep the cell undecided in the enclosing solve, which has no deadline.
     Without a strict deadline nothing changes.  A budget set by
     [with_valid_budget] is applied the same way, capped by the time left
     before a strict deadline when there is one; with neither, a question is
     asked as it always was. *)
  (* the phase report counts the cells that reach a solver and their time,
     beside the cells of [update_with_atom] and [update_with_qualifier] *)
  (* Under [COAR_Z3_RLIMIT_LOG] each solver check a cell question makes is
     logged with the label [truth-table@<phase path>] (the phase that asked:
     a labeling, a synthesis row or a rebuilt hypothesis space), with or
     without a resource limit set, so the work of every cell question can be
     read in Z3's own deterministic units; a diagnostic, inert without the
     variable (no label is installed then) *)
  let ask f phi =
    Common.PhaseTime.with_phase "cell-ask" (fun () ->
        if Option.is_some (Lazy.force Z3Smt.Z3interface.rlimit_log_file) then
          Z3Smt.Z3interface.with_rlimit
            ~label:("truth-table@" ^ Common.PhaseTime.current_path ())
            None
            (fun () -> ask f phi)
        else ask f phi)
  in
  (* [by_ranges is_valid]: [is_valid] for the validity questions
     [Evaluator.check] makes of the cell (the cell's formula under its
     condition, simplified), with each closed integer quantifier whose bound
     variable occurs only in comparisons with numerals and as the index of
     reads of ground arrays first decided by evaluating its body at one point
     of each interval those numerals and the arrays' stored indices cut the
     integers into ([Ast.RangePin.decide_ground_store_ranges], an equivalence
     in every model).  A question left quantifier-free and closed
     is answered by evaluation; one that does not evaluate, or keeps a
     quantifier, is asked of [is_valid] as rewritten.  Same answers: the
     question asked is equivalent to the one it replaces in every model *)
  (* [by_index_sets is_valid phi]: with [policy]'s [free_array_index_sets],
     a quantified [phi] that [Ast.RangePin.free_array_index_sets] makes
     quantifier-free is asked in that form, which is valid exactly when [phi]
     is, so in a pooled context rather than a fresh one; any other question
     is asked as it is.  Same answers: only validity is read of it *)
  let by_index_sets is_valid phi =
    if (not policy.free_array_index_sets) || Formula.is_quantifier_free phi
    then is_valid phi
    else
      match
        Common.PhaseTime.with_phase "cell-free-array-index-sets" (fun () ->
            Ast.RangePin.free_array_index_sets phi)
      with
      | Some psi ->
          Common.PhaseTime.event "tt-free-array-index-sets/decided";
          let r = is_valid psi in
          (* a diagnostic, inert without the variable: the question as it
             was is asked too, and a different answer is reported *)
          if Lazy.force free_array_index_sets_check then (
            let r0 = is_valid phi in
            if Bool.(r <> r0) then (
              Common.PhaseTime.event "tt-free-array-index-sets/MISMATCH";
              Stdlib.Printf.eprintf
                "[tt-free-array-index-sets] MISMATCH %b (rewritten) %b \
                 (asked)\n  %s\n  %s\n%!"
                r r0 (Formula.str_of phi) (Formula.str_of psi))
            else Common.PhaseTime.event "tt-free-array-index-sets/checked");
          r
      | None ->
          Common.PhaseTime.event "tt-free-array-index-sets/kept";
          is_valid phi
  in
  (* every question [by_ranges] sends on is first offered to
     [constructor_coverage_truth], which answers a datatype coverage
     question without the solver; the answer is the one the solver would
     have to give, since the formula's truth value is the same in every
     model and valuation *)
  let by_ranges is_valid phi =
    let is_valid =
      let is_valid = by_index_sets is_valid in
      fun phi ->
        match constructor_coverage_truth phi with
        | Some b ->
            Common.PhaseTime.event "tt-constructor-coverage/decided";
            b
        | None -> is_valid phi
    in
    if (not policy.ground_store_ranges) || Formula.is_quantifier_free phi then
      is_valid phi
    else
      let phi', decided, kept =
        Common.PhaseTime.with_phase "cell-ground-ranges" (fun () ->
            Ast.RangePin.decide_ground_store_ranges phi)
      in
      if kept > 0 then
        Common.PhaseTime.event "tt-ground-bounded-universal/kept";
      if decided = 0 then is_valid phi
      else (
        Common.PhaseTime.event "tt-ground-bounded-universal/decided";
        match
          if
            Formula.is_quantifier_free phi'
            && Set.is_empty (Formula.tvs_of phi')
            && Set.is_empty (Formula.fvar_apps_of phi')
          then
            try Some (Evaluator.eval phi')
            with exn_ when not (Common.Timer.is_async exn_) -> None
          else None
        with
        | Some b ->
            Common.PhaseTime.event "tt-ground-bounded-universal/evaluated";
            b
        | None -> is_valid phi')
  in
  let res =
    Common.PhaseTime.with_phase "cell-eval" @@ fun () ->
    (* a resource limit alone ([with_valid_rlimit]) also takes the budgeted
       branch, whose undecided answer leaves the cell undecided; the plain
       branch would read Z3's "unknown" through [z3_is_valid] *)
    match
      match SolveDeadline.cap_ms_strict (valid_budget_ms ()) with
      | None when Option.is_some (valid_rlimit ()) -> Some 0
      | b -> b
    with
    | _ when (match unfolded with `Skip -> true | _ -> false) ->
        Option.iter census_class ~f:(fun c -> RecQualCensus.add ((8 * c) + 7) 1);
        None
    | None when leave_unreturnable_cells () -> (
        let is_valid phi =
          let phi = shaped ~fenv phi in
          if Z3Smt.Z3interface.may_not_return phi then raise Undecided_in_time
          else ask (z3_is_valid ~policy ~id fenv) phi
        in
        try Evaluator.check ~cond (by_ranges is_valid) phi
        with Undecided_in_time -> None)
    | None -> (
        (* [z3_is_valid] raises [Undecided_in_time] on a question it refuses
           ([asks_for_a_long_sequence]); with the bound off it never does, and
           this is the call it always was *)
        try
          Evaluator.check ~cond
            (by_ranges (fun phi ->
                 ask (z3_is_valid ~policy ~id fenv) (shaped ~fenv phi)))
            phi
        with Undecided_in_time -> None)
    | Some _ -> (
        let is_valid phi =
          let phi = shaped ~fenv phi in
          if
            SolveDeadline.expired_strict ()
            || leave_unreturnable_cells ()
               && Z3Smt.Z3interface.may_not_return phi
          then raise Undecided_in_time
          else
            match
              (* only a set limit is installed: [with_rlimit None] would
                 clear a limit an enclosing caller set *)
              let asked () =
                ask
                  (z3_check_valid
                     ~policy
                     ~timeout:(SolveDeadline.cap_ms_strict (valid_budget_ms ()))
                     ~id fenv)
                  phi
              in
              (match valid_rlimit () with
              | None -> asked ()
              | Some _ as r ->
                  Z3Smt.Z3interface.with_rlimit ~label:"truth-table" r asked)
            with
            | `Valid -> true
            | `Invalid _ -> false
            | _ -> (
                (* [with_refuter]: Z3 left the cell undecided within the
                   budget; a refutation by a checked cvc5 model decides it
                   not valid, anything else leaves it undecided *)
                match refuter_ms () with
                | Some ms when Cvc5.Cvc5Validity.refute_by_checked_model ~ms ~id fenv phi
                  ->
                    false
                | _ -> raise Undecided_in_time)
        in
        try Evaluator.check ~cond (by_ranges is_valid) phi
        with Undecided_in_time -> None)
  in
  (match census_class with
  | None -> ()
  | Some c ->
      RecQualCensus.add (8 * c) 1;
      if !asked then (
        RecQualCensus.add ((8 * c) + 2) 1;
        if Option.is_some res then RecQualCensus.add ((8 * c) + 3) 1)
      else RecQualCensus.add ((8 * c) + 1) 1;
      RecQualCensus.snapshot ());
  (match res with
  | Some true -> print @@ lazy "[eval_pred_aux] true"
  | Some false -> print @@ lazy "[eval_pred_aux] false"
  | None -> print @@ lazy "[eval_pred_aux] unknown");
  res

(* assume the ExAtom argument is papp or ppapp*)
let eval_pred ?cond_of_qual ?policy ~id fenv qdeps (params, qual) = function
  | ExAtom.PApp ((_pvar, sorts), args) ->
      eval_pred_aux ?cond_of_qual ?policy ~id fenv qdeps (params, qual)
        (Map.Poly.empty, Formula.mk_true (), sorts, args)
  | ExAtom.PPApp ((param_senv, cond), ((_pvar, sorts), args)) ->
      eval_pred_aux ?cond_of_qual ?policy ~id fenv qdeps (params, qual)
        (param_senv, cond, sorts, args)
  | _ -> assert false

(* A CHECK, NOT A PASS: with [COAR_TT_ROW_PAIR=1], each row
   [update_with_atom] adds under [row_shared_simplify] is evaluated twice,
   inside a scope of [Evaluator.with_shared_simplify_scope] and without one,
   in an order alternating with the row's index, each with a [check] memo of
   its own (renewed whenever the enclosing memo scope changes, as the real
   memo is per constraint generation), so that neither pass answers from the
   other's simplifications and each keeps the reuse across rows the real memo
   gives; the scoped pass's cells are kept.  Printed to stderr at exit and at the
   phase-time report: rows, cells, cells whose verdicts differ (a nonzero
   count would mean the scope changed a verdict), and the seconds of each
   pass: the scope's saving on the same rows.  Each row is evaluated twice
   and draws its fresh names twice, so the run is not the run without the
   variable. *)
module RowPair = struct
  let on =
    Lazy.from_val
      (match Sys.getenv "COAR_TT_ROW_PAIR" with
      | Some ("1" | "true" | "yes") -> true
      | _ -> false)

  let rows = ref 0 (* global-ok: a diagnostic of COAR_TT_ROW_PAIR only, process-wide by design *)
  let cells = ref 0 (* global-ok: a diagnostic of COAR_TT_ROW_PAIR only, process-wide by design *)
  let diff = ref 0 (* global-ok: a diagnostic of COAR_TT_ROW_PAIR only, process-wide by design *)
  let scoped_s = ref 0. (* global-ok: a diagnostic of COAR_TT_ROW_PAIR only, process-wide by design *)
  let plain_s = ref 0. (* global-ok: a diagnostic of COAR_TT_ROW_PAIR only, process-wide by design *)
  let registered = ref false (* global-ok: a diagnostic of COAR_TT_ROW_PAIR only, process-wide by design *)

  let report () =
    Stdlib.Printf.eprintf
      "[tt-row-pair] rows=%d cells=%d DIFFERENT=%d scoped_s=%.3f plain_s=%.3f\n%!"
      !rows !cells !diff !scoped_s !plain_s

  let last_outer = ref None (* global-ok: a diagnostic of COAR_TT_ROW_PAIR only, process-wide by design *)
  let memos = ref None (* global-ok: a diagnostic of COAR_TT_ROW_PAIR only, process-wide by design *)

  let run ~parity row =
    if not !registered then (
      registered := true;
      Stdlib.at_exit report;
      Common.PhaseTime.at_report report);
    let outer = Evaluator.current_check_simplify_memo () in
    let same =
      match outer, !last_outer with
      | Some a, Some b -> phys_equal a b
      | None, None -> Option.is_some !memos
      | _ -> false
    in
    if not same then (
      last_outer := outer;
      memos :=
        Some (Evaluator.new_check_simplify_memo (), Evaluator.new_check_simplify_memo ()));
    let ma, mb = Option.value_exn !memos in
    let timed acc f =
      let t0 = Common.Clock.now_float () in
      let r = f () in
      acc :=
        !acc
        +. Time_float.Span.to_sec
             (Time_float.diff (Common.Clock.now_float ()) t0);
      r
    in
    let scoped () =
      timed scoped_s (fun () ->
          Evaluator.with_check_simplify_memo_as ma (fun () ->
              Evaluator.with_shared_simplify_scope row))
    in
    let plain () =
      timed plain_s (fun () ->
          Evaluator.with_check_simplify_memo_as mb (fun () ->
              Evaluator.without_shared_simplify row))
    in
    let a, b =
      if parity % 2 = 0 then
        let a = scoped () in
        (a, plain ())
      else
        let b = plain () in
        (scoped (), b)
    in
    incr rows;
    cells := !cells + Array.length a;
    Array.iter2_exn a b ~f:(fun x y -> if not (Stdlib.( = ) x y) then incr diff);
    a
end

let update_with_atom ~print ~id (table : table) fenv qdeps atom =
  (* two examples differing only by a bijection on their parameters are the same
     example, so they must be one row: otherwise they get two evaluations, two
     sets of undecided cells, and a refutation that needs them to be the same
     atom never gets it *)
  let atom = ExAtom.canon_key atom in
  if Hashtbl.Poly.mem table.aenv atom then ()
  else (
    (* What the synthesis phase receives.  There is no USE count beside it and
       that is a gap rather than an omission: a parametric argument makes a cell
       undecided, which the table records honestly, but nothing here says
       whether the candidate search then did anything a decided cell would not
       have let it do.  Until that exists, a mechanism upstream can be seen
       delivering generality to this phase and cannot be seen being paid for
       it. *)
    GeneralityMonitor.(
      if on () then
        arrive Synthesis
          ~ground:(if ExAtom.is_ppapp atom then 0 else 1)
          ~parametric:(if ExAtom.is_ppapp atom then 1 else 0)
          ~guarded:0);
    let ai = length_of_atoms table in
    table.aarr <- IncrArray.auto_set table.aarr ai atom;
    Hashtbl.Poly.add_exn table.aenv ~key:atom ~data:ai;
    let nq = length_of_quals table in
    let row () =
      Array.init nq ~f:(fun qi ->
          res_encode
          @@ Common.PhaseTime.with_phase "cell" (fun () ->
                 eval_pred
                   ~cond_of_qual:(column_cond ~print table qdeps qi)
                   ~print ~id fenv qdeps
                   (table.params, table.qarr.(qi))
                   atom))
    in
    (* Every cell of the row asks [Evaluator.check] about [guard => q] and
       [guard => not q], where [guard] is the atom's own guard, physically the
       same value in every cell (conjoined with the column's condition), so
       inside one scope of the simplifier's physical-identity memo each
       conjunct of the guard is simplified once for the row instead of twice
       per cell.  Exact: the scope returns the values and draws the fresh names
       the simplifier gives without it, so every cell gets the verdict it gets
       without the scope.  The scope is closed with the row, so the memo keeps
       nothing alive past it. *)
    let cells =
      if not (default_policy ()).row_shared_simplify then row ()
      else if not (Lazy.force RowPair.on) then
        Evaluator.with_shared_simplify_scope row
      else RowPair.run ~parity:ai row
    in
    Array.iteri cells ~f:(fun qi r ->
        table.cells <- IncrBigArray2.auto_set table.cells qi ai r))

let update_with_qualifier ~print ~id (table : table) fenv qdeps qual =
  if Hashtbl.Poly.mem table.qenv qual then ()
  else
    let qi = length_of_quals table in
    Hashtbl.Poly.add_exn table.qenv ~key:qual ~data:qi;
    table.qarr <- IncrArray.auto_set table.qarr qi qual;
    for ai = 0 to length_of_atoms table - 1 do
      table.cells <-
        IncrBigArray2.auto_set table.cells qi ai
          (res_encode
          @@ Common.PhaseTime.with_phase "cell" (fun () ->
                 eval_pred
                   ~cond_of_qual:(column_cond ~print table qdeps qi)
                   ~print ~id fenv qdeps (table.params, qual)
                   table.aarr.(ai)))
    done

type t = (CellArray.table_key, table) Hashtbl.Poly.t
(** map from a source predicate and its internal view to a table *)

let create () = Hashtbl.Poly.create ()

let clone t =
  Hashtbl.Poly.fold t ~init:(create ()) ~f:(fun ~key ~data acc ->
      Hashtbl.Poly.add_exn ~key ~data:(clone_table data) acc;
      acc)

let ordinary_key = CellArray.ordinary_table_key

let update_map_by_key t key table = Hashtbl.Poly.set t ~key ~data:table

let update_map t pvar table = update_map_by_key t (ordinary_key pvar) table

let find_table t pvar = Hashtbl.Poly.find t (ordinary_key pvar)

let get_table_by_key t key =
  match Hashtbl.Poly.find t key with
  | Some table -> table
  | None ->
      let table = create_table () in
      Hashtbl.Poly.add_exn ~key ~data:table t;
      table

let get_table t pvar =
  get_table_by_key t (ordinary_key pvar)

let update_map_with_atom ~print ~id t fenv hspaces atom =
  match ExAtom.pvar_of atom with
  | None -> ()
  | Some pvar ->
      (* Assumes every example mentions only unknowns that have a hypothesis
         space, i.e. unknowns of the problem the synthesizer was built for.
         Examples carried over from an earlier solve are filtered to such
         unknowns where the carry-over is made ([Context.remove_unused]); an
         example breaking the assumption is a defect upstream, and the failure
         names the unknown and the spaces present so that it says where the
         example came from, instead of Base's anonymous [Not_found_s]. *)
      match Hashtbl.Poly.find hspaces (Ident.pvar_to_tvar pvar) with
      | Some hspace ->
          update_with_atom ~print ~id (get_table t pvar) fenv
            hspace.HypSpace.qdeps atom
      | None ->
          failwith
            (sprintf
               "TruthTable: an example mentions %s, which has no hypothesis \
                space (spaces: %s); example atom: %s"
               (Ident.name_of_pvar pvar)
               (String.concat ~sep:","
                  (List.map (Hashtbl.Poly.keys hspaces) ~f:Ident.name_of_tvar))
               (ExAtom.str_of atom))

let update_map_with_atoms ~print ~id t qdeps fenv =
  Set.iter ~f:(update_map_with_atom ~print ~id t fenv qdeps)

(* [live], when given, is asked before each atom is entered, and an atom asked
   for while it answers [false] is left out.  An atom is entered whole (a row
   with every column) or not at all, and [index_of_atom] enters a missing one
   when it is looked up, so a table left short this way stays consistent and
   a later update completes it.  Without [live] every atom is entered. *)
let update_map_with_example ?(live = fun () -> true) ~print ~id t fenv hspaces
    example =
  let enter atom =
    if live () then update_map_with_atom ~print ~id t fenv hspaces atom
  in
  Set.iter example.ExClause.negative ~f:enter;
  Set.iter example.ExClause.positive ~f:enter

let update_map_with_examples ?live ~print ~id t fenv hspaces =
  Set.iter ~f:(update_map_with_example ?live ~print ~id t fenv hspaces)

(* The parameter list every qualifier in this table is read against.  A table
   is a cache of "what is this qualifier's value at this atom", and the two are
   related by substituting the atom's arguments for these parameters, so a
   table whose parameters are the wrong length cannot evaluate anything: the
   substitution is built by zipping the two.  A caller that puts rows of an
   extended shape into a table -- an atom carrying (index, value) columns
   beside the predicate's own arguments -- must say so here first.

   A table serves ONE parameter list.  Every qualifier column already in it
   was evaluated at every row by substituting the row's arguments for the
   list that was current then, and every row added later is evaluated against
   the list current now; so a second caller with a list that names different
   variables would leave the first caller's qualifiers mentioning variables
   the substitution no longer binds.  Such a qualifier evaluates to nothing and
   its cells are recorded undecided -- a legal value, so nothing downstream
   would notice, and a synthesis query built from them silently loses the
   constraints those qualifiers stood for.  Hence: setting the list a table
   already has is a no-op, setting it on a table that has none is the first
   setting, and anything else is refused.  Callers that generate several
   templates over one table must therefore name the template's parameters
   identically in all of them.  Names are compared with their sorts; the
   empty list is "not yet set", which is indistinguishable from the list of a
   nullary predicate, and for such a predicate every setting is the empty
   list again. *)
let set_params table params =
  let same (x1, s1) (x2, s2) =
    Ident.tvar_equal x1 x2
    && String.equal (Term.str_of_sort s1) (Term.str_of_sort s2)
  in
  if List.is_empty table.params then table.params <- params
  else if List.equal same table.params params then ()
  else
    failwith
    @@ sprintf
         "[TruthTable.set_params] this table's qualifiers are read against \
          the parameters (%s), and a caller now asks for (%s).  A table holds \
          one parameter list, and every qualifier column in it is evaluated \
          by substituting a row's arguments for that list, so it cannot serve \
          both: the qualifiers built over one list would have their variables \
          left free under the other and be recorded undecided.  Every \
          template sharing this table must name its parameters identically."
         (str_of_sort_env_list Term.str_of_sort table.params)
         (str_of_sort_env_list Term.str_of_sort params)

(* Adds [qualifiers] as columns of [pvar]'s table, read against [params].
   The list goes through [set_params] like every other setting, so a caller
   whose list names different variables from the one the table already holds
   is refused rather than silently re-pointing every existing column.  Both
   callers pass a list that is the same on every call for one predicate: the
   hypothesis space's parameters, which every template module builds as
   [x1 .. xn] over the predicate's argument sorts, and the classification
   synthesizer's list, built the same way from the same sorts; a table is
   never shared between predicates, and cloning one copies its list.
   [live] is read as in [update_map_with_example], before each qualifier: a
   column is entered whole or not at all, and [index_of_qual] enters a missing
   one when it is looked up. *)
let update_map_with_qualifiers ?(live = fun () -> true) ~print ~id t fenv qdeps
    pvar (params, qualifiers) =
  let table = get_table t pvar in
  set_params table params;
  Set.iter qualifiers ~f:(fun qual ->
      if live () then update_with_qualifier ~print ~id table fenv qdeps qual)

(* this may update truth table *)
let index_of_atom ~print ~id table fenv qdeps atom =
  (* the same key the insertion uses; a lookup that does not canonicalise finds
     nothing and adds a second row for an atom that is already there *)
  let atom = ExAtom.canon_key atom in
  match Hashtbl.Poly.find table.aenv atom with
  | Some ai -> ai
  | None ->
      print
      @@ lazy (sprintf "[index_of_atom] adding atom: %s" (ExAtom.str_of atom));
      let ai = length_of_atoms table in
      (* [COAR_NEWROW_TRACE=1]: a diagnostic, inert without the variable.
         Prints the atom a row is added for, its parameter count, the
         qualifier count, the seconds the row took, and the first existing
         row that is the same atom once every free variable is treated as a
         parameter (so unused parameters are dropped and all names numbered
         by first occurrence): a candidate duplicate up to renaming, not a
         proof that the two rows mean the same. *)
      let trace = Option.is_some (Sys.getenv "COAR_NEWROW_TRACE") in
      let t0 = Common.Clock.now_ns () in
      (* a row added on demand evaluates every qualifier at the atom; its own
         phase so that the account separates it from the rest of its caller *)
      Common.PhaseTime.with_phase "new-row" (fun () ->
          update_with_atom ~print ~id table fenv qdeps atom);
      (if trace then
         let shape = function
           | ExAtom.PPApp ((_, c), ((pv, ss), ts)) ->
               let senv =
                 Map.of_set_exn
                 @@ Set.Poly.union_list
                      (Formula.sort_env_of c :: List.map ts ~f:Term.sort_env_of)
               in
               ExAtom.str_of
                 (ExAtom.canon_key (ExAtom.PPApp ((senv, c), ((pv, ss), ts))))
           | a -> ExAtom.str_of a
         in
         let s = shape atom in
         let dup =
           List.find (List.range 0 ai) ~f:(fun i ->
               String.equal (shape table.aarr.(i)) s)
         in
         Stdlib.Printf.eprintf
           "[newrow] row=%d quals=%d params=%d secs=%.3f dup=%s atom=%s\n%!" ai
           (length_of_quals table)
           (Map.Poly.length (ExAtom.params_of atom))
           (Time_ns.Span.to_sec (Time_ns.diff (Common.Clock.now_ns ()) t0))
           (match dup with Some i -> string_of_int i | None -> "none")
           (ExAtom.str_of atom));
      ai

(* this may update truth table *)
let index_of_qual ~print ~id table fenv qdeps qual =
  match Hashtbl.Poly.find table.qenv qual with
  | Some qi -> qi
  | None ->
      print
      @@ lazy (sprintf "[index_of_qual] adding qual: %s" (Formula.str_of qual));
      let qi = length_of_quals table in
      update_with_qualifier ~print ~id table fenv qdeps qual;
      qi

(** qlist and alist *)

type qlist = int list
type alist = (int, int) Map.Poly.t
(* qlist = []; alist = Map.Poly.empty *)

let label_pos = 1
let label_neg = -1

let num_pos_neg_labeled_atoms alist =
  let pelist, nelist =
    Map.Poly.partition_tf alist ~f:(( = ) label_pos (*ToDo*))
  in
  (Map.Poly.length pelist, Map.Poly.length nelist)

let num_pos_labeled_atoms alist =
  Map.Poly.length @@ Map.Poly.filter alist ~f:(( = ) label_pos)

let num_neg_labeled_atoms alist =
  Map.Poly.length @@ Map.Poly.filter alist ~f:(( = ) label_neg)

let num_atoms alist = Map.Poly.length alist
let num_quals qlist = List.length qlist

(* return npapps, nppapps, ppapps, pppapps *)
let papps_of table alist =
  Map.Poly.fold alist
    ~init:(Set.Poly.empty, Set.Poly.empty, Set.Poly.empty, Set.Poly.empty)
    ~f:(fun ~key ~data (npapps, nppapps, ppapps, pppapps) ->
      match table.aarr.(key) with
      | ExAtom.PApp atom ->
          if data = label_pos then
            (npapps, nppapps, Set.add ppapps atom, pppapps)
          else if data = label_neg then
            (Set.add npapps atom, nppapps, ppapps, pppapps)
          else assert false
      | ExAtom.PPApp atom ->
          if data = label_pos then
            (npapps, nppapps, ppapps, Set.add pppapps atom)
          else if data = label_neg then
            (npapps, Set.add nppapps atom, ppapps, pppapps)
          else assert false
      | _ -> (npapps, nppapps, ppapps, pppapps))

let pos_neg_atoms_of table =
  Map.Poly.fold ~init:(Set.Poly.empty, Set.Poly.empty)
    ~f:(fun ~key ~data (pos, neg) ->
      let atom = table.aarr.(key) in
      if data = label_pos then (Set.add pos atom, neg)
      else if data = label_neg then (pos, Set.add neg atom)
      else assert false)

let labeled_atoms_of table =
  Map.Poly.fold ~init:Set.Poly.empty ~f:(fun ~key ~data atoms ->
      Set.add atoms (table.aarr.(key), data))

(** remove redundant atoms *)
let reduced_alist_of (t : table) (qlist, alist) =
  snd
  @@ Map.Poly.fold alist ~init:(Set.Poly.empty, Map.Poly.empty)
       ~f:(fun ~key:ai ~data:l (memo, alist) ->
         let example = (l, List.map qlist ~f:(fun qi -> t.cells.{qi, ai})) in
         if Set.mem memo example then (memo, alist)
         else (Set.add memo example, Map.Poly.add_exn alist ~key:ai ~data:l))

(** remove redundant qualifiers the prior qualifier in [qlist] is adopted if
    there are multiple indistinguishable qualifiers *)
let reduced_qlist_of ?(require_evidence = false) (t : table) (qlist, alist) =
  let atoms_length = length_of_atoms t in
  let alist = Map.Poly.to_alist alist in
  let neg_of qualifier =
    let neg_qualifier =
      Bigarray.Array1.create Bigarray.Int Bigarray.C_layout
        (Bigarray.Array1.dim qualifier)
    in
    Bigarray.Array1.blit qualifier neg_qualifier;
    for i = 0 to Bigarray.Array1.dim neg_qualifier - 1 do
      neg_qualifier.{i} <- 0 - neg_qualifier.{i}
    done;
    neg_qualifier
  in
  let rec inner memo = function
    | [] -> []
    | idx :: qlist ->
        let qualifier =
          if atoms_length = 0 then
            Bigarray.Array1.create Bigarray.Int Bigarray.C_layout 0
          else if List.is_empty alist then
            Bigarray.Array1.sub
              (Bigarray.Array2.slice_left t.cells idx)
              0 atoms_length
          else
            Bigarray.Array1.of_array Bigarray.Int Bigarray.c_layout
            @@ Array.of_list
            @@ List.map alist ~f:(fun (ai, _) -> t.cells.{idx, ai})
        in
        (* [require_evidence] is off by default so that the OTHER consumer of
           this function -- the decision-tree classifier, which calls it with no
           flag on every run -- keeps the behaviour it was measured with. The
           template path passes it.

           Two qualifiers may only be merged on EVIDENCE that they agree.  A
           column with no cells is not evidence of anything -- with no examples
           yet every column is empty, and merging on that collapses the whole
           space to one qualifier -- and neither is a cell whose value is
           undecided: [res_unknown] records that this example does not settle
           the qualifier, so two qualifiers undecided at the same place have not
           been shown to be the same, and an example that decides it later will
           tell them apart.  Merging them does not delete them, because the
           space is rebuilt each round, but it defers the distinction by a
           CEGIS round, which is paid for in refuted candidates. *)
        let has_evidence =
          (not require_evidence)
          || Bigarray.Array1.dim qualifier > 0
             &&
             let ok = ref true in
             for i = 0 to Bigarray.Array1.dim qualifier - 1 do
               if qualifier.{i} = res_unknown then ok := false
             done;
             !ok
        in
        if has_evidence && Set.mem memo qualifier then inner memo qlist
        else
          let memo' =
            if has_evidence then
              Set.add (Set.add memo qualifier) (neg_of qualifier)
            else memo
          in
          idx :: inner memo' qlist
  in
  inner Set.Poly.empty qlist

(** printers *)

let str_of_quals t qlist =
  let qlist = List.sort qlist ~compare:Int.compare in
  String.concat_map_list ~sep:"\n" qlist ~f:(fun qi ->
      let phi = t.qarr.(qi) in
      let rank = Rank.rank_of phi in
      sprintf "%d %s: %s" qi (Rank.str_of rank) (Formula.str_of phi))

let str_of_atoms t alist =
  let alist =
    List.sort (Map.Poly.to_alist alist) ~compare:(fun (x, _) (y, _) ->
        Int.compare x y)
  in
  String.concat_map_list ~sep:"\n" alist ~f:(fun (ai, label) ->
      let atom = t.aarr.(ai) in
      sprintf "%d (%d): %s" ai label (ExAtom.str_of atom))

let str_of_table t (qlist, alist) =
  let qlist = List.sort qlist ~compare:Int.compare in
  let alist =
    List.sort (Map.Poly.to_alist alist) ~compare:(fun (x, _) (y, _) ->
        Int.compare x y)
  in
  if List.is_empty alist then ""
  else
    String.concat_map_list ~sep:"\n" qlist ~f:(fun qi ->
        String.concat_map_list alist ~f:(fun (ai, _) ->
            str_of_res t.cells.{qi, ai}))

let str_of_table_transposed t (qlist, alist) =
  let qlist = List.sort qlist ~compare:Int.compare in
  let alist =
    List.sort (Map.Poly.to_alist alist) ~compare:(fun (x, _) (y, _) ->
        Int.compare x y)
  in
  if List.is_empty alist then ""
  else
    String.concat_map_list ~sep:"\n" alist ~f:(fun (ai, _) ->
        String.concat_map_list qlist ~f:(fun qi -> str_of_res t.cells.{qi, ai}))

let str_of (Ident.Pvar name, t) (qlist, alist) =
  let reduced_qlist = reduced_qlist_of t (qlist, alist) in
  sprintf "===== %s =====\n" name
  ^ sprintf "qualifiers (%d):\n%s\n" (List.length qlist) (str_of_quals t qlist)
  ^ sprintf "atoms (%d):\n%s\n" (Map.Poly.length alist) (str_of_atoms t alist)
  ^ sprintf "table:\n%s\n" (str_of_table t (qlist, alist))
  ^
  if List.length reduced_qlist = List.length qlist then ""
  else
    sprintf "reduced qualifiers (%d):\n%s\n"
      (List.length @@ reduced_qlist)
      (str_of_quals t reduced_qlist)

let str_of_map t (qlist, alist) =
  Hashtbl.Poly.fold t ~init:"" ~f:(fun ~key ~data ret ->
      ret ^ "\n" ^ str_of (key, data) (qlist, alist))
