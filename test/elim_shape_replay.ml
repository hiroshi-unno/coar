(* A measurement tool, not a check: reads an SMT-LIB file whose assertions are
   the negation of a validity question (the form the eliminator's question dump
   writes as [qN_native.smt2]: the question is valid exactly when the
   assertions are unsatisfiable), applies the rewrites named in the
   environment variable [REWRITES] (comma-separated, in order) to the
   conjunction of the assertions, and writes the result as SMT-LIB to the
   second argument, asking no solver.  Every rewrite offered but [abstract] is
   an equivalence in every model, so the written file is satisfiable exactly
   when the input is; replaying both in fresh [z3] processes shows whether a
   rewrite decides a question the solver leaves undecided.  [abstract] is a
   weakening of the question (it can only add models to the assertions), so
   only an [unsat] of its output says anything about the input.

     elim_shape_replay.exe IN OUT

   Rewrites: [onepoint] ([Evaluator.elim_onepoint_and_split_binders]),
   [onepoint_ctx] (the same with the contextual-ite step), [read_concat]
   ([rewrite_seq_read_over_concat]), [split_reads] ([split_seq_reads_for_validity]
   applied to the question, i.e. to the negation of the assertions),
   [prefix_concat] ([rewrite_seq_prefix_over_concat]), [oor_binders] (the
   out-of-range read abstractions of [Evaluator.is_valid_aux], the one for
   formulas with binders included), [seq_len_exists]
   ([elim_seq_existentials]), [simplify] ([Evaluator.simplify]), [nnf],
   [cons_points] (the one-point rule under [Evaluator.with_shape_rewrites]'s
   switches) and [abstract] ([Evaluator.abstract_seq_reads_and_functions]). *)
open Core
open Ast
open Ast.LogicOld
module Z3i = Z3Smt.Z3interface

let rewrite name phi =
  match name with
  | "onepoint" -> Evaluator.elim_onepoint_and_split_binders phi
  | "onepoint_ctx" -> Evaluator.elim_onepoint_and_split_binders_contextual phi
  | "read_concat" -> Evaluator.rewrite_seq_read_over_concat phi
  | "split_reads" ->
      Formula.negate
      @@ Evaluator.split_seq_reads_for_validity (Formula.negate phi)
  | "prefix_concat" -> Evaluator.rewrite_seq_prefix_over_concat phi
  | "seq_len_exists" -> Evaluator.elim_seq_existentials phi
  | "oor_binders" ->
      (* the abstractions a truth-table cell's validity question goes through
         ([Evaluator.is_valid_aux]), the one for formulas with binders on,
         applied to the question, i.e. to the negation of the assertions *)
      Atomic.set Evaluator.abstract_out_of_range_reads_under_binders true;
      Formula.negate
      @@ Evaluator.abstract_length_only_sequences
      @@ Evaluator.abstract_out_of_range_reads_guarded
      @@ Evaluator.abstract_out_of_range_reads
      @@ Formula.nnf_of (Formula.negate phi)
  | "cons_points" ->
      (* the one-point rule with every switch the shape proof sets, each an
         equivalence in every model *)
      Evaluator.with_shape_rewrites (fun () ->
          Evaluator.elim_onepoint_and_split_binders phi)
  | "abstract" ->
      (* a weakening of the question, so applied to the assertions (its
         negation) it can only add models: unsat still proves the question *)
      Evaluator.abstract_seq_reads_and_functions phi
  | "simplify" -> Evaluator.simplify phi
  | "nnf" -> Formula.nnf_of phi
  | "" -> phi
  | s -> failwithf "unknown rewrite %s" s ()

let () =
  match List.tl_exn (Array.to_list (Sys.get_argv ())) with
  | [ inp; out ] ->
      let phi =
        Formula.elim_let
        @@ SMT.Smtlib2.from_smt2_file ~print:(fun _ -> ()) ~inline:true inp
      in
      let names =
        String.split ~on:',' (Option.value (Sys.getenv "REWRITES") ~default:"")
      in
      let phi' = List.fold names ~init:phi ~f:(fun phi n -> rewrite n phi) in
      let text =
        Z3i.elimination_query_text ~id:None (get_fenv ()) [ phi' ]
        ^ "(check-sat)\n"
      in
      Out_channel.write_all out ~data:text;
      if Option.is_some (Sys.getenv "PRINT") then
        printf "%s\n" (Formula.str_of phi');
      printf "%s: %s, %s, %d -> %d chars\n" (Filename.basename inp)
        (String.concat ~sep:"," names)
        (if Stdlib.( == ) phi phi' then "unchanged" else "rewritten")
        (String.length (Formula.str_of phi))
        (String.length (Formula.str_of phi'))
  | _ ->
      eprintf "usage: elim_shape_replay.exe IN OUT\n";
      exit 2
