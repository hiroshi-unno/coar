(* The direct translation of one LLVM IR file to a muCLP problem: read and
   check the module, run the passes the config selects (no inlining by
   default; under the arbitrary-value reading of signed overflow, first a
   left shift clang's shift-base check rejects made a choice of its type),
   check what is left against the allow-list, optionally hold
   loop cells in registers and move loop-invariant reads of global memory
   before their loop (Hoist), then translate (Translate), for unreach-call
   and termination.  A program that creates threads is translated in the
   concurrent mode (the product of the threads' control, its threads
   inlined): unreach-call, or the per-thread termination and deadlock
   obligations, several problems answered one by one; Hoist is not run
   there, since another thread may write the global memory a loop reads.
   A construct outside what is translated is answered
   UNKNOWN with its reason. *)

type property = Unreach_call | Termination | Thread_obligations

(* Whether a NO of the problem is a NO of the program: [Unsound reason] when
   the problem over-approximates the program (the havoc float reading), so
   that only its YES is an answer. *)
type refutation = Sound | Unsound of string

(* With the [witness] setting, a problem comes with the map from its loop
   heads to the C program (LLVMWitness.Cmap); a program that creates threads
   may give several named problems instead. *)
(* For each predicate of a concurrent unreach-call problem, a tier per
   parameter: a hint, lower first, for which variables a solver should look
   at first (Translate.var_priority); [] for every other problem. *)
type var_priority = (Ast.Ident.pvar * int list) list

type answer =
  | Problem of
      MuCLP.Problem.t * LLVMWitness.Cmap.t option * refutation * var_priority
  | Problems of {
      problems : (string * MuCLP.Problem.t) list;
      derived : (string * string list) list;
          (** answers made from others: valid when all the named ones are,
              invalid when one is *)
      approximate : string option;
          (** why a negative answer is not to be trusted, if it is not *)
    }
  | Unknown of string

(* One line per predicate on standard error: its name, then each parameter
   with its tier. *)
let print_var_priority (problem : MuCLP.Problem.t) (priority : var_priority) =
  if priority = [] then prerr_endline "var-priority: none"
  else
    List.iter
      (fun (Ast.Ident.Pvar name, tiers) ->
        let params =
          match
            List.find_opt
              (fun (q : MuCLP.Pred.t) -> q.name = Ast.Ident.Pvar name)
              problem.preds
          with
          | Some q -> List.map (fun (Ast.Ident.Tvar x, _) -> x) q.args
          | None -> List.map (fun _ -> "?") tiers
        in
        Printf.eprintf "var-priority: %s %s\n" name
          (String.concat " "
             (List.map2 (fun x t -> Printf.sprintf "%s:%d" x t) params tiers)))
      priority;
  flush stderr

(* The C integer type of each declared-only function's result that the
   companion IR file at the given path describes, (name, (kind, bits)) with kind
   as [Ir.function_result_kind] gives it; empty without the file.  The file
   is read in a context of its own, disposed of at once.  A file that cannot
   be read describes nothing: every result is then read in the union of both
   ranges, which over-approximates and keeps a NO from being answered. *)
let declared_results ?data_model = function
  | None -> []
  | Some path ->
      let ctx = Llvm.create_context () in
      let results =
        match Reader.read ?data_model ctx path with
        | exception Outcome.Stop _ -> []
        | { llmodule; _ } ->
            Llvm.fold_left_functions
              (fun acc fn ->
                if Llvm.is_declaration fn then
                  match Ir.function_result_kind fn with
                  | Some kind -> (Llvm.value_name fn, kind) :: acc
                  | None -> acc
                else acc)
              [] llmodule
      in
      Llvm.dispose_context ctx;
      results

let run ~property ~(config : Config.t) path =
  Reader.install_fatal_error_handler ();
  let floats = Config.floats config in
  let ctx = Llvm.create_context () in
  let result =
    let data_model =
      match config.data_model with
      | Auto -> None
      | ILP32 -> Some Reader.ILP32
      | LP64 -> Some Reader.LP64
    in
    Scope.reset_externals
      ~declared_results:(declared_results ?data_model config.declarations_ir)
      ~no_effect:(config.external_calls <> Config.External_refused)
      ();
    match Reader.read ?data_model ctx path with
    | exception Outcome.Stop failure -> Error failure
    | { llmodule; _ } ->
        let result =
          let mode =
            match config.integers with
            | Ast.IntegerReading.Bit_vector _ -> Translate.Bv
            | Ast.IntegerReading.Mathematical -> Translate.Int
          in
          let passes =
            {
              Passes.simplifycfg = config.passes.simplifycfg;
              licm = config.passes.licm;
              tail_call_elimination = config.passes.tail_call_elimination;
              (* the progress rule reads a marked loop's body exactly only
                 where no call of the program's own functions is left in it *)
              inline = config.passes.inline || config.progress_rule;
              inline_keep_loops = config.passes.inline_keep_loops;
              inline_keep_all_loops = config.passes.inline_keep_all_loops;
              inline_keep_outside_loops = config.passes.inline_keep_outside_loops;
              inline_keep = config.passes.inline_keep;
              inline_helpers = config.passes.inline_helpers;
              inline_budget = config.passes.inline_budget;
            }
          in
          match
            (* before any call is classified: [uses_threads] refuses an
               external function it does not know, sqrtl among them *)
            Passes.fold_sqrtl_comparisons llmodule;
            Passes.fold_constant_sqrt_conversions llmodule;
            Passes.delete_empty_copies llmodule;
            Passes.define_kernel_ctype llmodule;
            Passes.read_nondet_int128 llmodule;
            Passes.split_barrier_waits llmodule;
            Passes.read_condition_variables llmodule;
            Passes.read_rounding_mode llmodule;
            let concurrent = Scope.uses_threads ~floats llmodule in
            (* under the arbitrary-value reading of signed overflow a left
               shift clang's check rejects yields an arbitrary value, which
               the IR states before any pass moves the check *)
            if config.signed_overflow = Arbitrary_value then
              Passes.havoc_rejected_shifts
                ~angelic:(config.value_choice = Angelic) llmodule;
            if not concurrent then Passes.localize_thread_locals llmodule;
            Passes.run ~concurrent ~floats passes llmodule;
            (* both assume one thread: a global localized into main, or a load
               moved by an extra pass, is not shared with another thread *)
            if config.passes.localize_globals && not concurrent then
              Passes.localize_globals ~keep:Translate.is_memoryk
                ~named_by:Scope.named_global llmodule;
            if not concurrent then Passes.run_extra config.passes.extra llmodule;
            Allowlist.check ~progress:config.progress_rule
              ~returns:(match property with Unreach_call -> true | _ -> false)
              ~floats ~concurrent llmodule;
            if config.passes.promote && not concurrent then
              ignore (Hoist.promote ~floats llmodule);
            if config.passes.hoist && not concurrent then
              ignore (Hoist.run ~floats llmodule);
            (* under the exact float reading, no IEEE literal stays negated
               (Translate.positive_fp_literals) *)
            let finish problem =
              if config.float_reading = Config.Exact then
                MuCLP.Problem.map_formula Translate.positive_fp_literals problem
              else problem
            in
            let single property =
              let problem, map, inexact =
                Translate.translate ~concurrent ~mode ~property ~config llmodule
              in
              let problem = finish problem in
              (* taken from the problem as handed over, so that its
                 predicates and positions are the solver's *)
              let priority =
                if concurrent && property = Translate.Unreach_call then
                  let priority = Translate.var_priority problem in
                  if Translate.var_priority_fits problem priority then priority
                  else []
                else []
              in
              if Sys.getenv_opt "LLVMFRONT_VAR_PRIORITY" <> None then
                print_var_priority problem priority;
              Problem
                ( problem,
                  map,
                  (match inexact with
                  | None -> Sound
                  | Some reason -> Unsound reason),
                  priority )
            in
            match property with
            | Unreach_call -> single Translate.Unreach_call
            | Termination -> single Translate.Termination
            | Thread_obligations ->
                if not concurrent then
                  Translate.stop_unknown
                    "the program creates no thread (-p llvmterm answers its \
                     termination)";
                let problems, derived, approximate =
                  Translate.translate_obligations ~mode ~config llmodule
                in
                Problems
                  {
                    problems =
                      List.map (fun (name, p) -> (name, finish p)) problems;
                    derived;
                    approximate;
                  }
          with
          | answer ->
              (* printed before solving, so each must hold whatever the
                 answer *)
              let side_effects =
                match config.external_calls with
                | Config.External_havoc ->
                    "may write every global object (external_calls \
                     External_havoc)"
                | Config.External_refused | Config.External_no_effect ->
                    "changes nothing (external_calls External_no_effect)"
              and return =
                match config.external_return with
                | Config.Returns -> "returns"
                | Config.May_not_return ->
                    "returns or never returns (external_return \
                     May_not_return)"
              in
              List.iter
                (fun name ->
                  prerr_endline
                    (Printf.sprintf
                       "assumption: the external function %s %s and %s" name
                       return side_effects))
                (Scope.assumed_externals ());
              Ok answer
          | exception Outcome.Stop (Unknown reason) -> Ok (Unknown reason)
          | exception Outcome.Stop failure -> Error failure
        in
        Option.iter (fun file -> Llvm.print_module file llmodule) config.dump_ll;
        Llvm.dispose_module llmodule;
        result
  in
  Llvm.dispose_context ctx;
  Result.map_error Outcome.to_string result
