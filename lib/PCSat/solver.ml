open Core
open Common.Util
open PCSatCommon
open Coordination
open Preprocessing

module type SolverType = sig
  val solve :
    ?bpvs:Ast.Ident.tvar_set ->
    ?filename:string option ->
    ?print_sol:bool ->
    ?solution_read:bool ->
    ?sygus_signature:SyGuS.Printer.signature ->
    PCSP.Problem.t ->
    State.output Or_error.t
  (** [solution_read] ([true] by default): whether the caller reads the
      solution returned with a [sat] verdict.  When it does not, the solution is
      not completed with the definitions of the predicates preprocessing
      eliminated, unless this solver prints it or checks it itself; the verdict
      and the printed answer are the same.  [sygus_signature]: the functions
      the SyGuS input the problem was read from requests, which a printed
      SyGuS-format answer defines exactly. *)

  val prints_solution : unit -> bool
  (** whether [solve ~print_sol:true] prints a [sat] answer's solution (the
      SyGuS format), which then is the whole answer: under that format every
      verdict is printed in the format's own words, so a caller adds no
      verdict line of its own *)

  val preprocess :
    ?bpvs:Ast.Ident.tvar_set -> PCSP.Problem.t -> PCSP.Problem.t Or_error.t

  val reset : unit -> unit
  val push : unit -> unit
  val pop : unit -> unit
end

(* The definitions recorded for predicates eliminated by resolution are
   existentially quantified over the clause variables.  Eliminating the
   quantifiers is
   done here, once, for the solution that is printed: inside the solving
   pipeline it would run on every PCSat call MuVal makes (Z3 queries and time
   between rounds), and unbounded it took longer than the solving itself
   (13.c.small), so each definition gets a 1 s budget and keeps the
   quantified form otherwise. *)
(* Which binders Z3's [qe] tactic must not be asked to eliminate.

   A sequence-sorted binder makes the call not return AT ALL -- not slowly,
   and not bounded by the [timeout] below, which is handed to the tactic as
   [try_for] and does not hold: 40 s and counting on one four-line definition.
   The process then never prints the answer it has already computed, because
   this step runs after the verdict is decided and only tidies the model about
   to be printed.

   Two repairs were rejected before this one.  Bounding the call with this
   process's own wall clock cannot work: the timer raises from a SIGALRM
   handler and OCaml runs handlers at safe points, so a Z3 call that does not
   return is not interruptible.  And declining inside the quantifier
   eliminator itself -- where three such declines already live, for bit
   vectors, [Power] and a cancelled tactic -- would hand a still-quantified
   formula back to every caller, including ones that assume it is
   quantifier-free; that shape has already produced a "safe" answer for an
   unsafe input once.  So the decline is here, at the one caller that provably
   tolerates it: what this function returns is cosmetic, and its existing
   handler already keeps the untidied definition when the call raises. *)
(* Whether a binder makes the call unable to return is one question with one
   answer, and it lives beside the solver entry points it is about: the sorts
   and the evidence for each are there, and so is the reason it must read the
   BOUND variables rather than the free ones. *)

(* Tidy the model that is about to be printed, and nothing more.

   Everything a caller needs to know is in its one call site and was not in
   the name this had before, which read as a step the answer depends on.  It
   runs ONLY when the answer is about to be printed; it CANNOT change a
   verdict, the solution being already assembled and the verdict already
   decided; and it is BEST EFFORT -- a definition whose elimination raises is
   kept as it was.

   The gap between that name and that contract is where a defect lived: because
   the function read as load bearing, nobody asked what happens when the
   elimination does not come back, and the answer was that the process never
   printed an answer it had already computed.  The guard below is the repair. *)
(* The wall clock the tidying of one solution may take, and the size, as a
   tree, past which a definition is kept as it is.  The definitions recorded
   for eliminated predicates are built by substituting one into the next,
   which shares the substituted term physically wherever its predicate
   occurred, so a chain of them is small in memory while its tree -- which
   the conversion below walks -- doubles with each link.  On a Rust-derived
   problem with 220 such definitions one took minutes to convert and the
   following ones twice as long each, so a run with the answer decided in
   half a minute printed nothing within ten.  Each budget of a second given to
   the quantifier elimination does not bound that conversion, which comes
   before it.  Both numbers are choices; past either the definitions are kept
   as they are, which is what the elimination's own failure already gives. *)

(* The closed-form guess's bounds that [RecFunReconstruct.reconstruct]
   takes, [None] when the configuration has no closed form. *)
let closed_form_bounds (lemmas : Config.lemmas) :
    RecFunClosedForm.bounds option =
  match lemmas.closed_form with
  | Config.No_closed_form -> None
  | Config.Closed_form
      {
        max_degree;
        max_arity;
        thresholds;
        max_regions;
        max_candidates;
        fuel;
        keep_covered_repeated_addition = _;
      } ->
      Some
        { max_degree; max_arity; thresholds; max_regions; max_candidates; fuel }

(* Whether the pass after elimination keeps a repeated-addition recursion
   its closed forms cover; [false] without the closed form. *)
let keep_covered_repeated_addition (lemmas : Config.lemmas) =
  match lemmas.closed_form with
  | Config.No_closed_form -> false
  | Config.Closed_form { keep_covered_repeated_addition; _ } ->
      keep_covered_repeated_addition

(* The complete reading policy of one solver invocation.  It is derived only
   from [config]: an earlier or concurrent invocation must not change how this
   input is translated. *)
let reader_policy (config : Config.t) : Common.ReaderPolicy.t =
  let pointwise_before_skolem =
    match ExtFile.unwrap config.preprocessor with
    | Ok p ->
        p.Preprocessing.Preprocessor.Config.clauses
          .Preprocessing.Preprocessor.Config.merge_pointwise_universals
    | Error _ -> false
  in
  {
    law_reaches_dependents = true;
    law_dedup_premises = config.reader.laws.dedup_premises;
    onepoint_constructor_binders = config.reader.onepoint_constructor_binders;
    fold_inlined_selector_reads = config.reader.fold_inlined_selector_reads;
    skolem_body_variables_only = config.reader.skolem_body_variables_only;
    pointwise_before_skolem;
    name_quantified_premises = config.reader.name_quantified_premises;
    premise_witness_disjuncts = config.reader.premise_witness_disjuncts;
    law_pin_indexed_relations = config.reader.pin_indexed_relations;
  }

let with_reader_policy config f =
  Common.ReaderPolicy.with_policy (reader_policy config) f

(* [unsat_withheld]: when [Some reason], an [unsat] this solver would print is
   printed and returned as [unknown], with [reason] on stderr.

   Why.  A defined function ([define-fun-rec]) is chosen in each model
   together with the unknowns, before the universally quantified functions:
   the file is satisfiable when SOME solution of the defining equations, with
   some interpretation of the unknowns, makes every clause hold.  This
   solver's validity questions declare the defining equation as an axiom, so
   they ask whether a clause holds under EVERY solution, and a refutation
   found that way refutes only "every solution works".  The two agree when
   the equations have exactly one solution in each model; when they may have
   several they do not: with [h(x) = h(x)], which every function satisfies,
   the clause [h(0) = 5] is invalid (some solution gives [h(0) = 6]) and still
   satisfiable (choose [h := lambda x. 5]), and it was answered [unsat].  So a
   caller that cannot show its defining context to have one solution per
   model (the totality certificate) sets this for the run.  A [sat] is
   unaffected: a clause that holds under every solution holds under the
   chosen one.

   Contract: set only at a file entry, before any solver domain or raced copy
   exists (a forked copy inherits it, and every copy that prints goes through
   the one print site of [solve_cell]); read only there.  It changes no
   search, only the verdict printed and returned. *)
let unsat_withheld : string option Atomic.t = Atomic.make None (* global-ok: one value per run, set at the file entry before any domain *)

let with_unsat_withheld reason f =
  let saved = Atomic.get unsat_withheld in
  Atomic.set unsat_withheld reason;
  Common.Timer.protect f ~finally:(fun () -> Atomic.set unsat_withheld saved)

(* Compatibility for direct reader tests.  Production paths use
   [with_reader_policy], which also isolates concurrent domains. *)
let law_reader_switches config =
  let p = reader_policy config in
  ( p.law_reaches_dependents,
    p.law_dedup_premises,
    p.onepoint_constructor_binders )

let set_law_reader_switches config =
  let p = reader_policy config in
  SMT.Smtlib2.law_reaches_dependents := p.law_reaches_dependents;
  SMT.Smtlib2.law_dedup_premises := p.law_dedup_premises;
  PCSP.Problem.onepoint_constructor_binders := p.onepoint_constructor_binders;
  SMT.Smtlib2.fold_inlined_selector_reads := p.fold_inlined_selector_reads;
  PCSP.Problem.skolem_body_variables_only := p.skolem_body_variables_only;
  PCSP.Problem.pointwise_before_skolem := p.pointwise_before_skolem;
  PCSP.Parser.name_quantified_premises := p.name_quantified_premises;
  SMT.Smtlib2.premise_witness_disjuncts := p.premise_witness_disjuncts;
  SMT.Smtlib2.law_pin_indexed_relations := p.law_pin_indexed_relations

(* The Z3 context rules that [config] asks for: the forced collection before a
   new context ([z3.collections]) and the context pool ([z3.pool]).
   [with_z3_context_policy config f] installs them for [f] only, in the calling
   domain (domains spawned and copies forked inside [f] inherit them), and
   restores the caller's rules on return and on raise, so a nested solver with
   other rules does not change its caller's.

   PCSat's own entry points ([solve], [preprocess]) install them, and so must
   any solver that asks questions in fresh Z3 contexts of its own on PCSat's
   behalf or beside it -- the solving entry for a problem this configuration
   will solve (the known-function context admission's fresh contexts come
   before the solver exists) and a mid-level solver configured with PCSat --
   or those contexts read the library's default, a full collection before
   every context.  Only the collector's timing depends on this; the questions
   asked are the same. *)
let z3_context_policy (config : Config.t) =
  let collection =
    match config.z3.collections with
    | By_count { new_context; seq_axiom } ->
        Z3Smt.Z3interface.Count
          { new_context = Int.max 1 new_context; seq_axiom = Int.max 1 seq_axiom }
    | By_bytes { bytes } -> Z3Smt.Z3interface.Bytes (Int.max 1 bytes)
    | By_z3_memory { megabytes } ->
        Z3Smt.Z3interface.Z3_memory (Int.max 1 megabytes)
  in
  let pool =
    match config.z3.pool with
    | Fresh_contexts -> Z3Smt.Z3interface.Fresh
    | Clean_pool { max_uses } ->
        Z3Smt.Z3interface.Clean { max_uses = Int.max 1 max_uses }
  in
  Z3Smt.Z3interface.{ collection; pool }

let with_z3_context_policy config f =
  Z3Smt.Z3interface.with_context_policy (z3_context_policy config) f

let seq_axiom_policy (config : Config.t) : Z3Smt.Z3interface.seq_axiom_policy =
  {
    fallback_ms = config.z3.seq_axiom_fallback_ms;
    defined_functions = config.z3.seq_axiom_defined_functions;
    extensionality = config.z3.seq_axiom_extensionality;
  }

let with_seq_axiom_policy config f =
  Z3Smt.Z3interface.with_seq_axiom_policy (seq_axiom_policy config) f

let flat_connective_policy (config : Config.t) :
    Z3Smt.Z3interface.flat_connective_policy =
  {
    flat_and_or = config.z3.flat_and_or;
    flat_long_and_or_min = config.z3.flat_long_and_or_min;
  }

let with_flat_connective_policy config f =
  Z3Smt.Z3interface.with_flat_connective_policy
    (flat_connective_policy config) f

let with_left_to_right_creation (config : Config.t) f =
  Z3Smt.Z3interface.with_left_to_right_creation
    config.z3.left_to_right_creation f

let with_drop_universe_fun_values (config : Config.t) f =
  Z3Smt.Z3interface.with_drop_universe_fun_values
    config.z3.drop_universe_fun_values f

let fp_policy (config : Config.t) : Z3Smt.Z3interface.fp_policy =
  {
    fresh_context = config.z3.fp_fresh_context;
    tactic_chain =
      Option.map config.z3.fp_tactic_chain
        ~f:(fun ({ timed; last } : Config.z3_fp_chain) ->
          ( List.map timed ~f:(fun (s : Config.z3_fp_stage) ->
                (s.tactic, s.budget_ms)),
            last ));
  }

let with_fp_policy config f =
  Z3Smt.Z3interface.with_fp_policy (fp_policy config) f

let int_to_bv_policy (config : Config.t) : Z3Smt.Z3interface.int_to_bv_policy =
  let range, mod_pow2, twins, split_ask_original =
    match config.z3.int_to_bv with
    | No_int_to_bv -> (false, false, false, false)
    | Range { mod_pow2; twins; split_ask_original } ->
        (true, mod_pow2, twins, split_ask_original)
  in
  {
    range;
    mod_pow2;
    twins;
    split_ask_original;
    pow2_shifts = config.z3.words.pow2_shifts;
  }

let with_int_to_bv_policy config f =
  Z3Smt.Z3interface.with_int_to_bv_policy (int_to_bv_policy config) f

let words_policy (config : Config.t) : Z3Smt.Z3interface.words_policy =
  {
    interface = config.z3.words.interface;
    seq_as_arrays = config.z3.words.seq_as_arrays;
  }

let with_words_policy config f =
  Z3Smt.Z3interface.with_words_policy (words_policy config) f

let seq_axiom_fork_runner (config : Config.t) =
  if config.z3.seq_axiom_fork then
    Some (fun ~ms ask -> PCSatCommon.ForkedQuery.run_forked ~ms ask)
  else None

let with_seq_axiom_fork_runner config f =
  Z3Smt.Z3interface.with_seq_axiom_fork_runner
    (seq_axiom_fork_runner config) f

let tidy_budget_s = 60.
let tidy_max_nodes = 2_000_000

(* [tidy_solution]: each definition of a [sat] solution with a quantifier is
   given to Z3's quantifier elimination with a second's budget, and kept as it
   is when the elimination declines.  Only the form changes: the result is
   equivalent, and a definition left as it is means what it meant.  A
   definition is not asked, and kept as it is, when it has a sequence-sorted
   binder ([Z3interface.may_not_return]) or applies a recursive function under
   a binder with [kill_unreturning_under_binder] on
   ([Z3interface.unreturning_under_binder]): Z3 5.1.0 does not keep the
   elimination's budget on either -- on one of the second, a universal over a
   list datatype applying a recursive guard to the tail, the elimination held
   the run 293 s past its one second, with the verdict printed and the
   solution check waiting behind it -- and the tactic runs in native code,
   where no alarm stops it.  Declining unasked is what the budget's
   cancellation gives. *)

let tidy_solution ?(budget_s = tidy_budget_s) ?(max_nodes = tidy_max_nodes) =
  function
  | PCSP.Problem.Sat sol ->
      let deadline = Common.Clock.now_s () +. budget_s in
      PCSP.Problem.Sat
        (Map.Poly.map sol ~f:(fun term ->
             if Float.(Common.Clock.now_s () >= deadline) then term
             else if Ast.Logic.Term.ast_size_up_to max_nodes term > max_nodes
             then term
             else
             try
               let params, body = Ast.Logic.ExtTerm.let_lam term in
               if
                 not
                   (Set.is_subset
                      (Ast.Logic.ExtTerm.fvs_of body)
                      ~of_:(Set.Poly.of_list @@ List.map ~f:fst params))
               then term
               else
                 let phi =
                   Ast.Logic.ExtTerm.to_old_fml Map.Poly.empty
                     (Map.Poly.of_alist_exn params)
                     body
                 in
                 if Ast.LogicOld.Formula.is_quantifier_free phi then term
                 else if
                   Z3Smt.Z3interface.may_not_return phi
                   || Z3Smt.Z3interface.unreturning_under_binder
                        (Ast.LogicOld.get_fenv ()) phi
                 then term
                 else
                   Ast.Logic.ExtTerm.mk_lambda params
                   @@ Ast.Logic.ExtTerm.of_old_formula
                   @@ Ast.Evaluator.simplify
                   @@ Z3Smt.Z3interface.qelim ~timeout:(Some 1000) ~id:None
                        ~fenv:(Ast.LogicOld.get_fenv ()) phi
             with exn_ when not (Common.Timer.is_async exn_) -> term))
  | sol -> sol

(* how many times a seeded problem was solved after preprocessing
   ([probes.witness_seed.after_preprocessing]); read by its property test *)
let seeded_after_preprocessing_solves = Atomic.make 0

(* how many times [probes.witness_seed.after_preprocessing] deferred seeds found on
   the problem as given (the sequential probe's own solve then skipped);
   read by its property test *)
let seeds_deferred_to_preprocessing = Atomic.make 0

(* how many times a solve at depth 1 found deferred seeds waiting and left
   them, because it was a probe's solve rather than the given problem's; read
   by its property test *)
let seeds_left_for_given_problem = Atomic.make 0

(* the configuration's types, named apart from the functor's parameter *)
module PCSatConfig = Config

(* [ub_filter_key phi]: [phi] printed, then its free variables with their
   sorts (which the printing leaves out), with every reader-drawn name
   [#tvar<n>] replaced by the number of distinct such names met before its
   first occurrence in the printed formula.  Guarantees: two formulas with the
   same key are the same formula up to a one-to-one renaming of their [#tvar]
   names, as far as the printer distinguishes formulas, with their free
   variables at the same sorts, and so are equivalent; a formula and its copy
   with those names drawn afresh (as a second reading of the same input draws
   them) have the same key, since the printer shows the copy's names where it
   shows the original's.  The upper-bound definition probe keys its candidate
   filter's answers on it. *)
let ub_filter_key phi =
  let s = Ast.LogicOld.Formula.str_of phi in
  let n = String.length s and prefix = "#tvar" in
  let names = Hashtbl.create (module String) in
  let canon v =
    match Hashtbl.find names v with
    | Some k -> k
    | None ->
        let k = sprintf "\001%d" (Hashtbl.length names) in
        Hashtbl.set names ~key:v ~data:k;
        k
  in
  let buf = Buffer.create n in
  let rec go i =
    if i < n then
      if
        String.is_substring_at s ~pos:i ~substring:prefix
        && i + 5 < n
        && Char.is_digit s.[i + 5]
      then (
        let j = ref (i + 5) in
        while !j < n && Char.is_digit s.[!j] do incr j done;
        Buffer.add_string buf (canon (String.sub s ~pos:i ~len:(!j - i)));
        go !j)
      else (
        Buffer.add_char buf s.[i];
        go (i + 1))
  in
  go 0;
  (* the free variables' sorts, each variable under its renamed name (a
     name the printing did not show is renamed after all the shown ones), in
     the order of those names, so that the list does not depend on the names
     drawn *)
  let renamed name =
    if
      String.is_prefix name ~prefix
      && String.length name > 5
      && String.for_all (String.drop_prefix name 5) ~f:Char.is_digit
    then canon name
    else name
  in
  Set.to_list (Ast.LogicOld.Formula.term_sort_env_of phi)
  |> List.map ~f:(fun (x, sort) ->
         ( renamed (Ast.Ident.name_of_tvar x),
           Ast.LogicOld.Term.str_of_sort sort ))
  |> List.sort ~compare:(fun (x1, s1) (x2, s2) ->
         match String.compare x1 x2 with 0 -> String.compare s1 s2 | c -> c)
  |> List.iter ~f:(fun (x, sort) ->
         Buffer.add_string buf (sprintf "\000%s:%s" x sort));
  Buffer.contents buf

(* [ub_filter_fingerprint phi]: what of [phi] does not depend on the order
   its disjuncts and binders come in, nor on the reader's [#tvar] names: the
   characters of its printing with every such name written [V], counted, and
   the sorts of its free variables, sorted.  Two formulas with different
   fingerprints differ; the converse does not hold, so the probe compares it
   only beside a position that already names the question (see its use). *)
let ub_filter_fingerprint phi =
  let s = Ast.LogicOld.Formula.str_of phi in
  let n = String.length s in
  let counts = Array.create ~len:256 0 in
  let rec go i =
    if i < n then
      if
        String.is_substring_at s ~pos:i ~substring:"#tvar"
        && i + 5 < n
        && Char.is_digit s.[i + 5]
      then (
        let j = ref (i + 5) in
        while !j < n && Char.is_digit s.[!j] do incr j done;
        counts.(Char.to_int 'V') <- counts.(Char.to_int 'V') + 1;
        go !j)
      else (
        counts.(Char.to_int s.[i]) <- counts.(Char.to_int s.[i]) + 1;
        go (i + 1))
  in
  go 0;
  String.concat ~sep:","
    (List.filter_mapi (Array.to_list counts) ~f:(fun c k ->
         if k = 0 then None else Some (sprintf "%d:%d" c k)))
  ^ "\000"
  ^ String.concat ~sep:"\000"
      (List.sort ~compare:String.compare
         (List.map
            (Set.to_list (Ast.LogicOld.Formula.term_sort_env_of phi))
            ~f:(fun (_, sort) -> Ast.LogicOld.Term.str_of_sort sort)))

module Make (Config : Config.ConfigType) : SolverType = struct
  let config = Config.config

  let simplifier_policy : Ast.Evaluator.simplifier_policy =
    {
      normal_forms = config.simplifier.normal_forms;
      abstract_oor_reads_under_binders =
        config.simplifier.abstract_oor_reads_under_binders;
      skip_simplified = config.simplifier.skip_simplified;
      let_inline_by_expanded_size = config.simplifier.let_inline_by_expanded_size;
      binders_outer_first = config.simplifier.binders_outer_first;
      evaluate_sequences = config.simplifier.evaluate_sequences;
      skip_settled_bv_eval = false;
      bool_ite_connectives = config.simplifier.bool_ite_connectives;
    }

  let context = Context.create ()

  (* Every cvc5 question and sequential-instantiation shortcut in one solver
     observes that solver's configuration.  The inherited domain-local scope
     reaches worker domains without leaking an enabled switch into a later or
     concurrent solver. *)
  let external_policy =
    match ExtFile.unwrap config.coordinator with
    | Error _ ->
        ( PCSatCommon.Cvc5Proof.
            {
              shortcuts = false;
              rename_reserved = false;
              unindex_recursive = false;
            },
          false )
    | Ok (c : Coordinator.Config.t) ->
        let ext = c.zero_unknown.external_ in
        ( PCSatCommon.Cvc5Proof.
            {
              shortcuts = ext.proof_shortcuts;
              rename_reserved = ext.cvc5_spelling.rename_reserved_symbols;
              unindex_recursive =
                ext.cvc5_spelling.unindex_recursive_functions;
            },
          ext.proof_shortcuts )

  let with_external_policy f =
    let cvc5, true_forms = external_policy in
    Ast.LogicOld.with_bv_unsigned_linear_templates
      config.z3.unsigned_linear_bv_templates (fun () ->
        Z3Smt.Z3interface.with_bv_reading_comparisons
          config.z3.bv_reading_comparisons (fun () ->
            PCSatCommon.Cvc5Proof.with_policy cvc5 (fun () ->
                PCSatCommon.SeqInstantiation.with_true_forms_proved true_forms f)))

  (* process-wide and unconditional: a fallback question asked where no
     runner above is set, over a shape Z3 may run past its own timer on, is
     asked in a copy killed shortly after its budget
     ([Z3interface.seq_axiom_shape_fork_runner]); the question and its
     budget are unchanged *)
  let () =
    Z3Smt.Z3interface.set_seq_axiom_shape_fork_runner
      (Some (fun ~ms ask -> PCSatCommon.ForkedQuery.run_forked ~ms ask))

  (* process-wide and unconditional: read only while
     [z3.runaway_fork_margin_ms] is set ([Z3interface.runaway_fork_plan]);
     the copy is sized by [Z3interface.runaway_copy_need] *)
  let () =
    Z3Smt.Z3interface.set_runaway_fork_runner
      (Some
         (fun ~ms ask ->
           PCSatCommon.ForkedQuery.run_forked
             ~need:(Z3Smt.Z3interface.runaway_copy_need ms)
             ~ms ask))

  let runaway_fork_margin = config.z3.runaway_fork_margin_ms

  (* process-wide, adding to what earlier configurations named
     ([z3.runaway_fork_scopes]); an unknown stage name is refused here, since
     no stage would ever read it *)
  let () =
    List.iter config.z3.runaway_fork_scopes ~f:(fun (name, _) ->
        if
          not
            (List.mem Z3Smt.Z3interface.runaway_scope_names name
               ~equal:String.equal)
        then
          failwith
            (sprintf "z3.runaway_fork_scopes: unknown stage %S (known: %s)"
               name
               (String.concat ~sep:", " Z3Smt.Z3interface.runaway_scope_names)));
    if not (List.is_empty config.z3.runaway_fork_scopes) then
      Z3Smt.Z3interface.set_runaway_scopes config.z3.runaway_fork_scopes

  (* process-wide and only ever switched on ([z3.self_feeding_refusal]) *)
  let () =
    if config.z3.self_feeding_refusal then
      Atomic.set Z3Smt.Z3interface.self_feeding_refusal true

  let reconstruction_policy =
    PCSatCommon.RecFunReconstruct.
      {
        qual_limit =
          (match config.recursive_functions.reconstruction with
          | Reconstruct r -> r.quals
          | No_reconstruction -> 0);
        refuse_seq_quantified =
          config.recursive_functions.refuse_seq_quantified_questions;
      }

  let known_function_residual_policy =
    let definitions = config.recursive_functions.definitions in
    Z3Smt.Z3interface.
      {
        contexts =
          (match definitions.residual_contexts with
          | Residual_fresh -> Residual_fresh
          | Residual_clean_pool -> Residual_clean_pool
          | Residual_full_major_every n ->
              Residual_full_major_every (Int.max 1 n));
        open_residual_rlimit = definitions.open_residual_rlimit;
        domain_closure_rlimit = definitions.domain_closure_rlimit;
        domain_closure_split_datatypes =
          definitions.domain_closure_split_datatypes;
        unfold_over_elements = definitions.unfold_over_elements;
      }

  (* Immutable policy captured by this solver instance and installed around
     each public entry point. *)
  let arith_shape_policy =
    Ast.ArithShape.
      {
        ask_bound_questions = config.z3.ask_nonlinear_int_bound_questions;
        ask_result_qelim = config.z3.ask_nonlinear_int_result_qelim;
      }

  let definition_query_policy =
    let definitions = config.recursive_functions.definitions in
    Z3Smt.Z3interface.
      {
        declare_reached_only = definitions.declare_reached_only;
        reached_first_validity = definitions.reached_first_validity;
        kill_unreturning_under_binder =
          definitions.kill_unreturning_under_binder;
        drop_unreached_with_property =
          definitions.drop_unreached_with_property;
        lambda_unsat_ignores_unreached_definitions =
          definitions.lambda_unsat_ignores_unreached_definitions;
      }

  (* the phase-time account, process-wide once on like the two above; also
     with [COAR_PHASE_TIME_REPORT] set (instrument only), so that a run can be
     given the account without changing how its configuration is written, and
     with [COAR_COPY_REPORT] set, whose per-copy reports need it *)
  let () =
    if
      config.phase_time_report
      || Option.is_some (Sys.getenv "COAR_PHASE_TIME_REPORT")
      || Common.ForkGuard.copy_report
    then Common.PhaseTime.enable ()

  (* [COAR_READ_STAGES] set: the reader's per-stage lines ([PCSP.Parser.stage_trace]) and each
     probe reading's outcome go to stderr, so that a run whose time goes to its readings names
     the stage and whether the reading was used; an instrument, it changes nothing else *)
  let read_stages = Option.is_some (Sys.getenv "COAR_READ_STAGES")
  let () =
    if read_stages then PCSP.Parser.stage_trace := fun l -> eprintf "%s\n%!" l

  (* one line on stderr saying the input was re-read for its [:law] premises,
     whenever a switch asked for that re-read, so that a run shows it happened *)
  let nondefault_reader_policy =
    let p = reader_policy config in
    (not p.law_dedup_premises)
    || not p.onepoint_constructor_binders
    || p.fold_inlined_selector_reads || p.skolem_body_variables_only
    || p.pointwise_before_skolem || p.name_quantified_premises
    || p.premise_witness_disjuncts || p.law_pin_indexed_relations

  module LawDebug =
    Common.Debug.Make
      ((val Common.Debug.Config.(
              if nondefault_reader_policy then enable else disable)))

  (* its counters, on stderr at the end of a top-level run that set it *)
  module SeqAxDebug =
    Common.Debug.Make
      ((val Common.Debug.Config.(
              match config.z3.seq_axiom_fallback_ms with
              | None -> disable
              | Some _ -> enable)))

  (* the solver's own trace, and the fresh-context counters at the end of a
     top-level run: on exactly when the coordinator's [verbose] is, so that a
     [dbg_] configuration (whose coordinator is the verbose one) traces the
     solver together with its phases.  The top-level record has no [verbose]
     of its own; reading the coordinator's needs no configuration file to
     change.  Stderr only, no answer depends on it. *)
  module Debug =
    Common.Debug.Make
      ((val Common.Debug.Config.(
              match ExtFile.unwrap config.coordinator with
              | Ok (c : Coordinator.Config.t) when c.verbose -> enable
              | Ok _ | Error _ -> disable)))

  let preprocessor =
    let open Or_error in
    ExtFile.unwrap config.preprocessor >>= fun cfg -> Ok (Preprocessor.make cfg)

  let coordinator =
    let open Or_error in
    ExtFile.unwrap config.coordinator >>= fun cfg ->
    let definitions = config.recursive_functions.definitions in
    Atomic.set PCSatCommon.TruthTable.fresh_quantified_cells
      config.simplifier.truth_table_fresh_quantified;
    Atomic.set PCSatCommon.TruthTable.ematching_off_race_cells
      config.simplifier.truth_table_ematching_off_race;
    Atomic.set PCSatCommon.TruthTable.fresh_quantified_pool_cells
      config.simplifier.truth_table_fresh_quantified_pool;
    Atomic.set PCSatCommon.TruthTable.ground_store_ranges_cells
      config.simplifier.truth_table_ground_store_ranges;
    Atomic.set PCSatCommon.TruthTable.free_array_index_sets_cells
      config.simplifier.truth_table_free_array_index_sets;
    let truth_table_policy =
      PCSatCommon.TruthTable.make_policy
        ~row_shared_simplify:config.simplifier.truth_table_row_shared_simplify
        ~fresh_quantified:config.simplifier.truth_table_fresh_quantified
        ~ematching_off_race:config.simplifier.truth_table_ematching_off_race
        ~fresh_quantified_pool:
          config.simplifier.truth_table_fresh_quantified_pool
        ~ground_store_ranges:config.simplifier.truth_table_ground_store_ranges
        ~free_array_index_sets:
          config.simplifier.truth_table_free_array_index_sets
        ~eval_ground_qualifiers:definitions.eval_ground_qualifiers
        ~skip_induction:definitions.skip_induction_cells
        ~seq_length_form:config.simplifier.truth_table_seq_length_form
        ~instantiate_ints:config.simplifier.truth_table_int_instances
        ~long_sequence:config.simplifier.truth_table_long_sequence_bound
        ~deep_unfolding:config.simplifier.truth_table_deep_unfolding_bound ()
    in
    Ok (Coordinator.make ~truth_table_policy cfg context)

  (* the checker's matched-instance forms ([Config.matched_forms_check_solution]):
     following the coordinator's switches unless overridden *)
  let checker_matched_forms =
    match ExtFile.unwrap config.coordinator with
    | Error _ -> None
    | Ok (c : Coordinator.Config.t) ->
        if
          Option.value config.matched_forms_check_solution
            ~default:c.zero_unknown.matched_instances.forms
        then
          Some
            ( c.zero_unknown.matched_instances.aligned_hyps,
              c.zero_unknown.matched_instances.hyp_budget )
        else None

  let sol_printer =
    let open Or_error in
    ExtFile.unwrap config.sol_printer >>= fun cfg -> Ok (SolPrinter.make cfg)

  (* a printer that cannot be loaded makes [solve] fail before it prints *)
  let prints_solution () =
    match sol_printer with
    | Ok (module SolPrinter : SolPrinter.SolPrinterType) ->
        SolPrinter.prints_solution
    | Error _ -> false

  let tidy_solution_for_printing solution = tidy_solution solution

  (* where the encoding of counted recursion is applied; [None] when it is
     off *)
  (* whether every encoding of counted recursion in this run also recognises
     the guarded counted body ([PCSP.RecFunGraph.guarded_body]); passed to each
     entry point, so all of them recognise the same definitions *)
  let guarded_counter = config.recursive_functions.guarded_counter

  let graph_placement =
    match config.recursive_functions.graph with
    | PCSatConfig.Off -> None
    | Graph { placement } -> Some placement

  (* whether the encoding is applied to the problem the preprocessor hands
     the CEGIS loop ([post_preprocessing_solve]) rather than to the problem
     as read; then the read-time encoding below is off on every path, so no
     constraint is encoded by both *)
  let rec_fun_graph_post =
    match graph_placement with
    | None | Some (PCSatConfig.As_read _) -> false
    | Some (After_preprocessing _ | After_elimination _ | Dynamic_only) -> true

  (* whether undecided clauses are encoded as validation meets them
     ([PCSatCommon.RecFunDynamic]); implies [rec_fun_graph_post] *)
  let rec_fun_graph_dynamic =
    match graph_placement with
    | Some PCSatConfig.Dynamic_only -> true
    | Some (After_preprocessing post | After_elimination post) -> post.dynamic
    | Some (As_read _) | None -> false

  (* the read-time placement: the problem with its counted recursive
     applications encoded by graph unknowns ([PCSP.RecFunGraph.encode], which
     states why the result is equisatisfiable); the problem itself under any
     other placement or with the encoding off.  [candidates] also records
     each graph as the first candidate of its unknown. *)
  let encode_rec_fun_graph pcsp =
    match graph_placement with
    | Some (PCSatConfig.As_read { unknown_free_only; candidates; _ }) ->
      let pcsp', added =
        PCSP.RecFunGraph.encode ~guarded_counter ~unknown_free_only
          ~graph_candidates:candidates pcsp
      in
      Debug.print
      @@ lazy
           (sprintf "rec_fun_graph_unknowns: %d unknown(s) introduced%s"
              (List.length added)
              (String.concat
                 (List.map added ~f:(fun v -> " " ^ Ast.Ident.name_of_tvar v))));
      pcsp'
    | Some (After_preprocessing _ | After_elimination _ | Dynamic_only) | None ->
        pcsp

  (* [After_preprocessing], and the dynamic encoding ([rec_fun_graph_dynamic]):
     [solve] (the coordinator's entry point) given the problem the
     preprocessor leaves, encoded as the placement says.  Contract: under
     [As_read] or with the encoding off, [solve p]; otherwise [solve] of a
     problem equisatisfiable with [p] -- [p] with its clauses that mention no
     unknown encoded ([PCSP.RecFunGraph.encode_clauses], under
     [After_preprocessing]), and, with the dynamic encoding, re-solved with each clause of that problem that validation
     left undecided and that applies a counted function encoded in turn
     ([PCSatCommon.RecFunDynamic.solve]).  Only clauses of [p] as the
     preprocessor gave it are ever candidates for the dynamic step, never
     the clauses an encoding produced.  The preprocessor's elimination
     records belong to the problem it holds, which this does not change, so
     completing a solution with the eliminated predicates is as without the
     switches; a solution's entries for graph unknowns are extra. *)
  (* [refute_first]: [`Refuted] only when [decide], the coordinator's solve,
     answers [unsat] in a forked copy within the budget for the problem made
     of [p]'s constraints that mention no unknown of [p] and no unknown at all
     in its signature.  Such a constraint has the same truth value under
     every interpretation of the unknowns, so a refutation of those
     constraints alone is one of [p].  [`Proved rest] only with [read_proof]
     and when the copy answers [sat] for them: each is then valid in every
     model, and [rest] is [p] without them (the same solutions).  [`Neither]
     under [No_refute_first], with no such constraint, or for any other
     outcome (the copy killed, lost, or answering anything else). *)
  let unknown_free_first ~(refute_first : PCSatConfig.refute_first) ~decide
      p =
    match refute_first with
    | No_refute_first -> `Neither
    | Refute_first { kill_ms; rlimit; read_proof } -> (
        let ms =
          Option.value_map read_proof ~default:kill_ms ~f:(Int.max kill_ms)
        in
        let read_proof = Option.is_some read_proof in
        let senv = PCSP.Problem.senv_of p in
        let params =
          {
            (PCSP.Problem.params_of p) with
            senv = Map.Poly.empty;
            stable_clauses = Set.Poly.empty;
          }
        in
        (* the problem of the unknown-free constraints, and [p] without them *)
        let sub =
          match PCSP.Problem.clauses_of_opt ~full_clauses:false p with
          | Some _ ->
              let all = PCSP.Problem.clauses_of p in
              let free = Set.filter all ~f:(UnknownFreeSweep.unknown_free senv) in
              if Set.is_empty free then None
              else
                Some
                  ( PCSP.Problem.of_clauses ~params free,
                    lazy
                      (PCSP.Problem.of_clauses
                         ~params:(PCSP.Problem.params_of p)
                         (Set.diff all free)) )
          | None ->
              let all = PCSP.Problem.formulas_of p in
              let free =
                Set.filter all ~f:(fun (_, term) ->
                    Set.for_all (Ast.Logic.Term.fvs_of term) ~f:(fun x ->
                        not (Map.Poly.mem senv x)))
              in
              if Set.is_empty free then None
              else
                Some
                  ( PCSP.Problem.to_cnf (PCSP.Problem.of_formulas ~params free),
                    lazy
                      (PCSP.Problem.of_formulas
                         ~params:(PCSP.Problem.params_of p)
                         (Set.diff all free)) )
        in
        match sub with
        | None -> `Neither
        | Some (sub, rest) ->
            let outcome =
              Common.PhaseTime.with_phase "rec-fun-graph-refute-first"
              @@ fun () ->
              Option.value ~default:`Neither
              @@ ForkedQuery.run ~ms (fun () ->
                  (* only [unsat] is read without [read_proof]: no stage that
                     can only prove runs then *)
                  (if read_proof then fun f -> f ()
                   else PCSatCommon.ShapeProof.with_refutation_only)
                  @@ fun () ->
                  Z3Smt.Z3interface.with_rlimit ~label:"rgr_first" rlimit
                  @@ fun () ->
                  PCSatCommon.NoUnknownLadder.with_refute_first @@ fun () ->
                  match decide sub with
                  | Ok (PCSP.Problem.Unsat _, _) -> `Refuted
                  | Ok (PCSP.Problem.Sat _, _) when read_proof -> `Proved
                  | _ -> `Neither)
            in
            Debug.print
            @@ lazy
                 (sprintf
                    "rec_fun_graph_refute_unknown_free_first: %d constraint(s) \
                     without an unknown %s"
                    (Set.length (PCSP.Problem.formulas_of sub))
                    (match outcome with
                    | `Refuted -> "refuted"
                    | `Proved -> "proved valid and dropped"
                    | `Neither -> "not refuted"));
            match outcome with
            | `Refuted -> `Refuted
            | `Proved ->
                Common.PhaseTime.event "rec-fun-graph-first-proved";
                `Proved (Lazy.force rest)
            | `Neither -> `Neither)

  (* [drop_proved]: [p] without the constraints the encoding would rewrite
     that are proved valid, each asked in a forked copy under the resource
     limit and the kill ([PCSP.RecFunGraph.drop_valid_encodable] has the
     contract); [p] itself under [No_drop_proved] *)
  let recfun_drop_dump_count = Atomic.make 0

  (* [proves_abstracted ~budget phi]: [true] only when the weakening of
     [not phi] by [PCSP.RecFunGraph.abstracted_weakening] -- the conjuncts
     [Z3interface.may_not_return] refuses dropped, every counted application
     outside a binder a fresh variable, every conjunct still applying a
     counted function dropped -- is found unsatisfiable in a fresh context
     within [budget] ms, which proves [phi] valid (the contract there);
     [false] when [budget] is [None], nothing is left, or the answer is
     anything else.  Every kept conjunct passed [may_not_return], so the
     solver's budget holds on the question. *)
  let proves_abstracted ?(name_bv_to_int = false) ~budget phi =
    match budget with
    | None -> false
    | Some ms -> (
        let defs =
          PCSP.RecFunGraph.counted_defs ~guarded_counter (Ast.LogicOld.get_fenv ())
        in
        match
          PCSP.RecFunGraph.abstracted_weakening ~defs
            ~keep:(fun c -> not (Z3Smt.Z3interface.may_not_return c))
            phi
        with
        | None -> false
        | Some rest -> (
            (* [name_bv_to_int]: [rest] is satisfiable iff [not q] is, for
               the question [q = not rest] and its rewrite, so an [unsat] of
               the rewrite's negation still proves [phi] *)
            let rest =
              if not name_bv_to_int then rest
              else
                match
                  Ast.QuestionRewrites.name_bv_to_int
                    (Ast.LogicOld.Formula.mk_neg rest)
                with
                | Some q -> Ast.LogicOld.Formula.mk_neg q
                | None -> rest
            in
            (* the phase [ask] counts and times the solver calls (the
               enclosing phase also counts the constraints for which nothing
               is left to ask), the event [proved] the proofs *)
            try
              Common.PhaseTime.with_phase "ask" @@ fun () ->
              match
                Z3Smt.Z3interface.check_sat ~id:None ~timeout:(Some ms)
                  ~fresh_solver:true
                  (Z3Smt.Z3interface.fenv_reached_by (Ast.LogicOld.get_fenv ()) rest)
                  [ rest ]
              with
              | `Unsat ->
                  Common.PhaseTime.event "rec-fun-graph-drop-weakened-proved";
                  true
              | _ -> false
            with exn when not (Common.Timer.is_async exn) -> false))

  (* [proves_by_read_instances ~rlimit ~ms phi]: [true] only when the
     negation of the question [phi], with each integer universal among its
     conjuncts replaced by its instances at the positions its ground sequence
     reads and its function applications give
     ([Ast.QuestionRewrites.int_universals_at_positions]), is
     found unsatisfiable by a forked copy within [rlimit] and [ms]; [false]
     when no instance is offered or the answer is anything else.  The
     rewritten negation is implied by the negation of [phi], so its [unsat]
     proves [phi] valid; nothing else is read from it.  Asked in a forked copy
     as the native question is, since a premise quantified over sequences
     stays in the question and Z3 may not return on it at its limit.  The
     events count the questions offered an instance, those that were not, and
     the proofs. *)
  let proves_by_read_instances ~rlimit ~ms phi =
    match
      Ast.QuestionRewrites.int_universals_at_positions
        (Ast.LogicOld.Formula.mk_neg phi)
    with
    | None ->
        Common.PhaseTime.event "rec-fun-graph-drop-read-instances-none";
        false
    | Some w ->
        Common.PhaseTime.event "rec-fun-graph-drop-read-instances";
        let proved =
          match
            ForkedQuery.valid_within ~ms (fun () ->
                Z3Smt.Z3interface.with_rlimit ~label:"rgr_drop_inst" (Some rlimit)
                @@ fun () ->
                let fenv = Ast.LogicOld.get_fenv () in
                let q = Ast.LogicOld.Formula.mk_neg w in
                (* [COAR_DUMP_READ_INSTANCES=dir] (instrument only): as
                   [COAR_DUMP_RECFUN_DROP] for the native question *)
                Z3Smt.Z3interface.with_validity_dump ~native:true
                  ~var:"COAR_DUMP_READ_INSTANCES"
                  ~counter:recfun_drop_dump_count ~id:None ~timeout:ms
                  ~outcome:(function
                    | `Valid -> "valid"
                    | `Invalid _ -> "invalid"
                    | _ -> "undecided")
                  fenv q
                @@ fun () ->
                Z3Smt.Z3interface.check_valid ~timeout:(Some ms) ~id:None fenv q)
          with
          | `Valid -> true
          | _ -> false
        in
        if proved then
          Common.PhaseTime.event "rec-fun-graph-drop-read-instances-proved";
        proved

  let drop_proved_encodable ~(drop_proved : PCSatConfig.drop_proved) p =
    match drop_proved with
    | No_drop_proved -> p
    | Drop_proved
        {
          rlimit;
          kill_ms = ms;
          shape_proof_ms;
          weaken_refused_ms;
          name_bv_to_int;
          free_int_singletons;
          int_universal_read_instances_ms;
        } ->
        (* [free_int_singletons], [name_bv_to_int]: rewrites that keep the
           question's validity (not its models), so they are applied to the
           questions whose proof alone is read, the native and the weakened
           one; the shape forms are built from the constraint as it is *)
        let pinned phi =
          if not free_int_singletons then phi
          else
            match Ast.QuestionRewrites.pin_free_int_singletons phi with
            | Some q ->
                Common.PhaseTime.event "rec-fun-graph-drop-free-singleton";
                q
            | None -> phi
        in
        let named phi =
          if not name_bv_to_int then phi
          else
            match Ast.QuestionRewrites.name_bv_to_int phi with
            | Some q ->
                Common.PhaseTime.event "rec-fun-graph-drop-named-bv-to-int";
                q
            | None -> phi
        in
        (* the native question: asked after the one-point rule and the
           binder splits, an equivalence in every model (a [let] of the input
           reaches the constraint as a binder fixed by an equation, which
           Z3's default strategy can leave open), then the rewrites above *)
        let native phi =
          named @@ pinned
          @@ Ast.Evaluator.elim_onepoint_singleton_and_split_binders phi
        in
        let valid phi =
          let phi0 = phi in
          Common.PhaseTime.with_phase "rec-fun-graph-drop-proved" @@ fun () ->
          match
            ForkedQuery.valid_within ~ms (fun () ->
                Z3Smt.Z3interface.with_rlimit ~label:"rgr_drop" (Some rlimit)
                @@ fun () ->
                let fenv = Ast.LogicOld.get_fenv () in
                let phi = native phi in
                (* [COAR_DUMP_RECFUN_DROP=dir] (instrument only): each question
                   is written as [dir/qN-PID_native.smt2] (its negation) with
                   its outcome in [dir/index.tsv]; the answer is unchanged *)
                Z3Smt.Z3interface.with_validity_dump ~native:true
                  ~var:"COAR_DUMP_RECFUN_DROP" ~counter:recfun_drop_dump_count
                  ~id:None ~timeout:ms
                  ~outcome:(function
                    | `Valid -> "valid"
                    | `Invalid _ -> "invalid"
                    | _ -> "undecided")
                  fenv phi
                @@ fun () ->
                Z3Smt.Z3interface.check_valid ~timeout:(Some ms) ~id:None fenv
                  phi)
          with
          | `Valid -> true
          | _ when
              Common.PhaseTime.with_phase "rec-fun-graph-drop-weakened"
                (fun () ->
                  proves_abstracted ~name_bv_to_int ~budget:weaken_refused_ms
                    (pinned phi0)) ->
              true
          | _ when
              Option.value_map int_universal_read_instances_ms ~default:false
                ~f:(fun ms ->
                  Common.PhaseTime.with_phase "rec-fun-graph-drop-read-instances"
                    (fun () ->
                      try proves_by_read_instances ~rlimit ~ms (native phi0)
                      with exn when not (Common.Timer.is_async exn) -> false)) ->
              true
          | _ -> (
              match shape_proof_ms with
              | None -> false
              | Some ms ->
                  Common.PhaseTime.with_phase "rec-fun-graph-drop-shape"
                  @@ fun () ->
                  PCSatCommon.ShapeProof.valid_within ~print:Debug.print ~ms
                    ~id:None phi0)
        in
        let p', n = PCSP.RecFunGraph.drop_valid_encodable ~guarded_counter ~valid p in
        Debug.print
        @@ lazy
             (sprintf
                "rec_fun_graph_drop_proved: %d constraint(s) proved valid and \
                 dropped"
                n);
        p'

  (* the problem [p] replaced by the single constraint [false] *)
  let refuted_problem p =
    PCSP.Problem.of_formulas ~params:(PCSP.Problem.params_of p)
      (Set.Poly.singleton
         (Map.Poly.empty, Ast.Logic.BoolTerm.mk_bool false))

  let post_preprocessing_solve ~decide solve p =
    if not rec_fun_graph_post then solve p
    else
      let p' =
        match graph_placement with
        | Some (PCSatConfig.After_preprocessing post) ->
          let p = drop_proved_encodable ~drop_proved:post.drop_proved p in
          let p', added =
            Common.PhaseTime.with_phase "rec-fun-graph-post" @@ fun () ->
            PCSP.RecFunGraph.encode_clauses ~guarded_counter ~unknown_free_only:true
              ~graph_candidates:post.candidates ~keep_functions:post.dynamic p
          in
          let p', added =
            if List.is_empty added then (p', added)
            else
              match
                unknown_free_first ~refute_first:post.refute_first ~decide p
              with
              | `Refuted -> (refuted_problem p, [])
              | `Proved rest -> (rest, [])
              | `Neither -> (p', added)
          in
          Debug.print
          @@ lazy
               (sprintf
                  "rec_fun_graph_after_preprocessing: %d unknown(s) \
                   introduced%s"
                  (List.length added)
                  (String.concat
                     (List.map added ~f:(fun v ->
                          " " ^ Ast.Ident.name_of_tvar v))));
          p'
        | Some (After_elimination _ | Dynamic_only | As_read _) | None -> p
      in
      if not rec_fun_graph_dynamic then solve p'
      else
        match
          ( PCSP.Problem.clauses_of_opt ~full_clauses:false p,
            PCSP.Problem.clauses_of_opt ~full_clauses:false p' )
        with
        | Some before, Some after ->
            PCSatCommon.RecFunDynamic.solve ~guarded_counter ~solve
              ~candidates:(Set.inter before after) p'
        | _ -> solve p'

  (* [After_elimination]: the same static encoding as
     [post_preprocessing_solve]'s, handed to the preprocessor as its
     [post_elim] hook so that the passes after elimination see the graph
     unknowns; [None] (the hook is not passed) under any other placement *)
  let post_elim_encoding ~decide =
    match graph_placement with
    | Some (PCSatConfig.After_elimination post) ->
      Some
        (fun p ->
          let p = drop_proved_encodable ~drop_proved:post.drop_proved p in
          let p', added =
            Common.PhaseTime.with_phase "rec-fun-graph-post-elim" @@ fun () ->
            (* right after elimination the problem may still be in formula
               form (the clausal form comes later in preprocessing); either
               entry point encodes exactly its constraints that mention no
               unknown *)
            if PCSP.Problem.is_raw p then
              PCSP.RecFunGraph.encode ~guarded_counter ~unknown_free_only:true
                ~graph_candidates:post.candidates ~keep_functions:post.dynamic
                p
            else
              PCSP.RecFunGraph.encode_clauses ~guarded_counter ~unknown_free_only:true
                ~graph_candidates:post.candidates ~keep_functions:post.dynamic
                p
          in
          let p', added =
            if List.is_empty added then (p', added)
            else
              match
                unknown_free_first ~refute_first:post.refute_first ~decide p
              with
              | `Refuted -> (refuted_problem p, [])
              | `Proved rest -> (rest, [])
              | `Neither -> (p', added)
          in
          Debug.print
          @@ lazy
               (sprintf
                  "rec_fun_graph_after_elimination: %d unknown(s) introduced%s"
                  (List.length added)
                  (String.concat
                     (List.map added ~f:(fun v ->
                          " " ^ Ast.Ident.name_of_tvar v))));
          p')
    | Some (After_preprocessing _ | Dynamic_only | As_read _) | None -> None

  (* [recursive_functions.reconstruction]'s [after_elimination]: the
     reconstruction run again on the problem predicate elimination leaves,
     with the atoms of other unknowns dropped from each defining clause
     ([RecFunReconstruct.reconstruct ~drop_other_unknowns:true]).  Contract:
     the problem returned has the clauses and the signature of [p]; only its
     function environment grows (and the process's, and the reconstructed
     function vocabulary), by total functions only, none put in an
     unknown's place, so every verdict of the problem returned is one of
     [p].  [COAR_RECON_TRACE] set: one stderr line [[recon-post-elim]] per
     run of the pass, with the count of functions it added, so a census
     tells the runs where it acted (a positive count), those where it ran
     and found nothing (zero) and those that never reached it (no line).
     [None] when reconstruction is off or the switch is. *)
  let post_elim_reconstruction =
    let rf = config.recursive_functions in
    match rf.reconstruction with
    | PCSatConfig.Reconstruct r when r.after_elimination ->
        Some
          (fun p ->
            let started = Core_unix.gettimeofday () in
            let out =
              Common.PhaseTime.with_phase "reconstruct-functions-post-elim"
              @@ fun () ->
              PCSatCommon.RecFunReconstruct.reconstruct ~print:Debug.print
                ~names_apart:rf.names_apart ~user_lemmas:rf.lemmas.user
                ~reuse_equal:r.reuse_equal_functions
                ~result_guards:r.result_guards ~compositions:r.compositions
                ~drop_other_unknowns:true
                ?closed_form:(closed_form_bounds rf.lemmas)
                ~keep_covered:(keep_covered_repeated_addition rf.lemmas)
                ~functions:true ~replace:false ~lemmas:rf.lemmas.built_in p
            in
            if PCSatCommon.RecFunReconstruct.trace then
              eprintf
                "[recon-post-elim] reconstructed %d refused %d lemmas %d time \
                 %.3f\n%!"
                (List.length out.reconstructed)
                (List.length out.refused)
                (List.length out.lemmas)
                (Core_unix.gettimeofday () -. started);
            List.iter out.reconstructed ~f:(fun _ ->
                Common.PhaseTime.event "reconstructed-function/post-elim");
            out.problem)
    | Reconstruct _ | No_reconstruction -> None

  (* the preprocessor's post-elimination hook: the reconstruction above,
     then the graph encoding of [post_elim_encoding] (which introduces
     unknowns the reconstruction need not look at) *)
  let post_elim_hook ~decide =
    match (post_elim_reconstruction, post_elim_encoding ~decide) with
    | None, None -> None
    | Some f, None | None, Some f -> Some f
    | Some f, Some g -> Some (fun p -> g (f p))

  (* [As_read]'s [every_reading]: a problem obtained by reading the input
     again (the forced-true reading, and the readings of the least-definition,
     true-precondition and lower-bound probes) gets the encoding decision the
     problem read first got, by the same function applied to it.  Without it
     those readings are solved as read, so whether the encoding is in force
     depends on whether some unrelated clause makes a reading happen (an
     unknown forced [true] replaces the encoded problem by an unencoded one).
     Each verdict stays sound: the encoding is equisatisfiable on any problem
     (see [PCSP.RecFunGraph]), and every reading's verdict was already sound
     for the problem it solves. *)
  let encode_reading pcsp =
    match graph_placement with
    | Some (PCSatConfig.As_read { every_reading = true; _ }) ->
        encode_rec_fun_graph pcsp
    | Some (As_read _ | After_preprocessing _ | After_elimination _ | Dynamic_only)
    | None ->
        pcsp

  (* set while the probe below runs, so that nothing it starts probes again.
     Per domain: MuVal solves its primal and dual side at once in two domains,
     and one side's probe must not stop the other side from probing *)
  let probing_key =
    Domain.DLS.new_key ~split_from_parent:(fun r -> ref !r) (fun () -> ref false)

  let probing () = Domain.DLS.get probing_key

  (* every probe below runs between these two: they set [probing] and keep
     the race duplicate check's probe depth
     ([PCSatCommon.ParallelRace.Duplicate.enter_probe]), so that a race started
     before the probe is not compared with the probe's problem, which the
     process solves under a budget for one verdict and does not go on to solve;
     [reading] (the probe's name) labels the instruments' dump files for the
     probe's duration ([Common.ForkGuard.reading]) *)
  let enter_probe reading =
    probing () := true;
    Common.ForkGuard.set_reading reading;
    PCSatCommon.ParallelRace.Duplicate.enter_probe ()

  let leave_probe () =
    probing () := false;
    Common.ForkGuard.set_reading "main";
    PCSatCommon.ParallelRace.Duplicate.leave_probe ()

  let probes = config.probes

  let probe_on = PCSatConfig.probe_runs
  let raced = PCSatConfig.probe_raced

  (* whether [true_precondition_probe] can try anything: a name given or the
     witness-causing selection on (the file checks are made by the probe) *)
  let true_precondition_probe_on () =
    probe_on probes.true_precondition.mode
    && ((not (List.is_empty probes.true_precondition.names))
       || probes.true_precondition.witness_causing
       || probes.true_precondition.quantified_heads)

  (* [true_precondition_probe]: [Some] only with a [sat] answer of the input
     re-read with the named unknowns defined as [true], extended with those
     definitions; [None] otherwise, and then the caller solves [pcsp] as given.

     Why the answer is sound.  Let [Q] be the unknowns the reader replaced and
     [P'] the problem it built.  A solution [s] of [P'] assigns every unknown
     of [P] but those of [Q], and [s] together with [q := fun x -> true] makes
     each constraint of [P] the corresponding constraint of [P'] under [s],
     which holds -- [P'] is [P] with [q] replaced before its existentials were
     skolemised, so the functional predicates [P] has for an existential an
     unknown of [Q] occurs under are absent from [P'], and their witnesses are
     the ones [s] gives inside the formulas.  So [sat] transfers.  [unsat] does
     not, [P'] having fixed a choice [P] leaves open, and it is never read; nor
     is anything else.  Re-reading the file sets the reader's process-wide
     record of the input assertions, which is put back before returning. *)
  (* the layers a probe's strict deadline is read by beyond the CEGIS loop,
     set for the probe's nested solve only: the predicate eliminator
     ([probes.deadline_in_preprocessing]) and the other stage boundaries before
     the loop's first phase ([probes.deadline_at_stages]) *)
  (* [probes.ladder_skips_unread_stages]: [f ()] with the zero-unknown
     verdict told which answer the probe reads *)
  let probe_reads r f =
    if probes.ladder_skips_unread_stages then
      PCSatCommon.NoUnknownLadder.with_read r f
    else f ()

  (* the process the outermost solve runs in ([solve_cell] sets it); a raced
     probe's forked copy continues that solve under another pid *)
  let solving_pid : Pid.t option ref = ref None (* global-ok: a process id, the same for every solve, file and domain of this process; a fork's copy compares its own *)

  let in_solving_process () =
    match !solving_pid with
    | Some pid -> Pid.equal pid (Core_unix.getpid ())
    | None -> false

  (* [with_probe_deadline_reads f]: [f], which runs a probe's nested solve
     under the probe's strict deadline ([SolveDeadline.within ~strict_budget]),
     with the readers of that deadline the configuration selects.
     Guarantees: with [probes.every_read_in_process], [every_read] (default
     [true]) and in the solving process itself (not a raced copy), every reader
     reads the deadline ([SolveDeadline.with_every_read],
     [with_question_check]), so the probe ends within its budget plus at most
     one step that reads no deadline (one solver question in flight, one
     synthesis call); a cut probe raises or answers [unknown], which every
     caller reads as no answer.  Otherwise the readers are
     [probes.deadline_in_preprocessing] and [probes.deadline_at_stages], as
     before the field existed.  Preserves: every reader switch is restored on
     every exit.  [~every_read:false] is passed by the upper-bound-definition
     probe, whose [sat] on a satisfiable input was measured arriving only past
     its per-candidate budget (78-92 s against 60 s) and lost once every
     reader read that budget; its whole loop has a bound of its own
     ([probes.upper_bound_definition.whole_budget_ms]). *)
  let with_probe_deadline_reads ?(every_read = true) f =
    if every_read && probes.every_read_in_process && in_solving_process ()
    then (
      Common.PhaseTime.event "probe-every-read";
      PCSatCommon.SolveDeadline.with_every_read @@ fun () ->
      PCSatCommon.SolveDeadline.with_question_check f)
    else
      PCSatCommon.SolveDeadline.with_preprocessing_check
        probes.deadline_in_preprocessing
      @@ fun () ->
      PCSatCommon.SolveDeadline.with_stage_check probes.deadline_at_stages f

  (* [probes.inner_skolem]: the input read again with every functional witness
     given only the universals its existential's body mentions, and only the
     preprocessing's refuting stages run on it ([preprocess], which never
     solves).  [Some unsat] when they reduce it to [false], [None] otherwise.
     Assumes: [pcsp] is the problem as read (its functional witnesses at full
     arity).  Guarantees: an [unsat] only, and only of a reading equisatisfiable
     with the input in every model (inner Skolemisation: a witness that works
     can be replaced by one choosing, from the variables its body reads alone,
     a value the body accepts), so it is an [unsat] of the input.  Preserves:
     the reader's switch and the record of input assertions are restored on
     every exit; the datatype and function environments the reading writes are
     those of the same input, as for the other probes' readings. *)
  let inner_skolem_probe ~filename ~preprocess pcsp =
    let fn_arity p =
      let kinds = PCSP.Problem.kind_map_of p in
      Map.Poly.fold (PCSP.Problem.senv_of p) ~init:0
        ~f:(fun ~key ~data acc ->
          match Map.Poly.find kinds key with
          | Some k when Ast.Kind.is_fn k ->
              acc + List.length (Ast.Logic.Sort.args_of data)
          | _ -> acc)
    in
    match filename with
    | _ when not (probe_on probes.inner_skolem.mode) -> None
    | _ when !(probing ()) -> None
    | None -> None
    | Some file
      when not
             (String.is_suffix file ~suffix:".smt2"
             && Sys_unix.file_exists_exn file) ->
        None
    | Some _ when fn_arity pcsp = 0 -> None
    | Some file -> (
        (* act counters: the gates above passed, and (below) the re-reading
           removed a witness argument so the copy is solved *)
        Common.PhaseTime.event "inner-skolem/read";
        let read =
          Common.ReaderPolicy.with_update
            (fun policy -> { policy with skolem_body_variables_only = true })
            (fun () ->
              Ast.LogicOld.with_saved_input_record (fun () ->
                  try
                    Some
                      (Common.PhaseTime.with_phase "read-inner-skolem" @@ fun () ->
                       PCSP.Parser.from_smt2_file ~print:Debug.print ~inline:true
                         ~skolem_pred:true file)
                  with exn_ when not (Common.Timer.is_async exn_) -> None))
        in
        match read with
        | None -> None
        | Some reduced when fn_arity reduced >= fn_arity pcsp ->
            Debug.print
            @@ lazy "[inner-skolem probe] no witness loses an argument; not tried";
            None
        | Some reduced -> (
            Common.PhaseTime.event "inner-skolem/tried";
            let started = Common.Clock.now_s () in
            let refuted =
              enter_probe "inner-skolem";
              Exn.protect
                ~finally:leave_probe
                ~f:(fun () ->
                  try
                    PCSatCommon.SolveDeadline.with_preprocessing_check true
                    @@ fun () ->
                    PCSatCommon.SolveDeadline.with_stage_check true @@ fun () ->
                    PCSatCommon.SolveDeadline.within ~strict_budget:true
                      ~seconds:
                        (Float.of_int probes.inner_skolem.budget_ms /. 1000.)
                      (fun () ->
                        Common.PhaseTime.with_phase "probe-inner-skolem"
                          (fun () ->
                            match preprocess reduced with
                            | Ok p ->
                                Set.exists (PCSP.Problem.formulas_of p)
                                  ~f:(fun (_, t) -> Ast.Logic.BoolTerm.is_false t)
                            | Error _ -> false))
                  with exn_ when not (Common.Timer.is_async exn_) -> false)
            in
            let took = Common.Clock.now_s () -. started in
            Debug.print
            @@ lazy
                 (sprintf "[inner-skolem probe] %s in %.2f s"
                    (if refuted then "refuted" else "nothing refuted")
                    took);
            if read_stages then
              eprintf "[inner-skolem probe] %s in %.2f s\n%!"
                (if refuted then "refuted" else "nothing refuted")
                took;
            if refuted then
              Some
                (Ok
                   ( PCSP.Problem.Unsat None,
                     State.
                       {
                         num_cegis_iters = 0;
                         unsat_witness = None;
                         kind_certificates = Map.Poly.empty;
                       } ))
            else None))

  (* [goal_candidate_term pcsp w phi]: the solution of [w.pred] that
     [PCSP.Parser.candidate_formula] read as [phi], when [pcsp] still has the
     unknown: a lambda over its dependency arguments (the declared set without
     repetitions, which is how the reader makes the set; named as the
     universal functions they stand for, as the reader names them) and its
     declared arguments.  [Ok None] when [pcsp] no longer has the unknown;
     [Error] when the arities disagree or the term would have a free variable
     (the reader renamed a parameter). *)
  let goal_candidate_term pcsp (w : PCSP.GoalRestatedPremise.witness) phi =
    match Map.Poly.find (PCSP.Problem.senv_of pcsp) (Ast.Ident.Tvar w.pred) with
    | None -> Ok None
    | Some sort ->
        let arg_sorts = Ast.Logic.Sort.args_of sort in
        let deps = List.stable_dedup w.deps ~compare:String.compare in
        if List.length arg_sorts <> List.length deps + List.length w.params then
          Error "arity"
        else
          let _, body, _ = Ast.LogicOld.Formula.let_forall_or_formula phi in
          let binders =
            List.map2_exn
              (List.map deps ~f:(fun d -> Ast.Ident.Tvar d)
              @ List.map w.params ~f:(fun (x, _) -> Ast.Ident.Tvar x))
              arg_sorts ~f:(fun x s -> (x, s))
          in
          let term =
            Ast.Logic.Term.mk_lambda binders (Ast.Logic.ExtTerm.of_old_formula body)
          in
          if Set.is_empty (Ast.Logic.Term.fvs_of term) then Ok (Some term)
          else Error "free-variable"

  (* [goal_restated_premise_probe]: [Some] only with a [sat] answer proved on
     the input's s-expressions by [PCSP.GoalRestatedPremise.find] (which states
     why the model it names is one of the input), with that model as the
     solution: the chosen unknown as a lambda over its dependency arguments
     (named as the universal functions they stand for, as the reader names
     them) and its declared arguments, every other unknown of [pcsp] [true].
     [None] when the switch is off, a probe is running, the solution is read
     further ([reads_solution]), the input is no [.smt2] file, the proof does
     not apply, or the solution term would have a free variable (the reader
     renamed a parameter): then the caller solves the problem as given.
     Reading the file sets the reader's record of the input assertions, which
     is put back.  Phase-report events: [goal-restated-premise/sat]. *)
  let goal_restated_premise_probe ~reads_solution ~filename pcsp =
    match filename with
    | _ when (not probes.goal_restated_premise) || reads_solution || !(probing ()) ->
        None
    | Some file
      when String.is_suffix file ~suffix:".smt2" && Sys_unix.file_exists_exn file -> (
        let read =
          Ast.LogicOld.with_saved_input_record (fun () ->
              try
                Common.PhaseTime.with_phase "goal-restated-premise" (fun () ->
                    PCSP.Parser.goal_restated_premise ~print:(fun _ -> ()) file)
              with exn_ when not (Common.Timer.is_async exn_) -> None)
        in
        match read with
        | None -> None
        | Some (w, phi) -> (
            let senv = PCSP.Problem.senv_of pcsp in
            let ptv = Ast.Ident.Tvar w.pred in
            let refuse why =
              Common.PhaseTime.event ("goal-restated-premise/not-answered:" ^ why);
              None
            in
            match goal_candidate_term pcsp w phi with
            | Error why -> refuse why
            | Ok sol_p ->
                Common.PhaseTime.event "goal-restated-premise/sat";
                Debug.print
                @@ lazy
                     (sprintf
                        "[goal-restated-premise probe] sat: %s := the goal's negated \
                         conjuncts, %d other unknown(s) true"
                        w.pred (List.length w.others));
                let trues =
                  PCSatCommon.TruePrecondition.true_subst pcsp
                    (List.filter_map (w.pred :: w.others) ~f:(fun q ->
                         let t = Ast.Ident.Tvar q in
                         if Map.Poly.mem senv t then Some t else None))
                in
                let sol =
                  match sol_p with
                  | Some term -> Map.Poly.set trues ~key:ptv ~data:term
                  | None -> trues
                in
                Some
                  (Ok
                     ( PCSP.Problem.Sat sol,
                       State.
                         {
                           num_cegis_iters = 0;
                           unsat_witness = None;
                           kind_certificates = Map.Poly.empty;
                         } ))))
    | _ -> None

  (* [opaque_definitions_probe]: [Some] only with a [sat] answer of the input
     re-read with its eligible definitions as universal functions without a
     body ([PCSP.Parser.opaque_definitions_sexps], which states why such a
     [sat] is one of the input); [None] otherwise, and then the caller solves
     the problem as given.  Not tried when [reads_solution]: the solution
     found is one of the re-read problem, whose unknowns may depend on the
     universal functions, and is not one of the input as it stands.  Re-reading
     the file sets the reader's domain-local record of the input assertions,
     which is put back before returning.  Phase-report events:
     [opaque-definitions/read] when something was made universal,
     [opaque-definitions/sat] when the probe answers. *)
  (* the reader's selection for the configuration's [selection] value [sel] *)
  let opaque_parser_selection sel =
    let p = probes.opaque_definitions in
    match sel with
    | PCSatConfig.Bodies ->
        PCSP.Parser.Bodies { keep_quantifier_free = p.keep_quantifier_free }
    | PCSatConfig.Goal_congruence -> PCSP.Parser.Goal_congruence
    | PCSatConfig.Goal_cone_congruence -> PCSP.Parser.Goal_cone_congruence
    | PCSatConfig.Bodies_or_goal_congruence ->
        PCSP.Parser.Bodies_or_goal_congruence
          { keep_quantifier_free = p.keep_quantifier_free }
    | PCSatConfig.Goal_cone_reach -> PCSP.Parser.Goal_cone_reach

  (* [COAR_OPAQUE_TRACE=dir] (instrument only): [with_opaque_trace f] runs
     [f] with every module's trace on ([Common.Debug.forced]) and this
     process's stderr sent to [dir/opaque.PID.log], then puts both back.  So
     the opaque-definitions reading's own solve, raced in a forked copy or run
     in the process, leaves a whole trace of its own without turning on the
     trace of anything else of the run.  Copies forked inside [f] inherit both
     and write to the same file.  Unset, [f ()]. *)
  let with_opaque_trace f =
    match Sys.getenv "COAR_OPAQUE_TRACE" with
    | None -> f ()
    | Some dir -> (
        let path =
          sprintf "%s/opaque.%d.log" dir (Pid.to_int (Core_unix.getpid ()))
        in
        match
          Core_unix.openfile path ~mode:Core_unix.[ O_WRONLY; O_CREAT; O_TRUNC ]
            ~perm:0o644
        with
        | exception exn_ when not (Common.Timer.is_async exn_) -> f ()
        | fd ->
            Out_channel.flush stderr;
            let saved = Core_unix.dup Core_unix.stderr in
            Core_unix.dup2 ~src:fd ~dst:Core_unix.stderr ();
            Core_unix.close fd;
            Atomic.set Common.Debug.forced true;
            Common.Timer.protect
              ~finally:(fun () ->
                Atomic.set Common.Debug.forced false;
                Out_channel.flush stderr;
                Core_unix.dup2 ~src:saved ~dst:Core_unix.stderr ();
                Core_unix.close saved)
              f)

  (* [selection] (default: the configuration's [selection]) is the one this
     reading uses; the copies of [also_raced] pass theirs *)
  let opaque_definitions_probe ?selection ~reads_solution ~filename ~solve_one
      () =
    let p = probes.opaque_definitions in
    let selection =
      opaque_parser_selection (Option.value selection ~default:p.selection)
    in
    (* [COAR_OPAQUE_CENSUS] (instrument only, decides nothing): phase-report
       events (and [opaque-census:] lines on stderr) [opaque-definitions/considered] whenever a solve reaches this
       probe's place, and [opaque-definitions/would-act] when every gate but
       the mode passes and the reading would make something universal, so
       that the probe's reach is counted with the field off *)
    if Option.is_some (Sys.getenv "COAR_OPAQUE_CENSUS") then (
      (* on stderr as well as in the phase report, so that a configuration
         without the report (a MuVal or RCaml one) is counted too *)
      let census name =
        Common.PhaseTime.event name;
        prerr_endline ("opaque-census: " ^ name)
      in
      census "opaque-definitions/considered";
      match filename with
      | Some file
        when (not reads_solution)
             && (not !(probing ()))
             && String.is_suffix file ~suffix:".smt2"
             && Sys_unix.file_exists_exn file
             && not
                  (List.is_empty
                     (PCSP.Parser.opaque_definitions_of_file ~selection file))
        ->
          census "opaque-definitions/would-act"
      | _ -> ());
    match filename with
    | _ when not (probe_on p.mode) -> None
    | _ when reads_solution -> None
    | _ when !(probing ()) -> None
    | None -> None
    | Some file
      when not
             (String.is_suffix file ~suffix:".smt2"
             && Sys_unix.file_exists_exn file) ->
        None
    | Some file -> (
        let made = ref [] in
        let read =
          Ast.LogicOld.with_saved_input_record (fun () ->
              try
                Some
                  (Common.PhaseTime.with_phase "read-opaque-definitions"
                  @@ fun () ->
                  PCSP.Parser.from_smt2_file
                    ~print:(fun _ -> ())
                    ~inline:true ~skolem_pred:true
                    ~opaque_definitions:(selection, made)
                    file)
              with exn_ when not (Common.Timer.is_async exn_) -> None)
        in
        match read with
        | None -> None
        | Some _ when List.is_empty !made -> None
        | Some opaque -> (
            Common.PhaseTime.event "opaque-definitions/read";
            (* [onepoint]: every assertion of the reading through the one-point
               rule, with negations on a quantifier's spine opened, an
               equivalence in every model (see the field) *)
            let opaque =
              if not p.onepoint then opaque
              else
                let saved = !Ast.Evaluator.spine_opens_negations in
                Ast.Evaluator.spine_opens_negations := true;
                Common.Timer.protect
                  ~finally:(fun () ->
                    Ast.Evaluator.spine_opens_negations := saved)
                  (fun () ->
                    Common.PhaseTime.event "opaque-definitions-onepoint/applied";
                    Common.PhaseTime.with_phase "opaque-definitions-onepoint"
                    @@ fun () ->
                    PCSP.Problem.map_old opaque ~f:(fun (uni_senv, phi) ->
                        ( uni_senv,
                          Ast.Evaluator.elim_onepoint_and_split_binders phi )))
            in
            Debug.print
            @@ lazy
                 (sprintf "[opaque-definitions probe] %d universal: %s"
                    (List.length !made)
                    (String.concat ~sep:", " !made));
            if read_stages then
              eprintf "[opaque-definitions probe] %d made universal\n%!"
                (List.length !made);
            let started = Common.Clock.now_s () in
            let answer =
              with_opaque_trace @@ fun () ->
              enter_probe "opaque-definitions";
              Exn.protect
                ~finally:leave_probe
                ~f:(fun () ->
                  try
                    with_probe_deadline_reads @@ fun () ->
                    PCSatCommon.SolveDeadline.within ~strict_budget:true
                      ~seconds:(Float.of_int p.budget_ms /. 1000.)
                      (fun () ->
                        Common.PhaseTime.with_phase "probe-opaque-definitions"
                          (fun () ->
                            probe_reads PCSatCommon.NoUnknownLadder.Proof_only
                              (fun () ->
                                (* only a [sat] of this solve is read (any other
                                   outcome is discarded below), so its
                                   preprocessing skips the costly stages that
                                   can only refute
                                   ([Preprocessing.Preprocessor.refutation_unread]):
                                   each leaves the problem as it is or replaces it
                                   by [false], so no [sat] this probe can reach
                                   is lost.  On two Rust-derived inputs those
                                   stages (the refutation by unfolding) took 26 s
                                   of the reading's 66 s against its 60 s budget,
                                   refuting nothing *)
                                let unread =
                                  Preprocessing.Preprocessor.refutation_unread ()
                                in
                                let saved_unread = !unread in
                                unread := true;
                                Exn.protect
                                  ~finally:(fun () -> unread := saved_unread)
                                  ~f:(fun () ->
                                    solve_one (encode_reading opaque)))))
                  with exn_ when not (Common.Timer.is_async exn_) ->
                    Or_error.of_exn exn_)
            in
            let took = Common.Clock.now_s () -. started in
            match answer with
            | Ok ((PCSP.Problem.Sat _ as sat), info) ->
                Common.PhaseTime.event "opaque-definitions/sat";
                Debug.print
                @@ lazy
                     (sprintf
                        "[opaque-definitions probe] sat in %.2f s; answering it"
                        took);
                Some (Ok (sat, info))
            | _ ->
                Debug.print
                @@ lazy
                     (sprintf
                        "[opaque-definitions probe] no sat in %.2f s; solving \
                         the problem as given"
                        took);
                None))

  (* [~all:true]: the all-true probe ([probes.all_true]), the same probe with
     every Boolean-valued unknown of the ordinary kind selected
     ([PCSP.Parser.from_smt2_file]'s [define_true_all]) in place of the
     configured selection; its answer is sound for the same reason *)
  let true_precondition_probe_once ?(all = false) ?(forced = [])
      ?(tried = ref []) ~quantified_heads ~filename ~solve_one pcsp =
    let label = if all then "all-true" else "true-precondition" in
    let mode, names, witness_causing, quantified_heads, budget_ms =
      if all then
        (probes.all_true.mode, [], false, false, probes.all_true.budget_ms)
      else
        ( probes.true_precondition.mode,
          probes.true_precondition.names,
          probes.true_precondition.witness_causing,
          quantified_heads,
          probes.true_precondition.budget_ms )
    in
    match (names, filename) with
    | _ when not (probe_on mode) -> None
    | [], _ when (not witness_causing) && (not quantified_heads) && not all ->
        None
    | _, None -> None
    | _ when !(probing ()) -> None
    | names, Some file
      when not
             (String.is_suffix file ~suffix:".smt2"
             && Sys_unix.file_exists_exn file) ->
        ignore names;
        None
    | names, Some file -> (
        let defined = ref [] in
        let restricted =
          Ast.LogicOld.with_saved_input_record (fun () ->
              try
                Some
                  (Common.PhaseTime.with_phase ("read-" ^ label)
                  @@ fun () ->
                  PCSP.Parser.from_smt2_file
                     ~print:(fun _ -> ())
                     ~inline:true ~skolem_pred:true
                     ~define_true_names:(names @ forced)
                     ~define_true_witness_causing:witness_causing
                     ~define_true_quantified_heads:quantified_heads
                     ~define_true_all:all ~defined_true:defined file)
              with exn_ when not (Common.Timer.is_async exn_) -> None)
        in
        if not all then PCSatCommon.TruePrecondition.set_last_probe `Not_tried;
        let previously_tried = !tried in
        tried := List.sort ~compare:Ast.Ident.tvar_compare !defined;
        match restricted with
        | None -> None
        | Some _ when List.is_empty !defined -> None
        | Some _
          when (not (List.is_empty previously_tried))
               && List.equal Ast.Ident.tvar_equal !tried previously_tried ->
            (* the same unknowns as an attempt that gave no [sat]: solving the
               same problem again could only repeat it *)
            None
        | Some _
          when probes.true_precondition.skip_forced_only
               && PCSatCommon.TruePrecondition.only_forced ~forced
                    (List.map !defined ~f:Ast.Ident.name_of_tvar) ->
            (* every unknown defined here was already defined as [true] by the
               forced-true reading, so the re-read problem is the one the
               caller solves as given: solving it again here could answer only
               what the caller answers, at the cost of a second solve *)
            Debug.print
            @@ lazy
                 (sprintf
                    "[%s probe] not tried: nothing to define beyond the \
                     forced-true unknowns"
                    label);
            None
        | Some restricted -> (
            Debug.print
            @@ lazy
                 (sprintf "[%s probe] trying true for %s" label
                    (String.concat ~sep:", "
                       (List.map !defined ~f:Ast.Ident.name_of_tvar)));
            let started = Common.Clock.now_s () in
            let answer =
              enter_probe label;
              Exn.protect
                ~finally:leave_probe
                ~f:(fun () ->
                  try
                    with_probe_deadline_reads @@ fun () ->
                    PCSatCommon.SolveDeadline.within ~strict_budget:true
                      ~seconds:(Float.of_int budget_ms /. 1000.)
                      (fun () ->
                        Common.PhaseTime.with_phase ("probe-" ^ label)
                          (fun () ->
                            probe_reads PCSatCommon.NoUnknownLadder.Proof_only (fun () ->
                                solve_one (encode_reading restricted))))
                  with exn_ when not (Common.Timer.is_async exn_) ->
                    Or_error.of_exn exn_)
            in
            let took = Common.Clock.now_s () -. started in
            match answer with
            | Ok (PCSP.Problem.Sat sol, info) ->
                Debug.print
                @@ lazy
                     (sprintf "[%s probe] sat in %.2f s; answering it" label
                        took);
                if not all then
                  PCSatCommon.TruePrecondition.set_last_probe `Answered;
                let trues =
                  PCSatCommon.TruePrecondition.true_subst pcsp
                    (List.filter !defined
                       ~f:(Map.Poly.mem (PCSP.Problem.senv_of pcsp)))
                in
                Some
                  (Ok
                     ( PCSP.Problem.Sat
                         (Map.Poly.fold trues ~init:sol
                            ~f:(fun ~key ~data acc ->
                              Map.Poly.set acc ~key ~data)),
                       info ))
            | _ ->
                Debug.print
                @@ lazy
                     (sprintf
                        "[%s probe] no sat in %.2f s; solving the problem as \
                         given"
                        label took);
                if not all then
                  PCSatCommon.TruePrecondition.set_last_probe `Discarded;
                None))

  (* The configured selection first, and only when it gives no [sat] the
     same selection extended with [PCSP.Parser.quantified_clause_heads]
     ([probes.true_precondition.quantified_heads]).  The extension is tried
     second, never in place of the configured selection, because defining
     more unknowns as [true] strengthens the problem: on inputs whose
     configured selection answers [sat], the extended one made the re-read
     problem unsatisfiable and the probe answered nothing, so the input fell
     back to the full solve and lost its answer.  Either answer is sound on
     its own (above), so trying both answers whenever either would. *)
  let true_precondition_probe ?(all = false) ?(forced = []) ~filename
      ~solve_one pcsp =
    let tried = ref [] in
    match
      true_precondition_probe_once ~all ~forced ~tried ~quantified_heads:false
        ~filename ~solve_one pcsp
    with
    | Some _ as answer -> answer
    | None when all || not probes.true_precondition.quantified_heads -> None
    | None ->
        true_precondition_probe_once ~forced ~tried ~quantified_heads:true
          ~filename ~solve_one pcsp

  (* [goal_candidate_probe ~reads_solution ~filename ~solve_one pcsp]: [Some]
     only with a [sat] answer of the input re-read with one unknown [p] of its
     goal defined as its goal-derived candidate and every other unknown of the
     ordinary kind defined as [true] ([PCSP.Parser.from_smt2_file]'s
     [goal_candidate] and [define_true_all]), extended with those [true]s and
     [p := candidate] ([goal_candidate_term]); the goal's unknowns are tried in
     the order the goal applies them, at most [max_unknowns] of them, all
     within one [budget_ms] from the search for candidates on, read by every
     reader of the deadline ([SolveDeadline.with_every_read]).  Sound for the all-true probe's reason: the re-read
     problem is the input with closed terms in place of those unknowns, and
     the candidate mentions only universal functions in [p]'s dependency set
     ([PCSP.GoalRestatedPremise.find_all]'s check 5).  [None] when the probe is
     off, a probe is running, the solution is read further ([reads_solution]:
     the hand-built term of [p] is not one an extension or a kind re-check is
     known to read), the input is no [.smt2] file, or no candidate's reading
     answers [sat].  Phase-report events: [goal-candidate/tried],
     [goal-candidate/sat], [goal-candidate/no-sat],
     [goal-candidate/not-answered:<why>] ([budget]: the deadline passed
     before this unknown was tried). *)
  let goal_candidate_probe ?(part = `Both) ~reads_solution ~filename ~solve_one pcsp =
    let p = probes.goal_candidate in
    match filename with
    | _ when (not (probe_on p.mode)) || reads_solution || !(probing ()) -> None
    | Some file
      when String.is_suffix file ~suffix:".smt2" && Sys_unix.file_exists_exn file
      ->
        let started_all = Common.Clock.now_s () in
        let left_s () =
          (Float.of_int p.budget_ms /. 1000.)
          -. (Common.Clock.now_s () -. started_all)
        in
        (* [COAR_GOAL_CARRIED_CENSUS] set (instrument only): one stderr line
           with the carried sets the input has (sets, and unknowns defined in
           all of them), and the process ends with status 0 before anything is
           solved: where [carry]
           can act at all *)
        if
          (not (Poly.equal part `Plain))
          && Option.is_some (Sys.getenv "COAR_GOAL_CARRIED_CENSUS")
        then (
          let sets =
            try
              PCSP.Parser.goal_carried_candidates
                ~max_conjuncts:p.carry_max_conjuncts ~print:(fun _ -> ()) file
            with exn_ when not (Common.Timer.is_async exn_) -> []
          in
          eprintf "[goal-carried-census] sets=%d defined=%d\n%!" (List.length sets)
            (List.sum (module Int) sets ~f:List.length);
          Common.ProcessExit.exit 0);
        let candidates =
          if Poly.equal part `Carry then []
          else
          Ast.LogicOld.with_saved_input_record (fun () ->
              try
                Common.PhaseTime.with_phase "goal-candidate-find" (fun () ->
                    PCSP.Parser.goal_candidates ~print:(fun _ -> ()) file)
              with exn_ when not (Common.Timer.is_async exn_) -> [])
        in
        let senv = PCSP.Problem.senv_of pcsp in
        let answer =
          List.take candidates p.max_unknowns
          |> List.find_map ~f:(fun ((w : PCSP.GoalRestatedPremise.witness), phi) ->
                 if Float.(left_s () <= 0.) then (
                   Common.PhaseTime.event "goal-candidate/not-answered:budget";
                   None)
                 else
                 match goal_candidate_term pcsp w phi with
                 | Error why ->
                     Common.PhaseTime.event ("goal-candidate/not-answered:" ^ why);
                     None
                 | Ok sol_p -> (
                     Common.PhaseTime.event "goal-candidate/tried";
                     let defined = ref [] in
                     let restricted =
                       Ast.LogicOld.with_saved_input_record (fun () ->
                           try
                             Some
                               (Common.PhaseTime.with_phase "read-goal-candidate"
                               @@ fun () ->
                               PCSP.Parser.from_smt2_file
                                 ~print:(fun _ -> ())
                                 ~inline:true ~skolem_pred:true ~define_true_all:true
                                 ~defined_true:defined ~goal_candidate:w file)
                           with exn_ when not (Common.Timer.is_async exn_) -> None)
                     in
                     match restricted with
                     | None ->
                         Common.PhaseTime.event "goal-candidate/not-answered:read";
                         None
                     | Some restricted -> (
                         Debug.print
                         @@ lazy
                              (sprintf
                                 "[goal-candidate probe] trying %s := the goal's \
                                  negated conjuncts, true for %d other unknown(s)"
                                 w.pred (List.length !defined));
                         let started = Common.Clock.now_s () in
                         let answer =
                           enter_probe "goal-candidate";
                           Exn.protect ~finally:leave_probe ~f:(fun () ->
                               try
                                 PCSatCommon.SolveDeadline.with_every_read
                                 @@ fun () ->
                                 PCSatCommon.SolveDeadline.within ~strict_budget:true
                                   ~seconds:(Float.max 0.001 (left_s ()))
                                   (fun () ->
                                     Common.PhaseTime.with_phase "probe-goal-candidate"
                                       (fun () ->
                                         probe_reads
                                           PCSatCommon.NoUnknownLadder.Proof_only
                                           (fun () ->
                                             solve_one (encode_reading restricted))))
                               with exn_ when not (Common.Timer.is_async exn_) ->
                                 Or_error.of_exn exn_)
                         in
                         let took = Common.Clock.now_s () -. started in
                         match answer with
                         | Ok (PCSP.Problem.Sat sol, info) ->
                             Common.PhaseTime.event "goal-candidate/sat";
                             Debug.print
                             @@ lazy
                                  (sprintf
                                     "[goal-candidate probe] sat in %.2f s with %s \
                                      := its candidate; answering it"
                                     took w.pred);
                             let trues =
                               PCSatCommon.TruePrecondition.true_subst pcsp
                                 (List.filter !defined ~f:(Map.Poly.mem senv))
                             in
                             let sol =
                               Map.Poly.fold trues ~init:sol ~f:(fun ~key ~data acc ->
                                   Map.Poly.set acc ~key ~data)
                             in
                             let sol =
                               match sol_p with
                               | Some term ->
                                   Map.Poly.set sol ~key:(Ast.Ident.Tvar w.pred)
                                     ~data:term
                               | None -> sol
                             in
                             Some (Ok (PCSP.Problem.Sat sol, info))
                         | _ ->
                             Common.PhaseTime.event "goal-candidate/no-sat";
                             Debug.print
                             @@ lazy
                                  (sprintf
                                     "[goal-candidate probe] no sat in %.2f s with \
                                      %s := its candidate"
                                     took w.pred);
                             None)))
        in
        (* [carry]: the carried sets ([PCSP.Parser.goal_carried_candidates]),
           each read with its unknowns defined, first with every other unknown
           [true], then with them kept; the set is only a guess: the reading
           re-checks every assertion, and only its [sat], extended with the
           [true]s and the set's definitions ([goal_candidate_term] of each),
           is read.  Events: [goal-candidate/carry-tried],
           [goal-candidate/carry-sat], [goal-candidate/carry-no-sat],
           [goal-candidate/carry-not-answered:<why>] *)
        let answer =
          match answer with
          | Some _ -> answer
          | None when (not p.carry) || Poly.equal part `Plain -> None
          | None ->
              (* the carried sets have a deadline of their own, from here: the
                 candidates above can spend the whole of [budget_ms] *)
              let started_carry = Common.Clock.now_s () in
              let left_s () =
                (Float.of_int p.carry_budget_ms /. 1000.)
                -. (Common.Clock.now_s () -. started_carry)
              in
              let sets =
                Ast.LogicOld.with_saved_input_record (fun () ->
                    try
                      Common.PhaseTime.with_phase "goal-carried-find" (fun () ->
                          PCSP.Parser.goal_carried_candidates
                            ~max_conjuncts:p.carry_max_conjuncts
                            ~print:(fun _ -> ())
                            file)
                    with exn_ when not (Common.Timer.is_async exn_) -> [])
              in
              (* the sets with fewer defined unknowns first: each defined
                 unknown is one more clause the guess must satisfy; measured
                 on one input (1 run), with its larger set (29 unknowns, one
                 of them concluded by a premise-free clause) tried before the
                 smaller (10) that answers, the answer came at 291 s of a
                 300 s cap *)
              List.take sets p.max_unknowns
              |> List.stable_sort ~compare:(fun a b ->
                     Int.compare (List.length a) (List.length b))
              |> List.find_map ~f:(fun wps ->
                     let terms =
                       List.map wps ~f:(fun (w, phi) ->
                           (w, goal_candidate_term pcsp w phi))
                     in
                     match
                       List.find_map terms ~f:(function
                         | _, Error why -> Some why
                         | _ -> None)
                     with
                     | Some why ->
                         Common.PhaseTime.event
                           ("goal-candidate/carry-not-answered:" ^ why);
                         None
                     | None ->
                         let ws = List.map wps ~f:fst in
                         (* readings, cheapest first: every other unknown
                            [true] with the opaque-definitions probe's
                            selection made universal (and its one-point rule
                            when that probe has it), the same without, then
                            the other unknowns kept *)
                         List.find_map
                           [ (true, true); (true, false); (false, false) ]
                           ~f:(fun (all_true, opaque) ->
                             if Float.(left_s () <= 0.) then (
                               Common.PhaseTime.event
                                 "goal-candidate/carry-not-answered:budget";
                               None)
                             else (
                               Common.PhaseTime.event "goal-candidate/carry-tried";
                               let defined = ref [] in
                               let made = ref [] in
                               let po = probes.opaque_definitions in
                               let restricted =
                                 Ast.LogicOld.with_saved_input_record (fun () ->
                                     try
                                       Some
                                         (Common.PhaseTime.with_phase "read-goal-carried"
                                         @@ fun () ->
                                         PCSP.Parser.from_smt2_file
                                           ~print:(fun _ -> ())
                                           ~inline:true ~skolem_pred:true
                                           ~define_true_all:all_true ~defined_true:defined
                                           ?opaque_definitions:
                                             (if opaque then Some (opaque_parser_selection po.selection, made)
                                              else None)
                                           ~goal_carried:ws file)
                                     with exn_ when not (Common.Timer.is_async exn_) -> None)
                               in
                               (* the opaque reading: only when it made something
                                  universal (else it is the next reading); with
                                  that probe's one-point rule, an equivalence *)
                               let restricted =
                                 match restricted with
                                 | Some _ when opaque && List.is_empty !made -> None
                                 | Some r when opaque && po.onepoint ->
                                     Common.PhaseTime.event
                                       "opaque-definitions-onepoint/carried";
                                     let saved = !Ast.Evaluator.spine_opens_negations in
                                     Ast.Evaluator.spine_opens_negations := true;
                                     Some
                                       (Common.Timer.protect
                                          ~finally:(fun () ->
                                            Ast.Evaluator.spine_opens_negations := saved)
                                          (fun () ->
                                            PCSP.Problem.map_old r
                                              ~f:(fun (uni_senv, phi) ->
                                                ( uni_senv,
                                                  Ast.Evaluator
                                                  .elim_onepoint_and_split_binders phi ))))
                                 | r -> r
                               in
                               match restricted with
                               | None when opaque -> None
                               | None ->
                                   Common.PhaseTime.event
                                     "goal-candidate/carry-not-answered:read";
                                   None
                               | Some restricted -> (
                                   Debug.print
                                   @@ lazy
                                        (sprintf
                                           "[goal-candidate probe] trying %d carried \
                                            candidate(s) from %s, other unknowns %s"
                                           (List.length ws)
                                           (match ws with
                                            | (w : PCSP.GoalRestatedPremise.witness) :: _ -> w.pred
                                            | [] -> "?")
                                           (if all_true then "true" else "kept"));
                                   let answer =
                                     enter_probe "goal-candidate";
                                     Exn.protect ~finally:leave_probe ~f:(fun () ->
                                         try
                                           PCSatCommon.SolveDeadline.with_every_read
                                           @@ fun () ->
                                           PCSatCommon.SolveDeadline.within
                                             ~strict_budget:true
                                             ~seconds:(Float.max 0.001 (left_s ()))
                                             (fun () ->
                                               Common.PhaseTime.with_phase
                                                 "probe-goal-carried" (fun () ->
                                                   probe_reads
                                                     PCSatCommon.NoUnknownLadder.Proof_only
                                                     (fun () ->
                                                       solve_one
                                                         (encode_reading restricted))))
                                         with exn_ when not (Common.Timer.is_async exn_) ->
                                           Or_error.of_exn exn_)
                                   in
                                   match answer with
                                   | Ok (PCSP.Problem.Sat sol, info) ->
                                       Common.PhaseTime.event "goal-candidate/carry-sat";
                                       let trues =
                                         PCSatCommon.TruePrecondition.true_subst pcsp
                                           (List.filter !defined ~f:(Map.Poly.mem senv))
                                       in
                                       let sol =
                                         Map.Poly.fold trues ~init:sol
                                           ~f:(fun ~key ~data acc ->
                                             Map.Poly.set acc ~key ~data)
                                       in
                                       let sol =
                                         List.fold terms ~init:sol ~f:(fun acc -> function
                                           | (w : PCSP.GoalRestatedPremise.witness), Ok (Some term) ->
                                               Map.Poly.set acc
                                                 ~key:(Ast.Ident.Tvar w.pred) ~data:term
                                           | _ -> acc)
                                       in
                                       Some (Ok (PCSP.Problem.Sat sol, info))
                                   | _ ->
                                       Common.PhaseTime.event
                                         "goal-candidate/carry-no-sat";
                                       None))))
        in
        (* [COAR_GOAL_CANDIDATE_CENSUS] set (instrument only): one stderr line
           with how many candidates there were and whether one answered, then
           the process exits with status 0, so a census of where the probe acts
           solves nothing else *)
        if Option.is_some (Sys.getenv "COAR_GOAL_CANDIDATE_CENSUS") then (
          eprintf "[goal-candidate-census] candidates=%d sat=%b took=%.1f\n%!"
            (List.length candidates) (Option.is_some answer)
            (Common.Clock.now_s () -. started_all);
          Common.ProcessExit.exit 0);
        answer
    | _ -> None

  (* [fn_assumption_candidates pcsp]: the assumptions the probe tries on
     [pcsp], in order, each with its first pass's slice in seconds and how
     it is applied: the ranked sign assumptions
     ([FnAssume.ranked_candidates], slice [ranked_slice_ms], substituted)
     first, then the plain ones ([FnAssume.candidates], slice [slice_ms],
     pinned); [[]] when the probe is off, inside another probe, or
     [pcsp] is not eligible.  Computed in the process before any copy is
     forked, so that an ineligible input never forks a copy and its event
     ([fn-assumption/ineligible]) is the process's own. *)
  let fn_assumption_candidates pcsp =
    let cfg = probes.fn_assumption in
    if not (probe_on cfg.mode) then []
    else if !(probing ()) then []
    else
      let with_slice how ms =
        List.map ~f:(fun c -> (Float.of_int ms /. 1000., (how, c)))
      in
      let cands =
        Common.PhaseTime.with_phase "fn-assumption-enumerate" @@ fun () ->
        try PCSatCommon.FnAssume.candidates ~max:cfg.max_assumptions pcsp
        with exn_ when not (Common.Timer.is_async exn_) -> []
      in
      if List.is_empty cands then (
        Common.PhaseTime.event "fn-assumption/ineligible";
        [])
      else (
        Common.PhaseTime.event "fn-assumption/eligible";
        let ranked =
          Common.PhaseTime.with_phase "fn-assumption-enumerate-ranked"
          @@ fun () ->
          try
            PCSatCommon.FnAssume.ranked_candidates
              ~drop_unread_signs:cfg.drop_unread_signs
              ~max:cfg.max_assumptions pcsp
          with exn_ when not (Common.Timer.is_async exn_) -> []
        in
        List.iter ranked ~f:(fun _ ->
            Common.PhaseTime.event "fn-assumption/ranked-candidate");
        with_slice `Substituted cfg.ranked_slice_ms ranked
        @ with_slice `Pinned cfg.slice_ms cands)

  (* [fn_assumption_probe ~solve_with cands pcsp]: [Some] only with a [sat]
     answer of [pcsp] found under an assumption on its functional unknowns
     ([PCSatCommon.FnAssume]); [None] otherwise, and then the caller solves
     [pcsp] as given.  [cands] are [fn_assumption_candidates pcsp].
     [solve_with oracle p] solves [p] with [oracle] (if any) as the run's
     oracle solution.
     An assumption is applied in one of two ways.  [`Pinned]: the problem is
     [pcsp] itself, the assumed unknowns' templates are their definitions and
     their atoms are labelled by them.  [`Substituted]: the definitions are
     substituted into [pcsp], which drops the assumed unknowns, and the
     problem left is solved as any problem is; a [sat] of it is completed
     with the definitions.  (On the inputs the ranked assumptions were
     measured on, substitution answered under the right assumption in 6-7 s
     where pinning took 7-23 s, and refuted a wrong one in 5 s where pinning
     had not refuted it after 300 s; pinning is kept for the plain ones,
     whose right assumption answered in 16 s pinned and 198 s substituted.)
     Why the answer is sound.  Pinned, the rest of the solve is the
     problem's own and a [sat] is a candidate validated against every clause
     of [pcsp].  Substituted, every clause of the problem solved is a clause
     of [pcsp] with the definitions in place of the assumed unknowns, so a
     solution of it together with the definitions satisfies every clause of
     [pcsp]; the definitions have their unknowns' kinds by construction
     (single-valued and total; well-founded).  Either way the answer is a
     solution of [pcsp].  An [unsat] under an assumption says only that no
     solution extends it, and drops it; nothing else is read.
     The schedule: passes over the assumptions not yet refuted, in the
     order of [cands], each solve under a strict cooperative deadline of its
     first-pass slice times four to the number of earlier solves of it, the
     whole probe within [budget_ms].  The first pass starts no new solve of
     a ranked assumption once [ranked_first_pass_share_pct] of the budget
     has passed; the second pass then takes the open assumptions first, in
     order, then those the first did not reach.  (The ranked assumptions are
     ordered by their goal score, so a ranked one near the front whose solve
     needs more than one slice is worth a retry before the tail; the plain
     ones are an enumeration with no such evidence, and keep the breadth
     first schedule.)  The
     schedule decides only which assumptions are solved and for how long,
     never how an answer is read, so the argument above holds for every
     schedule. *)
  let fn_assumption_probe ~solve_with cands pcsp =
    let cfg = probes.fn_assumption in
    if not (probe_on cfg.mode) then None
    else if !(probing ()) then None
    else if List.is_empty cands then None
    else
        let started = Common.Clock.now_s () in
        let budget_s = Float.of_int cfg.budget_ms /. 1000. in
        let left () = budget_s -. (Common.Clock.now_s () -. started) in
        let try_one slice_s (how, (names, oracle)) =
          Common.PhaseTime.event "fn-assumption/tried";
          let names, run =
            match how with
            | `Pinned -> (names, fun () -> solve_with (Some oracle) pcsp)
            | `Substituted ->
                let sub = PCSatCommon.FnAssume.substitution oracle in
                ( [],
                  fun () ->
                    match
                      solve_with None (PCSP.Problem.subst ~elim:true sub pcsp)
                    with
                    | Ok (PCSP.Problem.Sat sol, info) ->
                        Ok
                          ( PCSP.Problem.Sat
                              (Map.Poly.fold sub ~init:sol
                                 ~f:(fun ~key ~data acc ->
                                   Map.Poly.set acc ~key ~data)),
                            info )
                    | answer -> answer )
          in
          let answer =
            enter_probe "fn-assumption";
            Exn.protect ~finally:leave_probe ~f:(fun () ->
                PCSatCommon.FnAssume.with_assumed names @@ fun () ->
                try
                  with_probe_deadline_reads @@ fun () ->
                  PCSatCommon.SolveDeadline.within ~strict_budget:true
                    ~seconds:(Float.min slice_s (left ()))
                    (fun () ->
                      Common.PhaseTime.with_phase "probe-fn-assumption" run)
                with exn_ when not (Common.Timer.is_async exn_) ->
                  Or_error.of_exn exn_)
          in
          (* [COAR_FN_GOAL_TRACE] (instrument only): each tried assumption's
             outcome and wall time on stderr, also from a raced copy *)
          if PCSatCommon.FnAssume.goal_trace then
            eprintf "[fn-probe] %.1fs slice %.0fs %s: %s\n%!"
              (Common.Clock.now_s () -. started)
              slice_s
              (match answer with
              | Ok (PCSP.Problem.Sat _, _) -> "sat"
              | Ok (PCSP.Problem.Unsat _, _) -> "refuted"
              | _ -> "open")
              (PCSatCommon.FnAssume.str_of oracle);
          Debug.print
          @@ lazy
               (sprintf "[fn-assumption probe] %s: %s"
                  (PCSatCommon.FnAssume.str_of oracle)
                  (match answer with
                  | Ok (PCSP.Problem.Sat _, _) -> "sat"
                  | Ok (PCSP.Problem.Unsat _, _) -> "refuted"
                  | _ -> "open"));
          match answer with
          | Ok (PCSP.Problem.Sat _, _) ->
              Common.PhaseTime.event "fn-assumption/answered";
              `Answer answer
          | Ok (PCSP.Problem.Unsat _, _) ->
              Common.PhaseTime.event "fn-assumption/refuted";
              `Refuted
          | _ -> `Open
        in
        (* [share]: the part of the budget after which the first pass starts
           no new solve of a ranked assumption
           ([ranked_first_pass_share_pct]); at [1.] the first pass ends only
           with the list or the budget *)
        let share =
          Float.of_int
            (Int.clamp_exn cfg.ranked_first_pass_share_pct ~min:1 ~max:100)
          /. 100.
        in
        let cut_at = started +. (share *. budget_s) in
        (* each element: (first-pass slice, times tried and left open, the
           assumption); a solve's slice is its first-pass slice times four to
           the times tried *)
        let rec pass first cands =
          if List.is_empty cands || Float.(left () <= 0.) then None
          else
            let rec go acc = function
              | [] -> `Rest (List.rev acc, [])
              | (slice_s, tries, ((how, _) as c)) :: cs as unreached ->
                  if Float.(left () <= 0.) then `Rest ([], [])
                  else if
                    first
                    && Float.(share < 1. && Common.Clock.now_s () >= cut_at)
                    && Poly.equal how `Substituted
                  then (
                    (* the census of [ranked_first_pass_share_pct] counts
                       this event, or, from a raced copy, whose events are
                       its own, the trace line *)
                    Common.PhaseTime.event "fn-assumption/pass-cut";
                    if PCSatCommon.FnAssume.goal_trace then
                      eprintf
                        "[fn-probe] %.1fs pass cut: %d open, %d unreached\n%!"
                        (Common.Clock.now_s () -. started)
                        (List.length acc) (List.length unreached);
                    `Rest (List.rev acc, unreached))
                  else (
                    match try_one (slice_s *. Float.int_pow 4. tries) c with
                    | `Answer a -> `Found a
                    | `Refuted -> go acc cs
                    | `Open -> go ((slice_s, tries + 1, c) :: acc) cs)
            in
            match go [] cands with
            | `Found a -> Some a
            | `Rest (opened, unreached) -> pass false (opened @ unreached)
        in
        pass true (List.map cands ~f:(fun (slice_s, c) -> (slice_s, 0, c)))

  (* [repeated_premises_probe]: [Some] only with a [sat] answer of [pcsp] in
     clausal form with the premises [PCSatCommon.RepeatedPremises.strengthen]
     drops; [None] otherwise, and then the caller solves [pcsp] as given.

     Why the answer is sound.  Each stripped clause implies the clause it
     came from (a premise fewer), and the unknowns, sorts and kinds are those
     of [pcsp], so a solution of the stripped problem is a solution of
     [pcsp] as it stands.  [unsat] does not transfer and is never read; nor
     is anything else.  Nothing is solved when no premise is dropped. *)
  let repeated_premises_probe ~solve_one pcsp =
    if not (probe_on probes.repeated_premises.mode) then None
    else if !(probing ()) then None
    else
      (* [config.cnf_image_refusals]: the probe's one non-answer, no premise
         dropped, is read on the clauses' shapes
         ([PCSP.Problem.cnf_body_names_heads_of]) before the clausal form is
         built, exactly as [strengthen] would decide it
         ([PCSatCommon.RepeatedPremises.drops_none]); not under the census,
         which reports the clausal form's counts *)
      let decided_none = ref false in
      let stripped =
        Common.PhaseTime.with_phase "repeated-premises-strip" @@ fun () ->
        try
          let nnf =
            Common.PhaseTime.with_phase "nnf" @@ fun () ->
            PCSP.Problem.to_nnf @@ PCSP.Problem.normalize pcsp
          in
          if
            config.cnf_image_refusals
            && Option.is_none (Sys.getenv "COAR_REPEATED_PREMISES_CENSUS")
            && Common.PhaseTime.with_phase "image" (fun () ->
                   match PCSP.Problem.cnf_body_names_heads_of nnf with
                   | None -> false
                   | Some images ->
                       PCSatCommon.RepeatedPremises.drops_none images)
          then (
            (* counted: "no premise dropped" decided on the images *)
            Common.PhaseTime.event "cnf-image/repeated-premises-none";
            decided_none := true;
            None)
          else
            let cnf =
              Common.PhaseTime.with_phase "cnf" @@ fun () ->
              PCSP.Problem.to_cnf nnf
            in
            match PCSP.Problem.clauses_of_opt cnf with
            | None -> None
            | Some clauses ->
                let clauses, stats =
                  Common.PhaseTime.with_phase "strengthen" @@ fun () ->
                  PCSatCommon.RepeatedPremises.strengthen (Set.to_list clauses)
                in
                Some (cnf, clauses, stats)
        with exn_ when not (Common.Timer.is_async exn_) -> None
      in
      (* [COAR_REPEATED_PREMISES_CENSUS] set (instrument only): one stderr
         line with what the strip would drop, then the process exits with
         status 0, so a census of where the probe acts solves nothing *)
      (if Option.is_some (Sys.getenv "COAR_REPEATED_PREMISES_CENSUS") then
         match stripped with
         | None ->
             eprintf "[repeated-premises-census] not in clausal form\n%!";
             Common.ProcessExit.exit 0
         | Some
             ( _,
               all,
               { PCSatCommon.RepeatedPremises.clauses; dropped; unknowns } )
           ->
             eprintf
               "[repeated-premises-census] clauses=%d stripped=%d dropped=%d \
                unknowns=%d\n\
                %!"
               (List.length all) clauses dropped unknowns;
             Common.ProcessExit.exit 0);
      match stripped with
      | None when !decided_none ->
          Common.PhaseTime.event "repeated-premises/none";
          None
      | None -> None
      | Some (_, _, { PCSatCommon.RepeatedPremises.dropped = 0; _ }) ->
          Common.PhaseTime.event "repeated-premises/none";
          None
      | Some
          ( cnf,
            all,
            { PCSatCommon.RepeatedPremises.clauses; dropped; unknowns } ) -> (
          (* one event per dropped premise, so a phase report shows how much
             the probe changed *)
          Common.PhaseTime.event "repeated-premises/tried";
          for _ = 1 to dropped do
            Common.PhaseTime.event "repeated-premises/dropped-premise"
          done;
          Debug.print
          @@ lazy
               (sprintf
                  "[repeated-premises probe] %d premise(s) dropped from %d \
                   clause(s) defining %d unknown(s)"
                  dropped clauses unknowns);
          (* handed over as formulas, one per clause, not as a clausal
             problem: the predicate elimination resolves only a problem
             that is not yet in clausal form, and without it each
             stripped definition would stay an unknown to be learnt *)
          let stripped =
            PCSP.Problem.of_formulas ~params:(PCSP.Problem.params_of cnf)
              (Set.Poly.of_list
                 (List.map all ~f:Ast.Clause.to_senv_formula))
          in
          let started = Common.Clock.now_s () in
          let answer =
            enter_probe "repeated-premises";
            Exn.protect
              ~finally:leave_probe
              ~f:(fun () ->
                try
                  with_probe_deadline_reads @@ fun () ->
                  PCSatCommon.SolveDeadline.within ~strict_budget:true
                    ~seconds:
                      (Float.of_int probes.repeated_premises.budget_ms /. 1000.)
                    (fun () ->
                      Common.PhaseTime.with_phase "probe-repeated-premises"
                        (fun () ->
                          probe_reads PCSatCommon.NoUnknownLadder.Proof_only
                            (fun () -> solve_one stripped)))
                with exn_ when not (Common.Timer.is_async exn_) ->
                  Or_error.of_exn exn_)
          in
          let took = Common.Clock.now_s () -. started in
          match answer with
          | Ok (PCSP.Problem.Sat _, _) as answer ->
              Common.PhaseTime.event "repeated-premises/answered";
              Debug.print
              @@ lazy
                   (sprintf
                      "[repeated-premises probe] sat in %.2f s; answering it"
                      took);
              Some answer
          | _ ->
              Debug.print
              @@ lazy
                   (sprintf
                      "[repeated-premises probe] no sat in %.2f s; solving the \
                       problem as given"
                      took);
              None)

  (* [lower_bound_probe]: [Some] only with an [unsat] answer of the input
     re-read with the named unknowns relaxed ([PCSP.Parser.lower_bound_relax]:
     [true] where demanded, a lower bound derived from the input where
     assumed); [None] otherwise, and then the caller solves [pcsp] as given.

     Why the answer is sound.  The read problem [P'] is a relaxation of the
     input [P]: in every model of the background theory, an interpretation
     satisfying [P] satisfies [P'] once the relaxed unknowns are dropped.  So
     a model in which [P'] has no satisfying interpretation, which is what its
     [unsat] reports, is one in which [P] has none.  A [sat] of [P'] says
     nothing about [P] and is never read; nor is anything else.  The
     refutation of [P'] is not one of [P], so the answer carries none.
     Re-reading the file sets the reader's domain-local record of the input
     assertions, which is put back before returning. *)
  (* [probes.lower_bound.skip_unrelaxable]: every reading records which unknowns the relaxation
     would start from, so that the probe can see from the forced-true reading that it has none *)
  let () =
    PCSP.Parser.set_record_relaxable
      (probes.lower_bound.skip_unrelaxable
      || probe_on probes.upper_bound_definition.mode
         && probes.upper_bound_definition.skip_no_targets)

  let lower_bound_probe ?(forced = []) ~filename ~solve_one () =
    match (probes.lower_bound.names, filename) with
    | _ when not (probe_on probes.lower_bound.mode) -> None
    | [], _ when not probes.lower_bound.witness_causing -> None
    | _, None -> None
    | _ when !(probing ()) -> None
    | [], Some file
      when probes.lower_bound.skip_unrelaxable
           && Option.equal (List.equal String.equal)
                (PCSP.Parser.relaxable_known ~file
                   ~defined:forced
                   ~switches:(PCSP.Parser.relaxable_switches ()))
                (Some []) ->
        (* the reading would define [forced], find no unknown to relax and be discarded unread
           ([Some _ when List.is_empty !relaxed] below); an earlier reading with [forced]
           defined under the same switches has shown that, so the reading is not taken *)
        if read_stages then
          eprintf "[lower-bound probe] not read: nothing to relax, forced %d\n%!"
            (List.length forced);
        Debug.print
        @@ lazy "[lower-bound probe] not tried: nothing to relax";
        PCSatCommon.TruePrecondition.set_last_lower_bound_probe `Not_tried;
        None
    | _, Some file
      when not
             (String.is_suffix file ~suffix:".smt2"
             && Sys_unix.file_exists_exn file) ->
        None
    | _, Some file
      when Int64.(
             (Core_unix.stat file).st_size
             > of_int probes.lower_bound.max_input_bytes) ->
        Debug.print
        @@ lazy
             (sprintf "[lower-bound probe] not tried: %s is over %d bytes" file
                probes.lower_bound.max_input_bytes);
        None
    | names, Some file -> (
        let relaxed = ref [] in
        let read =
          Ast.LogicOld.with_saved_input_record (fun () ->
              try
                Some
                  (PCSP.Parser.with_lower_bound_linear_walk
                     probes.relax_linear_walk (fun () ->
                   Common.PhaseTime.with_phase "read-lower-bound" @@ fun () ->
                  PCSP.Parser.from_smt2_file
                     ~print:Debug.print ~inline:true ~skolem_pred:true
                     ~define_true_names:forced ~lower_bound_names:names
                     ~lower_bound_witness_causing:
                       probes.lower_bound.witness_causing
                     ~lower_bound_rounds:probes.lower_bound.rounds ~relaxed
                     file))
              with exn_ when not (Common.Timer.is_async exn_) -> None)
        in
        PCSatCommon.TruePrecondition.set_last_lower_bound_probe `Not_tried;
        if read_stages then
          eprintf "[lower-bound probe] read %s, relaxed %d, forced %d\n%!"
            (if Option.is_some read then "done" else "raised")
            (List.length !relaxed) (List.length forced);
        match read with
        | None -> None
        | Some _ when List.is_empty !relaxed -> None
        | Some relaxed_pcsp -> (
            Debug.print
            @@ lazy
                 (sprintf "[lower-bound probe] relaxing %s"
                    (String.concat ~sep:", "
                       (List.map !relaxed ~f:Ast.Ident.name_of_tvar)));
            let started = Common.Clock.now_s () in
            (* answer-neutral: counts the runs in which the probe solves *)
            Common.PhaseTime.event "lower-bound-probe-solves";
            let answer =
              enter_probe "lower-bound";
              Exn.protect
                ~finally:leave_probe
                ~f:(fun () ->
                  try
                    with_probe_deadline_reads @@ fun () ->
                    PCSatCommon.SolveDeadline.within ~strict_budget:true
                      ~seconds:
                        (Float.of_int probes.lower_bound.budget_ms
                        /. 1000.)
                      (fun () ->
                        Common.PhaseTime.with_phase "probe-lower-bound"
                          (fun () ->
                            (if probes.lower_bound.early_stages_only then
                               PCSatCommon.NoUnknownLadder.with_early_only
                             else
                               probe_reads
                                 PCSatCommon.NoUnknownLadder.Refutation_only)
                              (fun () ->
                                solve_one (encode_reading relaxed_pcsp))))
                  with exn_ when not (Common.Timer.is_async exn_) ->
                    Or_error.of_exn exn_)
            in
            let took = Common.Clock.now_s () -. started in
            match answer with
            | Ok (PCSP.Problem.Unsat _, info) ->
                Debug.print
                @@ lazy
                     (sprintf "[lower-bound probe] unsat in %.2f s; answering it"
                        took);
                Common.PhaseTime.event "lower-bound-probe-answers";
                PCSatCommon.TruePrecondition.set_last_lower_bound_probe
                  `Answered;
                Some (Ok (PCSP.Problem.Unsat None, info))
            | _ ->
                Debug.print
                @@ lazy
                     (sprintf
                        "[lower-bound probe] no unsat in %.2f s; solving the \
                         problem as given"
                        took);
                PCSatCommon.TruePrecondition.set_last_lower_bound_probe
                  `Discarded;
                None))

  (* [solve] holds the problem it is given in a cell, and no closure or stack
     slot of it names the problem directly, so that once the cell is emptied
     nothing of [solve] keeps the problem alive.  After the solve the problem is
     read by the solution checker only (merging one answer is the identity, and
     the problem's id is taken before); without the checker the cell is
     emptied before solving, and the problem as given is then garbage as soon
     as preprocessing has built its normal form.  On a generated input of
     thousands of clauses that problem was a third of the live heap through
     preprocessing. *)
  (* [reader.define_forced_true]: [Some (problem, names)] with the input re-read with
     its forced-true unknowns defined as [true], when there is at least one;
     [None] otherwise.  The caller solves that problem instead of the one given,
     and passes the names to the probes, which re-read the file themselves.

     Why both verdicts are read.  [PCSP.Parser.forced_true_unknowns] names only
     unknowns that are [true] at every argument in every solution, in every
     model of the theory, so the input and the re-read problem have the same
     solutions up to those unknowns: [sat] transfers with the [true]s added,
     and so does [unsat].  Re-reading the file sets the reader's process-wide
     record of the input assertions; it is left set to the re-read problem's,
     which is the one solved. *)
  (* [reader.laws.read_once]: whether the input was already read with the policy
     this configuration asks for ([with_reader_policy] around the first
     reading), so that reading it again would give the same problem *)
  let read_matches_policy file =
    match PCSP.Parser.get_last_plain_read () with
    | Some r ->
        let policy = reader_policy config in
        String.(r.file = file)
        && r.inline && r.skolem_pred
        && Bool.(r.law_reaches_dependents = policy.law_reaches_dependents)
        && Bool.(r.law_dedup_premises = policy.law_dedup_premises)
        && Bool.(
             r.onepoint_constructor_binders
             = policy.onepoint_constructor_binders)
        && Bool.(
             r.fold_inlined_selector_reads = policy.fold_inlined_selector_reads)
        && Bool.(
             r.skolem_body_variables_only = policy.skolem_body_variables_only)
        && Bool.(r.pointwise_before_skolem = policy.pointwise_before_skolem)
        && Bool.(r.name_quantified_premises = policy.name_quantified_premises)
        && Bool.(
             r.premise_witness_disjuncts = policy.premise_witness_disjuncts)
        && Bool.(r.pin_indexed_relations = policy.law_pin_indexed_relations)
    | None -> false

  let already_read file =
    config.reader.laws.read_once && read_matches_policy file

  (* [given], when passed, holds the problem the caller solves when this
     returns [None].  With [reader.forced_true_release_given] and a non-empty list
     from the kept assertions, it is emptied before the reading, so that the
     two problems are never alive together; the caller must then not hold the
     problem anywhere else, and reads [!given = None] after a [None] as "read
     the input again". *)
  let forced_true_read ?(given = ref None) ~id ~filename () =
    match filename with
    | Some file
      when config.reader.define_forced_true
           && String.is_suffix file ~suffix:".smt2"
           && Sys_unix.file_exists_exn file -> (
        let defined = ref [] in
        let valid phi =
          (not (Z3Smt.Z3interface.may_not_return phi))
          &&
          match
            Z3Smt.Z3interface.check_valid ~id ~timeout:(Some 1000)
              (Ast.LogicOld.get_fenv ()) phi
          with
          | `Valid -> true
          | _ -> false
        in
        (* [reader.laws.read_once]: the first reading kept its assertions, so the
           list this reading would define is computed from them; an empty
           list needs no reading (it would be discarded below), and a
           non-empty one is read once with it defined rather than first read
           to find it *)
        let known =
          if already_read file then
            Common.PhaseTime.with_phase "forced-true-kept" @@ fun () ->
            PCSP.Parser.forced_true_of_last_read ~file ~valid
          else None
        in
        PCSP.Parser.set_last_plain_assertions None;
        if Option.equal (List.equal Ast.Ident.tvar_equal) known (Some []) then (
          LawDebug.print
          @@ lazy "[forced-true] nothing forced in the first reading; not re-read";
          None)
        else
        (* a reading with a non-empty known list defines every unknown on it,
           so its answer is [Some] unless it raises: the given problem is
           needed afterwards only on that path, which reads the input again *)
        let read =
          Ast.LogicOld.with_saved_input_record (fun () ->
            (match known with
            | Some (_ :: _) when config.reader.forced_true_release_given ->
                LawDebug.print
                @@ lazy "[forced-true] first problem released before the reading";
                (* the firing event of [reader.forced_true_release_given] *)
                Common.PhaseTime.event "forced-true-release-fire";
                given := None
            | _ -> ());
            match
              Common.PhaseTime.with_phase "read-forced-true" @@ fun () ->
              match known with
              | Some known ->
                  PCSP.Parser.from_smt2_file
                    ~print:(fun _ -> ())
                    ~inline:true ~skolem_pred:true ~define_true_known:known
                    ~defined_true:defined file
              | None ->
                  PCSP.Parser.from_smt2_file
                    ~print:(fun _ -> ())
                    ~inline:true ~skolem_pred:true ~define_forced_true:valid
                    ~defined_true:defined file
            with
            | exception exn_ when not (Common.Timer.is_async exn_) -> None
            | _ when List.is_empty !defined ->
                if read_stages then
                  eprintf "[forced-true] read, nothing defined (known %s)\n%!"
                    (match known with
                    | None -> "none"
                    | Some l -> Int.to_string (List.length l));
                None
            | restricted ->
                (* the reading set the record of the input assertions to the whole
                   assertions; the Houdini pre-pass reads only their digest, which
                   gives it what the assertions do *)
                Houdini.Candidates.digest_input_assertions ();
                if read_stages then
                  eprintf "[forced-true] defined %d (known %s)\n%!"
                    (List.length !defined)
                    (match known with
                    | None -> "none"
                    | Some l -> Int.to_string (List.length l));
                Debug.print
                @@ lazy
                     (sprintf "[forced-true] defined as true: %s"
                        (String.concat ~sep:", "
                           (List.map !defined ~f:Ast.Ident.name_of_tvar)));
                Some
                  (restricted, !defined, Ast.LogicOld.get_input_record ()))
        in
        Option.map read ~f:(fun (restricted, defined, inputs) ->
            (* Unlike the temporary probe readings above, this successful
               reading supplies the assertion digest used by the Houdini
               pre-pass, so retain its input record after the protected scope. *)
            Ast.LogicOld.set_input_record inputs;
            (restricted, defined)))
    | _ ->
        PCSP.Parser.set_last_plain_assertions None;
        None

  (* [witness_seed_probe]: [Some] only with a [sat] of [pcsp] with its
     guarded witnesses defined as the last index ([PCSatCommon.WitnessSeed],
     which says why that [sat] is sound and nothing else is read) *)
  (* [least_definition_probe]: [Some] only with a [sat] answer of the input
     re-read with its witness-causing unknowns defined as their lower bounds
     ([PCSP.Parser.lower_bound_define]), extended with those definitions;
     [None] otherwise, and then the caller goes on as without the probe.

     Why the answer is sound.  The re-read problem is the input with the
     defined unknowns replaced, before the reader's skolemisation, by
     formulas that mention no unknown, so a solution of it together with the
     definitions makes each constraint of the input the corresponding
     constraint of the re-read one, which holds.  [unsat] does not transfer
     (the choice may be wrong) and is never read.  Re-reading the file sets
     the reader's domain-local record of the input assertions, which is put
     back before returning.

     With [probes.least_definition.nested_heads], a reading that gives no
     [sat] is followed by a second one that also defines as [true] the
     unknowns [PCSP.Parser.nested_universal_heads] reports (a closure's
     precondition demanded for every element by a callee's contract); its
     answer is sound for the same reason, a [true] being a definition that
     mentions no unknown.  It is not solved when it defines nothing the
     first reading did not. *)
  let least_definition_probe ?(forced = [])
      ~(base : PCSP.Parser.least_definition_base option) ~filename ~solve_one
      given_senv =
    let first_trues = ref None in
    let attempt ~nested =
    match filename with
    | _ when (not (probe_on probes.least_definition.mode)) || !(probing ()) -> None
    | None -> None
    | Some file
      when not
             (String.is_suffix file ~suffix:".smt2"
             && Sys_unix.file_exists_exn file) ->
        None
    | Some file -> (
        let defs = ref [] in
        let trues = ref [] in
        (* the assertions the problem in hand was made from, when their
           unknowns defined as [true] are exactly the ones this reading would
           define ([PCSP.Parser.least_definition_base]): the problem is then
           built from them, the same function of the same assertions, with no
           reading of the input *)
        let base =
          match base with
          | Some b
            when (not nested)
                 && String.(b.file = file)
                 && List.equal String.equal
                      (List.sort ~compare:String.compare
                         (List.map b.defined ~f:Ast.Ident.name_of_tvar))
                      (List.sort ~compare:String.compare forced) ->
              Some b
          | _ -> None
        in
        PCSP.Parser.set_least_definition_base None;
        let read =
          Ast.LogicOld.with_saved_input_record (fun () ->
              try
                Some
                  (PCSP.Parser.with_lower_bound_linear_walk
                     probes.relax_linear_walk (fun () ->
                   match base with
                   | Some b ->
                       Common.PhaseTime.with_phase "least-definition-from-read"
                       @@ fun () ->
                       trues := b.defined;
                       PCSP.Parser.least_definition_problem ~print:Debug.print
                         ~rounds:probes.least_definition.rounds
                         ~lower_bound_defined:defs b.phis b.envs
                   | None ->
                   Common.PhaseTime.with_phase "read-least-definition" @@ fun () ->
                  PCSP.Parser.from_smt2_file ~print:Debug.print ~inline:true
                     ~skolem_pred:true ~define_true_names:forced
                     ~define_true_nested_heads:nested
                     ~defined_true:trues
                     ~define_lower_bound_witness_causing:true
                     ~define_lower_bound_rounds:probes.least_definition.rounds
                     ~lower_bound_defined:defs file))
              with exn_ when not (Common.Timer.is_async exn_) -> None)
        in
        let sorted_trues () =
          List.sort ~compare:Ast.Ident.tvar_compare !trues
        in
        let previous = !first_trues in
        if not nested then first_trues := Some (sorted_trues ());
        match read with
        | None -> None
        | Some _ when List.is_empty !defs -> None
        | Some _
          when nested
               && Option.value_map previous ~default:false
                    ~f:(List.equal Ast.Ident.tvar_equal (sorted_trues ())) ->
            (* the same definitions as the first reading, which gave no
               [sat] *)
            None
        | Some defined_pcsp -> (
            Debug.print
            @@ lazy
                 (sprintf "[least-definition probe] defining %s; true: %s"
                    (String.concat ~sep:", "
                       (List.map !defs ~f:(fun (x, _) ->
                            Ast.Ident.name_of_tvar x)))
                    (String.concat ~sep:", "
                       (List.map !trues ~f:Ast.Ident.name_of_tvar)));
            let started = Common.Clock.now_s () in
            let answer =
              enter_probe "least-definition";
              Exn.protect
                ~finally:leave_probe
                ~f:(fun () ->
                  try
                    with_probe_deadline_reads @@ fun () ->
                    PCSatCommon.SolveDeadline.within ~strict_budget:true
                      ~seconds:
                        (Float.of_int probes.least_definition.budget_ms
                        /. 1000.)
                      (fun () ->
                        Common.PhaseTime.with_phase "probe-least-definition"
                          (fun () ->
                            probe_reads PCSatCommon.NoUnknownLadder.Proof_only (fun () ->
                                solve_one (encode_reading defined_pcsp))))
                  with exn_ when not (Common.Timer.is_async exn_) ->
                    Or_error.of_exn exn_)
            in
            let took = Common.Clock.now_s () -. started in
            match answer with
            | Ok (PCSP.Problem.Sat sol, info) ->
                Debug.print
                @@ lazy
                     (sprintf "[least-definition probe] sat in %.2f s" took);
                let sol =
                  Map.Poly.fold
                    (PCSatCommon.TruePrecondition.true_subst_senv given_senv
                       (List.filter !trues ~f:(Map.Poly.mem given_senv)))
                    ~init:sol
                    ~f:(fun ~key ~data acc -> Map.Poly.set acc ~key ~data)
                in
                Some
                  (Ok
                     ( PCSP.Problem.Sat
                         (List.fold !defs ~init:sol
                            ~f:(fun acc (x, (params, body)) ->
                              Map.Poly.set acc ~key:x
                                ~data:
                                  (Ast.Logic.Term.mk_lambda
                                     (Ast.Logic.of_old_sort_env_list params)
                                     (Ast.Logic.ExtTerm.of_old_formula body)))),
                       info ))
            | _ ->
                Debug.print
                @@ lazy
                     (sprintf
                        "[least-definition probe] no sat in %.2f s; going on"
                        took);
                None))
    in
    match attempt ~nested:false with
    | Some _ as answer -> answer
    | None when not probes.least_definition.nested_heads -> None
    | None -> attempt ~nested:true

  (* [upper_bound_definition_probe]: [Some] only with a [sat] answer of the
     input re-read with its witness-causing unknowns defined by one of their
     upper-bound candidates ([PCSP.Parser.upper_bound_candidates]), tried in
     turn, extended with those definitions; [None] otherwise, and then the
     caller goes on as without the probe.

     Why the answer is sound.  The re-read problem is the input with the
     defined unknowns replaced, before the reader's skolemisation, by
     formulas that mention no unknown, so a solution of it together with the
     definitions makes each constraint of the input the corresponding
     constraint of the re-read one, which holds.  [unsat] does not transfer
     (the choice may be wrong) and is never read.  The candidate filter's
     validity questions are asked in forked copies killed after 5 s, since a
     question over sequences can ignore Z3's own budget; an undecided one
     drops nothing.  Re-reading the file sets the reader's domain-local record
     of the input assertions, which is put back before returning. *)
  let upper_bound_definition_probe ?(forced = []) ~least_base ~filename
      ~solve_one () =
    match filename with
    | _ when (not (probe_on probes.upper_bound_definition.mode)) || !(probing ()) -> None
    | None -> None
    | Some file
      when probes.upper_bound_definition.skip_no_targets
           && Option.equal (List.equal String.equal)
                (PCSP.Parser.relaxable_known ~file ~defined:forced
                   ~switches:(PCSP.Parser.relaxable_switches ()))
                (Some []) ->
        (* the reading would define [forced] and find no unknown to build
           candidates for, so [defs] below would be empty and the reading
           discarded; an earlier reading with [forced] defined under the same
           switches has shown that, so the reading is not taken *)
        Common.PhaseTime.event_here "upper-bound-definition-not-read";
        Debug.print
        @@ lazy "[upper-bound definition probe] not tried: no target";
        None
    | Some file
      when not
             (String.is_suffix file ~suffix:".smt2"
             && Sys_unix.file_exists_exn file) ->
        None
    | Some file
      when Int64.(
             (Core_unix.stat file).st_size
             > of_int probes.upper_bound_definition.max_input_bytes) ->
        (* the probe's readings of a file this large can run for minutes each,
           while the inputs it answers are small; nothing is read *)
        Common.PhaseTime.event_here "upper-bound-definition-over-size";
        Debug.print
        @@ lazy
             (sprintf "[upper-bound definition probe] not tried: %s is over %d bytes"
                file probes.upper_bound_definition.max_input_bytes);
        None
    | Some file ->
        (* [probes.upper_bound_definition.whole_budget_ms]: with [Some], the
           whole loop over candidates runs under one strict deadline, and
           [whole_passed ()] says it (or an enclosing strict one) has passed;
           with [None] nothing here reads a deadline, as before the field *)
        let whole_on =
          Option.is_some probes.upper_bound_definition.whole_budget_ms
        in
        let whole_passed () =
          whole_on && PCSatCommon.SolveDeadline.expired_strict ()
        in
        (* the candidate filter's answers, kept for every reading of this
           probe: each candidate's reading builds the same candidates of the
           same file under the same switches and asks every filter question
           again, and on a Rust-derived input each of seven questions over
           sequences used its whole 5 s, 35 s per reading, deciding nothing.
           An answer is reused for a question that is the same formula up to
           the reader's [#tvar] names, which a re-reading draws afresh
           ([ub_filter_key]; its validity is then the same), or else for the
           question asked at the same position of the reading's sequence of
           filter questions with the same [ub_filter_fingerprint]: the
           readings build the same candidates in the same order, which the
           probe's candidate index [k] already presumes, so that question is
           the earlier one with its disjuncts and binders ordered by other
           names (sets ordered by names put them in another order: on a
           Rust-derived input three of five questions came back so).  Keeping
           an undecided answer also keeps the candidate list, and so the
           meaning of [k], the same in every reading, where asking again could
           drop a candidate in a later reading only and shift the indices past
           it.  Only which questions are asked changes: a [sat] of the probe
           holds for any candidate *)
        let filter_memo = Hashtbl.create (module String) in
        let filter_at = Hashtbl.create (module Int) in
        let filter_pos = ref 0 in
        let refuted phi =
          let pos = !filter_pos in
          incr filter_pos;
          (* past the whole-probe deadline the question is not asked: an
             unasked question drops no candidate, exactly as an undecided
             one does, and nothing is kept of it; counted as the event
             [ub-filter-not-asked/whole-budget], so that a run shows whether
             the whole budget changed which questions were asked *)
          (not
             (whole_passed ()
             && (Common.PhaseTime.event_here "ub-filter-not-asked/whole-budget";
                 true)))
          &&
          let keys =
            if probes.upper_bound_definition.filter_memo then
              Some (ub_filter_key phi, ub_filter_fingerprint phi)
            else None
          in
          let kept =
            Option.bind keys ~f:(fun (key, fingerprint) ->
                match Hashtbl.find filter_memo key with
                | Some r ->
                    Common.PhaseTime.event_here "ub-filter-reused";
                    Some r
                | None -> (
                    match Hashtbl.find filter_at pos with
                    | Some (fingerprint', r)
                      when String.equal fingerprint fingerprint' ->
                        Common.PhaseTime.event_here "ub-filter-reused-at";
                        Some r
                    | _ -> None))
          in
          (* the question's shape: quantifier-free, or quantified over a
             formula that mentions a sequence (refuted only by a model of a
             quantified formula over sequence reads), or neither *)
          let shape =
            lazy
            (if Ast.LogicOld.Formula.is_quantifier_free phi then "qf"
            else if Ast.SeqAxiomEncoding.mentions_seq phi then "quantified-seq"
            else "quantified")
          in
          match kept with
          | Some r -> r
          | None
            when probes.upper_bound_definition.filter_skips_quantified_seq
                 && String.equal (Lazy.force shape) "quantified-seq" ->
              (* not asked, and nothing kept: an unasked question drops no
                 candidate, as an undecided one does *)
              Common.PhaseTime.event_here "ub-filter-shape/quantified-seq/not-asked";
              false
          | None ->
              let r =
                Option.value ~default:false
                @@ PCSatCommon.ForkedQuery.run ~ms:5000 (fun () ->
                       match
                         Z3Smt.Z3interface.check_valid ~id:None
                           ~timeout:(Some 4000) (Ast.LogicOld.get_fenv ()) phi
                       with
                       | `Invalid _ -> true
                       | _ -> false)
              in
              (* counted only: which shapes the filter refutes *)
              Common.PhaseTime.event_here
                (sprintf "ub-filter-shape/%s/%s" (Lazy.force shape)
                   (if r then "refuted" else "kept"));
              Option.iter keys ~f:(fun (key, fingerprint) ->
                  Hashtbl.set filter_memo ~key ~data:r;
                  if not (Hashtbl.mem filter_at pos) then
                    Hashtbl.set filter_at ~key:pos ~data:(fingerprint, r));
              r
        in
        let rec attempt k =
          filter_pos := 0;
          (* every reading clears the reader's kept least-definition base, and
             this probe runs before the least-definition probe: without
             putting it back, that probe would read the input again whenever
             this one has read it.  The base is a record of an earlier reading
             of the same file, which this reading does not change, and the
             least-definition probe still checks its file and defined set, so
             putting it back is exact *)
          let saved_base = least_base in
          let defs = ref [] and count = ref 0 and trues = ref [] in
          let read =
            Common.Timer.protect
              ~finally:(fun () -> PCSP.Parser.set_least_definition_base saved_base)
              (fun () ->
                Ast.LogicOld.with_saved_input_record (fun () ->
                    try
                      Some
                        (Common.PhaseTime.with_phase
                           "read-upper-bound-definition" @@ fun () ->
                         PCSP.Parser.from_smt2_file ~print:Debug.print ~inline:true
                           ~skolem_pred:true ~define_true_names:forced
                           ~defined_true:trues
                           ~define_upper_bound:(k, refuted)
                           ~upper_bound_defined:defs ~upper_bound_count:count file)
                    with exn_ when not (Common.Timer.is_async exn_) -> None))
          in
          match read with
          | None -> None
          | Some _ when List.is_empty !defs -> None
          | Some _
            when (not probes.upper_bound_definition.quantified_candidates)
                 && List.exists !defs ~f:(fun (_, (_, body)) ->
                        not (Ast.LogicOld.Formula.is_quantifier_free body)) ->
              (* [quantified_candidates] off: a candidate that defines an
                 unknown by a quantified formula is not solved, and no later
                 one is read.  Each target's candidates come quantifier-free
                 first ([PCSP.Parser.upper_bound_definitions]), so every later
                 candidate defines that target by a quantified formula too, or
                 leaves it undefined; and only a [sat] is read, so ending here
                 loses only a [sat] such a candidate would have given *)
              Common.PhaseTime.event_here "ub-quantified-candidate-not-solved";
              Debug.print
              @@ lazy
                   (sprintf
                      "[upper-bound definition probe] candidate %d of %d \
                       defines an unknown by a quantified formula; not solved"
                      k !count);
              None
          | Some defined_pcsp -> (
              Debug.print
              @@ lazy
                   (sprintf
                      "[upper-bound definition probe] candidate %d of %d: %s"
                      k !count
                      (String.concat ~sep:"; "
                         (List.map !defs ~f:(fun (x, (_, body)) ->
                              sprintf "%s := %s" (Ast.Ident.name_of_tvar x)
                                (Ast.LogicOld.Formula.str_of body)))));
              let started = Common.Clock.now_s () in
              let answer =
                enter_probe "upper-bound-definition";
                Preprocessing.Preprocessor.in_upper_bound_probe () := true;
                (* only [sat] is read below, so the refuting stages of the
                   candidate's preprocessing may be skipped *)
                let unread = Preprocessing.Preprocessor.refutation_unread () in
                let saved_unread = !unread in
                if probes.upper_bound_definition.skip_refutations then
                  unread := true;
                Exn.protect
                  ~finally:(fun () ->
                    leave_probe ();
                    unread := saved_unread;
                    Preprocessing.Preprocessor.in_upper_bound_probe () := false)
                  ~f:(fun () ->
                    try
                      with_probe_deadline_reads ~every_read:false @@ fun () ->
                      PCSatCommon.SolveDeadline.within ~strict_budget:true
                        ~seconds:
                          (Float.of_int probes.upper_bound_definition.budget_ms
                          /. 1000.)
                        (fun () ->
                          Common.PhaseTime.with_phase
                            "probe-upper-bound-definition" (fun () ->
                              probe_reads PCSatCommon.NoUnknownLadder.Proof_only (fun () ->
                                  solve_one (encode_reading defined_pcsp))))
                    with exn_ when not (Common.Timer.is_async exn_) ->
                      Or_error.of_exn exn_)
              in
              let took = Common.Clock.now_s () -. started in
              match answer with
              | Ok (PCSP.Problem.Sat sol, info) ->
                  Debug.print
                  @@ lazy
                       (sprintf
                          "[upper-bound definition probe] sat in %.2f s with \
                           candidate %d"
                          took k);
                  Some
                    (Ok
                       ( PCSP.Problem.Sat
                           (List.fold !defs ~init:sol
                              ~f:(fun acc (x, (params, body)) ->
                                Map.Poly.set acc ~key:x
                                  ~data:
                                    (Ast.Logic.Term.mk_lambda
                                       (Ast.Logic.of_old_sort_env_list params)
                                       (Ast.Logic.ExtTerm.of_old_formula body)))),
                         info ))
              | _ ->
                  Debug.print
                  @@ lazy
                       (sprintf
                          "[upper-bound definition probe] candidate %d: no sat \
                           in %.2f s"
                          k took);
                  if k + 1 < !count then
                    if whole_passed () then (
                      PCSatCommon.SolveDeadline.cut ();
                      (* the one place the whole budget ends the probe early:
                         counted, so that a run shows which inputs the field
                         acts on (a later candidate not read) *)
                      Common.PhaseTime.event_here "ub-whole-budget-cut";
                      Debug.print
                      @@ lazy
                           (sprintf
                              "[upper-bound definition probe] whole budget \
                               passed after candidate %d of %d"
                              k !count);
                      None)
                    else attempt (k + 1)
                  else None)
        in
        match probes.upper_bound_definition.whole_budget_ms with
        | None -> attempt 0
        | Some ms ->
            PCSatCommon.SolveDeadline.within ~strict_budget:true
              ~seconds:(Float.of_int ms /. 1000.)
              (fun () -> attempt 0)

  (* [probes.witness_seed.after_preprocessing]: the seeds read off the problem as
     given, each with its witness's sort there, waiting for the outermost
     solve of that problem to reach its preprocessed problem
     ([seeded_after_preprocessing]); set by [witness_seed_probe], cleared by
     the first such solve and when the given problem's solve returns *)
  let seeds_after_preprocessing :
      (Ast.Ident.tvar * Ast.Logic.Sort.t * Ast.Logic.term) list option ref =
    ref None

  (* The witnesses of [seeds_after_preprocessing] that the preprocessed
     problem [p] still has as functional unknowns with the same argument list:
     the same sort, no argument position dropped or erased (every position
     kept in the argument record, no entry in the erasure trail), and no stable clause applying it,
     since only [p]'s clauses are substituted.  A seed is a lambda over the
     witness's arguments by position, so these conditions are what makes it
     a definition of the same witness in [p]. *)
  let surviving_seeds p seeds =
    let params = PCSP.Problem.params_of p in
    let fns = PCSP.Problem.fnpvs_of p in
    let stable = Ast.ClauseSet.pvs_of params.PCSP.Params.stable_clauses in
    List.filter_map seeds ~f:(fun (w, sort, d) ->
        let pv = Ast.Ident.tvar_to_pvar w in
        match Map.Poly.find params.PCSP.Params.senv w with
        | Some sort'
          when Set.mem fns w
               && (not (Set.mem stable w))
               && (match Map.Poly.find params.PCSP.Params.args_record pv with
                  | None -> true
                  | Some (kept, _) -> Array.for_all kept ~f:Fn.id)
               && (not (Map.Poly.mem params.PCSP.Params.erasure_trail pv))
               && (try Stdlib.(compare sort sort' = 0)
                   with exn_ when not (Common.Timer.is_async exn_) -> false) ->
            Some (w, d)
        | _ -> None)

  (* [p] with each witness of [defs] replaced by its definition in the clauses
     applying it (the other clauses kept as they are) and removed from the
     signature and the kind map, as [PCSP.Problem.subst] removes it *)
  let subst_seeds_in_clauses defs p =
    let sub = Map.Poly.of_alist_exn defs in
    let keys = Map.key_set sub in
    match PCSP.Problem.clauses_of_opt ~full_clauses:false p with
    | None -> PCSP.Problem.subst sub p
    | Some cls ->
        let params = PCSP.Problem.params_of p in
        let exi_senv = params.PCSP.Params.senv in
        let cls =
          Set.Poly.map cls ~f:(fun c ->
              if Set.is_empty (Set.inter (Ast.Clause.pvs_of c) keys) then c
              else Ast.Clause.subst exi_senv sub c)
        in
        let keep = Fn.non (Set.mem keys) in
        PCSP.Problem.of_clauses cls
          ~params:
            {
              params with
              PCSP.Params.senv = Map.Poly.filter_keys exi_senv ~f:keep;
              kind_map = Map.Poly.filter_keys params.PCSP.Params.kind_map ~f:keep;
            }

  (* [solve p] after the seeded problem [p] with the surviving seeds
     substituted has been tried under the probe's budget; only a [sat] of it
     is read, extended with the seeds (see [witness_seed_probe] for why that
     is sound; here it is a solution of [p], which the caller extends to the
     input as it extends any solution of [p]).  Only the outermost solve of
     the problem as given takes the seeds: not a nested solve of the
     preprocessing's finite instantiation (depth above 1), and not the solve
     of a probe that runs after the witness-seed probe in the sequential
     order (the true-precondition and lower-bound probes, each solving its
     own re-read problem at depth 1 with [probing] set).  A probe's problem
     has other unknowns or other argument lists, so taking the seeds there
     loses them for the given problem; it cannot give a wrong answer, since
     only a [sat] of the seeded problem is read and it is extended by the
     seeds it was solved with.

     Budget.  Assumes: [solve] is the solve of the preprocessed problem (no
     preprocessing left before its CEGIS loop).  Guarantees: the seeded solve
     ends within [probes.witness_seed.budget_ms] plus at most one phase step
     that reads no deadline (one solver question in flight, one synthesis
     call), after which [solve p] -- the given problem's own loop -- gets the
     rest of the run; a cut seeded solve is read as no answer.  Every reader
     of the strict deadline reads it here ([SolveDeadline.with_every_read]:
     the stage boundaries and the zero-unknown verdict; and
     [SolveDeadline.with_question_check]: the validator's clause questions),
     because this solve runs in place of the given problem's, not beside it:
     with the readers' default switches its deadline was read only at the
     CEGIS loop's phase boundaries, and one validation phase asking 70-111
     clause questions, or one zero-unknown verdict instantiating sequence
     clauses, kept a 60 s solve running for 77-206 s, past a 300 s limit,
     so the given problem's loop never started.  Preserves: the readers'
     switches and the enclosing deadline are restored on every exit. *)
  let seeded_after_preprocessing solve p =
    match !seeds_after_preprocessing with
    | Some _ when !(Preprocessing.Preprocessor.solve_depth ()) = 1 && !(probing ()) ->
        Atomic.incr seeds_left_for_given_problem;
        solve p
    | Some seeds when !(Preprocessing.Preprocessor.solve_depth ()) = 1 -> (
        seeds_after_preprocessing := None;
        match surviving_seeds p seeds with
        | [] ->
            Debug.print
            @@ lazy "[witness-seed probe] no seeded witness survives preprocessing";
            solve p
        | defs -> (
            Debug.print
            @@ lazy
                 (sprintf "[witness-seed probe] seeding after preprocessing %s"
                    (String.concat ~sep:", "
                       (List.map defs ~f:(fun (w, _) -> Ast.Ident.name_of_tvar w))));
            let answer =
              match
                Common.PhaseTime.with_phase "witness-seed-subst-post" (fun () ->
                    subst_seeds_in_clauses defs p)
              with
              | exception exn_ when not (Common.Timer.is_async exn_) ->
                  Or_error.of_exn exn_
              | seeded ->
                  Atomic.incr seeded_after_preprocessing_solves;
                  enter_probe "witness-seed";
                  Exn.protect
                    ~finally:leave_probe
                    ~f:(fun () ->
                      try
                        PCSatCommon.SolveDeadline.with_every_read @@ fun () ->
                        PCSatCommon.SolveDeadline.with_question_check @@ fun () ->
                        PCSatCommon.SolveDeadline.within ~strict_budget:true
                          ~seconds:
                            (Float.of_int probes.witness_seed.budget_ms
                            /. 1000.)
                          (fun () ->
                            Common.PhaseTime.with_phase "probe-witness-seed-post"
                              (fun () ->
                                probe_reads PCSatCommon.NoUnknownLadder.Proof_only (fun () ->
                                    solve seeded)))
                      with exn_ when not (Common.Timer.is_async exn_) ->
                        Or_error.of_exn exn_)
            in
            match answer with
            | Ok (PCSP.Problem.Sat sol, info) ->
                Ok
                  ( PCSP.Problem.Sat
                      (List.fold defs ~init:sol ~f:(fun acc (w, d) ->
                           Map.Poly.set acc ~key:w ~data:d)),
                    info )
            | _ -> solve p))
    | _ -> solve p

  let witness_seed_probe ~solve_one pcsp =
    if (not (probe_on probes.witness_seed.mode)) || !(probing ()) then None
    else
      match
        Common.PhaseTime.with_phase "witness-seed" (fun () ->
            PCSatCommon.WitnessSeed.seeds
              ~filter_disjuncts:probes.witness_seed.filter_disjuncts pcsp)
      with
      | [] -> None
      | defs
        when probes.witness_seed.after_preprocessing
             && not (raced probes.witness_seed.mode) ->
          (* the one place this switch changes what is run: the seeded
             problem is not solved here; an answer-neutral row of the phase
             account says so *)
          Atomic.incr seeds_deferred_to_preprocessing;
          Common.PhaseTime.event_here "witness-seed-deferred";
          let senv = PCSP.Problem.senv_of pcsp in
          seeds_after_preprocessing :=
            Some
              (List.filter_map defs ~f:(fun (w, d) ->
                   Option.map (Map.Poly.find senv w) ~f:(fun s -> (w, s, d))));
          None
      | defs -> (
          let sub = Map.Poly.of_alist_exn defs in
          match
            Common.PhaseTime.with_phase "witness-seed-subst" (fun () ->
                PCSP.Problem.subst sub pcsp)
          with
          | exception exn_ when not (Common.Timer.is_async exn_) -> None
          | seeded -> (
              Debug.print
              @@ lazy
                   (sprintf "[witness-seed probe] seeding %s"
                      (String.concat ~sep:", "
                         (List.map defs ~f:(fun (w, _) -> Ast.Ident.name_of_tvar w))));
              let answer =
                enter_probe "witness-seed";
                Exn.protect
                  ~finally:leave_probe
                  ~f:(fun () ->
                    try
                      with_probe_deadline_reads @@ fun () ->
                    PCSatCommon.SolveDeadline.within ~strict_budget:true
                        ~seconds:
                          (Float.of_int probes.witness_seed.budget_ms
                          /. 1000.)
                        (fun () ->
                          Common.PhaseTime.with_phase "probe-witness-seed"
                            (fun () ->
                              probe_reads PCSatCommon.NoUnknownLadder.Proof_only (fun () ->
                                  solve_one seeded)))
                    with exn_ when not (Common.Timer.is_async exn_) ->
                      Or_error.of_exn exn_)
              in
              match answer with
              | Ok (PCSP.Problem.Sat sol, info) ->
                  Some
                    (Ok
                       ( PCSP.Problem.Sat
                           (List.fold defs ~init:sol ~f:(fun acc (w, d) ->
                                Map.Poly.set acc ~key:w ~data:d)),
                         info ))
              | _ -> None))

  (* Re-read an input handed to the library under a different reader policy.
     The command-line path installs the configured policy around both reading
     and solving, so this is normally needed only by direct library callers. *)
  let law_dependents_read ~filename =
    match filename with
    | Some file
      when String.is_suffix file ~suffix:".smt2"
           && Sys_unix.file_exists_exn file
           && read_matches_policy file ->
        LawDebug.print
        @@ lazy "[reader policy] input already read with this policy; not re-read";
        None
    | Some file
      when String.is_suffix file ~suffix:".smt2"
           && Sys_unix.file_exists_exn file ->
        LawDebug.print
        @@ lazy "[reader policy] input re-read under the configured policy";
        let pcsp =
          Common.PhaseTime.with_phase "read-law" @@ fun () ->
          PCSP.Parser.from_smt2_file
            ~print:(fun _ -> ())
            ~inline:true ~skolem_pred:true file
        in
        (* the reading set the record of the input assertions to the whole
           assertions again; the Houdini pre-pass reads only their digest, and
           the digest gives it what the assertions do, so keep only that *)
        Houdini.Candidates.digest_input_assertions ();
        Some pcsp
    | _ -> None

  (* a [sat] of the problem with [defined] read as [true], made one of the
     problem as given, whose unknowns' sorts are [given_senv] (only the
     signature is read, so the problem itself need not be kept for this) *)
  let with_trues given_senv defined = function
    | Ok (PCSP.Problem.Sat sol, info) when not (List.is_empty defined) ->
        let trues =
          PCSatCommon.TruePrecondition.true_subst_senv given_senv
            (List.filter defined ~f:(Map.Poly.mem given_senv))
        in
        Ok
          ( PCSP.Problem.Sat
              (Map.Poly.fold trues ~init:sol ~f:(fun ~key ~data acc ->
                   Map.Poly.set acc ~key ~data)),
            info )
    | answer -> answer

  (* [race_probe ~on ~name probe next]: the answers of a probe placed before
     [next] -- the probe's answer when it has one, [next ()] otherwise.  With
     [on], [probe] is raced in a forked copy against [next ()]
     ([PCSatCommon.ParallelRace]): the copy that has an answer becomes the run
     and returns it here, as the sequential order would have at this point;
     the process kills the copy before its own answer leaves, and when the
     process cannot fork (it has a domain) the order is the sequential one.

     Contract: [probe] returns [Some] only with an answer that is sound on its
     own, whatever [next] would answer -- a probe that reads one verdict
     only, by an argument that does not depend on running before or after
     anything else.  Then every answer the race can give is one the
     sequential order could give: the copy's is the probe's, and the
     process's is [next]'s, which the sequential order gives whenever the
     probe has none.  A copy forked here holds the process's heap as it was
     (the operating system copies it on write), so its memory counts against
     the run's beside the process's own.  [reads] (default [`Sat]) is what
     the probe answers with, for the duplicate check
     ([PCSatCommon.ParallelRace.start]): a probe that answers only [sat]
     passes the default, and one that answers only [unsat] passes [`None]
     (its copy is never dropped).  [unforked] (default [`Sequential]) is
     what happens when [on] holds but no copy is forked (the process has a
     domain, the fork guard refuses, or the copy is too large to fork):
     [`Sequential] runs the probe in its sequential place, [`Skip] does not
     run it at all, for a probe whose time in the process would be added to
     every input it does not answer. *)
  let race_probe ?(reads = `Sat) ?(unforked = `Sequential) ~on ~name probe next
      =
    let sequential () =
      match probe () with Some answer -> [ answer ] | None -> next ()
    in
    let unforked_run () =
      match unforked with
      | `Sequential -> sequential ()
      | `Skip ->
          Common.PhaseTime.event (name ^ "/skipped-unforked");
          next ()
    in
    if not on then sequential ()
    else if
      probes.races_in_process_when_large
      && not
           (Common.ForkGuard.fits
             ~growth:(Common.ForkGuard.peak_excess_bytes ())
             ())
    then
      (* too large to copy: the probe in its sequential place, unless the
         caller skips it *)
      match unforked with
      | `Skip -> unforked_run ()
      | `Sequential -> (
          match Common.PhaseTime.with_phase (name ^ "-in-process") probe with
          | Some answer -> [ answer ]
          | None -> next ())
    else
      match
        Common.PhaseTime.with_phase (name ^ "-fork") (fun () ->
            PCSatCommon.ParallelRace.start ~nice:probes.copy_nice ~reads
              ~site:name
              ~reason:(name ^ "-copy-answered")
              ~log:(fun msg ->
                (* a line of the phase account, so only when it is on *)
                if !Common.PhaseTime.on || !Common.PhaseTime.in_child then (
                  prerr_endline
                    (sprintf "phase-time-race%s: at=%.3f %s: %s"
                       (Common.PhaseTime.copy_tag ())
                       (Common.PhaseTime.now () -. Common.PhaseTime.t0)
                       name msg);
                  Out_channel.flush stderr))
              probe)
      with
      | `Won answer -> [ answer ]
      | `Racing race ->
          Common.Timer.protect
            ~finally:(fun () -> PCSatCommon.ParallelRace.finish race)
            next
      | `Not_started -> unforked_run ()

  let rec solve ?(bpvs = Set.Poly.empty) ?(filename = None) ?(print_sol = false)
      ?(solution_read = true) ?sygus_signature pcsp =
    (* the problem is put in its cell here, before the policy scopes below:
       each scope's closure would otherwise hold [pcsp] for the whole solve,
       and [solve_cell] could not let it go when it empties the cell (the
       forced-true reading relies on the first problem being unreachable) *)
    let cell = ref (Some pcsp) in
    with_reader_policy config (fun () ->
    let drop_duplicates, early_duplicates =
      match config.races.duplicates with
      | Keep -> (false, false)
      | Drop_at_end -> (true, false)
      | Drop_early_and_end -> (true, true)
    in
    with_external_policy (fun () ->
    PCSatCommon.ParallelRace.with_policy
      {
        drop_duplicates;
        early_duplicates;
        two_claims = config.races.two_claims;
      }
      (fun () ->
    with_seq_axiom_fork_runner config (fun () ->
    with_left_to_right_creation config (fun () ->
    with_drop_universe_fun_values config (fun () ->
    with_fp_policy config (fun () ->
    with_int_to_bv_policy config (fun () ->
    with_words_policy config (fun () ->
    with_flat_connective_policy config (fun () ->
    with_z3_context_policy config (fun () ->
    Ast.ClauseOld.with_seq_read_range_guard
      config.simplifier.seq_read_range_guard (fun () ->
    Ast.RangePin.with_ground_expansion_width config.ground_range_expansion
      (fun () ->
    Ast.Evaluator.with_simplifier_policy simplifier_policy (fun () ->
    Ast.HypSpace.with_normalize_memo config.simplifier.hspace_normalize_memo
      (fun () ->
    Ast.Qelim.with_max_subst_growth config.z3.qelim_max_subst_growth (fun () ->
    with_seq_axiom_policy config (fun () ->
    Z3Smt.Z3interface.with_definition_query_policy definition_query_policy
      (fun () ->
        Ast.ArithShape.with_policy arith_shape_policy (fun () ->
            Z3Smt.Z3interface.with_known_function_residual_policy
              known_function_residual_policy (fun () ->
                Z3Smt.Z3interface.with_runaway_fork_margin runaway_fork_margin
                  (fun () ->
                    PCSatCommon.RecFunReconstruct.with_policy
                      reconstruction_policy (fun () ->
                        solve_cell ~bpvs ~filename ~print_sol ~solution_read
                          ~sygus_signature cell))))))))))))))))))))))

  and solve_cell ~bpvs ~filename ~print_sol ~solution_read ~sygus_signature
      cell =
    let open Or_error in
    if not !(probing ()) then solving_pid := Some (Core_unix.getpid ());
    (* the input's own assertions are read by the Houdini pre-pass only, and
       only through a digest that is a fraction of them *)
    Common.PhaseTime.with_phase "digest-input"
      Houdini.Candidates.digest_input_assertions;
    sol_printer >>= fun (module SolPrinter : SolPrinter.SolPrinterType) ->
    preprocessor
    >>= fun (module Preprocessor : Preprocessor.PreprocessorType) ->
    coordinator >>= fun (module Coordinator : Coordinator.CoordinatorType) ->
    let id, pcsps =
      let pcsp = Option.value_exn !cell in
      ( PCSP.Problem.id_of pcsp,
        if config.solve_each_query then PCSP.Problem.divide pcsp else [ pcsp ]
      )
    in
    (* [kind_recheck]: the problem a [sat] is re-checked against before it is
       reported, when a candidate could have broken a kind; [None] otherwise.
       The classification-based synthesizer builds candidates of only three
       kinds (Synthesis.CBSynthesizer.guarantees_kind), and validation checks
       the clauses alone, so with it in the phase list a [sat] giving an
       unknown of another kind a body (a total predicate given [false], say)
       may solve the clauses and not the problem.  Kept only then, so that
       freeing the problem below is unaffected elsewhere. *)
    let kind_recheck =
      let classification =
        match ExtFile.unwrap config.coordinator with
        | Error _ -> false
        | Ok (c : Coordination.Coordinator.Config.t) ->
            List.exists c.phase_list ~f:(function
              | Coordination.Coordinator.Config.S s -> (
                  match ExtFile.unwrap s with
                  | Ok { Synthesis.Synthesizer.Config.synthesizer =
                           Synthesis.Synthesizer.Config.Classification _; _ } ->
                      true
                  | _ -> false)
              | _ -> false)
      in
      match !cell with
      | Some pcsp
        when classification
             && Map.Poly.existsi (PCSP.Problem.senv_of pcsp) ~f:(fun ~key ~data:_ ->
                    let k = PCSP.Problem.kind_of pcsp key in
                    (not (Synthesis.CBSynthesizer.guarantees_kind k))
                    && Synthesis.CBSynthesizer.kind_checkable k) ->
          Some pcsp
      | _ -> None
    in
    if not (config.check_solution || List.length pcsps > 1) then cell := None;
    let oracle =
      if config.load_oracle_sol then
        Option.(
          filename >>= fun filename ->
          let basename =
            fst @@ Filename.split_extension @@ snd @@ Filename.split filename
          in
          let problem_file = filename in
          let filename =
            match config.oracle_sol_dir with
            | None -> "./" ^ basename ^ ".sol"
            | Some dir -> Filename.concat dir (basename ^ ".sol")
          in
          if config.oracle_sol_smtlib2 then
            match
              PCSP.Parser.oracle_of_smt2_file
                ~print:(fun _ -> ())
                ~problem_file filename
            with
            | defs -> Some (Map.Poly.empty, Set.Poly.of_list defs)
            | exception exn when not (Common.Timer.is_async exn) ->
                failwith
                @@ sprintf "failed to load %s: %s" filename (Exn.to_string exn)
          else
            match SyGuS.Parser.solution_from_file filename with
            | Ok defs ->
                Some
                  ( Map.Poly.empty,
                    Set.Poly.of_list
                    @@ List.map defs ~f:Ast.CandSolOld.of_fundef )
            | Error _ -> failwith @@ sprintf "failed to load %s" filename)
      else None
    in
    let extend =
      solution_read || config.check_solution
      || (print_sol && SolPrinter.prints_solution)
    in
    (* [definitions.prune_unreached]: the problem the CEGIS loop starts from
       keeps in its function environment only the definitions its clauses
       reach (see [PCSP.Problem.prune_unreached_definitions]), when every
       model of the kept definitions extends to one of the omitted ones
       ([Z3interface.omission_extends_models]); otherwise it keeps them all.
       Guarantees: an [unsat] or a counterexample of the problem returned is
       one of [p], since the pruned problem is used only when its refutations
       carry over, and a solution of it is one of [p] in any case (fewer
       axioms). *)
    let prune p =
      if not config.recursive_functions.definitions.prune_unreached then p
      else
        let pruned = PCSP.Problem.prune_unreached_definitions p in
        if phys_equal pruned p then p
        else if
          Z3Smt.Z3interface.omission_extends_models ~id:None
            ~kept:(PCSP.Problem.fenv_of pruned) (PCSP.Problem.fenv_of p)
        then pruned
        else (
          Common.PhaseTime.event_here "prune-unreached/uncertified-kept-all";
          p)
    in
    (* the coordinator's solve of a problem on its own, as the nested solve
       of the finite instantiation runs it; what
       [refute_first] asks in a forked copy *)
    let decide p =
      Context.isolated context (fun () ->
          Coordinator.solve ~witness:config.witness ~oracle:None (prune p))
    in
    let solve_one_with ~oracle =
      Preprocessor.solve ~witness:config.witness ~bpvs ~oracle ~extend
        ?post_elim:(post_elim_hook ~decide) ~nested_solver:decide
        (fun ?oracle p ->
          seeded_after_preprocessing
            (post_preprocessing_solve ~decide (fun p ->
                 Coordinator.solve ~witness:config.witness ?oracle
                   (* under the dynamic encoding the function environment
                      stays whole: an example carried across a restart may
                      mention a counted function's terms *)
                   (if rec_fun_graph_dynamic then p
                    else prune p)))
            p)
    in
    let solve_one = solve_one_with ~oracle in
    (* the check of a definition the Houdini pre-pass asks under
       [houdini.definition_check_ms]: [p] (no unknown left) solved as a probe
       solves its problem -- nested probes off, within a strict budget, only a
       proof read from the zero-unknown verdict -- and [true] only for its
       [sat] *)
    let definition_check ~ms p =
      if !(probing ()) then false
      else (
        enter_probe "definition-check";
        Exn.protect ~finally:leave_probe ~f:(fun () ->
            match
              with_probe_deadline_reads @@ fun () ->
              PCSatCommon.SolveDeadline.within ~strict_budget:true
                ~seconds:(Float.of_int ms /. 1000.)
                (fun () ->
                  probe_reads PCSatCommon.NoUnknownLadder.Proof_only (fun () ->
                      solve_one p))
            with
            | Ok (PCSP.Problem.Sat _, _) -> true
            | _ -> false
            | exception exn_ when not (Common.Timer.is_async exn_) -> false))
    in
    (* the problems reach the closure below through a cell it empties on
       entry: the closure's environment stays alive for the whole solve, and
       a list named in it would hold the problem as given through the
       forced-true reading, which [reader.forced_true_release_given] relies
       on that problem being unreachable during *)
    let pcsps_cell = ref (Some pcsps) in
    Houdini.FixedPoint.with_definition_check (Some definition_check) @@ fun () ->
    let pcsps = Option.value_exn !pcsps_cell in
    pcsps_cell := None;
    (* the problem solved when the law switches re-read the input; the
       checker below checks against it, not against [!cell] *)
    let law_read =
      match pcsps with
      | [ _ ] -> law_dependents_read ~filename
      | _ -> None
    in
    (* what the checker reads it for; kept apart so that, without the checker,
       nothing holds the re-read problem once the forced-true reading has
       replaced it *)
    let checked_law_read = if config.check_solution then law_read else None in
    (match pcsps with
    | [ pcsp ] -> (
        let pcsp = Option.value law_read ~default:pcsp in
        let pcsp = encode_rec_fun_graph pcsp in
        (* only the signature of the problem as given is read after the
           forced-true reading ([with_trues], the least-definition probe), so
           the problem itself is held only by [given] during that reading,
           and not at all once it has answered *)
        let given_senv = PCSP.Problem.senv_of pcsp in
        let given = ref (Some pcsp) in
        let pcsp, forced =
          match forced_true_read ~given ~id ~filename () with
          | Some (restricted, defined) -> (encode_reading restricted, defined)
          | None -> (
              match !given with
              | Some pcsp -> (pcsp, [])
              | None ->
                  (* released before a reading that then raised: the input
                     read again under the switches of the first reading,
                     which gives its problem up to fresh names *)
                  let file = Option.value_exn filename in
                  let pcsp =
                    Common.PhaseTime.with_phase "read-forced-true-fallback"
                    @@ fun () ->
                    PCSP.Parser.from_smt2_file
                      ~print:(fun _ -> ())
                      ~inline:true ~skolem_pred:true file
                  in
                  Houdini.Candidates.digest_input_assertions ();
                  (encode_rec_fun_graph pcsp, []))
        in
        given := None;
        (* Worker domains can predate this reading.  Pass its retained base
           explicitly to probes instead of relying on DLS inheritance from a
           domain created after the value was installed. *)
        let least_base = PCSP.Parser.get_least_definition_base () in
        (* [complement_to_horn]: the problem renamed to a Horn one when it
           has a disjunctive head and a renaming of ordinary unknowns to their
           complements removes every one (see
           [PCSP.Problem.complement_to_horn]; an exact transformation, whose
           renamed unknowns get their solutions back, as the complements of
           their copies', when the final answer is composed).  Placed before reconstruction so that it and every
           probe below see the Horn form.  [COAR_COMPLEMENT_TRACE] set: one
           stderr line each time it is decided, saying whether it fired and
           otherwise which condition refused, for
           a census of where it acts (a run without the line never reached
           it) *)
        let pcsp =
          if not config.complement_to_horn then pcsp
          else
            match
              Common.PhaseTime.with_phase "complement-to-horn" @@ fun () ->
              PCSP.Problem.complement_to_horn ~bpvs
                ~cnf_image:config.cnf_image_refusals pcsp
            with
            | Error why ->
                if Option.is_some (Sys.getenv "COAR_COMPLEMENT_TRACE") then
                  eprintf "[complement-to-horn] checked: not fired: %s\n%!" why;
                pcsp
            | Ok (renamed, s) ->
                Common.PhaseTime.event "complement-to-horn/fired";
                if Option.is_some (Sys.getenv "COAR_COMPLEMENT_TRACE") then
                  eprintf "[complement-to-horn] fired: renamed %d of %d [%s]\n%!"
                    (List.length s)
                    (Map.Poly.length (PCSP.Problem.senv_of pcsp))
                    (String.concat ~sep:","
                       (List.map s ~f:Ast.Ident.name_of_tvar));
                renamed
        in
        (* reconstruction and the lemmas: applied to the problem that is
           solved, whichever reading produced it.  Under [No_reconstruction]
           the reconstruction-only arguments are passed [false]: with
           [~functions:false] the pass tries no unknown, so they are not
           read *)
        let rf = config.recursive_functions in
        let functions, result_guards, compositions, reuse_equal, replace =
          match rf.reconstruction with
          | PCSatConfig.No_reconstruction -> (false, false, false, false, false)
          | Reconstruct r ->
              ( true,
                r.result_guards,
                r.compositions,
                r.reuse_equal_functions,
                r.replace_predicates )
        in
        let pcsp =
          if
            functions || rf.lemmas.built_in
            || Option.is_some (closed_form_bounds rf.lemmas)
            || rf.lemmas.user
               && not (List.is_empty (Ast.LogicOld.get_user_lemmas ()))
          then (
            let started = Core_unix.gettimeofday () in
            let out =
              Common.PhaseTime.with_phase "reconstruct-functions" @@ fun () ->
              PCSatCommon.RecFunReconstruct.reconstruct
                ~print:Debug.print ~names_apart:rf.names_apart
                ~user_lemmas:rf.lemmas.user ~reuse_equal ~result_guards
                ~compositions ?closed_form:(closed_form_bounds rf.lemmas)
                ~functions ~replace ~lemmas:rf.lemmas.built_in pcsp
            in
            Debug.print
            @@ lazy
                 (sprintf
                    "reconstruct_rec_functions: %d reconstructed, %d \
                     refused, %d replaced, lemmas for %d function(s)"
                    (List.length out.reconstructed)
                    (List.length out.refused)
                    (List.length out.replaced)
                    (List.length out.lemmas));
            (* [COAR_RECON_TRACE] set: one summary line per pass on stderr,
               with the pass's wall time, so a census over a corpus can tell
               the runs where it acted from those where it found nothing,
               whatever the configuration's tracing.  Prints only. *)
            if PCSatCommon.RecFunReconstruct.trace then
              eprintf
                "[recon-summary] reconstructed %d refused %d replaced %d \
                 lemmas %d time %.3f\n%!"
                (List.length out.reconstructed)
                (List.length out.refused)
                (List.length out.replaced)
                (List.length out.lemmas)
                (Core_unix.gettimeofday () -. started);
            (* [COAR_RECON_EXIT=n] set as well: the process exits (status 0)
               after the n-th pass has printed its summary, so a census of
               where the pass acts needs no solving.  Unset: no effect. *)
            (match Sys.getenv "COAR_RECON_EXIT" with
            | Some n when PCSatCommon.RecFunReconstruct.trace ->
                if
                  Atomic.fetch_and_add PCSatCommon.RecFunReconstruct.census_passes 1 + 1
                  >= Option.value ~default:1 (Int.of_string_opt n)
                then Common.ProcessExit.exit 0
            | _ -> ());
            (* One answer-neutral event per predicate the pass reconstructed,
               so a phase report tells a run in which reconstruction enlarged
               the hypothesis space from one in which the pass ran and found
               nothing eligible (its phase row alone is printed on every run
               with the switch on).  A run with no such row solved the problem
               it would have solved with the switch off. *)
            List.iter out.reconstructed ~f:(fun _ ->
                Common.PhaseTime.event "reconstructed-function");
            out.problem)
          else pcsp
        in
        let forced_names = List.map forced ~f:Ast.Ident.name_of_tvar in
        List.map ~f:(with_trues given_senv forced)
        @@
        (* The probes, in their sequential order: all-true, fn-assumption,
           opaque-definitions (and its further selections), repeated-premises,
           inner-Skolem, upper-bound-definition, least-definition,
           witness-seed, true-precondition, lower-bound, then the problem as given.  Each
           probe answers with one verdict only and is discarded otherwise;
           each one switched to a race ([race_probe]) is started in a forked
           copy at its place in this order and everything after it runs
           concurrently in the process, so one copy per raced probe races at
           once, nested: each race's [finish] encloses the races started after
           it, and the process hands itself over to at most one copy. *)
        let lower_bound () =
          Common.PhaseTime.with_phase "lower-bound-probe" @@ fun () ->
          lower_bound_probe ~forced:forced_names ~filename ~solve_one ()
        in
        let given_problem () =
          Common.PhaseTime.with_phase "given-problem" @@ fun () ->
          Exn.protect
            ~finally:(fun () -> seeds_after_preprocessing := None)
            ~f:(fun () -> [ solve_one pcsp ])
        in
        (* [probes.lower_bound.mode = Raced]: the probe raced against the problem
           as given.  The copy answers only with the probe's [unsat], sound on
           its own (see [lower_bound_probe]); a satisfiable input -- every
           input the probe does not answer by design -- no longer waits for
           the probe's whole time, which its budget does not bound. *)
        let after_true_precondition () =
          (* [`None]: the copy refutes a relaxation by a budgeted solve;
             the process's problem containing the relaxation's constraints
             makes it unsatisfiable too, but does not make the process find
             that refutation, in the copy's time or at all *)
          race_probe ~reads:`None
            ~on:
              (raced probes.lower_bound.mode
              && ((not (List.is_empty probes.lower_bound.names))
                 || probes.lower_bound.witness_causing)
              && not !(probing ()))
            ~name:"probe-lower-bound" lower_bound given_problem
        in
        let true_precondition () =
          true_precondition_probe ~forced:forced_names ~filename ~solve_one pcsp
        in
        (* [probes.true_precondition.mode = Raced]: the probe raced in a forked
           copy against the rest.  The copy answers only with the probe's
           [sat], which is sound on its own (see [true_precondition_probe]),
           and then runs the rest of the program as the sequential probe would
           have; the process kills the copy before its own answer leaves.  So
           each answer the process can give is one the sequential order could
           give, and the probe's time no longer delays the rest. *)
        let after_witness_seed () =
          race_probe
            ~on:
              (raced probes.true_precondition.mode
              && true_precondition_probe_on ())
            ~name:"probe-true-precondition" true_precondition
            after_true_precondition
        in
        let all_true () =
          true_precondition_probe ~all:true ~forced:forced_names ~filename
            ~solve_one pcsp
        in
        (* [probes.witness_seed.mode = Raced]: the probe, its seeding included,
           raced against everything after it.  The copy answers only with the
           probe's [sat] extended with the seeds, sound on its own (see
           [witness_seed_probe]); an input the probe does not answer no longer
           waits for its seeding and its seeded solve, neither of which its
           budget bounds. *)
        let after_least () =
          (* the process's copy of the base the least-definition probe may
             build from; the probe has taken it (in a forked copy, or before
             this point in order) *)
          PCSP.Parser.set_least_definition_base None;
          race_probe
            ~on:
              (raced probes.witness_seed.mode
              && not !(probing ()))
            ~name:"probe-witness-seed"
            (fun () -> witness_seed_probe ~solve_one pcsp)
            after_witness_seed
        in
        let least () =
          least_definition_probe ~forced:forced_names ~base:least_base ~filename
            ~solve_one given_senv
        in
        (* [probes.least_definition.mode = Raced]: the probe raced in a forked copy
           against everything after it.  The copy answers only with the
           probe's [sat], sound on its own (see [least_definition_probe]).
           Sequentially the probe's whole time is added to every input it does
           not answer -- every unsatisfiable one, since an [unsat] of the
           defined problem is never read -- and on an input whose defined
           problem is the unsatisfiable twin of the lower-bound probe's
           relaxation, the probe solves nearly that relaxation (the same
           preprocessing and zero-unknown check) only to discard the answer
           the lower-bound probe then computes again. *)
        let after_upper () =
          race_probe
            ~on:
              (raced probes.least_definition.mode
              && not !(probing ()))
            ~name:"probe-least-definition" least after_least
        in
        let upper () =
          upper_bound_definition_probe ~forced:forced_names ~least_base
            ~filename ~solve_one ()
        in
        (* [probes.upper_bound_definition.mode = Raced]: the probe raced in a
           forked copy against everything after it; the copy answers only with
           the probe's [sat], sound on its own (see
           [upper_bound_definition_probe]) *)
        let after_inner_skolem () =
          race_probe
            ~on:
              (raced probes.upper_bound_definition.mode
              && not !(probing ()))
            ~name:"probe-upper-bound-definition" upper after_upper
        in
        (* [probes.inner_skolem]: first of the probes after the
           repeated-premises one, since it only reads and preprocesses;
           [Raced], the copy answers only with its [unsat] *)
        let inner_skolem () =
          (* [`None]: the copy refutes the inner-Skolemised re-reading,
             which the process never solves *)
          race_probe ~reads:`None
            ~on:(raced probes.inner_skolem.mode && not !(probing ()))
            ~name:"probe-inner-skolem"
            (fun () ->
              inner_skolem_probe ~filename
                ~preprocess:(fun p ->
                  (* the preprocessor of this configuration, with the finite
                     instantiation's per-size budget the probe asks for *)
                  ExtFile.unwrap config.preprocessor >>= fun cfg ->
                  let cfg =
                    match
                      ( probes.inner_skolem.finite_query_timeout_ms,
                        cfg.Preprocessing.Preprocessor.Config.finite_forall_sorts )
                    with
                    | Some ms, Preprocessing.Preprocessor.Config.Instantiate r ->
                        {
                          cfg with
                          finite_forall_sorts =
                            Preprocessing.Preprocessor.Config.Instantiate
                              { r with query_timeout_ms = ms };
                        }
                    | _ -> cfg
                  in
                  let (module P : Preprocessing.Preprocessor.PreprocessorType) =
                    Preprocessing.Preprocessor.make cfg
                  in
                  Ok
                    (snd
                    @@ P.preprocess
                         ~purpose:
                           (Preprocessing.Preprocessor.Purpose.Decide
                              Set.Poly.empty)
                         p))
                pcsp)
            after_inner_skolem
        in
        (* [probes.opaque_definitions]: ahead of every other probe, since a
           [sat] it finds is found without unfolding a definition; [Raced],
           the copy answers only with its [sat] (see
           [opaque_definitions_probe]) *)
        let reads_solution = extend || Option.is_some kind_recheck in
        let opaque_on =
          raced probes.opaque_definitions.mode
          && (not reads_solution)
          && not !(probing ())
        in
        (* [probes.opaque_definitions.also_raced]: the further selections to
           race, each in a copy of its own after [selection]'s copy.
           Contract: computed here, in the process and before any copy of
           this place is forked, from the parse of the file alone; it keeps,
           in the configured order, exactly the further selections whose
           names are non-empty and differ (as sets: the reader returns them
           sorted) from [selection]'s names and from every earlier kept
           selection's, so no two copies solve the same reading and none
           solves a reading with nothing made universal.  [[]] when the
           opaque race is off or the input is no [.smt2] file, so the
           default (no further selection) reads nothing here.  Each copy
           answers only with its [sat], sound on its own whatever the
           selection ([opaque_definitions_probe]); the copies are forked by
           [race_probe] like the first, with its nice value, memory guard
           and duplicate check. *)
        let also_raced =
          let p = probes.opaque_definitions in
          match filename with
          | Some file
            when opaque_on
                 && (not (List.is_empty p.also_raced))
                 && String.is_suffix file ~suffix:".smt2"
                 && Sys_unix.file_exists_exn file ->
              Common.PhaseTime.with_phase "opaque-definitions-selections"
              @@ fun () ->
              let names sel =
                PCSP.Parser.opaque_definitions_of_file
                  ~selection:(opaque_parser_selection sel)
                  file
              in
              let first = names p.selection in
              snd
              @@ List.fold p.also_raced ~init:([ first ], [])
                   ~f:(fun (seen, kept) sel ->
                     let s = names sel in
                     if
                       List.is_empty s
                       || List.mem seen s ~equal:(List.equal String.equal)
                     then (seen, kept)
                     else (s :: seen, kept @ [ (sel, List.length s) ]))
          | _ -> []
        in
        (* [probes.all_true]: first of all, so that its copy is forked
           before any probe that runs in the process: a sequential
           witness-seed probe spent 102 s of a 120 s run preprocessing before
           a later place in the order was reached.  [Raced], the copy answers
           only with its [sat], sound on its own as the true-precondition
           probe's is (see [true_precondition_probe]) *)
        (* [probes.goal_restated_premise]: a proof with no solver, in the
           process before any copy is forked *)
        race_probe ~on:false ~name:"probe-goal-restated-premise"
          (fun () -> goal_restated_premise_probe ~reads_solution ~filename pcsp)
        @@ fun () ->
        race_probe
          ~on:(raced probes.all_true.mode && not !(probing ()))
          ~name:"probe-all-true" all_true
        @@ fun () ->
        (* [probes.fn_assumption]: [Raced], the copy answers only with its
           [sat], sound on its own (see [fn_assumption_probe]).  A copy is
           forked only for an eligible input, so an ineligible one pays for
           the enumeration alone.  [`None] for the duplicate check: the copy
           solves the process's very problem, only under an assumption (its
           oracle), so its digest at the preprocessor's checkpoints equals
           the process's, and the check -- which drops such a copy on the
           ground that the process reaches the same answer by the same
           questions -- dropped it at the first checkpoint of its first
           assumption, before any assumption was decided; the process does
           not ask the questions the assumption makes decidable. *)
        let fn_cands = lazy (fn_assumption_candidates pcsp) in
        (* [`Skip] when no copy is forked: run in the process, the probe
           would add up to [budget_ms] to every input it does not answer.
           Three smoke rows of OptPCSat, whose improver nests this solver,
           printed their first answer and then ran into their budget with
           the probe raced (test2: 150 s against 2 s with it off) *)
        race_probe ~reads:`None ~unforked:`Skip
          ~on:
            (raced probes.fn_assumption.mode
            && (not !(probing ()))
            && not (List.is_empty (Lazy.force fn_cands)))
          ~name:"probe-fn-assumption"
          (fun () ->
            fn_assumption_probe
              ~solve_with:(fun o p -> solve_one_with ~oracle:o p)
              (Lazy.force fn_cands) pcsp)
        @@ fun () ->
        (* [probes.goal_candidate]: next, so that its copy too is forked
           before any probe that runs in the process.  [Raced], the copy
           answers only with its [sat], sound on its own (see
           [goal_candidate_probe]) *)
        race_probe
          ~on:(raced probes.goal_candidate.mode && not !(probing ()))
          ~name:"probe-goal-candidate"
          (fun () ->
            goal_candidate_probe
              ~part:
                (if probes.goal_candidate.carry && raced probes.goal_candidate.mode
                 then `Plain
                 else `Both)
              ~reads_solution ~filename ~solve_one pcsp)
        @@ fun () ->
        (* [probes.goal_candidate.carry], raced: the carried sets in a copy of
           their own, beside the plain candidates' copy rather than after it,
           since those can spend their whole budget first *)
        race_probe
          ~on:
            (raced probes.goal_candidate.mode
            && probes.goal_candidate.carry
            && not !(probing ()))
          ~name:"probe-goal-carried"
          (fun () ->
            if probes.goal_candidate.carry && raced probes.goal_candidate.mode then
              goal_candidate_probe ~part:`Carry ~reads_solution ~filename
                ~solve_one pcsp
            else None)
        @@ fun () ->
        race_probe ~on:opaque_on ~name:"probe-opaque-definitions"
          (fun () ->
            opaque_definitions_probe ~reads_solution ~filename ~solve_one ())
        @@ fun () ->
        (* [probes.repeated_premises]: [Raced], the copy answers only with
           its [sat] *)
        let repeated () =
          race_probe
            ~on:(raced probes.repeated_premises.mode && not !(probing ()))
            ~name:"probe-repeated-premises"
            (fun () -> repeated_premises_probe ~solve_one pcsp)
            inner_skolem
        in
        (* [wrap next]: the copies of [also_raced] forked in their order,
           the first outermost, then [next ()] *)
        let wrap =
          List.foldi also_raced
            ~init:(fun next -> next ())
            ~f:(fun i outer (sel, n) next ->
            outer (fun () ->
                (* the firing count of a further selection: one event and,
                   with [COAR_READ_STAGES], one line per copy forked *)
                Common.PhaseTime.event "opaque-definitions/also-raced";
                if read_stages then
                  eprintf
                    "[opaque-definitions race] further copy %d forked: %s, %d \
                     names\n%!"
                    (i + 1)
                    (Yojson.Safe.to_string
                       (PCSatConfig.opaque_selection_to_yojson sel))
                    n;
                race_probe ~on:opaque_on
                  ~name:(sprintf "probe-opaque-definitions-%d" (i + 1))
                  (fun () ->
                    opaque_definitions_probe ~selection:sel ~reads_solution
                      ~filename ~solve_one ())
                  next))
        in
        wrap repeated)
    | _ -> List.map pcsps ~f:solve_one)
    |> Or_error.combine_errors
    >>= fun res ->
    let sols, infos = List.unzip res in
    let solution =
      match (sols, !cell) with
      | [ sol ], _ -> sol
      | _, Some pcsp -> PCSP.Problem.merge_sols pcsp sols
      | _, None -> assert false
    in
    let info = State.merge_infos infos in
    (* A [sat] re-checked for the kinds its synthesizer does not guarantee
       ([kind_recheck] above), against the problem the checker would read.  Only
       a check that passes for every such unknown lets it through: a failed
       one means the solution is not one (no total relation is [false]), and
       an undecided one (a solver timeout, a well-foundedness kind without a
       ranking certificate) means nothing is known; both are reported
       [unknown], with the reasons on stderr.  The loop is not resumed: a
       broken kind names no example that would exclude the candidate soundly
       (a totality failure at [x] asks for some [y] it does not name).
       [Adm] and [Integ] have no check; a problem with one never reaches a
       candidate of this synthesizer (it refuses the problem at its first
       round), so a [sat] for one was decided by a stage that does not use it
       and is passed through.
       Guarantees: a [sat] returned here satisfies the kind obligation of
       every unknown whose kind the synthesizer neither guarantees nor
       refuses. *)
    let solution =
      match (solution, kind_recheck) with
      | PCSP.Problem.Sat sol, Some given ->
          let pcsp = Option.value law_read ~default:given in
          let r =
            Common.PhaseTime.with_phase "kind-recheck" @@ fun () ->
            WitnessChecker.check_kind_constraints ~id
              ~certs:info.kind_certificates
              ~only:(fun k ->
                (not (Synthesis.CBSynthesizer.guarantees_kind k))
                && Synthesis.CBSynthesizer.kind_checkable k)
              pcsp sol
              WitnessChecker.empty
          in
          if List.is_empty r.failed && List.is_empty r.unchecked then solution
          else (
            prerr_endline
              ("sat withheld: the solution breaks or cannot be shown to meet \
                a kind its synthesizer does not guarantee: "
              ^ WitnessChecker.str_of_report "kind" r);
            PCSP.Problem.Unknown)
      | _ -> solution
    in
    (* an [unsat] of a run whose defining context may have several solutions
       refutes only "every solution works" ([unsat_withheld] says why) *)
    let solution =
      match (solution, Atomic.get unsat_withheld) with
      | PCSP.Problem.Unsat _, Some reason when print_sol ->
          Common.PhaseTime.event "unsat-withheld/defining-context-not-total";
          prerr_endline ("unsat withheld: " ^ reason);
          PCSP.Problem.Unknown
      | _ -> solution
    in
    (* The tidied solution is computed only when something reads it: the
       printer when it shows solutions, or the checker.  Otherwise the answer
       printed is the verdict alone, and the tidying -- a quantifier
       elimination per definition, each with a budget of a second, over
       definitions that closing the eliminated predicates' records may have
       made large -- cost minutes on inputs whose every predicate was
       eliminated by resolution, before a verdict decided long before was
       printed.  The value returned is then the solution as assembled, which
       the callers that print read only for its verdict.  When only the
       checker reads it, the verdict is printed first, so that a tidying or a
       check that runs long does not withhold an answer already decided. *)
    let tidy_for_check =
      print_sol && config.witness.sat && config.check_solution
      && not SolPrinter.prints_solution
    in
    let solution =
      if print_sol && config.witness.sat && SolPrinter.prints_solution then
        Common.PhaseTime.with_phase "tidy" (fun () ->
            tidy_solution_for_printing solution)
      else solution
    in
    if print_sol then (
      (* a raced copy that took the run over without a final answer asks for
         the right to print here (with [races.two_claims]) *)
      Common.ForkGuard.before_verdict ();
      SolPrinter.print ?sygus_signature (solution, info));
    let solution =
      if tidy_for_check then
        Common.PhaseTime.with_phase "tidy" (fun () ->
            tidy_solution_for_printing solution)
      else solution
    in
    if print_sol then
      Debug.print @@ lazy (Z3Smt.Z3interface.fresh_retry_report ());
    if print_sol then
      SeqAxDebug.print @@ lazy (Z3Smt.Z3interface.seq_axiom_fallback_report ());
    if print_sol then
      SeqAxDebug.print @@ lazy (Z3Smt.Z3interface.clean_pool_report ());
    (* the simplifier's process-wide switches as this run saw them, so that a
       run configured to turn them on can be shown to have done so *)
    if print_sol then
      SeqAxDebug.print
      @@ lazy
           (sprintf "(simplify-switches (normal-forms %b) (skip-simplified %b))"
              (Atomic.get Ast.Evaluator.simplify_normal_forms)
              (Atomic.get Ast.Evaluator.simplify_skip_simplified));
    (* [check_solution] re-verifies the answer (WitnessChecker); the report
       goes to stdout with the answer, to stderr otherwise *)
    (if config.check_solution then
       match
         (* A CHECKER THAT CANNOT CHECK HAS TO SAY SO, NOT RAISE.  This runs
            after the answer has been printed, so anything escaping here ends
            the process with a backtrace and a non-zero status on a run that
            has already succeeded -- the answer is on stdout and the shell is
            told the tool failed.  The checker's own rule is to prefer
            "unchecked, and here is why" over a verdict it cannot justify, and
            an internal failure is the strongest case for it: a wrong
            accusation costs more than a missing one, and a crash costs more
            than either.  The timeout guard is kept, because the alarm raises
            into whichever frame is running and turning that into a report
            would lose the timeout. *)
         try
           (* With the dependents' law reading, against the re-read problem, the one
              solved, and not the problem as first read.  The two differ only
              in premises: the re-read one has a law [L] also before each
              clause [C] that applies an unknown depending on the law's
              function.  The problem the laws state reads every such clause
              as "for every lawful interpretation of the function", that is
              [(forall L) => C].  So:
              - sat: a solution of the re-read problem makes [L => C] valid,
                which implies [(forall L) => C], so it solves the stated
                problem; checked against the first reading, which demands
                the bare [C] also for unlawful interpretations, a correct
                answer would be reported failed.
              - unsat: the witness is a derivation from the re-read problem's
                clauses and is checked against them; a refutation of the first
                reading would not be one of the problem solved.  Certified, it
                refutes the re-read problem; that is a refutation of the
                stated problem when every law is closed (then [L => C] is
                [(forall L) => C] exactly) and a lawful interpretation exists,
                and otherwise of a problem stronger than the stated one, an
                open law assuming only its instance at the clause's
                variables.
              The stated problem itself is not a pfwCSP the checker could be
              handed when a law is open, so the re-read problem is the
              nearest reference it can check; for closed laws it is the
              stated problem.
              And against the problem with every answer position of an
              admissible or integrable unknown relativised to the
              non-negative reals, which is the problem's meaning and what the
              preprocessor solves by default: a solution need not hold at a
              negative answer value, and a refutation resting on one is not a
              refutation *)
           Common.PhaseTime.with_phase "check-solution" @@ fun () ->
           (* [runaway_fork_margin_ms_check_solution]: the checker's
              sequence-reading questions in killed copies, whatever solving
              used; [None] keeps the solving scope's margin *)
           (fun f ->
             match config.runaway_fork_margin_ms_check_solution with
             | None -> f ()
             | Some m -> Z3Smt.Z3interface.with_runaway_fork_margin (Some m) f)
           @@ fun () ->
           WitnessChecker.check ~seq_as_array:config.seq_as_array_check_solution
             ~retry:config.retry_undecided_check_solution
             ~singleton_fn:config.singleton_fn_check_solution
             ~clause_timeout:(Some config.clause_timeout_ms_check_solution)
             ~budget_s:config.budget_s_check_solution
             ?matched:checker_matched_forms
             ?ladder:(Result.ok (ExtFile.unwrap config.coordinator))
             ~id
             (PCSP.Problem.relativise_prop_positions
                (match checked_law_read with
                | Some read -> read
                | None -> Option.value_exn !cell))
             (solution, info)
         with exn_ when not (Common.Timer.is_async exn_) ->
           Some
             (sprintf "(check (unchecked 1) (reason \"%s\"))"
             @@ String.concat ~sep:" " @@ String.split_lines
             @@ String.substr_replace_all ~pattern:"\"" ~with_:"'"
             @@ Exn.to_string exn_)
       with
       | None -> ()
       | Some report ->
           if print_sol then (
             Out_channel.print_endline report;
             Out_channel.flush stdout)
           else Out_channel.prerr_endline report);
    Or_error.return (solution, info)

  let preprocess ?(bpvs = Set.Poly.empty) pcsp =
    with_reader_policy config (fun () ->
    with_external_policy (fun () ->
    with_seq_axiom_fork_runner config (fun () ->
    with_left_to_right_creation config (fun () ->
    with_drop_universe_fun_values config (fun () ->
    with_fp_policy config (fun () ->
    with_int_to_bv_policy config (fun () ->
    with_words_policy config (fun () ->
    with_flat_connective_policy config (fun () ->
    with_z3_context_policy config (fun () ->
    Ast.ClauseOld.with_seq_read_range_guard
      config.simplifier.seq_read_range_guard (fun () ->
    Ast.RangePin.with_ground_expansion_width config.ground_range_expansion
      (fun () ->
    Ast.Evaluator.with_simplifier_policy simplifier_policy (fun () ->
    Ast.HypSpace.with_normalize_memo config.simplifier.hspace_normalize_memo
      (fun () ->
    Ast.Qelim.with_max_subst_growth config.z3.qelim_max_subst_growth (fun () ->
    with_seq_axiom_policy config (fun () ->
    Z3Smt.Z3interface.with_definition_query_policy definition_query_policy
      (fun () ->
        Ast.ArithShape.with_policy arith_shape_policy (fun () ->
          Z3Smt.Z3interface.with_known_function_residual_policy
            known_function_residual_policy (fun () ->
              Z3Smt.Z3interface.with_runaway_fork_margin runaway_fork_margin
                (fun () ->
                  PCSatCommon.RecFunReconstruct.with_policy
                    reconstruction_policy (fun () ->
                      let open Or_error in
                      preprocessor
                      >>=
                      fun (module Preprocessor : Preprocessor.PreprocessorType) ->
                      (* a satisfiability-deciding preprocessing, as it always
                         was: the refuting stages run, and [bpvs] is the set of
                         unknowns kept *)
                      Or_error.return
                        (snd
                        @@ Preprocessor.preprocess
                             ~purpose:
                               (Preprocessing.Preprocessor.Purpose.Decide bpvs)
                             pcsp))))))))))))))))))))))

  let reset () = Context.reset context
  let push () = Context.push context
  let pop () = ignore @@ Context.pop context
end

let make (config : Config.t) =
  (module Make (struct
    let config = config
  end) : SolverType)
