(* Is the default preprocessing repeatable within one process?
 *
 * Reads each input once and preprocesses it [PREPROC_REPEAT_RUNS] times
 * (default 3) with the preprocessor configuration the default solver uses,
 * in one process, and compares the printed problems at three strengths:
 * the raw print, the print with every fresh name renamed by first
 * occurrence, and the multiset of clauses each renamed by its own first
 * occurrences (so a reordering of the clause set, or a renumbering that
 * crosses clauses, does not count).  A difference that survives the third
 * comparison is a difference in clauses, not in names or order.
 *
 * Two causes were found this way on Rust-derived inputs.  (1) The value of
 * the fresh-name counter: a run during which the counter crosses a power of
 * ten (999 to 1000) spells some names with one more digit, names are ordered
 * by their spelling, and the order decided which of two equated integer
 * variables a rewrite kept -- [P(x, i - 1) => P(x', i)] in one run,
 * [P(x, j) => P(x', j + 1)] in the other, an equivalent clause; runs started
 * at one counter value print alike.  (2) Z3's history: one quantified
 * validity question of the predicate eliminator took 85,658 resource units on
 * the process's first preprocessing, 668,679 on the second (both the same in
 * every process) and 181,900 to 2,448,825 on the third, and when it ran past
 * its 5 s budget the eliminator kept a clause it otherwise drops.  Asking the
 * quantified questions in contexts of their own ([PREPROC_REPEAT_FRESH=1])
 * made the count the same in every run and the printed problems equal.
 *
 * With [PREPROC_REPEAT_FRESH=1] the eliminator asks its quantified validity
 * queries in Z3 contexts of their own ([pvar_elim_valid_fresh_quantified]).
 * With [COAR_Z3_RLIMIT_LOG=FILE] a [RUN k] line marks each run's start in the
 * solver interface's resource-counter log.
 *
 * With [PREPROC_REPEAT_MERGE_PRUNE=1] the condensation of resolvents uses
 * its merge-pattern prune ([condense_pure_merge_pattern_prune]).
 *
 * With [PREPROC_REPEAT_FULL_MAJOR=1] a [Gc.full_major] runs before each
 * preprocessing, so that every Z3 object the earlier runs dropped has been
 * finalized (its reference released) when the run starts, rather than at a
 * point the collector's schedule decides.
 *
 * With [PREPROC_REPEAT_CONFIG=FILE] the preprocessor configuration is read
 * from FILE instead of the default solver's.
 *
 * Each run also prints [KEEPSEQ <file> run <k> acts <n>]: the number of
 * argument reductions in which keeping the sequence arguments
 * ([argument_reduction.reduce.keep_sequences], set in the configuration) changed what
 * was erased; always 0 with the switch off.
 *
 * With [COAR_PREPROC_DIGEST=FILE] each stage boundary of each run (and its
 * end, as [final]) appends the stage's name, the fresh-name counter and the
 * digest of the problem's print to FILE, so the first stage at which two runs
 * started at one counter value differ can be read off.
 *
 * With [PREPROC_REPEAT_DUMP=DIR] each run's raw print is written to
 * [DIR/run<k>.txt].  With [PREPROC_REPEAT_COUNTER=N1,N2,...] the fresh-name
 * counter is set to [Ni] before run [i] (the list is cycled), which tells a
 * difference caused by the counter's value (fresh names ordered by their
 * spelling) from one caused by state an earlier run left behind: runs started
 * at one value print alike unless such state matters.  The values must lie
 * above every name the input and the reading drew.
 *
 * With [PREPROC_REPEAT_PHASES=1] the phase account is on, and its report is
 * printed to stderr at exit (or on SIGTERM), so a run reads where each
 * stage spent its time.
 *
 * Run from the repository root:
 *   ./_build/default/test/preproc_repeat.exe FILE.smt2 ... *)

open Core
open Common.Ext
open Ast

let config () =
  match
    Preprocessing.Preprocessor.Config.load_ext_file
      (Common.Util.ExtFile.Filename
         (Option.value (Sys.getenv "PREPROC_REPEAT_CONFIG")
            ~default:"./config/pcsat/preprocessor/enable.json"))
  with
  | Ok (Common.Util.ExtFile.Instance c) ->
      (* [PREPROC_REPEAT_FRESH=1]: the eliminator's quantified validity
         queries in contexts of their own *)
      {
        c with
        elimination =
          {
            c.elimination with
            questions =
              {
                c.elimination.questions with
                fresh_quantified =
                  c.elimination.questions.fresh_quantified
                  || Option.is_some (Sys.getenv "PREPROC_REPEAT_FRESH");
              };
          };
        (* [PREPROC_REPEAT_MERGE_PRUNE=1]: the condensation's merge-pattern
           prune *)
        condensation =
          {
            c.condensation with
            pure =
              {
                c.condensation.pure with
                merge_pattern =
                  {
                    c.condensation.pure.merge_pattern with
                    prune =
                      c.condensation.pure.merge_pattern.prune
                      || Option.is_some
                           (Sys.getenv "PREPROC_REPEAT_MERGE_PRUNE");
                  };
              };
          };
      }
  | Ok _ -> failwith "config not loaded"
  | Error e -> failwith (Error.to_string_hum e)

(* every name made of letters followed by digits renamed by first
   occurrence *)
let normalise_names s =
  let re = Str.regexp "[A-Za-z_#%][A-Za-z_#%]*[0-9]+" in
  let seen = Hashtbl.create (module String) in
  Str.global_substitute re
    (fun s ->
      let w = Str.matched_string s in
      sprintf "v%d"
        (Hashtbl.find_or_add seen w ~default:(fun () -> Hashtbl.length seen)))
    s

(* the clauses of a preprocessed problem, each printed and renamed on its
   own, sorted *)
let clause_multiset pcsp =
  let exi_senv = PCSP.Problem.senv_of pcsp in
  match
    PCSP.Problem.clauses_of_opt ~full_clauses:false (PCSP.Problem.to_cnf pcsp)
  with
  | None -> [ "<no clauses>" ]
  | Some cls ->
      Set.to_list cls
      |> List.map ~f:(fun c ->
             normalise_names
               (LogicOld.Formula.str_of
                  (Clause.to_old_formula exi_senv c)))
      |> List.sort ~compare:String.compare

let runs =
  match Sys.getenv "PREPROC_REPEAT_RUNS" with
  | Some s -> Int.of_string s
  | None -> 3

let () =
  if Option.is_some (Sys.getenv "PREPROC_REPEAT_PHASES") then
    Common.PhaseTime.enable ();
  let files = List.tl_exn (Array.to_list (Sys.get_argv ())) in
  List.iter files ~f:(fun file ->
      (* Read as the solver's entry point reads an .smt2 problem: with
         [skolem_pred:false] a head existential becomes a function unknown
         applied as a term instead of a predicate, so the preprocessing run
         here would be that of a different problem from the solver's. *)
      let pcsp =
        PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true
          ~skolem_pred:true file
      in
      (* [PREPROC_REPEAT_GC_EVERY=n]: the forced collection before a new
         solver context made before every n-th one only, as the solver's
         configuration sets it (8 by default there; 1, every context, here
         otherwise) *)
      (match Sys.getenv "PREPROC_REPEAT_GC_EVERY" with
      | Some n ->
          Z3Smt.Z3interface.set_new_context_full_major_every (Int.of_string n)
      | None -> ());
      (* [PREPROC_REPEAT_SEED=1]: the problem the witness-seed probe solves,
         its guarded witnesses defined as the last index, preprocessed
         instead of the input as read *)
      let pcsp =
        if Option.is_some (Sys.getenv "PREPROC_REPEAT_SEED") then (
          let defs =
            PCSatCommon.WitnessSeed.seeds ~filter_disjuncts:true pcsp
          in
          eprintf "seeded %d witness(es): %s\n%!" (List.length defs)
            (String.concat ~sep:", "
               (List.map defs ~f:(fun (w, _) -> Ident.name_of_tvar w)));
          let seeded = PCSP.Problem.subst (Map.Poly.of_alist_exn defs) pcsp in
          (* the constraints the seeding changed: [PCSP.Problem.subst] keeps
             a constraint it does not touch as the same value *)
          let before = PCSP.Problem.formulas_of pcsp in
          let after = PCSP.Problem.formulas_of seeded in
          let kept =
            Set.count after ~f:(fun (_, phi) ->
                Set.exists before ~f:(fun (_, phi') -> phys_equal phi phi'))
          in
          eprintf "seeding: %d constraints before, %d after, %d kept as they were\n%!"
            (Set.length before) (Set.length after) kept;
          seeded)
        else pcsp
      in
      let starts =
        match Sys.getenv "PREPROC_REPEAT_COUNTER" with
        | Some s -> List.map (String.split s ~on:',') ~f:Int.of_string
        | None -> []
      in
      (* in order: [List.init] builds its list from the last index down *)
      let outs =
        List.rev
        @@ List.fold (List.range 0 runs) ~init:[] ~f:(fun acc k ->
            (match starts with
            | [] -> ()
            | _ ->
                Atomic.set Ident.tvar_count
                  (List.nth_exn starts (k % List.length starts)));
            let c0 = Atomic.get Ident.tvar_count in
            (* a run boundary in the eliminator's question index, when one is
               kept *)
            (match Sys.getenv "COAR_ELIM_VALID_DUMP" with
            | Some dir ->
                Out_channel.with_file (dir ^ "/index.tsv") ~append:true
                  ~f:(fun oc -> fprintf oc "RUN\t%d\n" k)
            | None -> ());
            if Option.is_some (Sys.getenv "PREPROC_REPEAT_FULL_MAJOR") then
              Gc.full_major ();
            let (module P) = Preprocessing.Preprocessor.make (config ()) in
            Z3Smt.Z3interface.rlimit_log_line (sprintf "RUN\t%d" k);
            (match Sys.getenv "COAR_PREPROC_DIGEST" with
            | Some f ->
                Out_channel.with_file f ~append:true ~f:(fun oc ->
                    fprintf oc "RUN\t%d\n" k)
            | None -> ());
            let t0 = Core_unix.gettimeofday () in
            Atomic.set Preprocessing.DimReducer.count_kept_sequence_acts true;
            let acts0 =
              Atomic.get Preprocessing.DimReducer.kept_sequence_acts
            in
            let _, pcsp' =
              (* [PREPROC_REPEAT_LABEL=L] with [COAR_Z3_RLIMIT_LOG]: every
                 check of the run is logged under the label [L] *)
              Z3Smt.Z3interface.with_rlimit
                ?label:(Sys.getenv "PREPROC_REPEAT_LABEL")
                None
                (fun () -> P.preprocess ~normalize_params:true pcsp)
            in
            Preprocessing.Preprocessor.stage_digest "final" pcsp';
            printf "KEEPSEQ\t%s\trun %d\tacts %d\n%!" file k
              (Atomic.get Preprocessing.DimReducer.kept_sequence_acts - acts0);
            let raw = PCSP.Problem.str_of pcsp' in
            (match Sys.getenv "PREPROC_REPEAT_DUMP" with
            | Some dir ->
                Out_channel.write_all
                  (sprintf "%s/run%d.txt" dir k)
                  ~data:raw;
                Out_channel.write_all
                  (sprintf "%s/run%d.clauses.txt" dir k)
                  ~data:(String.concat ~sep:"\n" (clause_multiset pcsp'))
            | None -> ());
            (* [PREPROC_REPEAT_CLAUSE_SMT2=DIR]: each clause of the
               preprocessed problem as the satisfiability question whose
               [unsat] proves it valid (its negation, with the defined
               functions it reaches), in [DIR/run<k>_c<i>.smt2], asking
               nothing *)
            (match Sys.getenv "PREPROC_REPEAT_CLAUSE_SMT2" with
            | Some dir -> (
                let exi_senv = PCSP.Problem.senv_of pcsp' in
                match
                  PCSP.Problem.clauses_of_opt ~full_clauses:false
                    (PCSP.Problem.to_cnf pcsp')
                with
                | None -> ()
                | Some cls ->
                    List.iteri (Set.to_list cls) ~f:(fun i c ->
                        let phi = Clause.to_old_formula exi_senv c in
                        let data =
                          try
                            Z3Smt.Z3interface.elimination_query_text ~id:None
                              (LogicOld.get_fenv ())
                              [ LogicOld.Formula.negate phi ]
                            ^ "(check-sat)\n"
                          with exn when not (Common.Timer.is_async exn) ->
                            "; not printed: " ^ Exn.to_string exn ^ "\n"
                        in
                        Out_channel.write_all
                          (sprintf "%s/run%d_c%d.smt2" dir k i)
                          ~data))
            | None -> ());
            let t = Core_unix.gettimeofday () -. t0 in
            (raw, normalise_names raw, clause_multiset pcsp', t, c0) :: acc)
      in
      let r0, n0, c0, _, _ = List.hd_exn outs in
      List.iteri outs ~f:(fun k (r, n, c, t, start) ->
          printf
            "%s run %d: counter %d, %.1f s, %d clauses, raw %s, names %s, \
             clauses %s\n%!"
            file k start t (List.length c)
            (if String.equal r r0 then "same" else "DIFF")
            (if String.equal n n0 then "same" else "DIFF")
            (if List.equal String.equal c c0 then "same" else "DIFF")))
