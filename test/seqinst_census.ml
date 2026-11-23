(* Where does the size of the zero-unknown verdict's sequence-instantiated
 * questions come from?  A census, not a check: the input is read and
 * preprocessed as the constraint solver does before its coordinator sees it
 * (the preprocessor configuration given, [config/pcsat/preprocessor/enable.json]
 * by default), its clauses are turned into the formulas the zero-unknown
 * verdict asks about (sequence reads split, one-point rule and
 * single-constructor split applied, as with the coordinator's defaults), and
 * every form [SeqInstantiation.prove_valid] would ask of each piece is built
 * and measured.  Nothing is asked of a solver by the instantiation; the
 * preprocessor may ask its own questions, as it does before printing.
 *
 * Printed per piece and per form: the size (length of the printed formula) at
 * each step of [SeqInstantiation.instantiate_deep] (sequence round 1, round 2,
 * normal form, integer instantiation, split of reads over concatenations, final
 * simplification), the number of top-level disjuncts and how many are
 * distinct; and per instantiated quantifier the candidates each variable was
 * offered, the instances built, and how many are distinct after
 * simplification.
 *
 * Switches, each read from the environment and independent of the others:
 * CENSUS_NO_READ_DEDUP=1 has the integer step scan every read of its source
 * ([instantiate_int_dedup_reads] off; the forms must not change),
 * CENSUS_SKOLEM=1 turns [SeqInstantiation.skolemize_positive_universals_before_instantiation]
 * on, CENSUS_CANCEL=1 [cancel_forced_sequence_binders_before_instantiation],
 * CENSUS_OFFSET=1 [offset_int_candidates], CENSUS_ARRAY_INDEX=1
 * [array_read_int_candidates], CENSUS_ELEMENT_BINDERS=1
 * [instantiate_element_binders], CENSUS_SHIFT_MAPS=1
 * [index_map_shift_candidates], CENSUS_JOIN_MAPS=1
 * [index_map_join_candidates], CENSUS_LITERAL_RANGE=1
 * [literal_range_int_candidates], CENSUS_NESTED_FOCUS=1
 * [nested_focus_forms], CENSUS_CONS_ELEMENTS=1
 * [element_candidates_through_constructors], CENSUS_BOOL_BINDERS=1
 * [bool_binder_candidates], CENSUS_PREFIX_CONCAT=1
 * [split_seq_prefix_over_concat], CENSUS_CHAIN=1
 * [chain_concat_candidates], CENSUS_PREPEND=1 [prepend_unit_candidates],
 * CENSUS_POINTWISE=1 [pointwise_concat_candidates] (which also changes how a
 * clause is split into pieces), CENSUS_ARRAY_READS=1
 * [Evaluator.onepoint_array_reads] (in the one-point rewrite applied before
 * the pieces are taken), and CENSUS_WITNESS=1 adds a fourth form, the
 * piece's [witness_form], asked last, and CENSUS_DROP_HYPS=1 a fifth,
 * [drop_array_hypotheses_form], after it (printed only when it drops a
 * disjunct), CENSUS_CHAIN_FOCUS=1 the chain-focused forms
 * [chain_focus_forms_of] (f6.<n>) and CENSUS_ASSOC_MATCH=1 the
 * associativity-matched forms [assoc_match_forms_of] (f7.<n>), each after the
 * others, two per chosen match (integers left bound, then instantiated).
 * CENSUS_PUSH=1 fills the chain-focused existential's other sequence binders
 * by [SeqInstantiation.push_witnesses] and adds the pushed forms asked first
 * under that switch (f15.<n>).
 * CENSUS_CASE_SIZES=1 (with CENSUS_ACT) also prints, for that form and each
 * case question [SeqInstantiation.case_form] would ask, [CASE_SIZE <clause.piece>
 * <whole|c<k>.<lt|eq|gt>> ast=<n> ite=<n> concat_reads=<n>].
 * CENSUS_ACT=1 sets the switches from the shipped coordinator configuration
 * with [chain_focus_push_witnesses] and [case_split_index_forms] on, prints per
 * piece whether each could change what is asked (ACT_PUSH, ACT_CASES /
 * ACT_NOCASES) and exits (run from the repository root); CENSUS_ACT_ENV=1 keeps
 * the CENSUS_* switches instead and turns only those two on.
 * CENSUS_SHARE=1 also builds, first for each clause of more than one piece,
 * the pieces of the whole clause instantiated once ([shared_pieces], what
 * [share_premise_instances] asks first), printed as [SHARED <clause>: <n>
 * pieces, built in t=<cpu>] and one FORM line per piece (form [sh]); with
 * CENSUS_SHARE_ONLY=1 as well the per-piece forms are not built.
 * CENSUS_COST=1 prints, per clause of more than one piece, [COST <clause>
 * off|on: <n> forms, cpu=<s>, size min/max/total]: the CPU of building the
 * forms [prove_valid] asks when each first one is valid, per piece and
 * shared, timed without the census's own printing (with CENSUS_SMT2, the
 * shared ones are dumped too, only those numbered in the comma-separated
 * CENSUS_SMT2_PIECES when it is set); no other form is built then.
 * CENSUS_FOCUS_ONLY=1 builds none of the deep and plain forms (f1-f3), only the
 * focused ones.  CENSUS_CLAUSE=<n> restricts the census to clause <n>.  CENSUS_MAX_NODES=<n> gives
 * the plain and deep instantiations a node budget ([SeqInstantiation.piece_max_nodes]),
 * and each deep form prints the CPU time after each step.
 * CENSUS_PROJ_DEF=1 first replaces a clause's defined sequence-valued
 * projections of a variable by their definitions
 * ([Evaluator.subst_seq_projection_definitions]).
 * CENSUS_LEMMA=1 gives each prepared piece to
 * [PCSatCommon.LemmaApplication.prove] (small questions of CENSUS_LEMMA_MS ms,
 * default 2000, asked of Z3) and prints its trace and [LEMMA <tag> proved|not-proved];
 * CENSUS_LEMMA_EXT=1 turns [LemmaApplication.extended] on, CENSUS_LEMMA_SHOW=1
 * traces every question (facts, size, outcome) and every disjunct left
 * undecided, CENSUS_LEMMA_DUMP=<dir> writes every question as SMT-LIB with its
 * outcome, CENSUS_LEMMA_SPLIT=1 splits the piece by [LemmaApplication.goal_pieces]
 * first and CENSUS_LEMMA_SUB=<k> then asks only the k-th sub-piece.
 * CENSUS_RAW=1 also writes each prepared piece as asked (f0) and its ground
 * core ([SeqInstantiation.ground_core_form], f8: every top-level disjunct that
 * binds an array or a sequence dropped).  CENSUS_MATCHED=1 writes its
 * matched-instance forms ([SeqInstantiation.matched_instance_form]: f9, f10
 * with scalar binders kept, and f11 with the clause's earlier pieces as
 * hypotheses, [SeqInstantiation.earlier_pieces_form], its per-pass budget
 * CENSUS_HYP_BUDGET=<n> and its hypotheses aligned with CENSUS_ALIGNED=1; CENSUS_ELEMENT=1 offers the element-equation candidates, CENSUS_CHAIN_JOIN=1 the chain joins (and builds the chain-join forms, f13.n), CENSUS_LAST_INDEX=1 the last indices and CENSUS_ASSOC_OPEN=1 the matching modulo associativity with open scalar binders; CENSUS_JOIN_FOCUSED=1 makes the chain-join forms take two instances per existential ranked toward the goal's skolem constants, and CENSUS_COLLECTIONS_ONLY=1 adds the form instantiating only the blocks that bind a collection (f14); CENSUS_MATCHED_MAX_SIZE=<n> sets [SeqInstantiation.max_matched_form_size], a form past it printed as one line [SKIPPED <piece> <form> estimate=<n> t=<cpu>] instead of its FORM line, and each built one is preceded by its [estimate <n>]).  CENSUS_EXTRA_ONLY=1 builds none of the other forms.
 * CENSUS_SURJ=1 turns the surjective-pairing split of the one-point rewrite
 * on, CENSUS_SURJ_NESTED=1 its nested variant and CENSUS_LIFT_BLOCKS=1 the
 * merge of spine blocks there (the coordinator's defaults are the first on,
 * the other two off).
 * With CENSUS_LIST=1 no form is built: each
 * piece (as prepared) is printed whole after a line [PIECE <tag> size=<n>].  Each form also ends with one line
 *   FORM <clause.piece> <form> final=<size> asked=<size> [grep=yes|no]
 * where [grep] is printed when CENSUS_GREP=<regex> is set (OCaml [Str]
 * syntax) and says whether the form as asked contains a match; the run ends
 * with one line per clause, [CLAUSEMAX <clause> <largest asked size>].
 *
 * CENSUS_NF=1 turns [Evaluator.simplify_normal_forms] on once the input is
 * read; CENSUS_NF_MATRIX=1 builds each form under both settings of it and of
 * [simplify_skip_simplified] (see there), and CENSUS_PIECE_FROM=<i> skips the
 * pieces before <i>, to resume a run cut short (with CENSUS_IDEM the probe's
 * counts are printed after every piece as [IDEM_PROBE_SO_FAR]).
 * CENSUS_UNKNOWN_FREE=1 keeps only the clauses that mention no unknown (the
 * problem the solver asks the zero-unknown verdict about when unknowns remain).
 * In the CENSUS_GFA mode, CENSUS_PIECE=<i> and CENSUS_FORM=<k> force only that
 * piece and that form; CENSUS_BOUND_FIRST=1 turns
 * [SeqInstantiation.matched_bound_before_ranking] on; CENSUS_BOUND_CHECK=1
 * builds every form twice in one process, with that switch off and on (the
 * order alternating, every fresh-name counter restored before each), and
 * prints whether the outcomes are the same and the CPU of each.  The clause
 * numbering depends on what preprocessing gives, which can change with the
 * machine's load (on one input 15 clauses in some runs and 16 in others), so
 * a clause, piece or form number names a form only together with the
 * [clauses:] line of the same run.
 * Build and run from the repository root with
 *   dune build test/seqinst_census.exe && \
 *   ./_build/default/test/seqinst_census.exe FILE.smt2 [PREPROCESSOR.json] [PIECE_FILTER] *)

open Core
open Ast
open Ast.LogicOld
module Inst = PCSatCommon.SeqInstantiation

let str = Formula.str_of
let size phi = String.length (str phi)

let rec disjuncts = function
  | Formula.BinaryOp (Formula.Or, p, q, _) -> disjuncts p @ disjuncts q
  | phi -> [ phi ]

let distinct_count fs =
  Set.length (Set.Poly.of_list (List.map fs ~f:str))

let count_sub ~sub s =
  let n = String.length sub in
  let rec go i acc =
    match String.substr_index ~pos:i s ~pattern:sub with
    | Some j -> go (j + n) (acc + 1)
    | None -> acc
  in
  if n = 0 then 0 else go 0 0

let events = ref []

let () =
  Inst.census :=
    Some
      (fun step choices instances ->
        events := (step, choices, instances) :: !events)

let report_events tag =
  let evs = List.rev !events in
  events := [];
  let n = List.length evs in
  let tot = List.sum (module Int) evs ~f:(fun (_, _, is) -> List.length is) in
  let dist =
    List.sum (module Int) evs ~f:(fun (_, _, is) ->
        distinct_count (List.map is ~f:Evaluator.simplify))
  in
  printf "    %s: %d quantifiers instantiated, %d instances, %d distinct after simplify\n"
    tag n tot dist;
  List.iteri evs ~f:(fun i (step, choices, is) ->
      if i < 40 then
        printf "      [%s] %s -> %d inst (%d distinct), body sizes %s\n" step
          (String.concat ~sep:" "
             (List.map choices ~f:(fun (x, k) ->
                  sprintf "%s:%d" (Ident.name_of_tvar x) k)))
          (List.length is)
          (distinct_count (List.map is ~f:Evaluator.simplify))
          (match is with
          | [] -> "-"
          | i :: _ -> string_of_int (size i)))

let grep_re = Option.map (Sys.getenv "CENSUS_GREP") ~f:Str.regexp

let clause_max = Hashtbl.create (module Int)
let t_last = ref (Stdlib.Sys.time ())

(* with CENSUS_SMT2=DIR set, the negation of each form as asked is written to
   DIR/<clause.piece>.<form>.smt2 (built with the solver's printer, which does
   not solve), so that a form can be given to a solver process on its own *)
let smt2_of_neg phi =
  let ctx = Z3.mk_context [] in
  let neg = Formula.nnf_of (Formula.negate phi) in
  let dtenv = Z3Smt.Z3interface.z3_dtenv_of_formula ctx neg in
  let fenv =
    Z3Smt.Z3interface.z3_fenv_of ~id:None ctx [] [] (LogicOld.get_fenv ()) dtenv
  in
  let e =
    Z3Smt.Z3interface.of_formula_with_z3fenv ~id:None ctx [] [] fenv dtenv neg
  in
  let s = Z3.Solver.mk_simple_solver ctx in
  Z3.Solver.add s [ e ];
  Z3.Solver.to_string s ^ "(check-sat)\n"

let lemma_dump_count = ref 0

let form_line ~clause ~tag ~form ~final asked =
  (match Sys.getenv "CENSUS_SMT2" with
  | None -> ()
  | Some dir ->
      Out_channel.write_all (sprintf "%s/%s.%s.smt2" dir tag form)
        ~data:(smt2_of_neg asked));
  let sa = str asked in
  Hashtbl.update clause_max clause ~f:(function
    | None -> String.length sa
    | Some m -> max m (String.length sa));
  printf "FORM %s %s final=%d asked=%d t=%.2f%s\n" tag form final (String.length sa)
    (Stdlib.Sys.time () -. !t_last)
    (match grep_re with
    | None -> ""
    | Some re -> (
        try
          ignore (Str.search_forward re sa 0);
          " grep=yes"
        with Stdlib.Not_found -> " grep=no"));
  t_last := Stdlib.Sys.time ();
  (* flushed, so that a run stopped by a timeout keeps every form measured *)
  Out_channel.flush stdout

let form_stats tag phi =
  let ds = disjuncts phi in
  let s = str phi in
  printf "    %s: size %d, %d disjuncts (%d distinct), 'seq.++ x0 x1' x%d\n" tag
    (String.length s) (List.length ds) (distinct_count ds)
    (count_sub ~sub:"seq.++ x0 x1" s)

(* with CENSUS_DUMP=DIR set, each stage's formula is written to
   DIR/<piece>.<form>.<stage>.txt, one top-level disjunct per line *)
let cur = ref ""

let dump stage phi =
  match Sys.getenv "CENSUS_DUMP" with
  | None -> ()
  | Some dir ->
      Out_channel.write_lines
        (sprintf "%s/%s.%s.txt" dir !cur stage)
        (List.map (disjuncts phi) ~f:str)

(* CENSUS_MAX_NODES=<n>: the node budget [SeqInstantiation.piece_max_nodes]
   gives the plain and deep instantiations *)
let census_max_nodes =
  Option.map (Sys.getenv "CENSUS_MAX_NODES") ~f:Int.of_string

let deep ~clause ~tag ~form ?extra piece =
  let max_nodes = census_max_nodes in
  dump "0piece" piece;
  let t0 = Stdlib.Sys.time () in
  let r1 = Inst.instantiate ?extra ?max_nodes ~rounds:1 piece in
  report_events "seq round 1";
  printf "      size after seq round 1: %d\n" (size r1);
  printf "      cpu after seq round 1: %.2f\n%!" (Stdlib.Sys.time () -. t0);
  let r2 = Inst.instantiate ?extra ?max_nodes piece in
  report_events "seq rounds 1+2 (the form's own call)";
  printf "      size after seq round 2: %d\n" (size r2);
  printf "      cpu after seq round 2: %.2f\n%!" (Stdlib.Sys.time () -. t0);
  dump "1seq" r2;
  let n = Evaluator.simplify @@ Formula.nnf_of @@ Inst.right_nest_concats r2 in
  printf "      size after nnf+simplify: %d\n" (size n);
  dump "2nnf" n;
  printf "      cpu after nnf+simplify: %.2f\n%!" (Stdlib.Sys.time () -. t0);
  let i = Inst.instantiate_int ?max_nodes n in
  report_events "int";
  printf "      size after instantiate_int: %d\n" (size i);
  printf "      cpu after instantiate_int: %.2f\n%!" (Stdlib.Sys.time () -. t0);
  dump "3int" i;
  (* the prefix split [instantiate_deep] applies before the read split *)
  let i' = Inst.split_prefixes i in
  if not (phys_equal i i') then
    printf "      size after prefix-over-concat split: %d\n" (size i');
  dump "3pfx" i';
  let c = Evaluator.rewrite_seq_read_over_concat i' in
  printf "      size after read-over-concat split: %d\n" (size c);
  printf "      cpu after read split: %.2f\n%!" (Stdlib.Sys.time () -. t0);
  let f = Evaluator.simplify c in
  printf "      cpu after final simplify: %.2f\n%!" (Stdlib.Sys.time () -. t0);
  form_stats "final" f;
  dump "4final" f;
  let o = Evaluator.elim_onepoint_and_split_binders f in
  form_stats "as asked (one-point applied)" o;
  form_line ~clause ~tag ~form ~final:(size f) o

let () =
  let args = Sys.get_argv () in
  let file = args.(1) in
  let pre_cfg =
    if Array.length args > 2 then args.(2)
    else "./config/pcsat/preprocessor/enable.json"
  in
  let only = if Array.length args > 3 then Some args.(3) else None in
  (* CENSUS_LRD=0: the input read with each [:law] premise only in the
     assertions that mention its function directly or through definitions
     (the reading before [reader.laws.reach_dependents] became the default); unset
     or any other value: also in those that apply an unknown depending on it,
     as the solver reads it by default *)
  SMT.Smtlib2.law_reaches_dependents :=
    not (Option.equal String.equal (Sys.getenv "CENSUS_LRD") (Some "0"));
  let pcsp =
    PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true
      ~skolem_pred:true file
  in
  (* CENSUS_NF=1: [Evaluator.simplify_normal_forms] on from here, after the
     input is read, as the solver turns it on when it is configured *)
  if Option.equal String.equal (Sys.getenv "CENSUS_NF") (Some "1") then
    Atomic.set Evaluator.simplify_normal_forms true;
  let cfg =
    match
      Preprocessing.Preprocessor.Config.load_ext_file
        (Common.Util.ExtFile.Filename pre_cfg)
    with
    | Ok (Common.Util.ExtFile.Instance c) -> c
    | Ok _ -> failwith "config not loaded"
    | Error e -> failwith (Error.to_string_hum e)
  in
  let (module P) = Preprocessing.Preprocessor.make cfg in
  let pcsp =
    if cfg.clauses.relativise_prop_positions then
      PCSP.Problem.relativise_prop_positions pcsp
    else pcsp
  in
  let _, pcsp = P.preprocess ~normalize_params:true pcsp in
  printf "unknowns left after preprocessing: %d\n"
    (Map.Poly.length (PCSP.Problem.senv_of pcsp));
  Evaluator.split_constructor_equations := true;
  let on v = Option.is_some (Sys.getenv v) in
  Inst.skolemize_positive_universals_before_instantiation := on "CENSUS_SKOLEM";
  Inst.cancel_forced_sequence_binders_before_instantiation := on "CENSUS_CANCEL";
  Inst.offset_int_candidates := on "CENSUS_OFFSET";
  Inst.array_read_int_candidates := on "CENSUS_ARRAY_INDEX";
  Inst.instantiate_element_binders := on "CENSUS_ELEMENT_BINDERS";
  Inst.index_map_shift_candidates := on "CENSUS_SHIFT_MAPS";
  Inst.index_map_join_candidates := on "CENSUS_JOIN_MAPS";
  Inst.literal_range_int_candidates := on "CENSUS_LITERAL_RANGE";
  Inst.nested_focus_forms := on "CENSUS_NESTED_FOCUS";
  Inst.element_candidates_through_constructors := on "CENSUS_CONS_ELEMENTS";
  Inst.bool_binder_candidates := on "CENSUS_BOOL_BINDERS";
  Inst.split_seq_prefix_over_concat := on "CENSUS_PREFIX_CONCAT";
  Inst.chain_concat_candidates := on "CENSUS_CHAIN";
  Inst.prepend_unit_candidates := on "CENSUS_PREPEND";
  Inst.pointwise_concat_candidates := on "CENSUS_POINTWISE";
  Evaluator.onepoint_array_reads := on "CENSUS_ARRAY_READS";
  Inst.witness_forms := on "CENSUS_WITNESS";
  (* CENSUS_NO_READ_DEDUP=1: the integer step scans every read of its source,
     as before reads were deduplicated; the forms must be the same *)
  Inst.instantiate_int_dedup_reads := not (on "CENSUS_NO_READ_DEDUP");
  Inst.drop_array_hypotheses := on "CENSUS_DROP_HYPS";
  Inst.chain_focus_forms := on "CENSUS_CHAIN_FOCUS";
  Inst.chain_focus_push_witnesses := on "CENSUS_PUSH";
  Inst.chain_assoc_match_forms := on "CENSUS_ASSOC_MATCH";
  Inst.matched_instance_hyp_budget :=
    Option.map (Sys.getenv "CENSUS_HYP_BUDGET") ~f:Int.of_string;
  Inst.matched_instance_aligned_hyps := on "CENSUS_ALIGNED";
  Inst.matched_instance_element_candidates := on "CENSUS_ELEMENT";
  Inst.matched_instance_chain_join_candidates := on "CENSUS_CHAIN_JOIN";
  Inst.matched_instance_last_index_candidates := on "CENSUS_LAST_INDEX";
  Inst.matched_instance_collections_only := on "CENSUS_COLLECTIONS_ONLY";
  Inst.chain_join_focused := on "CENSUS_JOIN_FOCUSED";
  Inst.assoc_concat_matching := on "CENSUS_ASSOC_OPEN";
  Inst.open_scalar_matches := on "CENSUS_ASSOC_OPEN";
  Inst.max_matched_form_size :=
    Option.map (Sys.getenv "CENSUS_MATCHED_MAX_SIZE") ~f:Int.of_string;
  Evaluator.surjective_pairing := on "CENSUS_SURJ";
  Evaluator.surjective_pairing_nested := on "CENSUS_SURJ_NESTED";
  Evaluator.lift_spine_blocks := on "CENSUS_LIFT_BLOCKS";
  printf "surjective_pairing=%b\n" !Evaluator.surjective_pairing;
  printf "switches: skolem=%b cancel=%b offset=%b prefix_concat=%b chain=%b prepend=%b pointwise=%b array_reads=%b witness=%b drop_hyps=%b chain_focus=%b assoc_match=%b
"
    !Inst.skolemize_positive_universals_before_instantiation
    !Inst.cancel_forced_sequence_binders_before_instantiation
    !Inst.offset_int_candidates !Inst.split_seq_prefix_over_concat
    !Inst.chain_concat_candidates
    !Inst.prepend_unit_candidates !Inst.pointwise_concat_candidates
    !Evaluator.onepoint_array_reads !Inst.witness_forms
    !Inst.drop_array_hypotheses !Inst.chain_focus_forms
    !Inst.chain_assoc_match_forms;
  (* CENSUS_ACT=1: the switches as the shipped coordinator configuration sets
     them (./config/pcsat/coordinator/tbq_ar.json), with the two switches
     [chain_focus_push_witnesses] and [case_split_index_forms] on, overriding
     the CENSUS_* switches above *)
  let act = on "CENSUS_ACT" in
  if act && on "CENSUS_ACT_ENV" then (
    (* the CENSUS_* switches above kept, only the two switches turned on *)
    Inst.chain_focus_push_witnesses := true;
    Inst.case_split_index_forms := true)
  else if act then (
    let module Coord = Coordination.Coordinator in
    match
      Coord.Config.load_ext_file
        (Common.Util.ExtFile.Filename "./config/pcsat/coordinator/tbq_ar.json")
    with
    | Ok (Common.Util.ExtFile.Instance c) ->
        Coord.LadderSwitches.set
          {
            c with
            zero_unknown =
              {
                c.zero_unknown with
                chains =
                  {
                    c.zero_unknown.chains with
                    focus =
                      {
                        c.zero_unknown.chains.focus with
                        push_witnesses = true;
                      };
                  };
                case_split_index = (match c.zero_unknown.case_split_index with No_index_cases -> Index_cases { budget_ms = None; max_size_ratio = Some 0.5 } | c -> c);
              };
          }
    | Ok _ -> failwith "the coordinator configuration did not load as an instance"
    | Error e -> failwith (Error.to_string_hum e));
  (* CENSUS_DEFAULTS=1: the switches as the shipped coordinator configuration
     sets them, and the census continues; CENSUS_UNCAPPED=1 then also turns
     [uncapped_conjunction_pieces] on *)
  (if on "CENSUS_DEFAULTS" then
     let module Coord = Coordination.Coordinator in
     match
       Coord.Config.load_ext_file
         (Common.Util.ExtFile.Filename "./config/pcsat/coordinator/tbq_ar.json")
     with
     | Ok (Common.Util.ExtFile.Instance c) -> Coord.LadderSwitches.set c
     | Ok _ -> failwith "the coordinator configuration did not load as an instance"
     | Error e -> failwith (Error.to_string_hum e));
  if on "CENSUS_UNCAPPED" then Inst.uncapped_conjunction_pieces := true;
  let per_clause =
    List.map ~f:(fun phi ->
        Evaluator.split_seq_reads_for_validity
        @@ if on "CENSUS_PROJ_DEF" then
             Evaluator.subst_seq_projection_definitions phi
           else phi)
    @@ Set.to_list @@ ClauseSetOld.to_formulas
    (* the problem's unknowns: without them the conversion fails on the first
       clause that applies a predicate *)
    @@ ClauseSet.to_old_clause_set (PCSP.Problem.senv_of pcsp)
    (* CENSUS_UNKNOWN_FREE=1: only the clauses that mention no unknown, the
       problem the solver asks the zero-unknown verdict about first when
       unknowns remain after preprocessing *)
    @@ (if on "CENSUS_UNKNOWN_FREE" then
          Set.filter
            ~f:
              (PCSatCommon.UnknownFreeSweep.unknown_free
                 (PCSP.Problem.senv_of pcsp))
        else Fn.id)
    @@ PCSP.Problem.clauses_of pcsp
  in
  let per_clause = List.map per_clause ~f:Evaluator.elim_onepoint_and_split_binders in
  printf "clauses: %d\n" (List.length per_clause);
  (* CENSUS_ACT: where can the two switches change what the zero-unknown
     verdict asks?  Per piece, [ACT_PUSH <clause.piece> <n>]: the number of
     chain-focused forms the push witnesses fill (the switch changes a
     piece's forms exactly when it is positive); and [ACT_CASES
     <clause.piece> form=<k> n=<m>]: the first of the piece's forms, in the
     order they are asked, with an index read the case split would split on
     (forms forced one by one, at most CENSUS_ACT_FORMS, default 12; none
     found prints [ACT_NOCASES <clause.piece> forms=<k>]).  Nothing is asked
     of a solver; the census then exits. *)
  (* CENSUS_GFA=1: what share of building a piece's forms is the
     collection of ground function applications the matched-instance forms
     match against ([SeqInstantiation.ground_funapps])?  The switches are
     those of the shipped coordinator configuration
     (./config/pcsat/coordinator/tbq_ar.json; CENSUS_GFA_MATCHED_MAX_SIZE=<n>
     replaces its matched-form bound, 0 for none), every piece's forms are
     listed as [prove_valid] lists them (with the clause's earlier pieces) and
     each is forced in order, as if no form proved its piece.  Per piece one
     line [GFA <clause.piece> forms=<n> skipped=<k> build=<cpu s>
     gfa=<cpu s> calls=<n>], and per form [GFA_FORM <clause.piece> <k>
     build=<cpu s> gfa=<cpu s> checked=<n> mismatches=<n>] (the running
     counts of the check below); at the end [GFA_TOTAL build=<cpu s>
     gfa=<cpu s> calls=<n> mismatches=<n>].  CENSUS_GFA_LINEAR=1 uses the
     one-pass collection; CENSUS_GFA_CHECK=1 also computes both on every
     formula the collection is given and counts the calls on which they
     differ (not timed: the check runs before the timer starts).  Nothing
     is asked of a solver.  CENSUS_CLAUSE restricts it to one clause,
     CENSUS_PIECE and CENSUS_FORM to one piece and one form;
     CENSUS_TRACE=1 prints the instantiation's step lines with the CPU time. *)
  if on "CENSUS_GFA" then (
    (let module Coord = Coordination.Coordinator in
     match
       Coord.Config.load_ext_file
         (Common.Util.ExtFile.Filename "./config/pcsat/coordinator/tbq_ar.json")
     with
     | Ok (Common.Util.ExtFile.Instance c) -> Coord.LadderSwitches.set c
     | Ok _ -> failwith "the coordinator configuration did not load as an instance"
     | Error e -> failwith (Error.to_string_hum e));
    (match Sys.getenv "CENSUS_GFA_MATCHED_MAX_SIZE" with
    | Some "0" -> Inst.max_matched_form_size := None
    | Some n -> Inst.max_matched_form_size := Some (Int.of_string n)
    | None -> ());
    Inst.ground_funapps_linear := on "CENSUS_GFA_LINEAR";
    (* CENSUS_BOUND_FIRST=1: the matched-form bound tested before the
       ranking ([matched_bound_before_ranking]) *)
    Inst.matched_bound_before_ranking := on "CENSUS_BOUND_FIRST";
    (* CENSUS_TRACE=1: the instantiation's step lines, each with the CPU
       seconds since the census started, [TRACE <cpu> <step>] *)
    if on "CENSUS_TRACE" then
      Inst.clause_trace :=
        (fun msg ->
          printf "TRACE %.2f %s\n%!" (Stdlib.Sys.time ()) (Lazy.force msg));
    let mismatches = ref 0 in
    let checked = ref 0 in
    if on "CENSUS_GFA_CHECK" then
      Inst.ground_funapps_observer :=
        Some
          (fun phi ->
            incr checked;
            if
              not
                (List.equal Stdlib.( = )
                   (Inst.ground_funapps_quadratic phi)
                   (Inst.ground_funapps_one_pass phi))
            then incr mismatches);
    (* CENSUS_IDEM=1: is [Evaluator.simplify] idempotent here?  The probe
       [Evaluator.skip_simplified_probe] is on throughout (every part an [ite]
       or [Case] lift hands over is re-simplified and compared with itself),
       and each forced form [g] is simplified twice: [IDEM_FORM <clause.piece>
       <k> same|printed|fresh|DIFF] says whether [simplify (simplify g)] is
       [simplify g] structurally, once printed, up to fresh names, or not at
       all.  At the end, [IDEM_PROBE parts=<n> changed=<m>] and the first
       recorded parts that changed. *)
    let canon_fresh s =
      let tbl = Hashtbl.create (module String) in
      Str.global_substitute (Str.regexp "#[a-z_]+[0-9]+")
        (fun s ->
          let m = Str.matched_string s in
          sprintf "#F%d"
            (Hashtbl.find_or_add tbl m ~default:(fun () -> Hashtbl.length tbl)))
        s
    in
    let idem_form tag k g =
      let s1 = Evaluator.simplify g in
      let s2 = Evaluator.simplify s1 in
      let verdict =
        if Stdlib.( = ) s1 s2 then "same"
        else
          let p1 = Formula.str_of s1 and p2 = Formula.str_of s2 in
          if String.equal p1 p2 then "printed"
          else if String.equal (canon_fresh p1) (canon_fresh p2) then "fresh"
          else "DIFF"
      in
      printf "IDEM_FORM %s %d %s size=%d\n%!" tag k verdict (size s1)
    in
    if on "CENSUS_IDEM" then Atomic.set Evaluator.skip_simplified_probe true;
    let only_clause = Option.map (Sys.getenv "CENSUS_CLAUSE") ~f:Int.of_string in
    (* CENSUS_PIECE=<i> and CENSUS_FORM=<k>: only that piece of the clause,
       and only that form of each piece, is forced (the others are listed,
       not built), so that one form can be profiled alone *)
    let only_piece = Option.map (Sys.getenv "CENSUS_PIECE") ~f:Int.of_string in
    (* CENSUS_PIECE_FROM=<i>: the pieces before <i> are skipped, so that a
       run cut short can be resumed *)
    let piece_from =
      Option.value_map (Sys.getenv "CENSUS_PIECE_FROM") ~default:0
        ~f:Int.of_string
    in
    let only_form = Option.map (Sys.getenv "CENSUS_FORM") ~f:Int.of_string in
    let total_build = ref 0. in
    printf "matched_max=%s linear=%b check=%b\n%!"
      (Option.value_map !Inst.max_matched_form_size ~default:"none"
         ~f:Int.to_string)
      !Inst.ground_funapps_linear (on "CENSUS_GFA_CHECK");
    List.iteri per_clause ~f:(fun ci c ->
        if Option.value_map only_clause ~default:true ~f:(Int.equal ci) then (
          let ps = Inst.pieces (Evaluator.simplify (Formula.nnf_of c)) in
          List.iteri ps ~f:(fun pi piece ->
              if
                pi >= piece_from
                && Option.value_map only_piece ~default:true ~f:(Int.equal pi)
              then (
              let tag = sprintf "%d.%d" ci pi in
              let t0 = Stdlib.Sys.time () in
              let g0 = !Inst.ground_funapps_cpu in
              let n0 = !Inst.ground_funapps_calls in
              let forms = Inst.piece_forms ~earlier:(List.take ps pi) piece in
              let skipped = ref 0 in
              List.iteri forms ~f:(fun k f ->
                  if Option.value_map only_form ~default:true ~f:(Int.equal k) then (
                  (* CENSUS_BOUND_CHECK=1: the form built afresh with the
                     matched-form bound tested after the ranking and before
                     it ([matched_bound_before_ranking] off and on), every
                     fresh-name counter restored before each, and the two
                     outcomes compared (the form structurally, or the skip
                     with its estimate); [BOUND_CHECK <clause.piece> <k>
                     same|DIFFERENT off=<cpu s> on=<cpu s>]; the listed form is then not
                     forced *)
                  (* CENSUS_SKIP_CHECK=1: the same pairing with
                     [Evaluator.simplify_skip_simplified] off and on in place of
                     the bound switch, printed as [SKIP_CHECK ...] *)
                  (* CENSUS_NF_MATRIX=1: the same with
                     [simplify_normal_forms] and [simplify_skip_simplified]
                     each off and on (four builds, the order reversed every
                     other form; CENSUS_NF_SHOW=1 also prints, for a form
                     under 300,000 nodes whose two normal-form settings differ,
                     the text around the first difference), printed as [NF_MATRIX <clause.piece> <k>
                     skip=same|DIFFERENT nf=same|differs <cpu s> x4] in the
                     order nf0skip0 nf0skip1 nf1skip0 nf1skip1; [skip] compares
                     the skip settings under each normal-form setting *)
                  let nf_matrix = on "CENSUS_NF_MATRIX" in
                  let skip_check = on "CENSUS_SKIP_CHECK" || nf_matrix in
                  if on "CENSUS_BOUND_CHECK" || skip_check then (
                    let toggle sw =
                      if skip_check then
                        Atomic.set Evaluator.simplify_skip_simplified sw
                      else Inst.matched_bound_before_ranking := sw
                    in
                    let counters =
                      Ident.
                        [ tvar_count; dontcare_count; dummy_tvar_count;
                          svar_count; evar_count; rvar_count; pvar_count;
                          parameter_cout; head_arg_count ]
                    in
                    let saved = List.map counters ~f:Atomic.get in
                    let restore () =
                      List.iter2_exn counters saved ~f:Atomic.set
                    in
                    let saved_switch = !Inst.matched_bound_before_ranking in
                    let saved_skip =
                      Atomic.get Evaluator.simplify_skip_simplified
                    in
                    let saved_nf = Atomic.get Evaluator.simplify_normal_forms in
                    let outcome sw =
                      restore ();
                      toggle sw;
                      let t = Stdlib.Sys.time () in
                      let fs = Inst.piece_forms ~earlier:(List.take ps pi) piece in
                      let r =
                        try
                          match Lazy.force (List.nth_exn fs k) with
                          | Some g -> `Form g
                          | None -> `Skip !Inst.last_matched_form_estimate
                        with
                        | Inst.Matched_form_too_large ->
                            `Skip !Inst.last_matched_form_estimate
                        | Inst.Deep_form_too_large -> `Deep
                      in
                      (r, Stdlib.Sys.time () -. t)
                    in
                    let same_outcome a b =
                      match (a, b) with
                      | `Form a, `Form b -> Stdlib.( = ) a b
                      | `Skip a, `Skip b -> a = b
                      | `Deep, `Deep -> true
                      | _ -> false
                    in
                    if nf_matrix then (
                      (* at most three forms alive at once: each skip pair is
                         compared as soon as both are built, and one form of
                         the first normal-form setting is kept to compare the
                         two settings; the order is reversed every other form *)
                      let first_nf = (pi + k) mod 2 = 1 in
                      let build nf sw =
                        Atomic.set Evaluator.simplify_normal_forms nf;
                        outcome sw
                      in
                      let times = Hashtbl.Poly.create () in
                      let pair nf =
                        let order = if first_nf then [ true; false ] else [ false; true ] in
                        let rs =
                          List.map order ~f:(fun sw ->
                              let r, t = build nf sw in
                              Hashtbl.set times ~key:(nf, sw) ~data:t;
                              r)
                        in
                        match rs with
                        | [ a; b ] -> (a, same_outcome a b)
                        | _ -> assert false
                      in
                      let nf_first, nf_second =
                        if first_nf then (true, false) else (false, true)
                      in
                      let r_first, skip_first = pair nf_first in
                      let r_second, skip_second = pair nf_second in
                      let nf_same = same_outcome r_first r_second in
                      if (not nf_same) && on "CENSUS_NF_SHOW" then (
                        match (r_first, r_second) with
                        | `Form a, `Form b
                          when Formula.ast_size a < 300_000
                               && Formula.ast_size b < 300_000 ->
                            let sa = str a and sb = str b in
                            let n = min (String.length sa) (String.length sb) in
                            let rec first_diff i =
                              if i >= n || not (Char.equal sa.[i] sb.[i]) then i
                              else first_diff (i + 1)
                            in
                            let d = first_diff 0 in
                            let window s =
                              let lo = max 0 (d - 150) in
                              String.sub s ~pos:lo
                                ~len:(min 400 (String.length s - lo))
                            in
                            printf "NF_SHOW %s %d nf%d: %s\nNF_SHOW %s %d nf%d: %s\n"
                              tag k (Bool.to_int nf_first) (window sa) tag k
                              (Bool.to_int nf_second) (window sb)
                        | _ -> ());
                      restore ();
                      Atomic.set Evaluator.simplify_skip_simplified saved_skip;
                      Atomic.set Evaluator.simplify_normal_forms saved_nf;
                      let t key = Hashtbl.find_exn times key in
                      printf "NF_MATRIX %s %d skip=%s nf=%s %.2f %.2f %.2f %.2f\n%!"
                        tag k
                        (if skip_first && skip_second then "same" else "DIFFERENT")
                        (if nf_same then "same" else "differs")
                        (t (false, false)) (t (false, true)) (t (true, false))
                        (t (true, true)))
                    else
                    (* the order alternates between forms, so that neither
                       setting is always the one run on warm caches *)
                    let (r_off, t_off), (r_on, t_on) =
                      if (pi + k) mod 2 = 0 then
                        let a = outcome false in
                        (a, outcome true)
                      else
                        let b = outcome true in
                        (outcome false, b)
                    in
                    restore ();
                    Inst.matched_bound_before_ranking := saved_switch;
                    Atomic.set Evaluator.simplify_skip_simplified saved_skip;
                    let same =
                      match (r_off, r_on) with
                      | `Form a, `Form b -> Stdlib.( = ) a b
                      | `Skip a, `Skip b -> a = b
                      | `Deep, `Deep -> true
                      | _ -> false
                    in
                    printf "%s %s %d %s off=%.2f on=%.2f\n%!"
                      (if skip_check then "SKIP_CHECK" else "BOUND_CHECK")
                      tag k
                      (if same then "same" else "DIFFERENT") t_off t_on);
                  let ft = Stdlib.Sys.time () in
                  let fg = !Inst.ground_funapps_cpu in
                  (* with CENSUS_BOUND_CHECK the form was built twice above;
                     the listed one is not forced again *)
                  if not (on "CENSUS_BOUND_CHECK" || skip_check) then
                  (match
                     try Lazy.force f
                     with
                     | (Inst.Matched_form_too_large | Inst.Deep_form_too_large)
                     -> None
                   with
                  | None -> incr skipped
                  | Some g -> if on "CENSUS_IDEM" then idem_form tag k g);
                  printf "GFA_FORM %s %d build=%.2f gfa=%.2f checked=%d mismatches=%d\n%!" tag k
                    (Stdlib.Sys.time () -. ft)
                    (!Inst.ground_funapps_cpu -. fg) !checked !mismatches));
              let b = Stdlib.Sys.time () -. t0 in
              total_build := !total_build +. b;
              printf "GFA %s forms=%d skipped=%d build=%.2f gfa=%.2f calls=%d\n%!"
                tag (List.length forms) !skipped b
                (!Inst.ground_funapps_cpu -. g0)
                (!Inst.ground_funapps_calls - n0);
              (* the probe's counts so far, so that a run cut short still
                 says what it saw *)
              if on "CENSUS_IDEM" then
                printf "IDEM_PROBE_SO_FAR %s parts=%d changed=%d\n%!" tag
                  (Atomic.get Evaluator.probe_parts_checked)
                  (Atomic.get Evaluator.probe_parts_changed)))));
    printf "GFA_TOTAL build=%.2f gfa=%.2f calls=%d mismatches=%d\n" !total_build
      !Inst.ground_funapps_cpu !Inst.ground_funapps_calls !mismatches;
    if on "CENSUS_IDEM" then (
      printf "IDEM_PROBE parts=%d changed=%d\n"
        (Atomic.get Evaluator.probe_parts_checked)
        (Atomic.get Evaluator.probe_parts_changed);
      let cut s = if String.length s > 400 then String.prefix s 400 ^ "..." else s in
      List.iteri (List.rev !Evaluator.probe_examples) ~f:(fun i (p, p') ->
          if i < 40 then
            printf "IDEM_PART %d printed_equal=%b\n  part: %s\n  again: %s\n" i
              (String.equal (Term.str_of p) (Term.str_of p'))
              (cut (Term.str_of p)) (cut (Term.str_of p'))));
    printf "GFA DONE\n";
    exit 0);
  if act then (
    let max_forms =
      Option.value_map (Sys.getenv "CENSUS_ACT_FORMS") ~default:12
        ~f:Int.of_string
    in
    List.iteri per_clause ~f:(fun ci c ->
        let ps = Inst.pieces (Evaluator.simplify (Formula.nnf_of c)) in
        printf "clause %d: %d pieces\n%!" ci (List.length ps);
        List.iteri ps ~f:(fun pi piece ->
            let tag = sprintf "%d.%d" ci pi in
            let prepared = Inst.prepare_piece piece in
            printf "ACT_PUSH %s %d\n%!" tag
              (List.length (Inst.chain_focus_forms_of ~pushed_only:true prepared));
            let forms = Inst.piece_forms piece in
            let rec go k = function
              | _ when k >= max_forms -> printf "ACT_NOCASES %s forms=%d+\n%!" tag k
              | [] -> printf "ACT_NOCASES %s forms=%d\n%!" tag k
              | f :: rest -> (
                  match
                    try Lazy.force f
                    with exn_ when not (Common.Timer.is_async exn_) -> None
                  with
                  | Some f
                    when not (List.is_empty (Inst.index_split_candidates f)) ->
                      printf "ACT_CASES %s form=%d n=%d\n%!" tag k
                        (List.length (Inst.index_split_candidates f));
                      (* with CENSUS_CASE_SIZES, what each case question
                         is against the form it replaces: AST size, [ite]
                         terms, and reads of a concatenation *)
                      if Option.is_some (Sys.getenv "CENSUS_CASE_SIZES") then (
                        let ites g =
                          Set.length
                            (Formula.filtered_terms_of g ~f:(function
                              | Term.FunApp (T_bool.IfThenElse, _, _) -> true
                              | _ -> false))
                        in
                        let reads g =
                          Set.length
                            (Formula.filtered_terms_of g ~f:(function
                              | Term.FunApp
                                  ( T_seq.SqNth _,
                                    [ Term.FunApp (T_seq.SqConcat _, _, _); _ ],
                                    _ ) ->
                                  true
                              | _ -> false))
                        in
                        let line name g =
                          printf "CASE_SIZE %s %s ast=%d ite=%d concat_reads=%d\n%!"
                            tag name (Formula.ast_size g) (ites g) (reads g)
                        in
                        line "whole" f;
                        List.iteri (Inst.index_split_candidates f)
                          ~f:(fun ci (i, u) ->
                            let se =
                              Option.value_exn
                                (Inst.elem_of_seq (Term.sort_of u))
                            in
                            let len = T_seq.mk_len se u in
                            List.iter
                              [ ("lt", T_int.mk_geq i len);
                                ("eq", T_bool.mk_neq i len);
                                ("gt", T_int.mk_leq i len) ]
                              ~f:(fun (n, lit) ->
                                line (sprintf "c%d.%s" ci n)
                                  (Inst.case_form f lit))))
                  | _ -> go (k + 1) rest)
            in
            go 0 forms));
    printf "ACT DONE\n";
    exit 0);
  let share = Option.is_some (Sys.getenv "CENSUS_SHARE") in
  let only_clause =
    Option.map (Sys.getenv "CENSUS_CLAUSE") ~f:Int.of_string
  in
  List.iteri per_clause ~f:(fun ci c ->
      if Option.value_map only_clause ~default:true ~f:(Int.equal ci) then (
      let nnf = Evaluator.simplify (Formula.nnf_of c) in
      let ps = Inst.pieces nnf in
      printf "clause %d: size %d, %d pieces\n" ci (size c) (List.length ps);
      (* CENSUS_COST: the CPU of building what [prove_valid] asks of the
         clause when every first form is answered valid -- per piece the
         plain instantiation (built eagerly) and the first deep form, one
         point rule applied as the coordinator's asker does; and, with the
         switch, the shared pieces the same way -- timed without the
         census's own printing, the sizes taken afterwards *)
      if Option.is_some (Sys.getenv "CENSUS_COST") && List.length ps > 1 then (
        let timed f =
          let t0 = Stdlib.Sys.time () in
          let r = f () in
          (r, Stdlib.Sys.time () -. t0)
        in
        let per_piece, t_off =
          timed (fun () ->
              List.map ps ~f:(fun piece ->
                  let piece = Inst.prepare_piece piece in
                  let _plain = Inst.right_nest_concats (Inst.instantiate ?max_nodes:census_max_nodes piece) in
                  Evaluator.elim_onepoint_and_split_binders
                    (Inst.instantiate_deep piece)))
        in
        let shared, t_on =
          timed (fun () ->
              List.map (Inst.shared_pieces nnf)
                ~f:Evaluator.elim_onepoint_and_split_binders)
        in
        let sizes fs = List.map fs ~f:size in
        let summary name fs t =
          let ss = sizes fs in
          printf "COST %d %s: %d forms, cpu=%.2f, size min=%d max=%d total=%d\n"
            ci name (List.length ss) t
            (Option.value ~default:0 (List.min_elt ss ~compare:Int.compare))
            (Option.value ~default:0 (List.max_elt ss ~compare:Int.compare))
            (List.sum (module Int) ss ~f:Fn.id)
        in
        summary "off" per_piece t_off;
        summary "on" shared t_on;
        (match Sys.getenv "CENSUS_SMT2" with
        | None -> ()
        | Some dir ->
            let wanted k =
              match Sys.getenv "CENSUS_SMT2_PIECES" with
              | None -> true
              | Some l ->
                  List.mem (String.split l ~on:',') (Int.to_string k)
                    ~equal:String.equal
            in
            List.iteri shared ~f:(fun k q ->
                if wanted k then
                Out_channel.write_all (sprintf "%s/%d.s%d.sh.smt2" dir ci k)
                  ~data:(smt2_of_neg q)));
        Out_channel.flush stdout);
      (* the whole clause instantiated once and split, as [prove_valid] asks
         it first with [share_premise_instances] *)
      if share && List.length ps > 1 && Option.is_none (Sys.getenv "CENSUS_COST")
      then (
        let t0 = Stdlib.Sys.time () in
        let qs = Inst.shared_pieces nnf in
        printf "SHARED %d: %d pieces, built in t=%.2f\n" ci (List.length qs)
          (Stdlib.Sys.time () -. t0);
        t_last := Stdlib.Sys.time ();
        List.iteri qs ~f:(fun k q ->
            let tag = sprintf "%d.s%d" ci k in
            form_line ~clause:ci ~tag ~form:"sh" ~final:(size q)
              (Evaluator.elim_onepoint_and_split_binders q)));
      if
        not
          ((share && Option.is_some (Sys.getenv "CENSUS_SHARE_ONLY"))
          || Option.is_some (Sys.getenv "CENSUS_COST"))
      then
      List.iteri ps ~f:(fun pi piece ->
          let tag = sprintf "%d.%d" ci pi in
          if Option.is_some (Sys.getenv "CENSUS_LIST") then (
            let piece = Inst.prepare_piece piece in
            printf "PIECE %s size=%d\n%s\n" tag (size piece) (str piece);
            Out_channel.flush stdout)
          else if
            match only with
            | Some o -> String.equal o tag
            | None -> true
          then (
            let piece = Inst.prepare_piece piece in
            printf "  piece %s: size %d\n" tag (size piece);
            Out_channel.flush stdout;
            (* CENSUS_RAW: the prepared piece itself (f0) and its ground core
               (f8, every top-level quantified disjunct dropped), each
               written as asked, so that a solver process can be given the
               question before any instantiation *)
            (* CENSUS_LEMMA: the piece given to the forward application of
               its hypotheses ([PCSatCommon.LemmaApplication.prove]), each
               small question asked of Z3 for at most CENSUS_LEMMA_MS ms
               (default 2000); its trace and verdict printed *)
            if on "CENSUS_LEMMA" then (
              let ms =
                Option.value_map (Sys.getenv "CENSUS_LEMMA_MS") ~default:2000
                  ~f:Int.of_string
              in
              let t0 = Common.Clock.now_s () in
              (* CENSUS_LEMMA_DUMP=<dir>: every question written as its
                 negation, numbered, with its outcome.
                 CENSUS_LEMMA_SPLIT=1: the piece's conclusion conjuncts
                 split first ([LemmaApplication.goal_pieces]), each sub-piece
                 given to the route alone and the piece proved when all are
                 (CENSUS_LEMMA_SUB=<k> asks only the k-th);
                 CENSUS_LEMMA_EXT=1 sets [LemmaApplication.extended] *)
              let subs =
                if on "CENSUS_LEMMA_SPLIT" then
                  PCSatCommon.LemmaApplication.goal_pieces piece
                else [ piece ]
              in
              printf "LEMMA %s: %d sub-pieces (disjunct conjunct counts %s)\n" tag (List.length subs)
                (String.concat ~sep:" " (List.map (Formula.disjuncts_list_of piece) ~f:(fun d -> Int.to_string (List.length (Formula.conjuncts_list_of d)))));
              let only_sub = Option.map (Sys.getenv "CENSUS_LEMMA_SUB") ~f:Int.of_string in
              let proved =
                List.for_alli subs ~f:(fun si piece ->
                if (match only_sub with Some k -> k <> si | None -> false) then true else
                let t1 = Common.Clock.now_s () in
                let r =
                PCSatCommon.LemmaApplication.extended := on "CENSUS_LEMMA_EXT";
                PCSatCommon.LemmaApplication.trace_disjuncts := on "CENSUS_LEMMA_SHOW";
                let outcome q =
                  if Z3Smt.Z3interface.may_not_return q then `Unknown
                  else
                    let r =
                      match
                        Z3Smt.Z3interface.check_valid ~timeout:(Some ms)
                          ~fresh_solver:true ~id:None
                          (Z3Smt.Z3interface.fenv_reached_by (LogicOld.get_fenv ()) q)
                          q
                      with
                      | `Valid -> `Valid
                      | `Invalid _ -> `Invalid
                      | _ -> `Unknown
                    in
                    (match Sys.getenv "CENSUS_LEMMA_DUMP" with
                     | Some dir ->
                         incr lemma_dump_count;
                         Out_channel.write_all
                           (sprintf "%s/q%03d_%s.smt2" dir !lemma_dump_count
                              (match r with `Valid -> "valid" | `Invalid -> "invalid" | `Unknown -> "open"))
                           ~data:(smt2_of_neg q)
                     | None -> ());
                    r
                in
                PCSatCommon.LemmaApplication.prove ~outcome
                  ~trace:(fun l -> printf "    %s\n" (Lazy.force l))
                  ~usable:(fun f -> not (Z3Smt.Z3interface.may_not_return f))
                  ~valid:(fun q ->
                    (not (Z3Smt.Z3interface.may_not_return q))
                    &&
                    let r = Stdlib.( = ) (outcome q) `Valid in
                    r)
                  piece
                in
                printf "LEMMA %s sub %d (size %d) %s in %.2f s\n%!" tag si
                  (Formula.ast_size piece)
                  (if r then "proved" else "not-proved")
                  (Common.Clock.now_s () -. t1);
                r)
              in
              printf "LEMMA %s %s in %.2f s\n" tag
                (if proved then "proved" else "not-proved")
                (Common.Clock.now_s () -. t0);
              Out_channel.flush stdout);
            if on "CENSUS_RAW" then (
              form_line ~clause:ci ~tag ~form:"f0" ~final:(size piece) piece;
              match Inst.ground_core_form piece with
              | Some g ->
                  form_stats "ground core" g;
                  form_line ~clause:ci ~tag ~form:"f8" ~final:(size g) g
              | None -> printf "   form 8 (ground core): nothing to drop\n");
            (* CENSUS_MATCHED: the matched-instance form (f9) *)
            if on "CENSUS_MATCHED" then (
              (* a matched form past CENSUS_MATCHED_MAX_SIZE is not built:
                 one SKIPPED line instead of its FORM line *)
              let matched_form ~form label build =
                match build () with
                | m ->
                    printf "    estimate %d\n" !Inst.last_matched_form_estimate;
                    form_stats label m;
                    form_line ~clause:ci ~tag ~form ~final:(size m) m
                | exception Inst.Matched_form_too_large ->
                    printf "SKIPPED %s %s estimate=%d t=%.2f\n" tag form
                      !Inst.last_matched_form_estimate
                      (Stdlib.Sys.time () -. !t_last);
                    t_last := Stdlib.Sys.time ()
              in
              matched_form ~form:"f9" "matched" (fun () ->
                  Inst.matched_instance_form piece);
              matched_form ~form:"f10" "matched, scalar binders kept" (fun () ->
                  Inst.matched_instance_form ~keep_scalar:true piece);
              (* CENSUS_COLLECTIONS_ONLY: only the blocks binding a
                 collection instantiated (f14) *)
              if on "CENSUS_COLLECTIONS_ONLY" then
                matched_form ~form:"f14" "matched, collections only" (fun () ->
                    Inst.matched_instance_form ~collections_only:true piece);
              (* CENSUS_CHAIN_JOIN: the chain-join form (f13) *)
              if on "CENSUS_CHAIN_JOIN" then
                List.iteri
                  (Inst.chain_join_forms_of
                     ?per_existential:
                       (Option.map (Sys.getenv "CENSUS_JOIN_PER_EXIST")
                          ~f:Int.of_string)
                     ?per_pass:
                       (Option.map (Sys.getenv "CENSUS_JOIN_PER_PASS")
                          ~f:Int.of_string)
                     piece) ~f:(fun k m ->
                    matched_form ~form:(sprintf "f13.%d" k) "chain join"
                      (fun () -> Lazy.force m));
              if on "CENSUS_ROUNDS2" then (
                let rounds =
                  Option.value_map (Sys.getenv "CENSUS_ROUNDS") ~default:2
                    ~f:Int.of_string
                in
                events := [];
                let per_existential =
                  Option.value_map (Sys.getenv "CENSUS_PER_EXIST")
                    ~default:Inst.max_matched_instances ~f:Int.of_string
                in
                let m = Inst.matched_instance_form ~rounds ~per_existential piece in
                report_events "matched, rounds";
                form_stats "matched, two rounds" m;
                form_line ~clause:ci ~tag ~form:"f12" ~final:(size m) m);
              let earlier = List.take ps pi in
              if not (List.is_empty earlier) then (
                if on "CENSUS_ALIGNED" && on "CENSUS_SHOW_HYPS" then
                  List.iteri (Inst.aligned_hypotheses ~earlier piece)
                    ~f:(fun k h ->
                      printf "    aligned hypothesis %d (%d chars): %s\n" k
                        (size h) (str h));
                List.iteri (Inst.earlier_pieces_form ~earlier piece)
                  ~f:(fun k m ->
                    let form = if k = 0 then "f11" else sprintf "f11.%d" k in
                    matched_form ~form "matched, earlier pieces as hypotheses"
                      (fun () -> Lazy.force m))));
            (* CENSUS_EXTRA_ONLY: none of the forms below is built *)
            if not (on "CENSUS_EXTRA_ONLY") then (
            let variants = Inst.partner_variants piece in
            printf "    partner variants: %d\n" (List.length variants);
            (* CENSUS_FOCUS_ONLY: the deep and plain forms are not built,
               only the focused ones below *)
            let focus_only = on "CENSUS_FOCUS_ONLY" in
            if not focus_only then (
            printf "   form 1 (deep, no partners)\n";
            cur := tag ^ ".f1";
            deep ~clause:ci ~tag ~form:"f1" piece);
            if (not focus_only) && not (List.is_empty variants) then (
              printf "   form 2 (deep, with partner variants)\n";
              cur := tag ^ ".f2";
              deep ~clause:ci ~tag ~form:"f2"
                ~extra:(fun sort ->
                  List.filter variants ~f:(fun t ->
                      Stdlib.( = ) (Term.sort_of t) sort))
                piece);
            if not focus_only then (
            printf "   form 3 (plain)\n";
            let plain = Inst.right_nest_concats (Inst.instantiate ?max_nodes:census_max_nodes piece) in
            report_events "seq";
            form_stats "plain" plain;
            form_line ~clause:ci ~tag ~form:"f3" ~final:(size plain) plain);
            if !Inst.witness_forms then (
              printf "   form 4 (witness)\n";
              let w = Inst.witness_form piece in
              form_stats "witness" w;
              form_line ~clause:ci ~tag ~form:"f4" ~final:(size w) w);
            let focused name forms =
              List.iteri forms ~f:(fun n f ->
                  let form = sprintf "%s.%d" name n in
                  printf "   form %s\n" form;
                  cur := tag ^ "." ^ form;
                  let f = Lazy.force f in
                  report_events name;
                  dump "6focus" f;
                  form_stats name f;
                  form_line ~clause:ci ~tag ~form ~final:(size f) f)
            in
            if !Inst.chain_focus_forms then
              focused "f6" (Inst.chain_focus_forms_of piece);
            if !Inst.chain_focus_push_witnesses then
              focused "f15" (Inst.chain_focus_forms_of ~pushed_only:true piece);
            if !Inst.chain_assoc_match_forms then
              focused "f7" (Inst.assoc_match_forms_of piece);
            if !Inst.drop_array_hypotheses then
              match Inst.drop_array_hypotheses_form piece with
              | Some d ->
                  printf "   form 5 (array hypotheses dropped)\n";
                  cur := tag ^ ".f5";
                  dump "5drop" d;
                  form_stats "drop_hyps" d;
                  form_line ~clause:ci ~tag ~form:"f5" ~final:(size d) d
              | None -> printf "   form 5 (array hypotheses dropped): none to drop\n")))));
  List.iter
    (List.sort (Hashtbl.to_alist clause_max) ~compare:(fun (a, _) (b, _) ->
         Int.compare a b))
    ~f:(fun (c, m) -> printf "CLAUSEMAX %d %d\n" c m);
  printf "DONE\n"
