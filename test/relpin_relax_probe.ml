(* Census, not a check: what the early relation pin's relaxations cost per
 * clause and piece.  The input is read and preprocessed as the constraint
 * solver does (preprocessor configuration [config/pcsat/preprocessor/enable.json]
 * unless given), the ladder switches are set from the shipped coordinator
 * configuration, and for every piece of every clause that has a Boolean-valued
 * array among its free variables the first relaxation ([instantiate_deep] of
 * the piece, negated) is built step by step: printed are the piece's size, the
 * relaxation's size and CPU time ([ScalarPin.inst_relaxation]), and with
 * PROBE_OLD=1 also the size before the final simplification and after it when
 * reads over concatenations are split (as the relaxation did before), with
 * PROBE_STEPS=1 every step's size and CPU time, and with PROBE_CLAUSE=<i> only
 * that clause.  No solver is asked by the relaxation.  With PROBE_SEQPIN=1,
 * instead, the sequence-length pin's shapes per clause and the outcome of the
 * cheap-first shape test ([SeqPin.cheap_first]) on the whole problem.
 *   ./_build/default/test/relpin_relax_probe.exe FILE.smt2 [PREPROCESSOR.json] *)
open Core
open Ast
open Ast.LogicOld
module Inst = PCSatCommon.SeqInstantiation

let cpu () = Core_unix.(let t = times () in t.tms_utime +. t.tms_stime)

let () =
  let args = Sys.get_argv () in
  let file = args.(1) in
  let pre_cfg =
    if Array.length args > 2 then args.(2)
    else "./config/pcsat/preprocessor/enable.json"
  in
  let pcsp =
    PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true
      ~skolem_pred:true file
  in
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
  (let module Coord = Coordination.Coordinator in
   match
     Coord.Config.load_ext_file
       (Common.Util.ExtFile.Filename "./config/pcsat/coordinator/tbq_ar.json")
   with
   | Ok (Common.Util.ExtFile.Instance c) -> Coord.LadderSwitches.set c
   | Ok _ -> failwith "coordinator configuration not an instance"
   | Error e -> failwith (Error.to_string_hum e));
  let clauses =
    Set.to_list @@ ClauseSetOld.to_formulas
    @@ ClauseSet.to_old_clause_set Map.Poly.empty
    @@ PCSP.Problem.clauses_of pcsp
  in
  printf "clauses: %d\n%!" (List.length clauses);
  (* PROBE_SEQPIN=1: the sequence-length pin's shapes instead, per clause:
     its size, its quantifiers, its free sequences, the size of its
     length-guess relaxation, and the size and quantifiers of its negation
     pinned to length 0 before and after simplification (the measure of
     [SeqPin.cheap_first]); then what [SeqPin.cheap_first] gives for the
     whole problem and for each clause alone *)
  if Option.is_some (Sys.getenv "PROBE_SEQPIN") then (
    let module S = PCSatCommon.SeqPin in
    let cheap cs =
      match S.cheap_first cs with
      | `Not_applicable -> "not-applicable"
      | `Too_large n -> sprintf "too-large(%d)" n
      | `Ask q ->
          sprintf "ask(%d)" (Formula.ast_size (Evaluator.simplify q))
    in
    printf "unknowns: %d\n%!" (Map.Poly.length (PCSP.Problem.senv_of pcsp));
    List.iteri clauses ~f:(fun i c ->
        let size_opt = Option.value ~default:"-" in
        let size_opt' = Option.value_map ~default:"-" ~f:Int.to_string in
        printf
          "seqpin %d: clause=%d quantifiers=%d seqs=%d relaxation=%s \
           pinned0=%s cheap=%s\n%!"
          i (Formula.ast_size c)
          (Formula.number_of_quantifiers c)
          (List.length (S.free_sequences c))
          (size_opt'
             (Option.map (S.length_guess_query [ c ]) ~f:(fun (q, _) ->
                  Formula.ast_size q)))
          (size_opt
             (Option.map (S.strengthened_negation ~length:0 [ c ])
                ~f:(fun q ->
                  let q' = Evaluator.simplify q in
                  sprintf "%d/%d,simp=%d/%d" (Formula.ast_size q)
                    (Formula.number_of_quantifiers q) (Formula.ast_size q')
                    (Formula.number_of_quantifiers q'))))
          (cheap [ c ]));
    printf "seqpin all clauses: %s (bound %d)\n%!" (cheap clauses)
      S.cheap_max_size;
    exit 0);
  let only =
    Option.map (Sys.getenv "PROBE_CLAUSE") ~f:Int.of_string
  in
  List.iteri clauses ~f:(fun i c ->
      if Option.value_map only ~default:true ~f:(Int.equal i) then
        let pieces = Inst.pieces (Evaluator.simplify (Formula.nnf_of c)) in
        List.iteri pieces ~f:(fun j piece ->
            match PCSatCommon.ScalarPin.free_vars piece with
            | None -> printf "%d.%d: no free vars\n%!" i j
            | Some vars ->
                let rel =
                  List.exists vars ~f:(fun (_, s) ->
                      Option.is_some (PCSatCommon.RelationPin.relation_arity s))
                in
                if not rel then printf "%d.%d: relation-free\n%!" i j
                else
                  if Option.is_some (Sys.getenv "PROBE_STEPS") then (
                    let step name f x =
                      let t = cpu () in
                      let y = f x in
                      printf "  %d.%d %s: %d (%.2fs)\n%!" i j name
                        (Formula.ast_size y) (cpu () -. t);
                      y
                    in
                    let a =
                      step "seq" (fun p -> Inst.right_nest_concats (Inst.instantiate p)) piece
                    in
                    let a = step "nnf+simplify" (fun p -> Evaluator.simplify (Formula.nnf_of p)) a in
                    let a = step "int" (Inst.instantiate_int ~equated:false ~nested:false) a in
                    let a = step "split" Inst.split_prefixes a in
                    let _ = step "simplify-without-rewrite" Evaluator.simplify a in
                    let b = step "rewrite" Evaluator.rewrite_seq_read_over_concat a in
                    let _ = step "simplify" Evaluator.simplify b in
                    ());
                  let t = cpu () in
                  let r = PCSatCommon.ScalarPin.inst_relaxation piece in
                  printf "%d.%d: relaxation=%d qf=%b (%.2fs)\n%!" i j
                    (Formula.ast_size r) (Formula.is_quantifier_free r) (cpu () -. t);
                  if Option.is_none (Sys.getenv "PROBE_OLD") then () else
                  let t0 = cpu () in
                  let u = Inst.instantiate_deep_unsimplified piece in
                  let t1 = cpu () in
                  printf "%d.%d: piece=%d unsimplified=%d (%.2fs)\n%!" i j
                    (Formula.ast_size piece) (Formula.ast_size u) (t1 -. t0);
                  let s = Evaluator.simplify u in
                  let t2 = cpu () in
                  printf "%d.%d: simplified=%d (%.2fs)\n%!" i j
                    (Formula.ast_size s) (t2 -. t1)))
