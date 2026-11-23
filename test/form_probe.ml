(* A measurement tool, not a check: reads an SMT-LIB file whose assertions are
   the negation of a validity question (the form the ladder's question dump
   writes as [qN_native.smt2]), sets the zero-unknown ladder's switches from the
   default coordinator configuration, and for every piece of the question asks
   the piece and each of its matched-instance forms ([word_forms]) natively, one
   line per form with its size, whether it is quantifier-free, the answer and the
   seconds.  With DUMP=prefix every asked form is written as [prefix_N.smt2] (the
   negation, as the solver receives it).  TIMEOUT=n is the per-ask budget in ms
   (default 10000).  FAIR=1 turns [SeqInstantiation.goal_directed_instances] on;
   NNF=1 splits the question into pieces as the zero-unknown ladder does (of
   its simplified negation normal form) rather than as written.

     form_probe.exe IN *)
open Core
open Ast.LogicOld
module Z3i = Z3Smt.Z3interface
module Coord = Coordination.Coordinator
module SI = Coord.NoUnknownSeqInst

let ladder : Coord.Config.t =
  match
    Coord.Config.load_ext_file
      (Common.Util.ExtFile.Filename "./config/pcsat/coordinator/tbq_ar.json")
  with
  | Ok (Common.Util.ExtFile.Instance c) -> c
  | Ok _ -> failwith "the coordinator configuration did not load as an instance"
  | Error e -> failwith (Error.to_string_hum e)

let () =
  match List.tl_exn (Array.to_list (Sys.get_argv ())) with
  | [ inp ] ->
      Coord.LadderSwitches.set ladder;
      Z3i.set_int_to_bv_range true;
      if Option.is_some (Sys.getenv "TWINS") then Z3i.set_int_to_bv_twins true;
      if Option.is_some (Sys.getenv "FAIR") then SI.goal_directed_instances := true;
      if Option.is_some (Sys.getenv "TRACE") then
        SI.clause_trace := (fun m -> eprintf "  [trace] %s\n%!" (Lazy.force m));
      let neg =
        Formula.elim_let
        @@ SMT.Smtlib2.from_smt2_file ~print:(fun _ -> ()) ~inline:true inp
      in
      let phi = Formula.negate neg in
      let timeout =
        Option.value_map (Sys.getenv "TIMEOUT") ~default:10000 ~f:Int.of_string
      in
      let asked = ref 0 in
      let ask c =
        let t = Core_unix.gettimeofday () in
        let run () =
          Z3i.check_valid ~fresh_solver:(Option.is_some (Sys.getenv "FRESH")) ~timeout:(Some timeout) ~id:None (get_fenv ()) c
        in
        let r =
          match Sys.getenv "DUMP" with
          | None -> run ()
          | Some p ->
              incr asked;
              Z3i.with_query_dump (sprintf "%s_f%d" p !asked) run
        in
        let d = Core_unix.gettimeofday () -. t in
        printf "    size %d qf %b words %b: %s in %.2f s\n%!" (Formula.ast_size c)
          (Set.is_empty (Formula.quantified_sort_env_of c))
          (Z3i.reads_int_as_word c)
          (match r with
          | `Valid -> "valid"
          | `Invalid _ -> "invalid"
          | `Unknown s -> "unknown " ^ s
          | `Timeout -> "timeout"
          | _ -> "other")
          d
      in
      let phi =
        if Option.is_some (Sys.getenv "CTX") then
          Ast.Evaluator.elim_onepoint_and_split_binders_contextual phi
        else Ast.Evaluator.elim_onepoint_and_split_binders phi
      in
      (* NNF=1: the pieces as the zero-unknown ladder takes them (of the
         simplified negation normal form) *)
      let ps =
        if Option.is_some (Sys.getenv "NNF") then
          SI.pieces (Ast.Evaluator.simplify (Formula.nnf_of phi))
        else SI.pieces phi
      in
      List.iteri ps ~f:(fun k p ->
          printf "piece %d of %d, size %d\n%!" (k + 1) (List.length ps)
            (Formula.ast_size p);
          let p = SI.prepare_piece p in
          if Option.is_some (Sys.getenv "SHOW") then
            printf "PIECE %s\n%!" (Formula.str_of (Formula.nnf_of p));
          ask p;
          List.iteri (SI.word_forms ~two_rounds_first:true p) ~f:(fun i f ->
              match Lazy.force f with
              | None -> printf "  form %d: not built\n%!" i
              | Some f ->
                  printf "  form %d\n%!" i;
                  let f = Ast.Evaluator.elim_onepoint_and_split_binders f in
                  ask f;
                  if Option.is_some (Sys.getenv "DECIDE") then (
                    let n = ref 0 in
                    let entails l a =
                      incr n;
                      try
                      match
                        Z3i.check_valid ~fresh_solver:(Option.is_some (Sys.getenv "FRESHE")) ~timeout:(Some 1000) ~id:None
                          (get_fenv ()) (Formula.mk_imply l a)
                      with
                      | `Valid -> true
                      | _ -> false
                      with Z3.Error _ -> false
                    in
                    let t = Core_unix.gettimeofday () in
                    let f0 =
                      if Option.is_some (Sys.getenv "CTXF") then
                        Ast.Evaluator.elim_onepoint_and_split_binders_contextual f
                      else f
                    in
                    let f' = PCSatCommon.EntailedAtoms.decide ~entails f0 in
                    printf "  decided (%d entailment questions, %.2f s)\n%!" !n
                      (Core_unix.gettimeofday () -. t);
                    ask f';
                    let t = Core_unix.gettimeofday () in
                    let r =
                      Z3i.check_valid_by_words ~timeout:(Some timeout) ~id:None
                        (get_fenv ()) f'
                    in
                    printf "    words of decided: %s in %.2f s\n%!"
                      (match r with `Valid -> "valid" | _ -> "not proved")
                      (Core_unix.gettimeofday () -. t))))
  | _ ->
      eprintf "usage: form_probe.exe IN\n";
      exit 2
