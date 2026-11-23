(* Per input: what the true-precondition probe would solve (the default
 * reading: the witness-causing unknowns defined as [true], beside the
 * unknowns the forced-true reading defined), with no solve.  Prints one line
 * per file,
 *   "TP <witness> <forced> <only-forced> <pvars> <pvars'> <constraints> <constraints'> <names> <file>"
 * where <witness> counts the witness-causing unknowns alone, <forced> the
 * forced-true ones (decided as the solver decides them, by Z3 validity
 * questions of 1 s each: the only solver use), <only-forced> is 1 when the
 * probe would define nothing beyond the forced ones (its problem is then the
 * process's own, [probes.true_precondition.skip_forced_only]) and 0 otherwise,
 * the primed counts are the probe's problem's and the unprimed the problem's
 * as given; or "TP err <file>" when the file cannot be read.  A file with
 * nothing to define is one the probe's copy leaves at once.
 *   dune build test/true_precondition_census.exe && ./_build/default/test/true_precondition_census.exe FILE... *)

open Core

let () =
  Array.iteri (Sys.get_argv ()) ~f:(fun i file ->
      if i > 0 then
        (* the solver reads the file as given first, which registers its
           definitions; the probe's read comes after it *)
        match
          PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true
            ~skolem_pred:true file
        with
        | exception exn_ when not (Common.Timer.is_async exn_) ->
            printf "TP err %s (%s)\n%!" file
              (String.prefix (Exn.to_string exn_) 200)
        | given -> (
            let valid phi =
              (not (Z3Smt.Z3interface.may_not_return phi))
              &&
              match
                Z3Smt.Z3interface.check_valid ~id:None ~timeout:(Some 1000)
                  (Ast.LogicOld.get_fenv ()) phi
              with
              | `Valid -> true
              | _ -> false
            in
            let names l = List.map !l ~f:Ast.Ident.name_of_tvar in
            let witness = ref [] and forced = ref [] and defined = ref [] in
            match
              ignore
                (PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true
                   ~skolem_pred:true ~define_true_witness_causing:true
                   ~defined_true:witness file);
              ignore
                (PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true
                   ~skolem_pred:true ~define_forced_true:valid
                   ~defined_true:forced file);
              PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true
                ~skolem_pred:true ~define_true_names:(names forced)
                ~define_true_witness_causing:true ~defined_true:defined file
            with
            | probe ->
                printf "TP %d %d %d %d %d %d %d %s %s\n%!"
                  (List.length !witness) (List.length !forced)
                  (Bool.to_int
                     (PCSatCommon.TruePrecondition.only_forced
                        ~forced:(names forced) (names defined)))
                  (PCSP.Problem.num_pvars given)
                  (PCSP.Problem.num_pvars probe)
                  (PCSP.Problem.num_constrs given)
                  (PCSP.Problem.num_constrs probe)
                  (match names defined with
                  | [] -> "-"
                  | l -> String.concat ~sep:"," l)
                  file
            | exception exn_ when not (Common.Timer.is_async exn_) ->
                printf "TP err %s (%s)\n%!" file
                  (String.prefix (Exn.to_string exn_) 200)))
