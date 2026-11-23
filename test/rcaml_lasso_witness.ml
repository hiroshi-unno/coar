(* Does the check of a looping-run witness ([RCaml.ConcreteEval.check_lasso])
   accept the witnesses the search produces and reject corrupted ones?

   For each input (default: five programs of benchmarks/OCaml/temporal/simple
   with a termination assertion, two of which diverge by a looping run and
   three of which terminate), the program is read as RCaml reads it, and the
   looping-run search ([find_violation] with the externals admitted by their
   annotations) is run on each assertion:
   - a diverging input must yield a witness, the check must accept it, and
     every mutant of it must be rejected: a choice replaced by another legal
     value and by a value of the wrong type, a choice appended to the loop,
     the stem and the loop boundary shifted, the line, the argument and the
     loop's step count changed;
   - a terminating input must yield no witness.
   Run from the repository root.  Prints one FAIL line per violation and ends
   with "DONE files=N witnesses=W accepted=A mutants=M rejected=R fails=K". *)
open Core
module CE = RCaml.ConcreteEval

let rcaml_config =
  match
    Yojson.Safe.from_file
      "config/solver/rcaml_temp_eff_muval_loop_witness.json"
  with
  | `List [ _; json ] -> Result.ok_or_failwith (RCaml.Config.of_yojson json)
  | _ -> failwith "expected an RCaml configuration"

module Cgen = RCaml.Cgen.Make (struct
  let config = rcaml_config
end)

let fails = ref 0

let fail fmt =
  ksprintf
    (fun s ->
      incr fails;
      print_endline ("FAIL " ^ s))
    fmt

let dir = "benchmarks/OCaml/temporal/simple/"

let default_inputs =
  [
    (dir ^ "recursive_callee_diverges_invalid.ml", true);
    (dir ^ "nondet_choice_then_loop_invalid.ml", true);
    (dir ^ "recursive_callee_terminates_valid.ml", false);
    (dir ^ "repeated_returning_call_terminates_valid.ml", false);
    (dir ^ "write_between_equal_calls_terminates_valid.ml", false);
  ]

(* every corrupted copy of [w], with a name; each is a different claim from
   [w]'s, so none may pass the check *)
let mutants (w : CE.lasso_witness) =
  let n = List.length w.w_choices in
  let replace i v = List.mapi w.w_choices ~f:(fun j u -> if i = j then v else u) in
  let other_value = function
    | CE.VInt z -> CE.VInt (if Z.equal z Z.zero then Z.one else Z.zero)
    | CE.VBool b -> CE.VBool (not b)
    | v -> v
  in
  let wrong_type = function CE.VBool _ -> CE.VInt Z.zero | _ -> CE.VBool true in
  List.concat
    [
      List.concat_map (List.range 0 n) ~f:(fun i ->
          [
            ( sprintf "choice %d replaced" (i + 1),
              { w with w_choices = replace i (other_value (List.nth_exn w.w_choices i)) } );
            ( sprintf "choice %d of the wrong type" (i + 1),
              { w with w_choices = replace i (wrong_type (List.nth_exn w.w_choices i)) } );
          ]);
      [
        ( "a choice appended to the loop",
          { w with w_choices = w.w_choices @ [ CE.VInt Z.zero ]; w_loop = w.w_loop + 1 } );
        ("line + 1", { w with w_line = w.w_line + 1 });
        ("argument changed", { w with w_arg = w.w_arg ^ "0" });
        ("loop steps + 1", { w with w_steps = w.w_steps + 1 });
        ("loop steps - 1", { w with w_steps = w.w_steps - 1 });
      ];
      (if w.w_loop > 0 then
         [ ("stem + 1, loop - 1", { w with w_stem = w.w_stem + 1; w_loop = w.w_loop - 1 }) ]
       else []);
      (if w.w_stem > 0 then
         [ ("stem - 1, loop + 1", { w with w_stem = w.w_stem - 1; w_loop = w.w_loop + 1 }) ]
       else []);
    ]

let () =
  let args = List.tl_exn (Array.to_list (Sys.get_argv ())) in
  let inputs =
    if List.is_empty args then default_inputs
    else
      (* a named input is expected to diverge when its name says invalid *)
      List.map args ~f:(fun f -> (f, String.is_suffix f ~suffix:"_invalid.ml"))
  in
  let witnesses = ref 0 and accepted = ref 0 in
  let nmutants = ref 0 and rejected = ref 0 in
  List.iter inputs ~f:(fun (file, diverges) ->
      (match Cgen.from_ml_file rcaml_config.cgen_config file with
      | Ok _ -> ()
      | Error e -> fail "%s: not read (%s)" file (Error.to_string_hum e));
      let program = Option.value_exn !Cgen.typed_program in
      let lasso name =
        CE.admitted_by_annotation (Hashtbl.find Cgen.rtype_annotations name)
      in
      let specs = Hashtbl.to_alist Cgen.assertion_specs in
      if List.is_empty specs then fail "%s: no assertion" file;
      List.iter specs ~f:(fun (info, (tvar, rty)) ->
          let fname = Ast.Ident.name_of_tvar tvar in
          match CE.find_violation ~lasso ~program ~fname ~rty () with
          | Error why -> fail "%s %s: no run searched (%s)" file info why
          | Ok { witness = None; _ } ->
              if diverges then fail "%s %s: no witness found" file info
          | Ok { witness = Some w; _ } -> (
              incr witnesses;
              if not diverges then
                fail "%s %s: a witness on a terminating program" file info;
              (match CE.check_lasso ~lasso ~program ~fname ~rty w with
              | Ok () -> incr accepted
              | Error why -> fail "%s %s: witness rejected (%s)" file info why);
              List.iter (mutants w) ~f:(fun (name, m) ->
                  incr nmutants;
                  match CE.check_lasso ~lasso ~program ~fname ~rty m with
                  | Ok () -> fail "%s %s: mutant accepted (%s)" file info name
                  | Error why ->
                      incr rejected;
                      printf "rejected %s %s: %s -- %s\n" (Filename.basename file)
                        info name why))));
  printf "DONE files=%d witnesses=%d accepted=%d mutants=%d rejected=%d fails=%d\n"
    (List.length inputs) !witnesses !accepted !nmutants !rejected !fails;
  exit (if !fails = 0 then 0 else 1)
