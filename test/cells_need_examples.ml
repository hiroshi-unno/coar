(* Is a synthesizer configuration with cell columns in its array template
 * ([cells.number_of_cells_per_array > 0]) and no example expansion
 * ([celled_examples = 0]) refused when it is read, with an error naming both
 * fields, while the shipped celled configuration, the same configuration with
 * cells off, and an expansion without cells are accepted?  Without the
 * refusal the combination reads, and the first candidate's conversion raises
 * "failed to convert term" within seconds.
 *
 * Build and run from the repository root with
 *   dune build test/cells_need_examples.exe && ./_build/default/test/cells_need_examples.exe
 * Expected output: "N ok, 0 violations". *)
open Core
module ST = Synthesis.SolutionTemplate

let ok = ref 0
let bad = ref 0

let check what cond =
  if cond then incr ok
  else (
    incr bad;
    printf "VIOLATION: %s\n%!" what)

let celled_file = "./config/pcsat/synthesizer/tbq_ar_cellguard_wide.json"
let cell_free_template = "./config/pcsat/template/predicate_arrays_template_thr.json"

(* the [solution_template] object of a Template synthesizer file *)
let solution_template json =
  match json with
  | `Assoc fields -> (
      match List.Assoc.find fields ~equal:String.equal "synthesizer" with
      | Some (`List [ _; `Assoc s ]) -> (
          match List.Assoc.find s ~equal:String.equal "solution_template" with
          | Some st -> st
          | None -> failwith "no solution_template")
      | _ -> failwith "no Template strategy")
  | _ -> failwith "not an object"

let set key value = function
  | `Assoc fields ->
      `Assoc
        ((key, value)
        :: List.filter fields ~f:(fun (k, _) -> not (String.equal k key)))
  | _ -> failwith "not an object"

let read json =
  match ST.Config.of_yojson json with
  | Error e -> Or_error.error_string e
  | Ok cfg -> ST.Config.instantiate_ext_files cfg

let base = solution_template (Yojson.Safe.from_file celled_file)

let () =
  check "the shipped celled configuration is accepted"
    (Result.is_ok (read base));
  (match read (set "celled_examples" (`Int 0) base) with
  | Ok _ -> check "cells with celled_examples = 0 are refused" false
  | Error e ->
      let msg = Error.to_string_hum e in
      check "the refusal names number_of_cells_per_array"
        (String.is_substring msg ~substring:"number_of_cells_per_array");
      check "the refusal names celled_examples"
        (String.is_substring msg ~substring:"celled_examples"));
  let cell_free =
    set "predicate_template"
      (`List [ `String "Arrays"; `List [ `String "Filename"; `String cell_free_template ] ])
      base
  in
  check "no cells and celled_examples = 0 is accepted"
    (Result.is_ok (read (set "celled_examples" (`Int 0) cell_free)));
  check "an expansion without cells is accepted" (Result.is_ok (read cell_free));
  printf "%d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
