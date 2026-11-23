(* Parse-only, per input: how many unknowns the lower-bound probe would relax
 * (the default reading: the witness-causing unknowns, two rounds), with no
 * solver asked.  A file with none is one the probe is not tried on, so a
 * setting that changes only the probe's run cannot act there.  Prints one line
 * per file, "LB <count> <file>", or "LB err <file>" when the file cannot be
 * read.
 *   dune build test/lower_bound_census.exe && ./_build/default/test/lower_bound_census.exe FILE... *)

open Core

let () =
  Array.iteri (Sys.get_argv ()) ~f:(fun i file ->
      if i > 0 then
        let relaxed = ref [] in
        (* the solver reads the file as given first, which registers its
           definitions; the probe's read comes after it *)
        (try
           ignore
             (PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true
                ~skolem_pred:true file)
         with exn_ when not (Common.Timer.is_async exn_) ->
           printf "FIRST err %s\n%!" (String.prefix (Exn.to_string exn_) 200));
        match
          PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true
            ~skolem_pred:true ~lower_bound_witness_causing:true
            ~lower_bound_rounds:2 ~relaxed file
        with
        | _ -> printf "LB %d %s\n%!" (List.length !relaxed) file
        | exception exn_ when not (Common.Timer.is_async exn_) ->
            printf "LB err %s (%s)\n%!" file
              (String.prefix (Exn.to_string exn_) 200))
