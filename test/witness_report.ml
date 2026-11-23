open Core

let () =
  let module W = PCSat.WitnessChecker in
  List.iter ["ordinary reason"; "symbol \"quoted\""; "path \\tmp\\x";
             "line one\nsat\nline three"; "tab\tand\rcarriage"] ~f:(fun msg ->
      let report = W.add (W.add W.empty (W.Unchecked msg)) (W.Failed msg) in
      let text = W.str_of_report "sat" report in
      match Sexp.of_string text with
      | Sexp.List [ Atom "sat-check"; List [Atom "passed"; Atom "0"];
                    List [Atom "unchecked"; Atom "1"]; List [Atom "failed"; Atom "1"];
                    List [Atom "unchecked"; Atom why; Atom "1"];
                    List [Atom "FAILED"; Atom failure] ] ->
          assert (String.equal why msg && String.equal failure msg);
          assert (not (List.mem (String.split_lines text) "sat" ~equal:String.equal))
      | _ -> failwith "report shape changed");
  print_endline "5 diagnostic strings round-trip without verdict-line injection"
