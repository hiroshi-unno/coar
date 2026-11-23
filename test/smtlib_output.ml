(* Serializer cleanup must preserve SMT symbols and string values.  In addition
   to lexical controls, ask Z3 about both the source and the actual PCSP printer
   output, so consistently renaming two distinct inputs into one cannot pass. *)
open Core

let checks = ref 0
let failures = ref 0

let check name passed =
  incr checks;
  if not passed then (
    incr failures;
    printf "FAIL %s\n" name)

let lexical name input expected =
  let actual = Common.Smtlib.strip_annotations input in
  check name (String.equal actual expected);
  check (name ^ " is idempotent")
    (String.equal actual (Common.Smtlib.strip_annotations actual))

let status text =
  let ctx = Z3.mk_context [] in
  let solver = Z3.Solver.mk_simple_solver ctx in
  let params = Z3.Params.mk_params ctx in
  Z3.Params.add_int params (Z3.Symbol.mk_string ctx "timeout") 3000;
  Z3.Solver.set_parameters solver params;
  (* Z3's HORN logic excludes String even though its general SMT engine handles
     these first-order formulas.  Change only the theory selector for this oracle. *)
  Z3.Solver.from_string solver
    (String.substr_replace_all text ~pattern:"(set-logic HORN)"
       ~with_:"(set-logic ALL)");
  Z3.Solver.check solver []

let printer_case name file expected =
  let source = In_channel.read_all file in
  check (name ^ " source oracle") Stdlib.(status source = expected);
  List.iter [ false; true ] ~f:(fun add_missing_forall ->
      Ast.LogicOld.set_dtenv @@ Ast.LogicOld.DTEnv.mk_empty ();
      Ast.LogicOld.set_fenv @@ Ast.LogicOld.FunEnv.mk_empty ();
      let pcsp =
        PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true file
      in
      let printed_text =
        Printer.Smtlib2.of_pcsp ~id:None ~add_missing_forall pcsp
      in
      let oracle_text =
        if not add_missing_forall then printed_text
        else
          (* This Hoice compatibility option deliberately writes empty forall
             binders, which native Z3's standard reader rejects.  Check that the
             actual exported text reads back through CoAR, then ask the native
             oracle about its canonical standard export.  The default output
             above is always checked directly, without this normalization. *)
          let path = Filename_unix.temp_file "smtlib_output_hoice" ".smt2" in
          Exn.protect
            ~finally:(fun () -> Sys_unix.remove path)
            ~f:(fun () ->
              Out_channel.write_all path ~data:printed_text;
              Ast.LogicOld.set_dtenv @@ Ast.LogicOld.DTEnv.mk_empty ();
              Ast.LogicOld.set_fenv @@ Ast.LogicOld.FunEnv.mk_empty ();
              let reparsed =
                PCSP.Parser.from_smt2_file
                  ~print:(fun _ -> ())
                  ~inline:true path
              in
              Printer.Smtlib2.of_pcsp ~id:None reparsed)
      in
      check
        (sprintf "%s printer %s oracle" name
           (if add_missing_forall then "Hoice via CoAR readback"
            else "default direct"))
        Stdlib.(status oracle_text = expected))

let quoted_assertion_control label symbol =
  let path = Filename_unix.temp_file "smtlib_assertion_symbol" ".smt2" in
  Exn.protect
    ~finally:(fun () -> Sys_unix.remove path)
    ~f:(fun () ->
      Out_channel.write_all path
        ~data:
          (sprintf
             "(set-logic HORN)\n\
              (declare-fun %s (Int) Bool)\n\
              (assert (%s 0))\n\
              (check-sat)\n"
             symbol symbol);
      try
        printer_case label path Z3.Solver.SATISFIABLE;
        Ast.LogicOld.set_dtenv (Ast.LogicOld.DTEnv.mk_empty ());
        Ast.LogicOld.set_fenv (Ast.LogicOld.FunEnv.mk_empty ());
        let pcsp =
          PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true path
        in
        let printed =
          Printer.Smtlib2.of_pcsp ~id:None ~add_missing_forall:true pcsp
        in
        check
          (label ^ " preserves complete identifier")
          (String.is_substring printed ~substring:symbol)
      with exn when not (Common.Timer.is_async exn) ->
        check (label ^ " serializer completes") false)

let () =
  lexical "annotation wrapper" "(assert (! (P 0) :weight 3))" "(assert (P 0))";
  lexical "multiline annotation"
    "(assert (!\n  (P 0)\n  :weight 3\n  :pattern ((P 0))))" "(assert (P 0))";
  lexical "nested annotation"
    "(assert (! (and (! P :named inner) Q) :named outer))" "(assert (and P Q))";
  lexical "quoted symbol" "(assert (! (|P(! X| |x :weight 3)|) :weight 3))"
    "(assert (|P(! X| |x :weight 3)|))";
  lexical "string contents" "(assert (! (P \"(! :weight 3)\") :weight 3))"
    "(assert (P \"(! :weight 3)\"))";
  lexical "doubled quotes and bars in string"
    "(assert (! (P \"a\"\"|(! b\") :weight 3))" "(assert (P \"a\"\"|(! b\"))";
  lexical "quoted exclamation is a symbol" "(|!| P :weight 3)"
    "(|!| P :weight 3)";
  lexical "comments are not expressions"
    "; (! ignored\n(assert (! P ; ) ignored\n :weight 3))\n"
    "; (! ignored\n(assert P)\n";
  lexical "annotation-free whitespace"
    "(declare-fun |P(! X| (String) Bool)\n(assert (P \"(! data\"))\n"
    "(declare-fun |P(! X| (String) Bool)\n(assert (P \"(! data\"))\n";
  check "query removal respects exact symbol boundaries"
    (String.equal
       (Common.Smtlib.eliminate_query ~name:"__query__"
          "(declare-fun __query__ () Bool)\n\
           (assert (=> (P__query__Q \"__query__\") |__query__|))")
       "\n(assert (=> (P__query__Q \"__query__\") false))");
  check "a quoted query name cannot match a string token"
    (String.equal
       (Common.Smtlib.eliminate_query ~name:"\"q\""
          "(declare-fun |\"q\"| () Bool)\n(assert (P \"q\" |\"q\"|))")
       "\n(assert (P \"q\" false))");
  List.iter
    [
      ("query substring", "printer_query_substring_sat.smt2");
      ("quoted annotation", "quoted_identifier_annotation_sat.smt2");
      ("string annotation", "printer_string_annotation_sat.smt2");
      ("string query", "printer_string_query_sat.smt2");
      ("occupied helper names", "query_helper_names_taken_sat.smt2");
    ]
    ~f:(fun (name, basename) ->
      printer_case name
        ("benchmarks/CHC/simple/" ^ basename)
        Z3.Solver.SATISFIABLE);
  let path = Filename_unix.temp_file "smtlib_output_unsat" ".smt2" in
  Exn.protect
    ~finally:(fun () -> Sys_unix.remove path)
    ~f:(fun () ->
      Out_channel.write_all path
        ~data:
          "(set-logic HORN)\n\
           (declare-fun P () Bool)\n\
           (assert P)\n\
           (assert (not P))\n\
           (check-sat)\n";
      printer_case "false goal retains contradiction" path
        Z3.Solver.UNSATISFIABLE);
  quoted_assertion_control "LF command-like identifier"
    "|rel\n(assert true)\nrest|";
  quoted_assertion_control "CRLF command-like identifier"
    "|rel\r\n(assert true)\r\nrest|";
  quoted_assertion_control "ordinary quoted identifier" "|rel space|";
  List.iter
    [
      ( "encoded spelling in string",
        "(declare-fun P (String) Bool)\n\
         (assert (P \"#dt_61\"))\n\
         (assert (not (P \"a\")))\n" );
      ( "encoded uninterpreted spelling in string",
        "(declare-fun P (String) Bool)\n\
         (assert (P \"#sus_28696e7429\"))\n\
         (assert (not (P \"Int\")))\n" );
      ( "encoded predicate avoids existing target",
        "(declare-fun |#dt_61| () Bool)\n\
         (declare-fun a () Bool)\n\
         (assert |#dt_61|)\n\
         (assert (not a))\n" );
      ( "encoded suffix avoids existing target",
        "(declare-fun |cons@#dt_61| () Bool)\n\
         (declare-fun |cons@a| () Bool)\n\
         (assert |cons@#dt_61|)\n\
         (assert (not |cons@a|))\n" );
    ]
    ~f:(fun (name, body) ->
      let path = Filename_unix.temp_file "smtlib_sort_names" ".smt2" in
      Exn.protect
        ~finally:(fun () -> Sys_unix.remove path)
        ~f:(fun () ->
          Out_channel.write_all path
            ~data:("(set-logic HORN)\n" ^ body ^ "(check-sat)\n");
          printer_case name path Z3.Solver.SATISFIABLE));
  printf "smtlib_output: %d checks, %d failures\n" !checks !failures;
  if !failures > 0 then exit 1
