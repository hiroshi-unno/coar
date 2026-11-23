(* Parse-only census, per input: the candidate definitions the upper-bound
 * definition probe would try for each witness-causing unknown, strongest
 * first, and which of them the lower bound refutes (each such check one Z3
 * validity question asked in a forked copy killed at 5 s).  Prints the candidates and one line
 * "UB <targets> <candidates kept> <file>" per file, or "UB err <file>", each
 * after a line "UBT <first read s> <probe read s> <file>": the wall time of
 * the reading as given and of the probe's reading (its candidate filter
 * included), the reading every [.smt2] input pays with the probe on.  With
 * [UB_QUIET] set the reader's trace (the candidates among it) is not printed,
 * which is what makes the times those of the solver's reading.
 *   dune build test/upper_bound_defs.exe && ./_build/default/test/upper_bound_defs.exe FILE... *)

open Core

let parser_close_scope_tests check =
  let open Core in
  let open Ast in
  let open Ast.LogicOld in
  let x = Ident.Tvar "audit_close_head_x" in
  let y = Ident.Tvar "audit_close_head_y" in
  let vx = Term.mk_var x T_int.SInt and vy = Term.mk_var y T_int.SInt in
  let app h = Term.mk_fvar_app h [ T_int.SInt ] T_bool.SBool [ T_int.zero () ] in
  let reads_x = Formula.eq (app x) (T_bool.make true) in
  let pins = [ Formula.eq (app x) (T_bool.make false);
               Formula.eq (app y) (T_bool.make true) ] in
  let result phis =
    Z3Smt.Z3interface.check_sat ~timeout:(Some 1000) ~fresh_solver:true
      ~id:None (FunEnv.mk_empty ()) phis
  in
  let unsat = function `Unsat -> true | _ -> false in
  let sat = function `Sat _ -> true | _ -> false in
  let close bound conds =
    PCSP.Parser.close_existential
      ~split_secs:(ref 0.) ~elim_secs:(ref 0.) ~simplify_secs:(ref 0.) bound conds
  in
  let manual_original =
    Formula.mk_exists [ (x, T_int.SInt) ]
      (Formula.mk_and (Formula.eq vx vy) reads_x)
  in
  check "parser close: original is false in pinned background"
    (unsat (result (manual_original :: pins)));
  let p = Ident.Tvar "audit_close_boolean_alias" in
  let alias = Formula.mk_atom (Atom.mk_pvar_app (Ident.tvar_to_pvar p) [] []) in
  let false_alias = Formula.mk_neg alias in
  let old = !(PCSP.Parser.lower_bound_one_point_incremental) in
  Exn.protect
    ~finally:(fun () -> PCSP.Parser.lower_bound_one_point_incremental := old)
    ~f:(fun () ->
      List.iter [ false; true ] ~f:(fun incremental ->
        PCSP.Parser.lower_bound_one_point_incremental := incremental;
        let tag = if incremental then "incremental" else "rescan" in
        List.iter [ "variable", vy; "numeral", T_int.zero () ]
          ~f:(fun (kind, actual) ->
            check ("parser close " ^ tag ^ ": independent head preserved, " ^ kind)
              (try
                 let rewritten =
                   close [ (x, T_int.SInt) ] [ Formula.eq vx actual; reads_x ]
                 in
                 unsat (result (rewritten :: pins))
               with exn when not (Common.Timer.is_async exn) -> false));
        check ("parser close " ^ tag ^ ": Boolean point updates predicate alias")
          (try
             let rewritten = close [ (p, T_bool.SBool) ]
               [ Formula.eq (Term.mk_var p T_bool.SBool) (T_bool.make false); alias ] in
             unsat (result [ rewritten ])
           with exn when not (Common.Timer.is_async exn) -> false);
        check ("parser close " ^ tag ^ ": Boolean alias stays existentially bound")
          (try
             let rewritten = close [ (p, T_bool.SBool) ] [ alias ] in
             sat (result [ false_alias; rewritten ])
           with exn when not (Common.Timer.is_async exn) -> false)))

let () =
  if Array.exists (Sys.get_argv ()) ~f:(String.equal "--close-scope-only") then (
    let ok = ref 0 and bad = ref 0 in
    let check label passed =
      if passed then incr ok
      else (incr bad; printf "FAIL %s\n%!" label)
    in
    parser_close_scope_tests check;
    printf "parser_close_scope: %d ok, %d failed\n%!" !ok !bad;
    exit (if !bad = 0 then 0 else 1));
  if Option.is_some (Sys.getenv "UB_PHASES") then Common.PhaseTime.enable ();
  Array.iteri (Sys.get_argv ()) ~f:(fun i file ->
      if i > 0 then (
        (* the solver reads the file as given first, which registers its
           definitions; the probe's read comes after it *)
        let t0 = Common.Clock.now_s () in
        (try
           ignore
             (PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true
                ~skolem_pred:true file)
         with exn_ when not (Common.Timer.is_async exn_) ->
           printf "FIRST err %s\n%!" (String.prefix (Exn.to_string exn_) 200));
        let refuted phi =
          Option.value ~default:false
          @@ PCSatCommon.ForkedQuery.run ~ms:5000 (fun () ->
                 match
                   Z3Smt.Z3interface.check_valid ~id:None ~timeout:(Some 4000)
                     (Ast.LogicOld.get_fenv ()) phi
                 with
                 | `Invalid _ -> true
                 | _ -> false)
        in
        let quiet = Option.is_some (Sys.getenv "UB_QUIET") in
        let defined = ref [] and count = ref 0 in
        let t1 = Common.Clock.now_s () in
        let timing () =
          printf "UBT %.2f %.2f %s\n%!" (t1 -. t0) (Common.Clock.now_s () -. t1)
            file
        in
        match
          PCSP.Parser.from_smt2_file
            ~print:(fun s -> if not quiet then printf "%s\n%!" (Lazy.force s))
            ~inline:true ~skolem_pred:true
            ~define_upper_bound:(0, refuted) ~upper_bound_defined:defined
            ~upper_bound_count:count file
        with
        | _ ->
            timing ();
            printf "UB %d %d %s\n%!" (List.length !defined) !count file
        | exception exn_ when not (Common.Timer.is_async exn_) ->
            timing ();
            printf "UB err %s (%s)\n%!" file
              (String.prefix (Exn.to_string exn_) 300)))
