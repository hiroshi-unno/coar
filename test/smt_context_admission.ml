(* Requesting an SMT-LIB context model must be explicit and include
   original assertions, even when a body constrains an unknown. Internal
   pCSP validity of true stays vacuous over an inconsistent background;
   the file-context request instead refutes its defining equations. *)
open Core

let config =
  CoAR.Solver.Config.load_config "config/solver/spacer.json" |> ok_exn

module Solver = CoAR.Solver.Make (struct
  let config = config
end)

let ok = ref 0
let bad = ref 0
let native_refutation = ref false

let check label require_context_model pcsp expected =
  let old_hook = !Z3Smt.Z3interface.rec_func_decl_hook in
  let registrations = ref 0 in
  (Z3Smt.Z3interface.rec_func_decl_hook :=
     fun ctx name ->
       incr registrations;
       old_hook ctx name);
  let path = Filename_unix.temp_file "context_admission" ".out" in
  Out_channel.flush stdout;
  let saved = Caml_unix.dup Caml_unix.stdout in
  let fd =
    Caml_unix.openfile path [ Caml_unix.O_WRONLY; Caml_unix.O_TRUNC ] 0o600
  in
  let result =
    Exn.protect
      ~finally:(fun () ->
        Out_channel.flush stdout;
        Caml_unix.dup2 saved Caml_unix.stdout;
        Caml_unix.close saved;
        Caml_unix.close fd;
        Z3Smt.Z3interface.rec_func_decl_hook := old_hook)
      ~f:(fun () ->
        Caml_unix.dup2 fd Caml_unix.stdout;
        if require_context_model then
          Solver.solve_pcsp ~require_context_model pcsp
        else Solver.solve_pcsp pcsp)
  in
  let output = In_channel.read_all path in
  Sys_unix.remove path;
  if
    require_context_model && String.equal expected "unsat" && !registrations > 0
  then native_refutation := true;
  if Result.is_ok result && String.equal output (expected ^ "\n") then incr ok
  else (
    incr bad;
    printf "FAIL %s: %S\n%!" label output)

let () =
  List.iter
    [
      "self_neg_unsat";
      "mutual_unsat";
      "nullary_unsat";
      "identity_sat";
      "acyclic_sat";
    ] ~f:(fun name ->
      (* The reader publishes definitions in a process-global environment.
         Separate file loads need separate initial environments. *)
      let saved = Ast.LogicOld.get_fenv () in
      let pcsp =
        Exn.protect
          ~finally:(fun () -> Ast.LogicOld.set_fenv saved)
          ~f:(fun () ->
            Ast.LogicOld.set_fenv Map.Poly.empty;
            PCSP.Parser.from_smt2_file
              ~print:(fun _ -> ())
              ~inline:true
              ("benchmarks/CHC/simple/recursive_unused_" ^ name ^ ".smt2"))
      in
      check (name ^ " internal") false pcsp "sat";
      check (name ^ " context") true pcsp
        (if String.is_suffix name ~suffix:"_unsat" then "unsat" else "sat"));
  let open Ast in
  let open Ast.LogicOld in
  let var s = Ident.Tvar s in
  let bool = T_bool.SBool in
  let x = var "x" and p = var "p" and b = var "b" in
  let xt = Term.mk_var x bool and pt = Term.mk_var p bool in
  let bx = Term.mk_fsym_app (FVar (b, [ bool ], bool)) [ xt ] in
  let bit mask n = mask land (1 lsl n) <> 0 in
  let values = [ false; true ] in
  (* Expected answers search all four tables of b and both values of p.
     No AST evaluation or solver contributes to the oracle. *)
  for mask = 0 to 15 do
    let cell n = T_bool.make (bit mask n) in
    let body =
      T_bool.mk_if_then_else bx
        (T_bool.mk_if_then_else pt (cell 3) (cell 2))
        (T_bool.mk_if_then_else pt (cell 1) (cell 0))
    in
    let fenv =
      Map.Poly.singleton b ([ (x, bool) ], bool, body, true, Formula.mk_true ())
    in
    let saved = get_fenv () in
    Exn.protect
      ~finally:(fun () -> set_fenv saved)
      ~f:(fun () ->
        set_fenv fenv;
        List.iter [ None; Some false; Some true ] ~f:(fun pinned ->
            let expected =
              List.exists values ~f:(fun p ->
                  Option.value_map pinned ~default:true ~f:(Bool.equal p)
                  && List.exists (List.range 0 4) ~f:(fun table ->
                      List.for_all values ~f:(fun x ->
                          let bx = bit table (if x then 1 else 0) in
                          Bool.equal bx
                            (bit mask
                               ((if bx then 2 else 0) + if p then 1 else 0)))))
            in
            let phi =
              match pinned with
              | None -> Formula.mk_true ()
              | Some value -> Formula.eq pt (T_bool.make value)
            in
            let pcsp =
              PCSP.Problem.of_old_formulas
                ~params:
                  (PCSP.Params.make ~fenv
                     (Ast.Logic.of_old_sort_env_map (Map.Poly.singleton p bool)))
                (Set.Poly.singleton (Map.Poly.empty, phi))
            in
            List.iter
              [ pcsp; PCSP.Problem.to_cnf pcsp ]
              ~f:(fun pcsp ->
                check
                  (sprintf "coupled table %d" mask)
                  true pcsp
                  (if expected then "sat" else "unsat"))))
  done;
  (* A universally bound q must not become an existential free constant.
     The false clause also survives when stored as a stable clause. *)
  let fenv =
    Map.Poly.singleton b ([ (x, bool) ], bool, bx, true, Formula.mk_true ())
  in
  let q = var "q" in
  let pcsp =
    PCSP.Problem.of_old_formulas
      ~params:(PCSP.Params.make ~fenv Map.Poly.empty)
      (Set.Poly.singleton
         (Map.Poly.singleton q bool, Formula.of_bool_term (Term.mk_var q bool)))
  in
  let cnf = PCSP.Problem.to_cnf pcsp in
  List.iter [ pcsp; cnf ] ~f:(fun pcsp ->
      check "universal closure" true pcsp "unsat");
  let params = PCSP.Problem.params_of pcsp in
  let params = { params with stable_clauses = PCSP.Problem.clauses_of cnf } in
  let stable = PCSP.Problem.of_formulas ~params Set.Poly.empty in
  List.iter
    [ stable; PCSP.Problem.to_cnf stable ]
    ~f:(fun pcsp -> check "stable universal clause" true pcsp "unsat");
  (* Ordinary joint models must not choose a diagonal relation forbidden
     by well-foundedness. The finite Boolean constraints certify both twins. *)
  List.iter [ "unsat"; "sat" ] ~f:(fun suffix ->
      let saved = get_fenv () in
      let pcsp = Exn.protect
          ~finally:(fun () -> set_fenv saved)
          ~f:(fun () ->
              set_fenv Map.Poly.empty;
              PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true
                ("benchmarks/pfwnCSP/simple/recursive_boolean_wf_context_" ^ suffix ^ ".smt2")) in
      List.iter [pcsp; PCSP.Problem.to_cnf pcsp] ~f:(fun pcsp ->
          check ("WF defining context " ^ suffix) true pcsp suffix));
  List.iter [ "unsat"; "sat" ] ~f:(fun suffix ->
      let saved = get_fenv () in
      let pcsp = Exn.protect ~finally:(fun () -> set_fenv saved)
          ~f:(fun () -> set_fenv Map.Poly.empty;
              PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true
                ("benchmarks/pfwnCSP/simple/recursive_boolean_wf_acyclic_" ^ suffix ^ ".smt2")) in
      List.iter [pcsp; PCSP.Problem.to_cnf pcsp] ~f:(fun pcsp ->
          check ("WF acyclic context " ^ suffix) true pcsp suffix));
  List.iter [ "unsat"; "sat" ] ~f:(fun suffix ->
      let saved = get_fenv () in
      let pcsp = Exn.protect ~finally:(fun () -> set_fenv saved)
          ~f:(fun () -> set_fenv Map.Poly.empty;
              PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true
                ("benchmarks/pfwnCSP/simple/recursive_boolean_wf_cycle_" ^ suffix ^ ".smt2")) in
      List.iter [pcsp; PCSP.Problem.to_cnf pcsp] ~f:(fun pcsp ->
          check ("WF two-state cycle " ^ suffix) true pcsp suffix));
  let saved = get_fenv () in
  let model_only = Exn.protect ~finally:(fun () -> set_fenv saved)
      ~f:(fun () -> set_fenv Map.Poly.empty;
          PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true
            "benchmarks/CHC/simple/recursive_boolean_model_only_unknown.smt2") in
  List.iter [model_only; PCSP.Problem.to_cnf model_only] ~f:(fun pcsp ->
      check "model existence is not uniform validity" true pcsp "unknown");
  (* A body reading a term the theory leaves open (a division by zero) has
     a defining model in some backgrounds and none in others; a satisfiable
     full-equation question is no uniform certificate.  A defined symbol is
     chosen per background with the unknowns, so a background pinned on the
     open terms that admits no defining model refutes the file (the [_unsat]
     files); where every tried background admits one, the file context
     declines ([_unknown]: satisfiable, but no uniform certificate is found).
     A total definition reading the same term is certified, and so is an
     unreached one whose equation is valid at the constant [0] in every
     background: the negation and alias files, satisfiable in every
     background, whose names predate that and still say unknown. *)
  List.iter
    [ ("recursive_open_division_guard_unsat", "unsat");
      ("recursive_open_division_body_unsat", "unsat");
      ("recursive_open_real_division_unsat", "unsat");
      ("recursive_open_division_unknown_pred_unsat", "unsat");
      ("recursive_open_division_negation_sat", "sat");
      ("recursive_open_division_alias_sat", "sat");
      ("recursive_open_division_unknown_pred_unknown", "unknown");
      ("recursive_open_division_total_sat", "sat");
      ("recursive_literal_divisor_sat", "sat");
      ("recursive_literal_divisor_unsat", "unsat") ]
    ~f:(fun (name, expected) ->
      let saved = get_fenv () in
      let pcsp = Exn.protect ~finally:(fun () -> set_fenv saved)
          ~f:(fun () -> set_fenv Map.Poly.empty;
              PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true
                ("benchmarks/CHC/simple/" ^ name ^ ".smt2")) in
      check (name ^ " context") true pcsp expected);
  (* The pinned refutation rests on two questions; the first (the pins alone
     are satisfiable) is load-bearing.  In the alias file [div 1 0] and
     [div (2 - 1) 0] are one value in every structure, so a pin set giving
     them different values describes no background; with the defining
     equations it is unsatisfiable, and a refuter skipping the first question
     would answer a satisfiable file unsat. *)
  let saved = get_fenv () in
  let alias = Exn.protect ~finally:(fun () -> set_fenv saved)
      ~f:(fun () -> set_fenv Map.Poly.empty;
          PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true
            "benchmarks/CHC/simple/recursive_open_division_alias_sat.smt2") in
  let fenv = PCSP.Problem.fenv_of alias in
  let pins = Z3Smt.Z3interface.open_term_pins fenv [] in
  let sat_alone pins =
    match Z3Smt.Z3interface.check_sat_base ~timeout:(Some 1000)
            ~fresh_solver:true ~id:None Map.Poly.empty pins with
    | `Sat _ -> true | _ -> false in
  let unsat_with_equations pins =
    match Z3Smt.Z3interface.check_sat_base ~timeout:(Some 1000)
            ~fresh_solver:true ~defining_equations:true ~id:None fenv pins with
    | `Unsat -> true | _ -> false in
  let mutant = List.exists pins ~f:(fun pins ->
      (not (sat_alone pins)) && unsat_with_equations pins) in
  if mutant
     && not (Z3Smt.Z3interface.refutes_defining_context_by_open_term_pins
               ~id:None fenv)
  then incr ok
  else (incr bad;
        printf "FAIL alias pins: inconsistent refuting set found %b\n%!" mutant);
  (* Every pin set is variable-free and mentions no function variable, the
     shape the soundness argument needs. *)
  let saved = get_fenv () in
  let guard = Exn.protect ~finally:(fun () -> set_fenv saved)
      ~f:(fun () -> set_fenv Map.Poly.empty;
          PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true
            "benchmarks/CHC/simple/recursive_open_division_unknown_pred_unsat.smt2") in
  let gpins = Z3Smt.Z3interface.open_term_pins (PCSP.Problem.fenv_of guard) [] in
  if (not (List.is_empty gpins))
     && List.for_all gpins ~f:(List.for_all ~f:(fun phi ->
         Set.is_empty (Ast.LogicOld.Formula.fvs_of phi)
         && Set.is_empty (Ast.LogicOld.Formula.fvar_apps_of phi)))
  then incr ok
  else (incr bad; printf "FAIL pin sets are not variable-free\n%!");
  if !native_refutation then (
    incr bad;
    printf "FAIL admission refutation registered native recursion\n%!")
  else incr ok;
  printf "%d ok, %d failed\n%!" !ok !bad;
  if !bad > 0 then exit 1
