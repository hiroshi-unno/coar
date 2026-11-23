(* Known-function contexts over first-order sorts other than Bool, Int and
   Real (datatypes, bit-vectors, arrays, sequences, declared sorts): the
   instance refutation, the pinned refutation over datatype-sorted open
   terms, and the projection with a total sub-context kept as defined.

   With no argument: the file-context cases (each reproducer through the
   SMT-LIB file entry with a context model required, Spacer as backend) and
   the API checks, mutations included.  With FILE arguments: a census of
   which of the new questions fires on each file, asked exactly as the file
   entry asks them, with no backend run. *)
open Core
open Ast
open Ast.LogicOld

let config = CoAR.Solver.Config.load_config "config/solver/spacer.json" |> ok_exn

module Solver = CoAR.Solver.Make (struct
  let config = config
end)

let ok = ref 0
let bad = ref 0

let expect label cond =
  if cond then incr ok
  else (
    incr bad;
    printf "FAIL %s\n%!" label)

let load file =
  let saved = get_fenv () in
  Exn.protect
    ~finally:(fun () -> set_fenv saved)
    ~f:(fun () ->
      set_fenv Map.Poly.empty;
      PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true file)

(* the original constraints as the file entry closes them *)
let original_phis pcsp =
  let fenv = PCSP.Problem.fenv_of pcsp in
  let known_senv =
    Logic.of_old_sort_env_map
      (Map.Poly.map fenv ~f:(fun (formals, sret, _, _, _) ->
           Sort.mk_fun (List.map formals ~f:snd @ [ sret ])))
  in
  PCSP.Problem.formulas_of pcsp |> Set.to_list
  |> List.map ~f:(fun (uni_senv, phi) ->
         Formula.mk_forall_if_bounded
           (Map.Poly.to_alist @@ Logic.to_old_sort_env_map uni_senv)
           (Logic.ExtTerm.to_old_fml (PCSP.Problem.senv_of pcsp)
              (Map.Poly.merge known_senv uni_senv ~f:(fun ~key:_ -> function
                 | `Left s | `Right s -> Some s
                 | `Both (_, s) -> Some s))
              phi))

let run_file_entry pcsp =
  let path = Filename_unix.temp_file "context_sorts" ".out" in
  Out_channel.flush stdout;
  let saved = Caml_unix.dup Caml_unix.stdout in
  let fd = Caml_unix.openfile path [ Caml_unix.O_WRONLY; Caml_unix.O_TRUNC ] 0o600 in
  let result =
    Exn.protect
      ~finally:(fun () ->
        Out_channel.flush stdout;
        Caml_unix.dup2 saved Caml_unix.stdout;
        Caml_unix.close saved;
        Caml_unix.close fd)
      ~f:(fun () ->
        Caml_unix.dup2 fd Caml_unix.stdout;
        Solver.solve_pcsp ~require_context_model:true pcsp)
  in
  let output = In_channel.read_all path in
  Sys_unix.remove path;
  (Result.is_ok result, String.strip output)

let census files =
  List.iter files ~f:(fun file ->
      let name = Filename.basename file in
      match load file with
      | exception exn ->
          printf "CENSUS %s parse-error %s\n%!" name
            (String.prefix (Exn.to_string exn) 60)
      | pcsp ->
          let fenv = PCSP.Problem.fenv_of pcsp in
          if Map.Poly.is_empty fenv then printf "CENSUS %s no-definitions\n%!" name
          else
            let phis = try original_phis pcsp with _ -> [] in
            let guard f = try f () with exn when not (Common.Timer.is_async exn) -> false in
            let total = guard (fun () ->
                Z3Smt.Z3interface.has_total_defining_context ~id:None fenv) in
            let scalar = guard (fun () ->
                Z3Smt.Z3interface.supports_defining_equation_instances fenv
                && Z3Smt.Z3interface.refutes_defining_context_by_instances ~phis
                     ~id:None fenv) in
            let fo = (not total) && (not scalar)
                     && guard (fun () ->
                         Z3Smt.Z3interface.refutes_defining_context_by_first_order_instances
                           ~phis ~id:None fenv) in
            let proj = guard (fun () ->
                Option.is_some
                  (Z3Smt.Z3interface.defining_context_projection_model ~id:None fenv phis)) in
            let proj_total = (not proj) && (not total)
                             && guard (fun () ->
                                 Option.is_some
                                   (Z3Smt.Z3interface.defining_context_projection_model_over_total
                                      ~id:None fenv phis)) in
            let open_terms = List.exists (Map.Poly.data fenv) ~f:(fun (_, _, b, _, _) ->
                ClauseOld.has_theory_open_term b) in
            let pins = open_terms && (not total)
                       && guard (fun () ->
                           Z3Smt.Z3interface.refutes_defining_context_by_open_term_pins
                             ~phis ~id:None fenv) in
            printf "CENSUS %s total=%b scalar_refutes=%b fo_refutes=%b proj=%b proj_over_total=%b open=%b pins_refute=%b\n%!"
              name total scalar fo proj proj_total open_terms pins);
  printf "DONE\n%!"

let simple name = "benchmarks/CHC/simple/" ^ name ^ ".smt2"

let is_codt_sort = function T_dt.SDT dt -> Datatype.is_codt dt | _ -> false

let unit_checks () =
  (* 1. File-context verdicts.  The [_unsat] files are refuted by instances
     of their definitions (or a pinned open term); the [_sat] files are
     admitted by a projection with the generated sizes kept as defined; the
     [_unknown] files are satisfiable and must never be refuted. *)
  List.iter
    [ ("recursive_datatype_formal_self_unsat", "unsat");
      ("recursive_datatype_result_cycle_unsat", "unsat");
      ("recursive_datatype_nil_cell_unsat", "unsat");
      ("recursive_datatype_ground_cell_unsat", "unsat");
      ("recursive_datatype_int_cell_unsat", "unsat");
      ("recursive_datatype_self_with_pred_unsat", "unsat");
      ("recursive_datatype_open_selector_guard_unsat", "unsat");
      ("recursive_datatype_open_tail_guard_unsat", "unsat");
      ("recursive_bv_self_unsat", "unsat");
      ("recursive_bv_cell_unsat", "unsat");
      ("recursive_array_formal_self_unsat", "unsat");
      ("recursive_array_result_store_unsat", "unsat");
      ("recursive_seq_formal_self_unsat", "unsat");
      ("recursive_seq_result_length_unsat", "unsat");
      ("recursive_declared_sort_self_unsat", "unsat");
      ("recursive_datatype_identity_sat", "sat");
      ("recursive_datatype_ground_cell_sat", "sat");
      ("recursive_datatype_nonterminating_sat", "sat");
      ("recursive_declared_sort_identity_sat", "sat");
      ("recursive_bv_cell_sat", "sat");
      ("recursive_array_formal_identity_sat", "sat");
      ("recursive_seq_formal_identity_sat", "sat");
      ("recursive_datatype_open_selector_alias_sat", "sat") ]
    ~f:(fun (name, expected) ->
      let pcsp = load (simple name) in
      let returned, output = run_file_entry pcsp in
      expect (sprintf "%s: expected %s, got %S" name expected output)
        (returned && String.equal output expected));
  (* 2. Every general instance is a consequence of the definitions: the
     defining equations, read with the known symbols uninterpreted, together
     with the negation of the instance, have no model.  A mutant pairing an
     instantiated left-hand side with the body at another closed argument is
     no consequence, which the same check tells apart. *)
  let consequence fenv inst =
    match
      Z3Smt.Z3interface.check_sat_base ~timeout:(Some 5000) ~fresh_solver:true
        ~id:None Map.Poly.empty
        (Z3Smt.Z3interface.defining_equations_of fenv @ [ Formula.mk_neg inst ])
    with
    | `Unsat -> true
    | _ -> false
    | exception exn ->
        printf "consequence check raised %s on %s\n%!" (Exn.to_string exn)
          (Formula.str_of inst);
        false
  in
  List.iter
    [ "recursive_datatype_ground_cell_sat"; "recursive_datatype_ground_cell_unsat";
      "recursive_datatype_int_cell_unsat"; "recursive_bv_cell_sat";
      "recursive_bv_cell_unsat"; "recursive_seq_result_length_unsat" ]
    ~f:(fun name ->
      let pcsp = load (simple name) in
      let fenv = PCSP.Problem.fenv_of pcsp in
      let insts =
        Z3Smt.Z3interface.defining_equation_instances_of ~first_order:true
          ~phis:(original_phis pcsp) fenv
      in
      expect (name ^ ": instances generated") (not (List.is_empty insts));
      List.iteri insts ~f:(fun i inst ->
          expect (sprintf "%s: instance %d is a consequence" name i)
            (consequence fenv inst)));
  (* the ground-cell file has an instance at the called argument, and a
     mutant moving that instance's left-hand side to [nil] is no
     consequence *)
  let pcsp = load (simple "recursive_datatype_ground_cell_sat") in
  let fenv = PCSP.Problem.fenv_of pcsp in
  let insts =
    Z3Smt.Z3interface.defining_equation_instances_of ~first_order:true
      ~phis:(original_phis pcsp) fenv
  in
  let mutated =
    List.filter_map insts ~f:(function
      | Formula.Atom
          ( Atom.App
              ( Predicate.Psym T_bool.Eq,
                [ Term.FunApp (FVar (f, ([ T_dt.SDT dt ] as sorts), sret), [ arg ], _); rhs ],
                _ ),
            _ )
        when Set.is_empty (Term.fvs_of arg) ->
          let nil = T_dt.mk_cons dt "nil" [] in
          if Stdlib.(arg = nil) then None
          else Some (Formula.eq (Term.mk_fsym_app (FVar (f, sorts, sret)) [ nil ]) rhs)
      | _ -> None)
  in
  expect "ground-cell: an instance at the called argument (mutant built)"
    (not (List.is_empty mutated));
  List.iter mutated ~f:(fun inst ->
      expect "ground-cell: mutant instance is not a consequence"
        (not (consequence fenv inst)));
  (* 4. The pinned refutation over a datatype open term needs condition (i):
     [hd nil] and [hd (tl (cons 0 nil))] are one value in every structure,
     so a pin set giving them different values describes no background, and
     with the equations it is unsatisfiable. *)
  let alias = load (simple "recursive_datatype_open_selector_alias_sat") in
  let afenv = PCSP.Problem.fenv_of alias in
  let pins =
    Z3Smt.Z3interface.open_term_pins afenv []
    @ Z3Smt.Z3interface.open_term_pins ~datatype_terms:true afenv []
  in
  let sat_alone pins =
    match
      Z3Smt.Z3interface.check_sat_base ~timeout:(Some 1000) ~fresh_solver:true
        ~id:None Map.Poly.empty pins
    with
    | `Sat _ -> true
    | _ -> false
  in
  let refuted_with pins =
    Z3Smt.Z3interface.refutes_defining_context_by_first_order_instances ~phis:pins
      ~id:None afenv
  in
  expect "alias: a pin set describing no background refutes the equations"
    (List.exists pins ~f:(fun pins -> (not (sat_alone pins)) && refuted_with pins));
  expect "alias: the refuter does not refute"
    (not (Z3Smt.Z3interface.refutes_defining_context_by_open_term_pins ~id:None afenv));
  (* datatype pins: present only with the datatype terms, variable-free,
     with no function variable *)
  let tail = load (simple "recursive_datatype_open_tail_guard_unsat") in
  let tfenv = PCSP.Problem.fenv_of tail in
  let dpins = Z3Smt.Z3interface.open_term_pins ~datatype_terms:true tfenv [] in
  expect "datatype pins: some datatype-sorted pin"
    (List.exists dpins ~f:(List.exists ~f:(function
       | Formula.Atom (Atom.App (_, [ t; _ ], _), _) -> Term.is_dt_sort (Term.sort_of t)
       | _ -> false)));
  expect "datatype pins: variable-free"
    (List.for_all dpins ~f:(List.for_all ~f:(fun phi ->
         Set.is_empty (Formula.fvs_of phi) && Set.is_empty (Formula.fvar_apps_of phi))));
  expect "datatype pins: none without the datatype terms"
    (List.is_empty (Z3Smt.Z3interface.open_term_pins tfenv []));
  (* 5. The projection over a total sub-context.  On the identity file the
     kept part is the generated sizes; the plain projection cannot match
     them, the projection over them holds.  A constraint mentioning a kept
     size is refused (the kept symbols are uninterpreted in the questions,
     so a model of such a constraint is no model of the definitions), and a
     non-projectable context stays refused. *)
  let ident = load (simple "recursive_datatype_identity_sat") in
  let ifenv = PCSP.Problem.fenv_of ident in
  let kept = Z3Smt.Z3interface.total_closed_subcontext ~id:None ifenv in
  expect "identity: kept part nonempty and proper"
    ((not (Map.Poly.is_empty kept)) && Map.Poly.length kept < Map.Poly.length ifenv);
  expect "identity: kept part is certified total"
    (Z3Smt.Z3interface.has_total_defining_context ~id:None kept);
  expect "identity: the plain projection fails"
    (Option.is_none (Z3Smt.Z3interface.defining_context_projection_model ~id:None ifenv []));
  expect "identity: the projection over the total part holds"
    (Option.is_some
       (Z3Smt.Z3interface.defining_context_projection_model_over_total ~id:None ifenv []));
  let size_app =
    let var, (params, sret, _, _, _) = List.hd_exn (Map.Poly.to_alist kept) in
    Term.mk_fsym_app (FVar (var, List.map params ~f:snd, sret))
      (List.map params ~f:(fun (_, s) -> Term.mk_dummy s))
  in
  expect "identity: a constraint over a kept size is refused"
    (Option.is_none
       (Z3Smt.Z3interface.defining_context_projection_model_over_total ~id:None ifenv
          [ Formula.eq size_app size_app ]));
  let self = load (simple "recursive_datatype_formal_self_unsat") in
  expect "self: no projection over the total part"
    (Option.is_none
       (Z3Smt.Z3interface.defining_context_projection_model_over_total ~id:None
          (PCSP.Problem.fenv_of self) []));
  (* 6. (Last, since a codatatype declaration stays in the process-global
     datatype environment, and Z3 conversion of a later question refuses
     it.)  A codatatype is outside the class: over a codatatype the stream
     [g x = scons 0 (g x)] exists, while an inductive reading of the sort
     would refute it.  The eligibility test keeps it out, so nothing is
     refuted, and the file entry declines. *)
  let codt = load (simple "recursive_codatatype_result_cycle_unknown") in
  let cfenv = PCSP.Problem.fenv_of codt in
  let codt_entries =
    Map.Poly.filter cfenv ~f:(fun (_, sret, _, _, _) -> is_codt_sort sret)
  in
  expect "codatatype: an entry with a codatatype result" (not (Map.Poly.is_empty codt_entries));
  expect "codatatype: not eligible"
    (not
       (List.exists (Map.Poly.data codt_entries) ~f:(fun (_, sret, _, _, _) ->
            Z3Smt.Z3interface.first_order_instance_sort sret)));
  expect "codatatype: not refuted"
    (not
       (Z3Smt.Z3interface.refutes_defining_context_by_first_order_instances ~id:None
          cfenv));
  (* the conversion to Z3 refuses a codatatype sort outright, so even an
     eligibility test that admitted one would ask nothing (a refused question
     supplies no refutation); the eligibility test is the first of two
     layers *)
  expect "codatatype: the Z3 conversion refuses the sort"
    (match
       Z3Smt.Z3interface.check_sat_base ~timeout:(Some 5000) ~fresh_solver:true
         ~id:None Map.Poly.empty
         (Z3Smt.Z3interface.defining_equations_of codt_entries)
     with
    | _ -> false
    | exception Common.Refusal.Refused msg ->
        (* a deliberate refusal naming the sort, not an internal error *)
        String.is_substring msg ~substring:"codatatype");
  let returned, output = run_file_entry codt in
  expect (sprintf "codatatype file: expected unknown, got %S" output)
    (returned && String.equal output "unknown");
  printf "%d ok, %d failed\n%!" !ok !bad;
  if !bad > 0 then exit 1

let () =
  match List.tl_exn (Array.to_list (Sys.get_argv ())) with
  | [] -> unit_checks ()
  | files -> census files
