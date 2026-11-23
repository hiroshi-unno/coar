(* The datatype lookup of the Z3 encoding ([Z3interface.find_z3_datatype])
   answers from an index of the declared environment; the scan over the
   environment it replaces is kept ([find_z3_datatype_by_scan]) and selected
   by switching [dt_index_enabled] off.  The index is to be exact: the same
   member (physically) or none, and the same exception, on every query; hence
   the same Z3 expression for every formula converted, and the same answer
   from every question the file entry asks.

   Checked here, on each file (default: the known-function context
   reproducers, datatype inputs among them, and two ADT CHC inputs):
   1. the file entry's answer (the known-function context admission with a
      context model required, Spacer as backend) with the index on and off;
   2. in one fresh context with the file's datatypes declared, the Z3
      expression of every original constraint and every defining-equation
      instance the admission asks, converted with the index on and off,
      compared by Z3's own identity of expressions (Z3 shares structurally
      equal expressions within a context);
   3. lookups of random variants of every declared datatype -- itself, a
      structural copy, a renamed one (no member), its constructors dropped,
      one constructor dropped (a duplicate definition, which raises), a
      parameter changed -- each asked repeatedly so that the index's memory
      of checked values is exercised, against the scan, also in an
      environment where two members share an instance key.
   With FILE arguments, the same checks on those files ([--no-entry FILE...]
   leaves out the file entry). *)
open Core
open Ast
open Ast.LogicOld
module Z = Z3Smt.Z3interface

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

let with_index on f =
  let saved = Atomic.get Z.dt_index_enabled in
  Atomic.set Z.dt_index_enabled on;
  Exn.protect ~finally:(fun () -> Atomic.set Z.dt_index_enabled saved) ~f

let load file =
  let saved = get_fenv () in
  Exn.protect
    ~finally:(fun () -> set_fenv saved)
    ~f:(fun () ->
      set_fenv Map.Poly.empty;
      PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true file)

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
  let path = Filename_unix.temp_file "dt_index" ".out" in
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
        try Solver.solve_pcsp ~require_context_model:true pcsp
        with exn when not (Common.Timer.is_async exn) ->
          Or_error.error_string (Exn.to_string exn))
  in
  let output = In_channel.read_all path in
  Sys_unix.remove path;
  (Result.is_ok result, String.strip output)

let outcome dtenv dt =
  match Z.find_z3_datatype dtenv dt with
  | None -> `None
  | Some member -> `Some member
  | exception exn when not (Common.Timer.is_async exn) -> `Raised (Exn.to_string exn)

let same a b =
  match (a, b) with
  | `None, `None -> true
  | `Some (d, s), `Some (d', s') -> phys_equal d d' && phys_equal s s'
  | `Raised m, `Raised m' -> String.equal m m'
  | _ -> false

let show = function
  | `None -> "none"
  | `Some (d, _) -> "some " ^ Datatype.name_of d
  | `Raised m -> "raised " ^ m

(* variants of a declared datatype a lookup may meet *)
let variants rng (dt : Datatype.t) =
  (* equal in structure, physically new at every record *)
  let copy : Datatype.t =
    { dt with dts = List.map dt.dts ~f:(fun (d : Datatype.dt) ->
          { d with conses = List.map d.conses ~f:(fun (c : Datatype.cons) ->
                { c with name = c.name }) }) } in
  let map_main f =
    { dt with dts = List.map dt.dts ~f:(fun (d : Datatype.dt) ->
          if String.equal d.name dt.name then f d else d) } in
  let renamed = { dt with name = dt.name ^ "_absent"; dts = List.map dt.dts ~f:(fun (d : Datatype.dt) ->
      if String.equal d.name dt.name then { d with name = d.name ^ "_absent" } else d) } in
  let no_conses = { dt with dts = List.map dt.dts ~f:(fun d -> { d with conses = [] }) } in
  let one_dropped =
    map_main (fun d -> match d.conses with
      | _ :: rest when not (List.is_empty rest) ->
          { d with conses = List.filteri d.conses ~f:(fun i _ ->
                i <> Random.State.int rng (List.length d.conses)) }
      | _ -> { d with conses = [] }) in
  let param_changed =
    map_main (fun d -> match d.params with
      | [] -> { d with params = [ T_int.SInt ] }
      | _ :: ps -> { d with params = T_bool.SBool :: ps }) in
  [ ("self", dt); ("copy", copy); ("renamed", renamed); ("no-conses", no_conses);
    ("one-dropped", one_dropped); ("param-changed", param_changed) ]

let lookup_checks rng label dtenv =
  let members = Set.to_list dtenv in
  let queries =
    List.concat_map members ~f:(fun (dt, _) -> variants rng dt) in
  (* a random order with repeats, so that a value is asked again after
     others have been checked against its member *)
  let order = List.init (3 * List.length queries) ~f:(fun _ ->
      List.nth_exn queries (Random.State.int rng (List.length queries))) in
  List.iter (queries @ order) ~f:(fun (kind, dt) ->
      let indexed = with_index true (fun () -> outcome dtenv dt) in
      let scanned = with_index false (fun () -> outcome dtenv dt) in
      let same = same indexed scanned in
      expect (if same then "" else
                sprintf "%s lookup %s %s: index %s, scan %s" label kind
                  (Datatype.name_of dt) (show indexed) (show scanned))
        same)

let file_checks ~entry rng file =
  let name = Filename.basename file in
  match load file with
  | exception exn ->
      printf "SKIP %s (not read: %s)\n%!" name (Exn.to_string exn)
  | pcsp ->
      (* 1. the file entry's answer *)
      if entry then (
        let on = with_index true (fun () -> run_file_entry pcsp) in
        let off = with_index false (fun () -> run_file_entry pcsp) in
        printf "ANSWER %s %S\n%!" name (snd on);
        expect (sprintf "%s answer: index %S, scan %S" name (snd on) (snd off))
          (Bool.equal (fst on) (fst off) && String.equal (snd on) (snd off)));
      (* 2. the Z3 expressions of the admission's question *)
      let fenv = PCSP.Problem.fenv_of pcsp in
      let phis = original_phis pcsp in
      let phis =
        if (not (Map.Poly.is_empty fenv)) && Z.supports_defining_equation_instances fenv
        then Z.defining_equation_instances_of ~phis fenv @ phis
        else phis in
      let phis = List.map phis ~f:(fun phi ->
          Formula.nnf_of (Z.expand_finite_array_eqs phi)) in
      let ctx = Z3.mk_context [ ("model", "true") ] in
      (match
         let dtenv = Z.z3_dtenv_of_formula ctx (Formula.and_of phis) in
         let z3fenv =
           Map.Poly.mapi fenv ~f:(fun ~key:var ~data:(params, sret, _, _, _) ->
               Z3.FuncDecl.mk_func_decl_s ctx (Ident.name_of_tvar var)
                 (List.map params ~f:(fun (_, s) -> Z.of_sort ctx dtenv s))
                 (Z.of_sort ctx dtenv sret)) in
         let convert on =
           with_index on (fun () ->
               List.map phis ~f:(fun phi ->
                   match Z.of_formula_with_z3fenv ~id:None ctx [] [] z3fenv dtenv phi with
                   | e -> Ok e
                   | exception exn when not (Common.Timer.is_async exn) ->
                       Error (Exn.to_string exn))) in
         (dtenv, convert true, convert false)
       with
       | exception exn when not (Common.Timer.is_async exn) ->
           printf "SKIP %s conversion (%s)\n%!" name (Exn.to_string exn)
       | dtenv, indexed, scanned ->
           List.iteri (List.zip_exn indexed scanned) ~f:(fun i -> function
             | Ok e, Ok e' ->
                 expect (sprintf "%s expression %d differs" name i) (Z3.Expr.equal e e')
             | Error m, Error m' ->
                 expect (sprintf "%s expression %d: %s / %s" name i m m') (String.equal m m')
             | _ -> expect (sprintf "%s expression %d: one side raised" name i) false);
           (* 3. lookups, also with two members sharing a key *)
           lookup_checks rng name dtenv;
           (match Set.choose dtenv with
            | Some (dt, sort) ->
                let twin =
                  { dt with dts = List.map dt.dts ~f:(fun d -> { d with conses = List.rev d.conses }) } in
                lookup_checks rng (name ^ " shared-key") (Set.add dtenv (twin, sort))
            | None -> ()));
      printf "FILE %s done\n%!" name

let default_files =
  List.map ~f:(fun n -> ("benchmarks/CHC/simple/" ^ n ^ ".smt2", true))
    [ "recursive_datatype_formal_self_unsat"; "recursive_datatype_ground_cell_sat";
      "recursive_datatype_ground_cell_unsat"; "recursive_datatype_identity_sat";
      "recursive_datatype_int_cell_unsat"; "recursive_datatype_nil_cell_unsat";
      "recursive_datatype_open_selector_guard_unsat"; "recursive_datatype_open_tail_guard_unsat";
      "recursive_datatype_result_cycle_unsat"; "recursive_datatype_self_with_pred_unsat";
      "recursive_bv_self_unsat"; "recursive_open_division_total_sat";
      "recursive_literal_divisor_unsat"; "recursive_open_division_unknown_pred_unsat" ]
  (* ADT inputs with no context to admit: the backend's own search has no
     budget, so only conversions and lookups are compared *)
  @ [ ("benchmarks/CHC/ADTs/list_int_exists_1.smt2", false);
      ("benchmarks/CHC/ADTs/list_int_exists_2.smt2", false) ]

let () =
  let rng = Random.State.make [| 20261021 |] in
  let files = match List.tl_exn (Array.to_list (Sys.get_argv ())) with
    | [] -> default_files
    | "--no-entry" :: files -> List.map files ~f:(fun f -> (f, false))
    | files -> List.map files ~f:(fun f -> (f, true)) in
  List.iter files ~f:(fun (f, entry) ->
      if Sys_unix.file_exists_exn f then file_checks ~entry rng f
      else printf "SKIP %s (absent)\n%!" f);
  printf "%d ok, %d failed\n%!" !ok !bad;
  if !bad > 0 || !ok = 0 then exit 1
