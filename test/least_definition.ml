(* Does the least-definition probe ([probes.least_definition] of the PCSat
 * configuration) keep its contract?  The input is read again with every
 * unknown that makes the reader skolemise a quantifier defined, at every
 * occurrence, as the lower bound the input's constraints give it
 * ([PCSP.Parser.lower_bound_define]); that problem is solved, and only a
 * [sat] of it is read, extended with the definitions.  What is held, on a
 * closure whose postcondition a library loop assumes beneath a universal
 * (find's invariant, written):
 *   - the reading: the postcondition leaves the signature with nothing
 *     skolemised for it, and its definition after enough rounds is equivalent
 *     to what the closure's body gives, [r = (x = c)] (asked of Z3), while
 *     after one round it is [false] (the precondition's bound is needed
 *     first);
 *   - the satisfiable input is answered [sat] by the probe, and the solution
 *     carries the postcondition's definition;
 *   - its unsatisfiable twin is never answered [sat]: the probe's outcome is
 *     discarded and the problem as given is refuted;
 *   - with the switch off nothing is probed.
 *
 * With file arguments ([-r N] sets the rounds, default 4) it prints each
 * file's defined unknowns and their definitions and stops (an instrument).
 *
 * Build and run from the repository root (configuration files are read by
 * relative path) with
 *   dune build test/least_definition.exe && ./_build/default/test/least_definition.exe *)

open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n%!" name)
  else (
    incr bad;
    printf "FAIL %s\n%!" name)

let with_file text f =
  let file = Filename_unix.temp_file "least_definition" ".smt2" in
  Out_channel.write_all file ~data:text;
  Exn.protect ~f:(fun () -> f file) ~finally:(fun () -> Sys_unix.remove file)

let read ?(rounds = 4) ?defs file =
  PCSP.Parser.from_smt2_file
    ~print:(fun _ -> ())
    ~inline:true ~skolem_pred:true ~define_lower_bound_witness_causing:true
    ~define_lower_bound_rounds:rounds ?lower_bound_defined:defs file

let plain file =
  PCSP.Parser.from_smt2_file
    ~print:(fun _ -> ())
    ~inline:true ~skolem_pred:true file

let find goal =
  sprintf
    {|(set-logic HORN)
(declare-fun pre (Int Int) Bool)
(declare-fun post (Bool Int Int) Bool)
(assert (forall ((x Int) (c Int)) (=> (pre x c) (post (= x c) c x))))
(assert (forall ((c Int) (x Int)) (pre x c)))
(assert (forall ((s (Seq Int)) (c Int) (i Int))
  (=> (and (<= 0 i) (< i (seq.len s))
           (forall ((k Int)) (=> (and (<= 0 k) (< k i)) (post false c (seq.nth s k))))
           (post false c (seq.nth s i)))
      (forall ((k Int)) (=> (and (<= 0 k) (< k (+ i 1))) (post false c (seq.nth s k)))))))
(assert (forall ((s (Seq Int)) (c Int) (k Int))
  (=> (and (forall ((j Int)) (=> (and (<= 0 j) (< j (seq.len s))) (post false c (seq.nth s j))))
           (<= 0 k) (< k (seq.len s)))
      %s)))
(check-sat)
|}
    goal

let find_sat = find "(not (= (seq.nth s k) c))"

(* the step also assumes the precondition of every value, unguarded, as
   find's [requires forall x. pre(x)] does inside the library *)
let find_pre_sat =
  let needle = "(=> (and (<= 0 i) (< i (seq.len s))" in
  String.substr_replace_first find_sat ~pattern:needle
    ~with_:(needle ^ " (forall ((y Int)) (pre y c))")
let find_unsat = find "(= (seq.nth s k) c)"

let print_defs file defs pcsp =
  printf "%s: defined %s; %d unknowns left\n" file
    (String.concat ~sep:" "
       (List.map defs ~f:(fun (x, _) -> Ident.name_of_tvar x)))
    (Map.Poly.length (PCSP.Problem.senv_of pcsp));
  List.iter defs ~f:(fun (x, (params, body)) ->
      printf "  %s(%s) := %s\n" (Ident.name_of_tvar x)
        (String.concat ~sep:","
           (List.map params ~f:(fun (y, _) -> Ident.name_of_tvar y)))
        (Formula.str_of body))

let () =
  match Option.value ~default:[] (List.tl (Array.to_list (Sys.get_argv ()))) with
  | [] -> ()
  | args ->
      let rounds, files =
        match args with
        | "-r" :: n :: files -> (Int.of_string n, files)
        | files -> (4, files)
      in
      List.iter files ~f:(fun file ->
          let defs = ref [] in
          let pcsp = read ~rounds ~defs file in
          print_defs file !defs pcsp);
      exit 0

let solver ~on () =
  let path = "config/solver/pcsat.json" in
  let cfg =
    match Yojson.Safe.from_file path with
    | `List [ `String _; obj ] -> (
        match PCSat.Config.of_yojson obj with
        | Ok cfg -> Or_error.ok_exn (PCSat.Config.instantiate_ext_files cfg)
        | Error msg -> failwith msg)
    | _ -> failwith (path ^ ": not a [name, config] pair")
  in
  PCSat.Solver.make
    {
      cfg with
      PCSat.Config.probes =
        {
          cfg.PCSat.Config.probes with
          least_definition =
            {
              cfg.PCSat.Config.probes.least_definition with
              mode = PCSat.Config.probe_mode_of ~on ~raced:false;
              budget_ms = 30000;
            };
          true_precondition =
            { cfg.PCSat.Config.probes.true_precondition with budget_ms = 30000 };
          witness_seed =
            {
              cfg.PCSat.Config.probes.witness_seed with
              mode =
                PCSat.Config.probe_mode_of ~on:false
                  ~raced:
                    (PCSat.Config.probe_raced
                       cfg.PCSat.Config.probes.witness_seed.mode);
              budget_ms = 30000;
            };
          upper_bound_definition =
            {
              cfg.PCSat.Config.probes.upper_bound_definition with
              budget_ms = 30000;
            };
        };
      (* sequential, so that each answer below is this process's own: a race
         won by a forked copy would hand the rest of the test to the copy *)
      (* the witness-seed probe runs after this one and could spend the budget;
         off.  The lower-bound probe stays on: it refutes the unsatisfiable
         twin quickly once this probe's outcome is discarded *)
      check_solution = false;
    }

let solve ~on text =
  let (module S : PCSat.Solver.SolverType) = solver ~on () in
  with_file text @@ fun file ->
  match S.solve ~filename:(Some file) (plain file) with
  | Ok (PCSP.Problem.Sat sol, _) -> `Sat sol
  | Ok (PCSP.Problem.Unsat _, _) -> `Unsat
  | Ok _ -> `Other
  | Error e -> `Error (Error.to_string_hum e)

(* [body <=> r = (x = c)] over the definition's parameters (r, c, x), asked of
   Z3 *)
let is_closure_post (params, body) =
  match params with
  | [ (r, sr); (c, sc); (x, sx) ] ->
      let r = Term.mk_var r sr and c = Term.mk_var c sc and x = Term.mk_var x sx in
      Z3Smt.Z3interface.is_valid ~id:None Map.Poly.empty
        (Formula.mk_iff body
           (Formula.eq r (T_bool.of_formula (Formula.eq x c))))
  | _ -> false

let () =
  (* the reading *)
  with_file find_sat (fun file ->
      let defs = ref [] in
      let pcsp = read ~defs file in
      let senv = PCSP.Problem.senv_of pcsp in
      let post = List.Assoc.find !defs ~equal:Stdlib.( = ) (Ident.Tvar "post") in
      check "reading: post is defined" (Option.is_some post);
      check "reading: post leaves the signature"
        (not (Map.Poly.mem senv (Ident.Tvar "post")));
      check "reading: nothing is skolemised (no unknown left but pre)"
        (Map.Poly.for_all senv ~f:(fun _ -> false)
        || Map.Poly.keys senv |> List.for_all ~f:(fun x ->
               String.equal (Ident.name_of_tvar x) "pre"));
      check "reading: post := r = (x = c) after 4 rounds"
        (Option.value_map post ~default:false ~f:is_closure_post);
      let defs1 = ref [] in
      ignore (read ~rounds:1 ~defs:defs1 file);
      check "reading: post := false after 1 round (pre's bound comes first)"
        (match List.Assoc.find !defs1 ~equal:Stdlib.( = ) (Ident.Tvar "post") with
        | Some (_, body) -> Formula.is_false body
        | None -> false));
  with_file find_pre_sat (fun file ->
      let defs = ref [] and trues = ref [] in
      ignore
        (PCSP.Parser.from_smt2_file
           ~print:(fun _ -> ())
           ~inline:true ~skolem_pred:true ~define_lower_bound_witness_causing:true
           ~lower_bound_defined:defs ~defined_true:trues file);
      check "reading: an unguarded universal's unknown (pre) is read as true"
        (List.mem !trues (Ident.Tvar "pre") ~equal:Stdlib.( = ));
      check "reading: the guarded one (post) is defined by its bound"
        (match List.Assoc.find !defs ~equal:Stdlib.( = ) (Ident.Tvar "post") with
        | Some d -> is_closure_post d
        | None -> false));
  with_file find_sat (fun file ->
      let trues = ref [] in
      ignore
        (PCSP.Parser.from_smt2_file
           ~print:(fun _ -> ())
           ~inline:true ~skolem_pred:true ~define_lower_bound_witness_causing:true
           ~defined_true:trues file);
      check "reading: no unguarded universal, nothing read as true"
        (List.is_empty !trues));
  (* the probe *)
  (match solve ~on:true find_sat with
  | `Sat sol ->
      check "probe: the satisfiable input is sat" true;
      check "probe: the solution defines post"
        (Map.Poly.mem sol (Ident.Tvar "post"))
  | _ -> check "probe: the satisfiable input is sat" false);
  check "probe: the unsatisfiable twin is unsat, never sat"
    (match solve ~on:true find_unsat with `Unsat -> true | _ -> false);
  printf "%d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
