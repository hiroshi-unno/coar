(* Does the true-precondition probe ([probes.true_precondition] of the PCSat
 * configuration) keep its contract?  The input file is read again with the
 * unknowns it names -- ordinary and Boolean -- defined as [true], and the problem is
 * solved; only a [sat] of that problem is read, and it is extended with the
 * [true]s.  What is held:
 *   - qualification (the reader's [define_true]): a named ordinary Boolean
 *     unknown is replaced and leaves the signature; an unnamed one is not, nor
 *     a named well-founded one; a name outside the signature is ignored;
 *     an existential the unknown occurred under is no longer skolemised (the
 *     witness predicate is gone with it); and the clause set is the one the
 *     same input gives with the unknown defined as [true] in the file;
 *   - a problem that [p := true] solves is answered [sat] by the probe, with
 *     [p] defined as [true] in the solution;
 *   - a problem that [p := true] makes unsatisfiable while it is satisfiable
 *     (another clause forces [p] false somewhere) is still answered [sat]:
 *     the probe's outcome is discarded and the problem solved as given;
 *   - an unsatisfiable problem stays [unsat] with the probe on;
 *   - with the switch off nothing is probed;
 *   - selection without names ([probes.true_precondition.witness_causing], the
 *     reader's [witness_causing_unknowns]): an unknown beneath a written
 *     [exists] in a head or a written [forall] in a body is selected, one
 *     beneath a [forall] in a head or at the top of a body is not, nor one
 *     that is not an unknown; and the probe with this selection answers,
 *     discards and stays [unsat] exactly as with the name;
 *   - with the probe raced in a forked copy
 *     ([probes.true_precondition.mode]) the three verdicts are the same.
 *
 * Build and run from the repository root (configuration files are read by
 * relative path) with
 *   dune build test/true_precondition.exe && ./_build/default/test/true_precondition.exe *)

open Core
open Ast
module TP = PCSatCommon.TruePrecondition

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

(* [text] written to a file, which the probe reads again *)
let with_file text f =
  let file = Filename_unix.temp_file "true_precondition" ".smt2" in
  Out_channel.write_all file ~data:text;
  Exn.protect ~f:(fun () -> f file) ~finally:(fun () -> Sys_unix.remove file)

let parse ?(names = []) ?defined file =
  PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true ~skolem_pred:true
    ~define_true_names:names ?defined_true:defined file

(* [p] is demanded of every [y] in [0, 3) beneath an inner forall, and
   assumed by the loop; [extra] is one more clause *)
let problem extra =
  sprintf
    {|(set-logic HORN)
(declare-fun p (Int) Bool)
(declare-fun inv (Int) Bool)
(assert (forall ((a Int)) (=> (= a 0)
  (forall ((y Int)) (=> (and (<= 0 y) (< y 3)) (p y))))))
(assert (forall ((x Int)) (=> (= x 0) (inv x))))
(assert (forall ((x Int)) (=> (and (inv x) (< x 3) (p x)) (inv (+ x 1)))))
(assert (forall ((x Int)) (=> (and (inv x) (> x 3)) false)))
%s
(check-sat)
|}
    extra

let solvable = problem ""

(* forces [p] false at 10, so [p := true] is refuted while [p := 0 <= y < 3]
   solves it *)
let true_refuted =
  problem "(assert (forall ((x Int)) (=> (and (p x) (= x 10)) false)))"

(* unsatisfiable whatever [p] is: [p 1] is demanded and [p 1] is refuted *)
let unsat = problem "(assert (forall ((x Int)) (=> (and (p x) (= x 1)) false)))"

let census_text =
  {|(set-logic HORN)
(declare-fun p (Int) Bool)
(declare-fun q (Int) Bool)
(declare-fun r (Int) Bool)
(declare-wfp w (Int Int) Bool)
(assert (forall ((a Int)) (=> (= a 0) (forall ((y Int)) (=> (< y a) (p y))))))
(assert (forall ((x Int)) (=> (= x 0) (q x))))
(assert (forall ((x Int)) (=> (and (p x) (q x) (r x)) (> x 0))))
(assert (forall ((a Int)) (=> (= a 0) (forall ((y Int)) (=> (< y a) (w y a))))))
(check-sat)
|}

(* [p] demanded beneath a forall in a head, and assumed beneath a forall in
   the loop's body, which the reader skolemises because [p] occurs under it *)
let assumed_under_forall extra =
  sprintf
    {|(set-logic HORN)
(declare-fun p (Int) Bool)
(declare-fun inv (Int) Bool)
(assert (forall ((a Int)) (=> (= a 0)
  (forall ((y Int)) (=> (and (<= 0 y) (< y 3)) (p y))))))
(assert (forall ((x Int)) (=> (= x 0) (inv x))))
(assert (forall ((x Int)) (=> (and (inv x) (< x 3)
  (forall ((y Int)) (=> (and (<= 0 y) (< y 3)) (p y)))) (inv (+ x 1)))))
(assert (forall ((x Int)) (=> (and (inv x) (> x 3)) false)))
%s
(check-sat)
|}
    extra

let solver ?(auto = false) ?(parallel = false) ~probe () =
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
          true_precondition =
            {
              cfg.PCSat.Config.probes.true_precondition with
              mode =
                PCSat.Config.probe_mode_of
                  ~on:
                    ((not (List.is_empty (if probe then [ "p" ] else [])))
                    || auto)
                  ~raced:parallel;
              names = (if probe then [ "p" ] else []);
              witness_causing = auto;
            };
          witness_seed =
            {
              cfg.PCSat.Config.probes.witness_seed with
              mode =
                PCSat.Config.probe_mode_of ~on:false
                  ~raced:
                    (PCSat.Config.probe_raced
                       cfg.PCSat.Config.probes.witness_seed.mode);
            };
          upper_bound_definition =
            {
              cfg.PCSat.Config.probes.upper_bound_definition with
              mode =
                PCSat.Config.probe_mode_of ~on:false
                  ~raced:
                    (PCSat.Config.probe_raced
                       cfg.PCSat.Config.probes.upper_bound_definition.mode);
            };
          least_definition =
            {
              cfg.PCSat.Config.probes.least_definition with
              mode =
                PCSat.Config.probe_mode_of ~on:false
                  ~raced:
                    (PCSat.Config.probe_raced
                       cfg.PCSat.Config.probes.least_definition.mode);
            };
        };
      (* the forced-true reading and the witness-seed probe, both defaults,
         would decide these inputs before the probe under test; off.  A test
         that isolates one stage of an ordered chain has to switch off every
         earlier stage, including ones added after it *)
      reader = { cfg.PCSat.Config.reader with define_forced_true = false };
      (* nor may a probe that became a default later and runs first: the
         least-definition probe and the upper-bound-definition probe (both
         switched off above) each answer the satisfiable twin [sat] before
         this probe is tried, which left it [`Not_tried] *)
      check_solution = false;
    }

let solve ?auto ?parallel ~probe text =
  let (module S : PCSat.Solver.SolverType) = solver ?auto ?parallel ~probe () in
  TP.set_last_probe `Not_tried;
  with_file text @@ fun file ->
  let answer =
    match S.solve ~filename:(Some file) (parse file) with
    | Ok (PCSP.Problem.Sat sol, _) -> `Sat sol
    | Ok (PCSP.Problem.Unsat _, _) -> `Unsat
    | Ok _ -> `Other
    | Error e -> `Error (Error.to_string_hum e)
  in
  (answer, TP.last_probe_here ())

(* a [solve] outcome in words, for a failing check's message *)
let str_outcome (answer, probe) =
  (match answer with
  | `Sat _ -> "sat"
  | `Unsat -> "unsat"
  | `Other -> "other"
  | `Error e -> "error " ^ e)
  ^ ", probe "
  ^
  match probe with
  | `Not_tried -> "not tried"
  | `Answered -> "answered"
  | `Discarded -> "discarded"

let is_true_lambda t =
  let rec body = function
    | Logic.Bin (Logic.Lambda, _, _, b, _) -> body b
    | t -> t
  in
  Logic.BoolTerm.is_true (body t)

(* with file arguments, print each file's selection without names and stop
   (an instrument: which unknowns the probe would try on an input) *)
let () =
  match List.tl (Array.to_list (Sys.get_argv ())) with
  | Some (_ :: _ as files) ->
      List.iter files ~f:(fun file ->
          let defined = ref [] in
          let pcsp =
            PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true
              ~skolem_pred:true ~define_true_witness_causing:true
              ~defined_true:defined file
          in
          printf "%s: %d selected (%s); %d unknowns left\n" file
            (List.length !defined)
            (String.concat ~sep:" " (List.map !defined ~f:Ident.name_of_tvar))
            (Map.Poly.length (PCSP.Problem.senv_of pcsp));
          if Option.is_some (Sys.getenv "TRUE_PRECONDITION_DUMP") then
            print_endline (PCSP.Problem.str_of pcsp));
      exit 0
  | _ -> ()

let () =
  let names named =
    with_file census_text @@ fun file ->
    let defined = ref [] in
    let pcsp = parse ~names:named ~defined file in
    ( List.map !defined ~f:Ident.name_of_tvar,
      List.map (Map.Poly.keys (PCSP.Problem.senv_of pcsp)) ~f:Ident.name_of_tvar )
  in
  let replaced, senv = names [ "p" ] in
  check "qualify: a named ordinary unknown is replaced"
    (List.equal String.equal replaced [ "p" ]);
  check "qualify: and leaves the signature"
    (not (List.mem senv "p" ~equal:String.equal));
  check "qualify: nothing unnamed" (List.is_empty (fst (names [])));
  check "qualify: not a named well-founded unknown"
    (List.equal String.equal (fst (names [ "p"; "w" ])) [ "p" ]);
  check "qualify: a name outside the signature is ignored"
    (List.equal String.equal (fst (names [ "q"; "nosuch" ])) [ "q" ]);
  (* the reason for reading again: an existential an unknown occurs under is
     skolemised into a functional predicate, and with the unknown defined as
     [true] it is not *)
  let skolem_text =
    {|(set-logic HORN)
(declare-fun p (Int) Bool)
(declare-fun q (Int) Bool)
(assert (forall ((x Int)) (=> (q x) (exists ((y Int)) (and (> y x) (p y))))))
(assert (forall ((x Int)) (=> (= x 0) (q x))))
(check-sat)
|}
  in
  let count named =
    with_file skolem_text @@ fun file ->
    Map.Poly.length (PCSP.Problem.senv_of (parse ~names:named file))
  in
  check "qualify: defining the unknown removes the witness predicate too"
    (count [] >= 3 && count [ "p" ] = 1);
  (* reading with [p] replaced gives the clause set of the same input with
     [p] defined as [true] in the file, up to the names of variables: a
     quantifier whose body the replacement makes constant leaves no variable
     behind in its clause *)
  let shape text named =
    with_file text @@ fun file ->
    let pcsp = parse ~names:named file in
    String.split_lines (PCSP.Problem.str_of pcsp)
    |> List.map ~f:(fun l ->
        Str.global_replace (Str.regexp "#tvar[0-9]+") "#t" l)
    |> List.sort ~compare:String.compare
  in
  let decl = "(declare-fun p (Int) Bool)" in
  let defn = "(define-fun p ((z Int)) Bool true)" in
  let replace_decl text =
    Str.global_replace (Str.regexp_string decl) defn text
  in
  let nested_text =
    {|(set-logic HORN)
(declare-fun p (Int) Bool)
(declare-fun q (Int) Bool)
(define-fun pre ((v Int)) Bool
  (forall ((e Int) (i Int)) (or (not (< e v)) (and true (and true true) (p e)))))
(assert (forall ((x Int)) (=> (= x 0) (and (q x) (pre x)))))
(assert (forall ((x Int)) (=> (and (q x) (pre x)) (and (q (+ x 1)) (pre (+ x 1))))))
(check-sat)
|}
  in
  check "qualify: the same clause set as the input with p defined as true"
    (List.equal String.equal
       (shape census_text [ "p" ])
       (shape (replace_decl census_text) [])
    && List.equal String.equal
         (shape nested_text [ "p" ])
         (shape (replace_decl nested_text) []));
  (match solve ~probe:true solvable with
  | `Sat sol, `Answered ->
      check "solvable: answered by the probe" true;
      check "solvable: p := true in the solution"
        (match Map.Poly.find sol (Ident.Tvar "p") with
        | Some t -> is_true_lambda t
        | None -> false)
  | _ -> check "solvable: answered by the probe" false);
  (match solve ~probe:true true_refuted with
  | `Sat sol, `Discarded ->
      check "true refuted: probe discarded, still sat" true;
      check "true refuted: p is not true in the solution"
        (match Map.Poly.find sol (Ident.Tvar "p") with
        | Some t -> not (is_true_lambda t)
        | None -> true)
  | _ -> check "true refuted: probe discarded, still sat" false);
  (match solve ~probe:true unsat with
  | `Unsat, `Discarded -> check "unsat: stays unsat, probe discarded" true
  | _ -> check "unsat: stays unsat, probe discarded" false);
  (match solve ~probe:false solvable with
  | `Sat _, `Not_tried -> check "off: sat, nothing probed" true
  | _ -> check "off: sat, nothing probed" false);
  (* selection without names *)
  let selected text =
    with_file text @@ fun file ->
    let sexps =
      In_channel.with_file file ~f:(fun ic ->
          SMT.Parser.program SMT.Lexer.token (Lexing.from_channel ic))
    in
    let phis, envs =
      SMT.Smtlib2.toplevel ~print:(fun _ -> ()) ~inline:true []
        {
          decl_reading = SMT.Problem.Synthesize;
          lifted_universals = Map.Poly.empty;
          candidates = Map.Poly.empty;
          uni_sort = Set.Poly.empty;
          uni_senv = Map.Poly.empty;
          exi_senv = Map.Poly.empty;
          dep_map = Map.Poly.empty;
          kind_map = Map.Poly.empty;
          fenv = Map.Poly.empty;
          dtenv = Map.Poly.empty;
        }
        sexps
    in
    List.sort ~compare:String.compare
      (PCSP.Parser.witness_causing_unknowns phis envs)
  in
  check "select: beneath an exists in a head"
    (List.equal String.equal (selected skolem_text) [ "p" ]);
  check "select: beneath a forall in a body"
    (List.equal String.equal (selected (assumed_under_forall "")) [ "p" ]);
  check "select: not beneath a forall in a head, nor at the top of a body"
    (List.is_empty (selected solvable) && List.is_empty (selected census_text));
  check "select: a theory-only quantifier selects nothing"
    (List.is_empty
       (selected
          {|(set-logic HORN)
(declare-fun q (Int) Bool)
(assert (forall ((x Int)) (=> (and (q x) (forall ((y Int)) (> (+ x y y) y))) false)))
(check-sat)
|}));
  (match solve ~auto:true ~probe:false (assumed_under_forall "") with
  | `Sat sol, `Answered ->
      check "auto: answered by the probe" true;
      check "auto: p := true in the solution"
        (match Map.Poly.find sol (Ident.Tvar "p") with
        | Some t -> is_true_lambda t
        | None -> false)
  | _ -> check "auto: answered by the probe" false);
  (match
     solve ~auto:true ~probe:false
       (assumed_under_forall
          "(assert (forall ((x Int)) (=> (and (p x) (= x 10)) false)))")
   with
  | `Sat _, `Discarded -> check "auto, true refuted: discarded, still sat" true
  | r ->
      check
        ("auto, true refuted: discarded, still sat (got " ^ str_outcome r ^ ")")
        false);
  (match
     solve ~auto:true ~probe:false
       (assumed_under_forall
          "(assert (forall ((x Int)) (=> (and (p x) (= x 1)) false)))")
   with
  | `Unsat, `Discarded -> check "auto, unsat: stays unsat, discarded" true
  | _ -> check "auto, unsat: stays unsat, discarded" false);
  (match solve ~auto:true ~probe:false solvable with
  | `Sat _, `Not_tried -> check "auto: nothing selected, nothing probed" true
  | _ -> check "auto: nothing selected, nothing probed" false);
  (* [probes.true_precondition.mode]: the probe raced in a forked copy.
     Which side answers first is a matter of timing, and when the copy wins
     it is the copy that goes on with this program, so only the verdict is
     held: each answer is one the sequential order could give. *)
  (match solve ~auto:true ~parallel:true ~probe:false (assumed_under_forall "") with
  | `Sat _, _ -> check "parallel: a problem p := true solves is sat" true
  | _ -> check "parallel: a problem p := true solves is sat" false);
  (match
     solve ~auto:true ~parallel:true ~probe:false
       (assumed_under_forall
          "(assert (forall ((x Int)) (=> (and (p x) (= x 10)) false)))")
   with
  | `Sat _, _ -> check "parallel, true refuted: still sat" true
  | _ -> check "parallel, true refuted: still sat" false);
  (match
     solve ~auto:true ~parallel:true ~probe:false
       (assumed_under_forall
          "(assert (forall ((x Int)) (=> (and (p x) (= x 1)) false)))")
   with
  | `Unsat, _ -> check "parallel, unsat: stays unsat" true
  | _ -> check "parallel, unsat: stays unsat" false);
  printf "true_precondition: %d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
