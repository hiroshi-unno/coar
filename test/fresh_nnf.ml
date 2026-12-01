(* Does a question asked in a context of its own reach Z3 in negation normal
 * form, with the answers it had, and does its budget hold?
 *
 * [Z3interface.check_sat ~fresh_solver:true] (and everything that reaches it:
 * [check_valid ~fresh_solver:true], the words question, the fresh retry) asks
 * in a context made for the question, where Z3 runs its default strategy.
 * The question is put in negation normal form there after its definitions
 * are inlined, whoever the caller is; the pooled path is left as it was.
 *
 * Checks, with no argument:
 * - shape: every formula a fresh question hands to the converter (read
 *   through [z3_input_hook]) is in negation normal form -- a negation only
 *   over an atom, no implication -- for questions written with negated
 *   quantifiers and implications over them, asked by [check_sat] and by
 *   [check_valid]; and a pooled question still reaches the converter as
 *   written (a non-normal input stays non-normal);
 * - answers: each question asked pooled and fresh is never [sat] one way and
 *   [unsat] the other, and each decided answer is the expected one;
 * - forms at the Z3 API: each question's text as written and in negation
 *   normal form, asked in a new context of Z3's own under the same budget,
 *   are never decided differently (each side's decided count printed).
 * With SMT-LIB files as arguments: each file's assertions asked under a budget
 * of [FRESH_NNF_MS] milliseconds (default 1000) three ways -- through
 * [check_sat ~fresh_solver:true], in a new context through the Z3 API as
 * written, and the same after [(push)] -- with the answer and the seconds
 * each took, and a budget overrun (more than twice the budget plus a second)
 * reported, not failed: the budget is Z3's own parameter, and whether Z3
 * honours it on a shape is what is being measured.
 * Prints one line per check and exits 1 on a failure.
 *
 * Build and run from the repository root with
 *   dune build test/fresh_nnf.exe && ./_build/default/test/fresh_nnf.exe *)

open Core

open Ast.LogicOld
module Z = Z3Smt.Z3interface

let failures = ref 0

let check name ok detail =
  printf "%-62s %s  %s\n%!" name (if ok then "ok" else "FAIL") detail;
  if not ok then incr failures

let read_file file =
  SMT.Smtlib2.from_smt2_file ~print:(fun _ -> ()) ~inline:true file

let parse_formula text =
  let file = Filename_unix.temp_file "fresh_nnf" ".smt2" in
  Out_channel.write_all file ~data:text;
  let phi = read_file file in
  Core_unix.unlink file;
  phi

let rec is_nnf = function
  | Formula.Atom _ -> true
  | UnaryOp (Not, Atom _, _) -> true
  | UnaryOp (_, _, _) -> false
  | BinaryOp (Imply, _, _, _) -> false
  | BinaryOp (_, p1, p2, _) -> is_nnf p1 && is_nnf p2
  | Bind (_, _, p, _) -> is_nnf p
  | LetFormula (_, _, _, p, _) -> is_nnf p
  | LetRec ([], p, _) -> is_nnf p
  | LetRec _ -> false

type outcome = Sat | Unsat | Undecided

let str_of_outcome = function
  | Sat -> "sat"
  | Unsat -> "unsat"
  | Undecided -> "undecided"

let outcome_of = function
  | `Sat _ -> Sat
  | `Unsat -> Unsat
  | `Unknown _ | `Timeout -> Undecided

let canary_decls =
  "(declare-sort a3 0) (declare-sort a0 0) (declare-sort a1 0) \
   (declare-datatypes ((T 0)) (((tup (p0 (Array Int a3)) (p1 Int))))) \
   (declare-const A (Array a0 (Array T (Array a0 Bool)))) (declare-const B \
   (Array a1 (Array a3 Bool))) (declare-const C (Array a1 (Array a3 Bool))) \
   (declare-const D (Array a0 Bool)) (declare-const E a0) (declare-const F a1) \
   (declare-const G a0) (declare-const H a3) "

(* (name, declarations, the asserted formula as written, the same in negation
   normal form, the expected answer of a satisfiability question) *)
let questions =
  [
    ( "negated existential",
      "",
      "(not (exists ((x Int)) (> x 0)))",
      "(forall ((x Int)) (<= x 0))",
      Unsat );
    ( "negated forall-exists",
      "",
      "(not (forall ((x Int)) (exists ((y Int)) (> y x))))",
      "(exists ((x Int)) (forall ((y Int)) (<= y x)))",
      Unsat );
    ( "negated bounded forall",
      "(declare-const c Int) ",
      "(not (forall ((x Int)) (>= x c)))",
      "(exists ((x Int)) (< x c))",
      Sat );
    ( "implication over a forall (array)",
      "(declare-const a (Array Int Int)) ",
      "(=> (forall ((i Int)) (= (select a i) 0)) (= (select a 3) 1))",
      "(or (exists ((i Int)) (not (= (select a i) 0))) (= (select a 3) 1))",
      Sat );
    ( "negated implication (array)",
      "(declare-const a (Array Int Int)) (declare-const k Int) ",
      "(and (forall ((i Int)) (= (select a i) 0)) (not (=> (> k 0) (= (select \
       a 3) 0))))",
      "(and (forall ((i Int)) (= (select a i) 0)) (> k 0) (not (= (select a 3) \
       0)))",
      Unsat );
    ( "negated pointwise weakening (sequence)",
      "(declare-const s (Seq Int)) ",
      "(not (=> (forall ((i Int)) (=> (and (<= 0 i) (< i (seq.len s))) (>= \
       (seq.nth s i) 0))) (forall ((i Int)) (=> (and (<= 0 i) (< i (seq.len \
       s))) (>= (seq.nth s i) (- 1))))))",
      "(and (forall ((i Int)) (or (not (<= 0 i)) (not (< i (seq.len s))) (>= \
       (seq.nth s i) 0))) (exists ((i Int)) (and (<= 0 i) (< i (seq.len s)) \
       (not (>= (seq.nth s i) (- 1))))))",
      Unsat );
    ( "negated disjunction of existentials (canary)",
      canary_decls,
      "(not (or (not (select D E)) (not (select D G)) (select (select B F) H) \
       (exists ((x a0) (f (Array Int a3))) (and (not (select (select C F) \
       (select f 0))) (select (select (select A G) (tup f 1)) x))) (exists ((f \
       (Array Int a3))) (not (select (select (select A G) (tup f 0)) G))) \
       (exists ((f (Array Int a3))) (and (not (select (select (select A G) \
       (tup f 1)) E)) (= H (select f 0))))))",
      "(and (select D E) (select D G) (not (select (select B F) H)) (forall ((x \
       a0) (f (Array Int a3))) (or (select (select C F) (select f 0)) (not \
       (select (select (select A G) (tup f 1)) x)))) (forall ((f (Array Int \
       a3))) (select (select (select A G) (tup f 0)) G)) (forall ((f (Array \
       Int a3))) (or (select (select (select A G) (tup f 1)) E) (not (= H \
       (select f 0))))))",
      Sat );
  ]

(* validity questions: (name, declarations, formula, valid?) *)
let validity =
  [
    ("valid forall-exists", "", "(forall ((x Int)) (exists ((y Int)) (> y x)))", true);
    ("invalid forall", "", "(forall ((x Int)) (> x 0))", false);
    ( "valid array weakening",
      "(declare-const a (Array Int Int)) ",
      "(=> (forall ((i Int)) (>= (select a i) 0)) (forall ((i Int)) (>= \
       (select a i) (- 1))))",
      true );
  ]

let timeout = Some 5000

let collected = ref []

let with_collect f =
  collected := [];
  (Z.z3_input_hook := fun fresh phis -> collected := (fresh, phis) :: !collected);
  let r = f () in
  (Z.z3_input_hook := fun _ _ -> ());
  (r, List.rev !collected)

let fresh_inputs_nnf inputs =
  List.for_all inputs ~f:(fun (fresh, phis) ->
      (not fresh) || List.for_all phis ~f:is_nnf)

let shape_and_answers () =
  List.iter questions ~f:(fun (name, decls, written, _, expected) ->
      let phi = parse_formula (decls ^ "(assert " ^ written ^ ")") in
      let fresh, inputs =
        with_collect (fun () ->
            outcome_of
              (Z.check_sat ~timeout ~fresh_solver:true ~id:None Map.Poly.empty
                 [ phi ]))
      in
      check
        ("shape: " ^ name)
        ((not (List.is_empty inputs)) && fresh_inputs_nnf inputs)
        (sprintf "written in nnf: %b; %d fresh input(s)" (is_nnf phi)
           (List.count inputs ~f:fst));
      let pooled, pinputs =
        with_collect (fun () ->
            outcome_of (Z.check_sat ~timeout ~id:None Map.Poly.empty [ phi ]))
      in
      (* the pooled path is not rewritten: a non-normal question reaches it
         non-normal *)
      check
        ("pooled untouched: " ^ name)
        (is_nnf phi
        || List.exists pinputs ~f:(fun (f, phis) ->
               (not f) && not (List.for_all phis ~f:is_nnf)))
        "";
      let agree =
        not
          (match (fresh, pooled) with
          | Sat, Unsat | Unsat, Sat -> true
          | _ -> false)
      in
      let as_expected o =
        match o with Undecided -> true | o -> Stdlib.( = ) o expected
      in
      check
        ("answers: " ^ name)
        (agree && as_expected fresh && as_expected pooled)
        (sprintf "fresh %s, pooled %s, expected %s" (str_of_outcome fresh)
           (str_of_outcome pooled) (str_of_outcome expected)));
  List.iter validity ~f:(fun (name, decls, text, valid) ->
      let phi = parse_formula (decls ^ "(assert " ^ text ^ ")") in
      let r, inputs =
        with_collect (fun () ->
            Z.check_valid ~timeout ~fresh_solver:true ~id:None Map.Poly.empty
              phi)
      in
      let str =
        match r with
        | `Valid -> "valid"
        | `Invalid _ -> "invalid"
        | `Unknown _ -> "unknown"
        | `Timeout -> "timeout"
        | _ -> "other"
      in
      let ok =
        match r with
        | `Valid -> valid
        | `Invalid _ -> not valid
        | _ -> true
      in
      check ("validity shape: " ^ name)
        ((not (List.is_empty inputs)) && fresh_inputs_nnf inputs)
        (sprintf "%d fresh input(s)" (List.count inputs ~f:fst));
      check ("validity answer: " ^ name) ok str)

(* a question's text asked in a new context of Z3's own, through the API *)
let api_check ?(push = false) ~ms text =
  let ctx = Z3.mk_context [ ("model", "true") ] in
  let asts = Z3.SMT.parse_smtlib2_string ctx text [] [] [] [] in
  let solver = Z3.Solver.mk_solver ctx None in
  let params = Z3.Params.mk_params ctx in
  Z3.Params.add_int params (Z3.Symbol.mk_string ctx "timeout") ms;
  Z3.Solver.set_parameters solver params;
  if push then Z3.Solver.push solver;
  Z3.Solver.add solver (Z3.AST.ASTVector.to_expr_list asts);
  let t0 = Time_float.now () in
  let r =
    match Z3.Solver.check solver [] with
    | Z3.Solver.SATISFIABLE ->
        (* a model is reported with how many assertions it makes true
           (completed), so that a [sat] can be told from a wrong one *)
        (match Z3.Solver.get_model solver with
        | Some m ->
            let es = Z3.AST.ASTVector.to_expr_list asts in
            let t =
              List.count es ~f:(fun e ->
                  match Z3.Model.eval m e true with
                  | Some v -> Z3.Boolean.is_true v
                  | None -> false)
            in
            let f =
              List.count es ~f:(fun e ->
                  match Z3.Model.eval m e true with
                  | Some v -> Z3.Boolean.is_false v
                  | None -> false)
            in
            printf "  model: %d of %d assertions true, %d false\n%!" t
              (List.length es) f
        | None -> ());
        Sat
    | Z3.Solver.UNSATISFIABLE -> Unsat
    | Z3.Solver.UNKNOWN -> Undecided
  in
  (r, Time_float.Span.to_sec (Time_float.diff (Time_float.now ()) t0))

let api_forms () =
  let decided = ref (0, 0) in
  List.iter questions ~f:(fun (name, decls, written, nnf, _) ->
      let w, _ = api_check ~ms:5000 (decls ^ "(assert " ^ written ^ ")") in
      let n, _ = api_check ~ms:5000 (decls ^ "(assert " ^ nnf ^ ")") in
      let dw, dn = !decided in
      decided :=
        ( (dw + match w with Undecided -> 0 | _ -> 1),
          dn + match n with Undecided -> 0 | _ -> 1 );
      check ("api forms: " ^ name)
        (not
           (match (w, n) with
           | Sat, Unsat | Unsat, Sat -> true
           | _ -> false))
        (sprintf "written %s, nnf %s" (str_of_outcome w) (str_of_outcome n)));
  let dw, dn = !decided in
  printf "api forms decided: written %d, nnf %d of %d\n%!" dw dn
    (List.length questions)

let strip_commands text =
  String.split_lines text
  |> List.filter ~f:(fun l ->
         let l = String.strip l in
         not
           (String.is_prefix l ~prefix:";"
           || String.is_prefix l ~prefix:"(check-sat"
           || String.is_prefix l ~prefix:"(get-"
           || String.is_prefix l ~prefix:"(exit"))
  |> String.concat ~sep:"\n"

let run_file ~ms file =
  let over secs = Float.(secs > (2. *. of_int ms /. 1000.) +. 1.) in
  let line way (o, secs) =
    printf "FILE %s %s %s %.2f s%s\n%!" (Filename.basename file) way
      (str_of_outcome o) secs
      (if over secs then " OVER-BUDGET" else "")
  in
  let t0 = Time_float.now () in
  (* the dumps name shared subterms with [let]s, which the converter does not
     take; inlining them is what every caller does before asking *)
  let phi = Formula.elim_let (read_file file) in
  let o =
    outcome_of
      (Z.check_sat ~timeout:(Some ms) ~fresh_solver:true ~id:None
         Map.Poly.empty [ phi ])
  in
  line "wrapper-fresh"
    (o, Time_float.Span.to_sec (Time_float.diff (Time_float.now ()) t0));
  let text = strip_commands (In_channel.read_all file) in
  line "api-as-written" (api_check ~ms text);
  line "api-push" (api_check ~push:true ~ms text)

exception Nested_retry_probe

(* A fresh-query input hook may itself ask a fresh question. Its dynamic
   retry label belongs to a scope, including when the nested question raises. *)
let nested_retry_label_controls () =
  let previous_hook = !Z.z3_input_hook in
  let previous_label = Stdlib.Domain.DLS.get Z.fresh_retry_in_progress_key in
  Exn.protect
    ~finally:(fun () ->
      Z.z3_input_hook := previous_hook;
      Stdlib.Domain.DLS.set Z.fresh_retry_in_progress_key previous_label)
    ~f:(fun () ->
      List.iter [ false; true ] ~f:(fun raises ->
          let stage = ref 0 in
          let outer_label = ref false in
          let after_nested = ref false in
          let phi name =
            Formula.eq (Term.mk_var (Ast.Ident.Tvar name) T_int.SInt)
              (T_int.from_int 1)
          in
          Z.z3_input_hook := (fun fresh _ ->
            if fresh then
              match !stage with
              | 0 ->
                  stage := 1;
                  outer_label := Stdlib.Domain.DLS.get Z.fresh_retry_in_progress_key;
                  (try
                     ignore
                       (Z.check_sat_fresh ~timeout:(Some 1000) ~id:None
                          Map.Poly.empty [ phi "nested_retry_inner" ])
                   with Nested_retry_probe -> ());
                  after_nested := Stdlib.Domain.DLS.get Z.fresh_retry_in_progress_key
              | 1 -> stage := 2; if raises then raise Nested_retry_probe
              | _ -> ());
          ignore
            (Z.check_sat_fresh ~timeout:(Some 1000) ~id:None Map.Poly.empty
               [ phi "nested_retry_outer" ]);
          let suffix = if raises then "exception" else "success" in
          check ("nested retry label: inner query reached, " ^ suffix)
            (Int.equal !stage 2) "";
          check ("nested retry label: outer scope survives, " ^ suffix)
            (!outer_label && !after_nested) "";
          check ("nested retry label: initial scope restored, " ^ suffix)
            (Bool.equal
               (Stdlib.Domain.DLS.get Z.fresh_retry_in_progress_key)
               previous_label) ""))

(* Exercise the actual diagnostic policy composition with controlled solver
   responses. Real Z3 Unknown depends on identifier draws; output association
   and retry selection must hold for every outcome independently of them. *)
let diagnostic_comparison_controls () =
  let cases =
    [ ("unknown/sat", `Unknown "primary", Some (`Sat "fresh"),
       `Sat "fresh", [ "fresh-values" ], true);
      ("unknown/unsat", `Unknown "primary", Some `Unsat,
       `Unsat, [], true);
      ("unknown/unknown", `Unknown "primary", Some (`Unknown "fresh"),
       `Unknown "primary", [ "primary-values" ], true);
      ("unknown/refused", `Unknown "primary", None,
       `Unknown "primary", [ "primary-values" ], true);
      ("sat/sat", `Sat "primary", Some (`Sat "fresh"),
       `Sat "primary", [ "primary-values" ], false);
      ("sat/unsat", `Sat "primary", Some `Unsat,
       `Sat "primary", [ "primary-values" ], false);
      ("unsat/sat", `Unsat, Some (`Sat "fresh"),
       `Unsat, [ "primary-values" ], false);
      ("timeout/sat", `Timeout, Some (`Sat "fresh"),
       `Timeout, [ "primary-values" ], false) ]
  in
  List.iter cases ~f:(fun (name, pooled, alt, expected, values, retry) ->
      let out = ref [ "stale" ] in
      let events = ref [] in
      let got =
        Z.check_sat_diagnostic_comparison ~fun_values_out:out ~empty:[]
          ~primary:(fun dst ->
            events := !events @ [ "primary" ];
            Option.iter dst ~f:(fun dst -> dst := [ "primary-values" ]);
            pooled)
          ~comparison:(fun ~is_retry dst ->
            events := !events @ [ "comparison" ];
            check ("ALT retry classification " ^ name) (Bool.equal is_retry retry) "";
            dst := (match alt with Some (`Sat _) -> [ "fresh-values" ] | _ -> []);
            alt)
          ~record:(fun primary alternative ->
            events := !events @ [ "record" ];
            check ("ALT records original responses " ^ name)
              (Poly.equal primary pooled && Poly.equal alternative alt) "")
          ()
      in
      check ("ALT model and function values stay associated " ^ name)
        (Poly.equal got expected && Poly.equal !out values) "";
      check ("ALT callbacks occur once in order " ^ name)
        (Poly.equal !events [ "primary"; "comparison"; "record" ]) "");
  let got =
    Z.check_sat_diagnostic_comparison ~empty:[]
      ~primary:(fun _ -> `Unknown "primary")
      ~comparison:(fun ~is_retry:_ out -> out := []; Some (`Sat "fresh"))
      ~record:(fun _ _ -> ()) ()
  in
  check "ALT accepts a fresh decision without an output receiver"
    (Poly.equal got (`Sat "fresh")) ""

let () =
  match List.tl_exn (Array.to_list (Sys.get_argv ())) with
  | [] ->
      nested_retry_label_controls ();
      diagnostic_comparison_controls ();
      shape_and_answers ();
      api_forms ();
      printf "%d failure(s)\n" !failures;
      if !failures > 0 then exit 1
  | files ->
      let ms =
        Option.value_map (Sys.getenv "FRESH_NNF_MS") ~default:1000
          ~f:Int.of_string
      in
      List.iter files ~f:(fun f ->
          try run_file ~ms f
          with exn_ when not (Common.Timer.is_async exn_) ->
            printf "FILE %s error: %s\n%!" (Filename.basename f)
              (Exn.to_string exn_));
      printf "DONE\n"
