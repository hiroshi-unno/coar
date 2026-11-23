(* Does the counted-recursion encoding ([recursive_functions.graph] of the PCSat
 * configuration, [PCSP.RecFunGraph.encode]) keep its contract?  What is held:
 *   - the shape: a [define-fun-rec] is counted exactly when its body is
 *     [ite (k <= c) base step] (also spelled [k < c + 1], [c >= k]) with one
 *     recursive call at [k - 1] passing every other argument on; a body
 *     guarded by [k = 0], one with two recursive calls, one recursing at
 *     [k - 2] and one changing another argument are not;
 *   - the encoding: on a goal with two applications of a counted function at
 *     one counter term, exactly one unknown is introduced, of arity
 *     (variables of the applications) + 1 + 2, with a base and a step
 *     clause, and no application of the function is left in the problem,
 *     nor its definition in the problem's environment (one still applied
 *     under a binder stays);
 *     applications at two counter terms give two unknowns; a problem with no
 *     counted function, or none applied outside a binder, is returned as it
 *     is;
 *   - equisatisfiability, end to end: small relational properties of a
 *     counted sum (true and false twins, one and two applications, guarded
 *     and not, each with a linear invariant) get the verdict their twin is named for from the encoded
 *     problem;
 *   - with [~unknown_free_only:true], a constraint that mentions an unknown
 *     is kept as it is and an unknown-free one beside it is still encoded.
 *
 * With file arguments it prints each file's encoded problem and stops (an
 * instrument).
 *
 * Build and run from the repository root (configuration files are read by
 * relative path) with
 *   dune build test/rec_fun_graph.exe && ./_build/default/test/rec_fun_graph.exe *)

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
  let file = Filename_unix.temp_file "rec_fun_graph" ".smt2" in
  Out_channel.write_all file ~data:text;
  Exn.protect ~f:(fun () -> f file) ~finally:(fun () -> Sys_unix.remove file)

let parse file =
  PCSP.Parser.from_smt2_file
    ~print:(fun _ -> ())
    ~inline:true ~skolem_pred:true file

let sum_def =
  {|(define-fun-rec sum ((x Int) (k Int)) Int
  (ite (<= k 0) 0 (+ (sum x (- k 1)) x)))|}

let add2_def =
  {|(define-fun-rec add2 ((x Int) (k Int)) Int
  (ite (<= k 0) x (+ (add2 x (- k 1)) 2)))|}

let problem defs asserts =
  sprintf "(set-logic HORN)\n%s\n%s\n(check-sat)\n" defs asserts

let counted_names text =
  with_file text @@ fun file ->
  let pcsp = parse file in
  PCSP.RecFunGraph.counted_defs (PCSP.Problem.params_of pcsp).PCSP.Params.fenv
  |> Map.Poly.keys
  |> List.map ~f:Ident.name_of_tvar
  |> List.sort ~compare:String.compare

let def name body =
  sprintf "(define-fun-rec %s ((x Int) (k Int)) Int\n  %s)" name body

(* a goal that applies every function named, so the reader keeps them *)
let uses names =
  String.concat ~sep:"\n"
  @@ List.map names ~f:(fun n ->
      sprintf "(assert (forall ((x Int)) (>= (%s x 3) 0)))" n)

let shape_tests () =
  let defs =
    [
      ("leq", "(ite (<= k 0) 0 (+ (leq x (- k 1)) x))", true);
      ("lt", "(ite (< k 1) 0 (+ (lt x (- k 1)) 1))", true);
      ("geq", "(ite (>= 2 k) x (+ (geq x (+ k (- 1))) 1))", true);
      ("eqz", "(ite (= k 0) 0 (+ (eqz x (- k 1)) x))", false);
      ("two", "(ite (<= k 1) 1 (+ (two x (- k 1)) (two x (- k 2))))", false);
      ("by2", "(ite (<= k 0) 0 (+ (by2 x (- k 2)) x))", false);
      ("moves", "(ite (<= k 0) 0 (+ (moves (+ x 1) (- k 1)) x))", false);
    ]
  in
  let text =
    problem
      (String.concat ~sep:"\n" (List.map defs ~f:(fun (n, b, _) -> def n b)))
      (uses (List.map defs ~f:(fun (n, _, _) -> n)))
  in
  let found = counted_names text in
  List.iter defs ~f:(fun (n, _, expected) ->
      check
        (sprintf "shape: %s is %scounted" n (if expected then "" else "not "))
        (Bool.equal expected (List.mem found n ~equal:String.equal)))

let has_app_of name pcsp =
  let fml = PCSP.Problem.old_formula_of pcsp in
  Set.exists (Formula.fvar_apps_of fml) ~f:(function
    | Term.FunApp (FVar (g, _, _), _, _) ->
        String.equal (Ident.name_of_tvar g) name
    | _ -> false)

let in_fenv name pcsp =
  Map.Poly.existsi (PCSP.Problem.params_of pcsp).PCSP.Params.fenv
    ~f:(fun ~key ~data:_ -> String.equal (Ident.name_of_tvar key) name)

let encode_text text =
  with_file text @@ fun file ->
  let pcsp = parse file in
  let pcsp', added = PCSP.RecFunGraph.encode pcsp in
  (pcsp, pcsp', added)

let arity pcsp v =
  match Map.Poly.find (PCSP.Problem.senv_of pcsp) v with
  | Some s -> List.length (Logic.Sort.args_of s)
  | None -> -1

let encoding_tests () =
  let two_apps =
    problem sum_def
      "(assert (forall ((x Int)) (=> (>= x 0) (= (sum (+ x 1) 4) (+ (sum x 4) \
       4)))))"
  in
  let pcsp, pcsp', added = encode_text two_apps in
  check "encode: one unknown for two applications at one counter"
    (List.length added = 1);
  check "encode: arity is 1 variable + counter + 2 results"
    (match added with [ v ] -> arity pcsp' v = 4 | _ -> false);
  check "encode: goal, base and step"
    (PCSP.Problem.num_constrs pcsp' = PCSP.Problem.num_constrs pcsp + 2);
  check "encode: no application of the function is left"
    (has_app_of "sum" pcsp && not (has_app_of "sum" pcsp'));
  check "encode: a definition nothing applies leaves the environment"
    (in_fenv "sum" pcsp && not (in_fenv "sum" pcsp'));
  let kept =
    problem sum_def
      "(assert (forall ((x Int)) (= (sum x 4) (sum x 4))))\n\
       (assert (forall ((x Int)) (exists ((y Int)) (= (sum y 3) (* 3 x)))))"
  in
  let _, pcsp', added = encode_text kept in
  check "encode: a definition still applied under a binder stays"
    (List.length added = 1 && in_fenv "sum" pcsp' && has_app_of "sum" pcsp');
  let two_counters =
    problem sum_def "(assert (forall ((x Int)) (= (sum x 4) (- (sum x 5) x))))"
  in
  let _, _, added = encode_text two_counters in
  check "encode: two counter terms give two unknowns" (List.length added = 2);
  let none =
    problem "(define-fun f ((x Int)) Int (+ x 1))"
      "(assert (forall ((x Int)) (> (f x) x)))"
  in
  let pcsp, pcsp', added = encode_text none in
  check "encode: no counted function, problem unchanged"
    (List.is_empty added && phys_equal pcsp pcsp');
  let bound =
    problem sum_def
      "(assert (forall ((x Int)) (exists ((y Int)) (= (sum y 3) (* 3 y)))))"
  in
  let pcsp, pcsp', added = encode_text bound in
  check "encode: an application over a bound variable is left alone"
    (List.is_empty added && phys_equal pcsp pcsp')

(* A recursive definition applying a universally quantified function: the
   reader passes the function as a trailing parameter (closure conversion),
   so the body is closed and the encoding sees the clause's own copy. *)
let occ_def =
  {|(declare-forall-sort a0)
(declare-forall-fun ix (a0) Int)
(define-fun-rec occ ((x Int) (s (Seq a0)) (k Int)) Int
  (ite (<= k 0) 0 (+ (occ x s (- k 1)) (ite (= (ix (seq.nth s (- k 1))) x) 1 0))))|}

let occ_goal =
  "(assert (forall ((x Int) (s (Seq a0))) (=> (and (not (= (ix (seq.nth s 0)) \
   x)) (not (= (occ x s 1) 0))) false)))"

let fenv_of pcsp = (PCSP.Problem.params_of pcsp).PCSP.Params.fenv
let find_def name pcsp = Map.Poly.find (fenv_of pcsp) (Ident.Tvar name)

let closed_def fenv (params, _, body, _, _) =
  Set.for_all (Term.tvs_of body) ~f:(fun x ->
      List.exists params ~f:(fun (y, _) -> Ident.tvar_equal x y)
      || Map.Poly.mem fenv x)

let param_names (params, _, _, _, _) =
  List.map params ~f:(fun (x, _) -> Ident.name_of_tvar x)

let lifting_tests () =
  let text = problem occ_def occ_goal in
  with_file text (fun file ->
      let pcsp = parse file in
      let fenv = fenv_of pcsp in
      match find_def "occ" pcsp with
      | None -> check "lift: occ is in the environment" false
      | Some ((params, sret, body, is_rec, prop) as d) ->
          check "lift: occ gets ix as a trailing parameter"
            (List.equal String.equal (param_names d) [ "x"; "s"; "k"; "ix" ]);
          check "lift: occ's body is closed" (closed_def fenv d);
          check "lift: occ is counted"
            (Map.Poly.mem
               (PCSP.RecFunGraph.counted_defs fenv)
               (Ident.Tvar "occ"));
          (* the same body with the lifted parameter dropped mentions [ix]
             free; the encoding must decline it rather than build clauses
             over an unbound variable *)
          let open_def =
            (List.take params (List.length params - 1), sret, body, is_rec, prop)
          in
          let fenv' =
            Map.Poly.set fenv ~key:(Ident.Tvar "occ") ~data:open_def
          in
          check "lift: a body with a free universal is not counted"
            (not
               (Map.Poly.mem
                  (PCSP.RecFunGraph.counted_defs fenv')
                  (Ident.Tvar "occ")));
          let _, added =
            try PCSP.RecFunGraph.encode pcsp
            with exn_ when not (Common.Timer.is_async exn_) ->
              (pcsp, [ Ident.Tvar ("raised: " ^ Exn.to_string exn_) ])
          in
          check
            (sprintf "lift: encode introduces one unknown (%s)"
               (String.concat ~sep:"," (List.map added ~f:Ident.name_of_tvar)))
            (List.length added = 1));
  (* transitive: a definition applying a lifted one is lifted too, and
     mutual recursion lifts the whole group *)
  let text =
    problem
      (occ_def
     ^ {|
(define-fun-rec occ2 ((x Int) (s (Seq a0)) (k Int)) Int
  (ite (<= k 0) 0 (+ (occ2 x s (- k 1)) (occ x s 1))))
(define-funs-rec ((ev ((s (Seq a0)) (k Int)) Bool) (od ((s (Seq a0)) (k Int)) Bool))
  ((ite (<= k 0) true (od s (- k 1))) (ite (<= k 0) (= (ix (seq.nth s 0)) 0) (ev s (- k 1)))))|}
      )
      "(assert (forall ((x Int) (s (Seq a0))) (>= (+ (occ2 x s 2) (ite (ev s \
       3) 1 0)) 0)))"
  in
  with_file text (fun file ->
      let pcsp = parse file in
      let fenv = fenv_of pcsp in
      List.iter
        [
          ("occ2", [ "x"; "s"; "k"; "ix" ]);
          ("ev", [ "s"; "k"; "ix" ]);
          ("od", [ "s"; "k"; "ix" ]);
        ]
        ~f:(fun (n, expected) ->
          match find_def n pcsp with
          | None -> check (sprintf "lift: %s is in the environment" n) false
          | Some d ->
              check
                (sprintf "lift: %s's parameters are %s" n
                   (String.concat ~sep:" " expected))
                (List.equal String.equal (param_names d) expected);
              check (sprintf "lift: %s's body is closed" n) (closed_def fenv d)))

(* [~unknown_free_only:true]: a constraint that mentions an unknown is kept
   as it is (the function stays applied and defined), an unknown-free one
   beside it is encoded as without the switch *)
let unknown_free_only_tests () =
  let encode_only text =
    with_file text @@ fun file ->
    let pcsp = parse file in
    let pcsp', added = PCSP.RecFunGraph.encode ~unknown_free_only:true pcsp in
    (pcsp, pcsp', added)
  in
  let with_unknown =
    problem
      (sum_def ^ "\n(declare-fun p (Int Int) Bool)")
      "(assert (forall ((x Int)) (=> (>= x 0) (p x 4))))\n\
       (assert (forall ((x Int) (y Int)) (=> (p x y) (>= (sum x y) 0))))"
  in
  let pcsp, pcsp', added = encode_only with_unknown in
  check "unknown-free only: a constraint with an unknown is not encoded"
    (List.is_empty added && phys_equal pcsp pcsp' && has_app_of "sum" pcsp'
   && in_fenv "sum" pcsp');
  let _, _, added_all = encode_text with_unknown in
  check "unknown-free only: the same constraint is encoded without the switch"
    (List.length added_all = 1);
  let mixed =
    problem
      (sum_def ^ "\n(declare-fun p (Int Int) Bool)")
      "(assert (forall ((x Int)) (=> (>= x 0) (p x 4))))\n\
       (assert (forall ((x Int) (y Int)) (=> (p x y) (>= (sum x y) 0))))\n\
       (assert (forall ((x Int)) (= (sum (+ x 1) 4) (+ (sum x 4) 4))))"
  in
  let pcsp, pcsp', added = encode_only mixed in
  check "unknown-free only: the unknown-free constraint beside it is encoded"
    (List.length added = 1
    && PCSP.Problem.num_constrs pcsp' = PCSP.Problem.num_constrs pcsp + 2
    && has_app_of "sum" pcsp' && in_fenv "sum" pcsp')

let solver ~on =
  let path = "config/solver/pcsat.json" in
  let cfg =
    match Yojson.Safe.from_file path with
    | `List [ `String _; obj ] -> (
        match PCSat.Config.of_yojson obj with
        | Ok cfg -> Or_error.ok_exn (PCSat.Config.instantiate_ext_files cfg)
        | Error msg -> failwith msg)
    | _ -> failwith (path ^ ": not a [name, config] pair")
  in
  (* on: the encoding as the configuration file places it (the default) *)
  PCSat.Solver.make
    {
      cfg with
      PCSat.Config.recursive_functions =
        {
          cfg.recursive_functions with
          graph = (if on then cfg.recursive_functions.graph else Off);
        };
    }

let solve ~on text =
  let (module S : PCSat.Solver.SolverType) = solver ~on in
  with_file text @@ fun file ->
  match S.solve ~filename:(Some file) (parse file) with
  | Ok (PCSP.Problem.Sat _, _) -> `Sat
  | Ok (PCSP.Problem.Unsat _, _) -> `Unsat
  | Ok _ -> `Other
  | Error e -> `Error (Error.to_string_hum e)

let str_of = function
  | `Sat -> "sat"
  | `Unsat -> "unsat"
  | `Other -> "other"
  | `Error e -> "error " ^ e

let verdict_tests () =
  (* the invariants are linear: [r = x + 2 j] for [add2], [r1 = r2 + j] for
     the two applications of [sum], [r >= 0] under [x >= 0] *)
  let cases =
    [
      ( "one application, sat",
        "(assert (forall ((x Int)) (= (add2 x 3) (+ x 6))))",
        `Sat );
      ( "one application, unsat",
        "(assert (forall ((x Int)) (= (add2 x 3) (+ x 7))))",
        `Unsat );
      ( "two applications, sat",
        "(assert (forall ((x Int)) (= (sum (+ x 1) 4) (+ (sum x 4) 4))))",
        `Sat );
      ( "two applications, unsat",
        "(assert (forall ((x Int)) (= (sum (+ x 1) 4) (+ (sum x 4) 5))))",
        `Unsat );
      ( "guarded, sat",
        "(assert (forall ((x Int)) (=> (>= x 0) (>= (sum x 4) 0))))",
        `Sat );
      ( "guarded, unsat",
        "(assert (forall ((x Int)) (=> (>= x 0) (> (sum x 4) 0))))",
        `Unsat );
    ]
  in
  List.iter cases ~f:(fun (name, goal, expected) ->
      let text = problem (sum_def ^ "\n" ^ add2_def) goal in
      let on = solve ~on:true text in
      check
        (sprintf "verdict on: %s (%s)" name (str_of on))
        (Stdlib.( = ) on expected));
  (* a valid clause over a recursive function applying a universal function:
     never [unsat], with the encoding on or off *)
  List.iter [ true; false ] ~f:(fun on ->
      let v = solve ~on (problem occ_def occ_goal) in
      check
        (sprintf "verdict %s: forall function in a recursive body (%s)"
           (if on then "on" else "off")
           (str_of v))
        (Stdlib.( = ) v `Sat))

(* A retained reader environment must keep the implicit arguments of its own
   recursive definitions, independently of later reads. *)
let lifted_reader_lifetime_checks () =
  let initial_fenv = get_fenv () in
  Exn.protect
    ~finally:(fun () -> set_fenv initial_fenv)
    ~f:(fun () ->
      let print _ = () in
      let read text =
        set_fenv Map.Poly.empty;
        SMT.Smtlib2.from_string ~print ~inline:false text
      in
      let _, env_a =
        read "(declare-var u Int)\n(define-fun-rec f ((x Int)) Int (+ x u))\n"
      in
      let application () =
        set_fenv env_a.fenv;
        SMT.Smtlib2.of_term ~print ~inline:false env_a
          (Sexp.List [ Sexp.Atom "f"; Sexp.Atom "1" ])
      in
      let actuals = function Term.FunApp (_, args, _) -> args | _ -> [] in
      let expected_extra = Term.mk_var (Ident.Tvar "u") T_int.SInt in
      let correct t =
        match actuals t with
        | [ _; extra ] -> Stdlib.( = ) extra expected_extra
        | _ -> false
      in
      check
        "lifted definition's saved reader environment initially passes its \
         universal"
        (correct (application ()));
      ignore (read "(define-fun-rec f ((x Int)) Int x)\n");
      check
        "independent recursive definition cannot erase saved environment's \
         lifted actual"
        (correct (application ()));
      ignore
        (read "(declare-var v Int)\n(define-fun-rec f ((x Int)) Int (+ x v))\n");
      check
        "independent recursive definition cannot change saved environment's \
         lifted actual"
        (correct (application ()));
      (* [f] is written with one parameter; an application with the converted
         arity (one more argument, standing where the lifted universal goes)
         is ill-formed input and refused, never read with the extra argument
         in the universal's place *)
      check "application with the converted arity is refused"
        (match
           SMT.Smtlib2.of_term ~print ~inline:false env_a
             (Sexp.List [ Sexp.Atom "f"; Sexp.Atom "1"; Sexp.Atom "2" ])
         with
        | _ -> false
        | exception Common.Refusal.Refused _ -> true);
      let _, continued =
        SMT.Smtlib2.from_string ~print ~inline:false ~uni_senv:env_a.uni_senv
          ~fenv:env_a.fenv ~lifted_universals:env_a.lifted_universals
          "(define-fun-rec g ((x Int)) Int (f x))"
      in
      check
        "explicit reader continuation preserves transitive lifted parameters"
        (match Map.Poly.find continued.lifted_universals (Ident.Tvar "g") with
        | Some [ (u, _) ] -> Ident.tvar_equal u (Ident.Tvar "u")
        | _ -> false))

let () =
  match List.tl_exn (Array.to_list (Sys.get_argv ())) with
  | [ "--reader-lifetime" ] ->
      lifted_reader_lifetime_checks ();
      printf "reader lifetime: %d ok, %d failed\n" !ok !bad;
      if !bad > 0 then exit 1
  | [] ->
      lifted_reader_lifetime_checks ();
      shape_tests ();
      encoding_tests ();
      lifting_tests ();

      unknown_free_only_tests ();
      verdict_tests ();
      printf "rec_fun_graph: %d ok, %d failed\n" !ok !bad;
      if !bad > 0 then exit 1
  | files ->
      List.iter files ~f:(fun file ->
          let pcsp = parse file in
          let pcsp', added = PCSP.RecFunGraph.encode pcsp in
          printf "== %s: %d unknown(s) introduced:%s\n%s\n" file
            (List.length added)
            (String.concat
               (List.map added ~f:(fun v -> " " ^ Ident.name_of_tvar v)))
            (PCSP.Problem.str_of pcsp'))
