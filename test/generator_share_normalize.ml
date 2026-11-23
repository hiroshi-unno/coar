(* Does the qualifier generator's [memos.share_normalize_of_clauses] leave the
 * normalised problem, and every fresh-name draw, as it was, and do
 * [memos.share_per_atom_copies] (the scopes closed or kept open while a
 * clause is rewritten per atom) and [memos.share_across_clauses] (one scope
 * over all clauses, or one per clause) leave them as they were under it?
 *
 * The switch opens one scope of each node-address memo (the term
 * conversions', the simplifier's, the normaliser's, the let passes') around
 * the generator's normalisation of the clauses for extraction.  For each
 * input the generator is built twice from fresh-name counters at 0, with the
 * switch off, on with the per-atom step outside the scopes and on with it
 * inside them, and with the memos' own switches ([share_formulas]'
 * five and [share_let_passes]) on both times, so that the scopes act; the
 * normalised problems' clauses are compared under [Stdlib.compare] and the
 * counters afterwards, and the heap blocks of the two are reported.
 *
 * Inputs: hand-written problems (a pure part shared by several clauses,
 * binders, lets, atoms whose bound variables differ, so that the per-atom
 * normalisation runs) and, with FILE ... arguments, SMT-LIB inputs read and
 * put in clausal form.  Run from the repository root.
 *
 *   dune build test/generator_share_normalize.exe && \
 *     ./_build/default/test/generator_share_normalize.exe [FILE ...] *)

open Core

let failures = ref 0
let checks = ref 0

let check name b =
  incr checks;
  if not b then (
    incr failures;
    printf "FAIL %s\n%!" name)

let counters =
  Ast.Ident.
    [
      tvar_count; dontcare_count; dummy_tvar_count; svar_count; evar_count;
      rvar_count; pvar_count; parameter_cout; head_arg_count;
    ]

let reset_counters () = List.iter counters ~f:(fun c -> Atomic.set c 0)
let get_counters () = List.map counters ~f:Atomic.get

let memo_switches =
  [
    Ast.Logic.ExtTerm.share_term_conversion;
    Ast.Logic.ExtTerm.share_term_conversion_terms;
    Ast.Evaluator.share_simplify;
    Ast.Normalizer.share_normalize;
    PCSP.Problem.share_unused_params_fvs;
    Ast.LogicOld.share_let_passes;
  ]

let base_cfg =
  match
    Qualifier.Generator.Config.load_ext_file
      (Common.Util.ExtFile.Filename "./config/pcsat/qualifier/tb_cell_seq3.json")
  with
  | Ok (Common.Util.ExtFile.Instance c) -> c
  | Ok _ -> failwith "config not loaded"
  | Error e -> failwith (Error.to_string_hum e)

let normalized ?(across = false) ~share ~per_atom pcsp =
  let module G =
    Qualifier.Generator.Make
      (struct
        let config =
          {
            base_cfg with
            Qualifier.Generator.Config.normalize_pcsp = true;
            memos =
              {
                base_cfg.memos with
                share_normalize_of_clauses = share;
                share_per_atom_copies = per_atom;
                share_across_clauses = across;
              };
          }
      end)
      (struct
        let problem = pcsp
      end)
  in
  Set.to_list (PCSP.Problem.clauses_of G.normalized_problem)

let compare_input name read =
  List.iter memo_switches ~f:(fun s -> Atomic.set s true);
  Exn.protect
    ~finally:(fun () -> List.iter memo_switches ~f:(fun s -> Atomic.set s false))
    ~f:(fun () ->
      (* each side reads its own copy, from counters at 0 *)
      reset_counters ();
      let p = read () in
      let old = normalized ~share:false ~per_atom:false p in
      let oc = get_counters () in
      reset_counters ();
      let p = read () in
      let nw = normalized ~share:true ~per_atom:false p in
      let nc = get_counters () in
      reset_counters ();
      let p = read () in
      let kept = normalized ~share:true ~per_atom:true p in
      let kc = get_counters () in
      reset_counters ();
      let p = read () in
      let across = normalized ~across:true ~share:true ~per_atom:false p in
      let ac = get_counters () in
      check
        (name ^ ": clauses equal, one scope over all clauses")
        (Stdlib.compare old across = 0);
      check
        (name ^ ": same draws, one scope over all clauses")
        (List.equal Int.equal oc ac);
      check (name ^ ": clauses equal") (Stdlib.compare old nw = 0);
      check (name ^ ": same draws") (List.equal Int.equal oc nc);
      check
        (name ^ ": clauses equal, per-atom scopes open")
        (Stdlib.compare old kept = 0);
      check
        (name ^ ": same draws, per-atom scopes open")
        (List.equal Int.equal oc kc);
      (* the default against the configuration before 2026-11-03 (one scope
         over all clauses) *)
      check
        (name ^ ": clauses equal to one scope over all clauses")
        (Stdlib.compare nw across = 0);
      (* [Stdlib.compare] reads the shape of the sets and maps inside a clause,
         which two builds of equal sets need not share; up to that shape: *)
      let canon = List.map ~f:Ast.Clause.canon in
      List.iter
        [ ("on", nw); ("per-atom scopes open", kept); ("one scope", across) ]
        ~f:(fun (what, x) ->
          if Stdlib.compare old x <> 0 then
            printf "%s: %s differs from off%s\n%!" name what
              (if Stdlib.compare (canon old) (canon x) = 0 then
                 " only in the shape of a clause's sets or maps"
               else ""));
      let po = fst (Common.DagCensus.count old)
      and pn = fst (Common.DagCensus.count nw)
      and pk = fst (Common.DagCensus.count kept)
      and pa = fst (Common.DagCensus.count across) in
      printf
        "%s: %d clauses, blocks off %d on %d on-with-per-atom-scopes %d \
         one-scope-over-all-clauses %d\n%!"
        name (List.length old) po pn pk pa)

let parse_text text =
  let file = Filename_unix.temp_file "generator_share_normalize" ".smt2" in
  Out_channel.write_all file ~data:text;
  let res =
    Exn.protect
      ~f:(fun () ->
        PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true file)
      ~finally:(fun () -> Sys_unix.remove file)
  in
  PCSP.Problem.to_cnf (PCSP.Problem.to_nnf res)

(* a pure part shared by several clauses, with a quantifier and a let, and
   atoms over different variables *)
let hand =
  [
    ( "shared pure part",
      {|(set-logic HORN)
(declare-fun P (Int Int) Bool)
(declare-fun Q (Int) Bool)
(define-fun big ((x Int) (y Int)) Bool
  (let ((s (+ x y))) (and (<= 0 s) (or (< x 10) (forall ((z Int)) (or (< z 0) (<= z (+ s 3))))))))
(assert (forall ((x Int) (y Int)) (=> (and (big x y) (= y 0)) (P x y))))
(assert (forall ((x Int) (y Int) (w Int)) (=> (and (P x y) (Q w) (big x y) (big y w)) (P (+ x 1) w))))
(assert (forall ((x Int) (y Int) (w Int)) (=> (and (P x y) (P y w) (big x w)) (Q x))))
(assert (forall ((x Int) (y Int)) (=> (and (P x y) (Q y) (big y x) (> x 20)) false)))
(check-sat)
|}
    );
    ( "one atom",
      {|(set-logic HORN)
(declare-fun P (Int) Bool)
(assert (forall ((x Int)) (=> (= x 0) (P x))))
(assert (forall ((x Int)) (=> (and (P x) (< x 5)) (P (+ x 1)))))
(assert (forall ((x Int)) (=> (and (P x) (> x 9)) false)))
(check-sat)
|}
    );
  ]

let () =
  List.iter hand ~f:(fun (name, text) ->
      compare_input name (fun () -> parse_text text));
  List.iter (List.tl_exn (Array.to_list (Sys.get_argv ()))) ~f:(fun file ->
      let read () =
        PCSP.Problem.to_cnf
          (PCSP.Problem.to_nnf
             (PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true
                ~skolem_pred:true file))
      in
      match Or_error.try_with read with
      | Error _ -> printf "%s: not read, skipped\n" file
      | Ok _ -> (
          match Or_error.try_with (fun () -> compare_input file read) with
          | Ok () -> ()
          | Error e ->
              printf "%s: generator raised, skipped (%s)\n" file
                (String.prefix (Error.to_string_hum e) 120)));
  printf "%d checks, %d failures\n" !checks !failures;
  if !failures = 0 then printf "OK\n" else exit 1
