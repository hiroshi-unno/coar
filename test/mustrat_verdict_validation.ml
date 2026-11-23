(* Does MuStrat's verdict validation accept a CHC backend's correct answers
   about the check it was given, and refuse an answer the backend found for a
   check that some rewrite on the way to it changed?

   A strategy check's verdict is a fact about the check object MuStrat builds.
   The validation re-reads the backend's certificate -- a solution for a win, a
   derivation for a refutation -- against that object, so a rewrite between
   the object and the backend that changed its meaning must not survive it.
   The mutants here are such rewrites, applied to the problem text before the
   real Spacer backend solves it; the certificate Spacer returns for the mutant
   is validated against the unmutated problem.

   (1) fixed systems: a win and a refutation validated against their own
       problem; a mutant whose win (a weakened query) and a mutant whose
       refutation (a widened step guard) are refused against the original;
   (2) random small systems over one counter, each with a mutant that moves one
       constant by one: Spacer's verdict on the original is always validated,
       and a mutant's certificate validated against the original always agrees
       with Spacer's verdict on the original (a validated certificate is never
       wrong), and is refused whenever the two verdicts differ;
   (3) rewrites of formulas: a wrong rewrite of an inequality is refused as an
       equivalence, an exact one accepted;
   (4) a formula with an unknown under an equivalence (no single polarity) is
       rejected by the polarity-strict reading a refutation needs;
   (5) the guard on every win ([solution_refuted]): a wrong solution refuted,
       a correct, an empty and a partial one not.

   Build and run from the repository root with
     dune build test/mustrat_verdict_validation.exe \
       && ./_build/default/test/mustrat_verdict_validation.exe *)

open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let expect name cond detail =
  if cond then (
    incr ok;
    printf "ok   %s\n%!" name)
  else (
    incr bad;
    printf "FAIL %s: %s\n%!" name detail)

let inner_config path of_yojson instantiate =
  match Yojson.Safe.from_file path with
  | `List [ `String _; obj ] -> (
      match of_yojson obj with
      | Ok cfg -> (
          match instantiate cfg with
          | Ok cfg -> cfg
          | Error e -> failwith (path ^ ": " ^ Error.to_string_hum e))
      | Error msg -> failwith (path ^ ": " ^ msg))
  | _ -> failwith (path ^ ": not a [name, config] pair")

module Spacer = SPACER.Solver.Make (struct
  let config =
    inner_config "config/solver/spacer_cex.json" SPACER.Config.of_yojson
      SPACER.Config.instantiate_ext_files
end)

module M = MuStrat.Solver.Make (struct
  let config =
    inner_config "config/solver/mustrat.json" MuStrat.Config.of_yojson
      MuStrat.Config.instantiate_ext_files
end)

let timeout_ms = 5000

let parse text =
  let file = Filename_unix.temp_file "verdict_validation" ".smt2" in
  Out_channel.write_all file ~data:text;
  let pcsp =
    PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:false file
  in
  Sys_unix.remove file;
  pcsp

(* a counter from [init], stepping by [step] while below [bound], with the
   query that it never exceeds [limit] *)
let counter ~init ~step ~bound ~limit =
  sprintf
    "(set-logic HORN)\n\
     (declare-fun P (Int) Bool)\n\
     (assert (forall ((x Int)) (=> (= x %d) (P x))))\n\
     (assert (forall ((x Int)) (=> (and (P x) (< x %d)) (P (+ x %d)))))\n\
     (assert (forall ((x Int)) (=> (P x) (<= x %d))))\n\
     (check-sat)\n"
    init bound step limit

type certificate =
  | Win of Logic.term_subst_map
  | Refutation of Formula.t
  | Other of string

let solve pcsp =
  match Spacer.solve ~timeout:(Some 10) pcsp with
  | Ok (PCSP.Problem.Sat sol) -> Win sol
  | Ok (PCSP.Problem.Unsat (Some (PCSP.Problem.Formula cex))) -> Refutation cex
  | Ok sol -> Other (PCSP.Problem.str_of_solution sol)
  | Error e -> Other (Error.to_string_hum e)

(* the certificate validated against [chc]: [Ok true] a validated win,
   [Ok false] a validated refutation, [Error] refused *)
let validate chc = function
  | Win sol ->
      Result.map
        ~f:(fun () -> true)
        (MuStrat.VerdictValidation.solution_validates ~timeout_ms chc sol)
  | Refutation cex -> (
      match M.derivation_roots chc cex with
      | exception MuStrat.VerdictValidation.Reject r -> Error r
      | roots ->
          Result.map
            ~f:(fun () -> false)
            (MuStrat.VerdictValidation.refutation_validates ~timeout_ms chc
               roots))
  | Other s -> Error ("no certificate: " ^ s)

let str_of_validation = function
  | Ok true -> "validated win"
  | Ok false -> "validated refutation"
  | Error r -> "refused: " ^ String.prefix r 120

let fixed () =
  let safe = parse (counter ~init:0 ~step:1 ~bound:10 ~limit:10) in
  let unsafe = parse (counter ~init:0 ~step:1 ~bound:10 ~limit:9) in
  let r = validate safe (solve safe) in
  expect "a win validated against its own check"
    (match r with Ok true -> true | _ -> false)
    (str_of_validation r);
  let r = validate unsafe (solve unsafe) in
  expect "a refutation validated against its own check"
    (match r with Ok false -> true | _ -> false)
    (str_of_validation r);
  (* the rewrite [x <= 9] ~> [x <= 10] makes the unsafe check winnable *)
  let r = validate unsafe (solve safe) in
  expect "a win of a weakened query refused against the original"
    (Result.is_error r) (str_of_validation r);
  (* the rewrite [x < 10] ~> [x < 11] lets the counter reach 11 *)
  let widened = parse (counter ~init:0 ~step:1 ~bound:11 ~limit:10) in
  let r = validate safe (solve widened) in
  expect "a refutation through a widened guard refused against the original"
    (Result.is_error r) (str_of_validation r)

let random_systems n =
  let rng = Random.State.make [| 20261025 |] in
  let agree = ref 0 and refused_differ = ref 0 and accepted_same = ref 0 in
  for i = 1 to n do
    let init = Random.State.int rng 5
    and step = 1 + Random.State.int rng 3
    and bound = 3 + Random.State.int rng 10 in
    (* the largest value the counter reaches; a limit next to it puts the
       verdict where a one-constant mutant flips it *)
    let top =
      if init >= bound then init
      else init + (step * ((bound - init + step - 1) / step))
    in
    let limit = top - Random.State.int rng 2 in
    let orig = (init, step, bound, limit) in
    let mutant =
      let d = if Random.State.bool rng then 1 else -1 in
      match Random.State.int rng 4 with
      | 0 -> (init + d, step, bound, limit)
      | 1 -> (init, Int.max 1 (step + d), bound, limit)
      | 2 -> (init, step, bound + d, limit)
      | _ -> (init, step, bound, limit + d)
    in
    let mk (init, step, bound, limit) =
      parse (counter ~init ~step ~bound ~limit)
    in
    let chc = mk orig and chc' = mk mutant in
    let cert = solve chc and cert' = solve chc' in
    let verdict = function
      | Win _ -> Some true
      | Refutation _ -> Some false
      | Other _ -> None
    in
    let v = validate chc cert and v' = validate chc cert' in
    let name = sprintf "random system %d" i in
    (match (verdict cert, v) with
    | Some b, Ok b' when Bool.equal b b' -> incr agree
    | _ ->
        expect
          (name ^ ": Spacer's own certificate validated")
          false (str_of_validation v));
    match (verdict cert, verdict cert', v') with
    | Some b, Some b', Ok bv ->
        if not (Bool.equal bv b) then
          expect
            (name ^ ": a validated mutant certificate is right")
            false
            (sprintf "validated %b, original verdict %b" bv b)
        else if Bool.equal b b' then incr accepted_same
        else
          expect
            (name ^ ": a mutant of a different verdict refused")
            false "validated"
    | Some b, Some b', Error _ ->
        if not (Bool.equal b b') then incr refused_differ
    | _ -> ()
  done;
  expect
    (sprintf
       "random systems: %d of %d own certificates validated, %d mutants of a \
        different verdict refused, %d of the same verdict validated"
       !agree n !refused_differ !accepted_same)
    (!agree = n && !refused_differ >= n / 10)
    "an own certificate refused, or too few mutants changed a verdict for the \
     refusal to be exercised"

let rewrites () =
  let x = Term.mk_var (Ident.Tvar "x") T_int.SInt
  and y = Term.mk_var (Ident.Tvar "y") T_int.SInt in
  let ge1 = Formula.mk_atom (T_int.mk_geq x (T_int.mk_add y (T_int.one ()))) in
  let ge0 = Formula.mk_atom (T_int.mk_geq x y) in
  let gt = Formula.mk_atom (T_int.mk_gt x y) in
  let p t =
    Formula.mk_atom (Atom.mk_pvar_app (Ident.Pvar "P") [ T_int.SInt ] [ t ])
  in
  let r =
    MuStrat.VerdictValidation.equivalent_pairs ~timeout_ms
      [ (Formula.mk_and ge1 (p x), Formula.mk_and gt (p x)) ]
  in
  expect "an exact rewrite accepted as an equivalence" (Result.is_ok r)
    (match r with Ok () -> "" | Error e -> e);
  let r =
    MuStrat.VerdictValidation.equivalent_pairs ~timeout_ms
      [
        (Formula.mk_and gt (p x), Formula.mk_and gt (p x));
        (Formula.mk_and ge1 (p x), Formula.mk_and ge0 (p x));
      ]
  in
  expect "a wrong rewrite refused as an equivalence"
    (match r with
    | Error e -> String.is_prefix e ~prefix:"rewrite 1"
    | Ok () -> false)
    (match r with Ok () -> "accepted" | Error e -> e)

let polarity () =
  let x = Term.mk_var (Ident.Tvar "x") T_int.SInt in
  let px =
    Formula.mk_atom (Atom.mk_pvar_app (Ident.Pvar "P") [ T_int.SInt ] [ x ])
  in
  let phi = Formula.mk_iff px (Formula.eq x (T_int.zero ())) in
  let unknowns = Set.Poly.singleton (Ident.Pvar "P") in
  let res =
    try
      ignore
        (MuStrat.VerdictValidation.mixed_point ~unknowns
           ~pos:(fun _ _ -> Formula.mk_true ())
           ~neg:(fun _ _ -> Formula.mk_false ())
           phi);
      false
    with MuStrat.VerdictValidation.Reject _ -> true
  in
  expect "an unknown under an equivalence rejected" res "read with a polarity"

(* (5) [solution_refuted], the guard MuStrat applies to every win whether or
   not verdicts are validated: a wrong solution is refuted, and nothing that
   cannot be refuted is -- a correct solution, an empty one (a verdict-only
   answer), and one that leaves out an unknown a formula still mentions. *)
let refuted () =
  let safe = parse (counter ~init:0 ~step:1 ~bound:10 ~limit:10) in
  let unsafe = parse (counter ~init:0 ~step:1 ~bound:10 ~limit:9) in
  let refuted chc sol =
    MuStrat.VerdictValidation.solution_refuted ~timeout_ms chc sol
  in
  match solve safe with
  | Win sol ->
      expect "a correct solution not refuted"
        (Option.is_none (refuted safe sol))
        (Option.value ~default:"" (refuted safe sol));
      (* the solution of the weakened query ([x <= 10]) violates [x <= 9]
         at the counter's top, a concrete counter-model *)
      expect "a wrong solution refuted"
        (Option.is_some (refuted unsafe sol))
        "not refuted";
      expect "an empty solution not refuted"
        (Option.is_none (refuted unsafe Map.Poly.empty))
        "refuted";
      let partial =
        Map.Poly.filter_keys sol ~f:(fun k ->
            not (String.equal (Ident.name_of_tvar k) "P"))
      in
      expect "a solution leaving out a mentioned unknown not refuted"
        (Map.Poly.length partial < Map.Poly.length sol
        && Option.is_none (refuted unsafe partial))
        "refuted, or the solution did not define P"
  | c ->
      expect "Spacer wins the safe counter" false
        (match c with Refutation _ -> "a refutation" | Other s -> s | Win _ -> "")

let concurrent_rewrite_recorders () =
  let ready = Atomic.make 0 and go = Atomic.make false in
  let worker n =
    Domain.spawn (fun () ->
        snd
        @@ MuCLP.Reducer.with_recorded_rewrites (fun () ->
               ignore (Atomic.fetch_and_add ready 1 : int);
               while not (Atomic.get go) do
                 Domain.cpu_relax ()
               done;
               for _ = 1 to n do
                 MuCLP.Reducer.record_rewrite (Formula.mk_true ())
                   [ Formula.mk_true () ]
               done))
  in
  let a = worker 1 and b = worker 2 in
  while Atomic.get ready < 2 do
    Domain.cpu_relax ()
  done;
  Atomic.set go true;
  let counts = List.sort ~compare:Int.compare [ List.length (Domain.join a); List.length (Domain.join b) ] in
  expect "concurrent reduction validators own separate rewrite records"
    (List.equal Int.equal counts [ 1; 2 ])
    (sprintf "record counts [%s]" (String.concat ~sep:"," (List.map counts ~f:Int.to_string)))

let () =
  fixed ();
  random_systems 60;
  rewrites ();
  polarity ();
  refuted ();
  concurrent_rewrite_recorders ();
  printf "%d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
