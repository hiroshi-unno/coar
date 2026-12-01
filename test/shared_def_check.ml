(* Does the preprocessing check read a definition over an unknown that
 * preprocessing introduced, and keep it out of its premises?
 *
 * The pass that shares an argument determined by the others replaces a predicate
 * P by `fun (a, b) -> a = b && Q(a)`, with Q a fresh unknown.  A later step may
 * reduce the problem to `false` and drop Q from the preprocessed signature, so Q
 * is known only from the argument record.  The check used to read that
 * definition in the original signature and raise on the unbound Q, which lost
 * the whole report; and once reduced to `false`, the preprocessed problem's kind
 * map no longer knows the original predicates, which raised a second time.
 *
 * The definition carries no recorded reason, so nothing justifies the equality
 * it imposes on P, and it must not serve as a premise.  Two problems:
 *
 *   refuted:    P(0, 1) and P(x, y) => x = y.  `false` follows from the original
 *               clauses alone, so the consequence check passes;
 *   satisfiable: P(0, 1) alone.  `false` follows only with the definition as a
 *               premise (it forces 0 = 1), so a check that used it would pass a
 *               consequence that does not hold; it must be failed.
 *
 * In both, the definition itself is reported unchecked, naming the introduced
 * unknown, and nothing raises.
 *
 * Build and run with
 *   dune build test/shared_def_check.exe && ./_build/default/test/shared_def_check.exe *)

open Core
open Ast

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

let parse text =
  let file = Filename_unix.temp_file "shared_def" ".smt2" in
  Out_channel.write_all file ~data:text;
  let pcsp = PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:false file in
  Sys_unix.remove file;
  pcsp

let p = Ident.Tvar "P"
let q = Ident.Tvar "P_shared0"

(* the preprocessed problem: `false`, no unknowns, P defined through Q, and Q
   known only from the argument record *)
let preprocessed () =
  let a = Ident.Tvar "a" and b = Ident.Tvar "b" in
  let def =
    Logic.Term.mk_lambda
      [ (a, Logic.IntTerm.SInt); (b, Logic.IntTerm.SInt) ]
      (Logic.BoolTerm.and_of
         [
           Logic.ExtTerm.of_old_formula
             (LogicOld.Formula.eq
                (LogicOld.Term.mk_var a LogicOld.T_int.SInt)
                (LogicOld.Term.mk_var b LogicOld.T_int.SInt));
           Logic.ExtTerm.mk_var_app q [ Logic.ExtTerm.mk_var a ];
         ])
  in
  let params =
    PCSP.Params.make
      ~sol_for_eliminated:(Map.Poly.singleton p def)
      ~args_record:
        (Map.Poly.singleton (Ident.tvar_to_pvar q)
           ([| true |], [ Logic.IntTerm.SInt ]))
      Map.Poly.empty
  in
  PCSP.Problem.of_old_formulas ~params
    (Set.Poly.singleton (Map.Poly.empty, LogicOld.Formula.mk_false ()))

let witness pre =
  PCSatCommon.UnsatWitness.make ~problem:(Some pre) Map.Poly.empty
    (PCSatCommon.UnsatWitness.FalseConstraint
       (Map.Poly.empty, Logic.BoolTerm.mk_bool false))

let introduced (r : PCSat.WitnessChecker.report) =
  List.exists r.unchecked ~f:(fun (why, n) ->
      n = 1 && String.is_substring why ~substring:"introduced by preprocessing")

let run name text expect_passed =
  let orig = parse text in
  match PCSat.WitnessChecker.check_preprocessing ~id:None orig (witness (preprocessed ())) with
  | exception e ->
      check (name ^ ": no exception (" ^ Exn.to_string e ^ ")") false
  | r ->
      check (name ^ ": no exception") true;
      check (name ^ ": definition over the introduced unknown reported unchecked")
        (introduced r);
      if expect_passed then
        check (name ^ ": false follows from the original clauses, passed")
          (r.passed = 1 && List.is_empty r.failed)
      else
        check
          (name ^ ": false does not follow without the definition, failed")
          (r.passed = 0 && List.length r.failed = 1)

let () =
  run "refuted"
    "(set-logic HORN)\n\
     (declare-fun P (Int Int) Bool)\n\
     (assert (P 0 1))\n\
     (assert (forall ((x Int) (y Int)) (=> (P x y) (= x y))))\n\
     (check-sat)\n"
    true;
  run "satisfiable"
    "(set-logic HORN)\n\
     (declare-fun P (Int Int) Bool)\n\
     (assert (P 0 1))\n\
     (check-sat)\n"
    false;
  let erased = Set.Poly.of_list [ Ident.Tvar "P"; Ident.Tvar "Q" ] in
  let names reserved =
    PCSat.WitnessChecker.reduced_predicate_names
      ~reserved:(String.Set.of_list reserved) erased
  in
  let preferred = names [] in
  check "reduced predicates keep the preferred spelling when it is free"
    (Stdlib.( = )
       (Map.Poly.find_exn preferred (Ident.Pvar "P"))
       (Ident.Pvar "P#reduced")
    && Stdlib.( = )
         (Map.Poly.find_exn preferred (Ident.Pvar "Q"))
         (Ident.Pvar "Q#reduced"));
  let colliding = names [ "P#reduced"; "P#reduced1"; "Q#reduced" ] in
  check "reduced predicates skip every source predicate spelling"
    (Stdlib.( = )
       (Map.Poly.find_exn colliding (Ident.Pvar "P"))
       (Ident.Pvar "P#reduced2")
    && Stdlib.( = )
         (Map.Poly.find_exn colliding (Ident.Pvar "Q"))
         (Ident.Pvar "Q#reduced1"));
  printf "%d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
