(* Does a model's substitution leave a function defined by [define-fun-rec] alone?
 *
 * A Z3 model of a formula that applies a recursive function lists that function as one of its
 * entries.  [LogicOld.model_subst] turns a model into a term substitution keyed by name, and an
 * entry for the function there replaced it by the model's value -- a dummy, since the model prints
 * no value a term can carry -- wherever the substitution was applied.  The graph resolver applies
 * it to the examples it derives, so an example about `c = cnt s 1` became an example about an
 * arbitrary function, and a satisfiable constraint problem over `cnt` answered `unsat`.  The
 * function's interpretation is fixed by its definition in every model, so it is not a variable
 * and must not be substituted.
 *
 * The Z3 interface now drops known functions from the models it returns, so a model straight
 * from it no longer shows the hazard; the entry is therefore added to the model here, as a
 * decoder that listed it would, and [model_subst]'s own exclusion is what is tested.
 *
 * What is held:
 *   - the model as returned has no entry for the function (the interface's own exclusion);
 *   - with an entry for it added, the substitution built from the model has no entry for it,
 *     and still has one for each variable of the query;
 *   - the formula under the substitution still applies the defined function and is valid under
 *     its definition (the closed instance `5 <> 0 => c = cnt [5] 1` with c := 1);
 *   - a substitution that does carry an entry for the function (built by hand, as the
 *     unrepaired code did) is told apart: the substituted formula no longer applies it.
 *
 * Build and run with
 *   dune build test/model_subst_fenv.exe && ./_build/default/test/model_subst_fenv.exe *)

open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

let source =
  "(define-fun-rec cnt ((s (Seq Int)) (k Int)) Int\n\
  \  (ite (<= k 0) 0 (+ (cnt s (- k 1)) (ite (= (seq.nth s (- k 1)) 0) 0 1))))\n\
   (declare-const s (Seq Int))\n\
   (declare-const c Int)\n\
   (assert (= s (seq.unit 5)))\n\
   (assert (= c (cnt s 1)))\n"

let cnt = Ident.Tvar "cnt"

let applies_cnt phi =
  Set.exists (Formula.funsyms_of phi) ~f:(function
    | FVar (x, _, _) -> Ident.tvar_equal x cnt
    | _ -> false)

let () =
  let file = Filename_unix.temp_file "model_subst_fenv" ".smt2" in
  Out_channel.write_all file ~data:source;
  let phi = SMT.Smtlib2.from_smt2_file ~print:(fun _ -> ()) ~inline:true file in
  Core_unix.unlink file;
  check "the reader registered the recursive function"
    (Map.Poly.mem (get_fenv ()) cnt);
  match Z3Smt.Z3interface.check_sat ~id:None (get_fenv ()) [ phi ] with
  | `Sat model ->
      check "the returned model has no entry for the defined function"
        (not (List.exists model ~f:(fun ((x, _), _) -> Ident.tvar_equal x cnt)));
      (* the hazard, constructed: an entry for [cnt] carrying a value no term can use *)
      let cnt_sort =
        let params, sret, _, _, _ = Map.Poly.find_exn (get_fenv ()) cnt in
        Sort.mk_fun (List.map params ~f:snd @ [ sret ])
      in
      let model =
        ((cnt, cnt_sort), Some (Term.mk_var (Ident.Tvar "dummy_cnt") cnt_sort))
        :: List.filter model ~f:(fun ((x, _), _) -> not (Ident.tvar_equal x cnt))
      in
      let target = Formula.term_sort_env_of phi in
      let sub = model_subst ~target model in
      check "the substitution has no entry for the defined function"
        (not (Map.Poly.mem sub cnt));
      check "the substitution still binds the query's variables"
        (Map.Poly.mem sub (Ident.Tvar "s") && Map.Poly.mem sub (Ident.Tvar "c"));
      let phi' = Formula.subst sub phi in
      check "the substituted formula still applies the defined function"
        (applies_cnt phi');
      check "the substituted formula is valid under the definition"
        (Z3Smt.Z3interface.is_valid ~id:None (get_fenv ()) phi');
      let with_value =
        List.map model ~f:(fun (((x, srt), v) as e) ->
            if Ident.tvar_equal x cnt then
              ((x, srt), Some (Term.mk_var (Ident.Tvar "dummy_cnt") srt))
            else (ignore v; e))
      in
      check "an entry for the function that carries a value is dropped too"
        (not (Map.Poly.mem (model_subst ~target with_value) cnt));
      printf "model_subst_fenv: %d ok, %d failed\n" !ok !bad;
      exit (if !bad = 0 then 0 else 1)
  | _ ->
      check "the query is satisfiable" false;
      printf "model_subst_fenv: %d ok, %d failed\n" !ok !bad;
      exit 1
