(* Does the binder instantiation before the counted-recursion encoding
 * ([PCSP.RecFunGraph.binder_instances], [with_binder_instances]) keep its
 * contract?
 *
 *   - a constraint whose body states a lemma about the counted function as a
 *     universal ([forall y. y >= 0 -> sum y k >= 0]) and also applies the
 *     function outside every binder ([sum x k]) gets exactly one instance,
 *     at [y := x], which mentions no binder and only the constraint's own
 *     variables;
 *   - the instance carries what the constraint needs: the constraint with
 *     its existential disjunct (the lemma) deleted and the instance added is
 *     proved valid by Z3, while the same constraint without the instance
 *     needs induction and is not proved (so the test can fail: an
 *     instantiation at the wrong term, or none, leaves it unproved);
 *   - an application under the binder that matches no outside application
 *     (counter [k + 1] against [k]) gives no instance, and a constraint with
 *     no outside application is returned as the very value it was;
 *   - the extended constraint is equivalent to the original: each instance
 *     implies the existential disjunct it came from (asked of Z3);
 *   - [abstracted_weakening] (behind PCSat's [drop_proved.weaken_refused_ms])
 *     of the extended constraint's negation applies no function and is
 *     unsatisfiable, a proof of the constraint, while that of the original
 *     is not (the lemma is dropped with nothing in its place).
 *
 * Build and run from the repository root with
 *   dune build test/rec_fun_graph_binder_instances.exe \
 *     && ./_build/default/test/rec_fun_graph_binder_instances.exe *)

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
  let file = Filename_unix.temp_file "rec_fun_graph_binder_instances" ".smt2" in
  Out_channel.write_all file ~data:text;
  Exn.protect ~f:(fun () -> f file) ~finally:(fun () -> Sys_unix.remove file)

let parse file =
  PCSP.Parser.from_smt2_file
    ~print:(fun _ -> ())
    ~inline:true ~skolem_pred:true file

(* the first constraint uses the lemma at its own [x]; the second states it
   at the counter [k + 1], which the outside [sum x k] does not match; the
   third applies [sum] only under the binder *)
let text =
  {|(set-logic HORN)
(define-fun-rec sum ((x Int) (k Int)) Int
  (ite (<= k 0) 0 (+ (sum x (- k 1)) x)))
(assert (forall ((x Int) (k Int)) (=> (and (>= x 0) (forall ((y Int)) (=> (>= y 0) (>= (sum y k) 0)))) (>= (sum x k) 0))))
(assert (forall ((x Int) (k Int)) (=> (and (>= x 0) (forall ((y Int)) (=> (>= y 0) (>= (sum y (+ k 1)) 0)))) (>= (sum x k) 0))))
(assert (forall ((k Int)) (=> (forall ((y Int)) (>= (sum y k) 0)) (>= k (- 1)))))
(check-sat)
|}

let valid phi =
  match
    Z3Smt.Z3interface.check_valid ~timeout:(Some 5000) ~id:None (get_fenv ())
      phi
  with
  | `Valid -> true
  | _ -> false

let () =
  with_file text @@ fun file ->
  let raw = parse file in
  let params = PCSP.Problem.params_of raw in
  let fenv = params.PCSP.Params.fenv in
  let defs = PCSP.RecFunGraph.counted_defs fenv in
  check "sum is counted" (Map.Poly.length defs = 1);
  let phis =
    List.map (Set.to_list (PCSP.Problem.formulas_of ~full_clauses:false raw))
      ~f:(fun (uni_senv, t) ->
        let old_senv = Map.Poly.map uni_senv ~f:Logic.ExtTerm.to_old_sort in
        ( Map.key_set old_senv,
          Formula.nnf_of
          @@ Logic.ExtTerm.to_old_fml params.PCSP.Params.senv uni_senv t ))
  in
  check (sprintf "three constraints (%d)" (List.length phis))
    (List.length phis = 3);
  let insts =
    List.map phis ~f:(fun (scope, phi) ->
        ( scope,
          phi,
          List.concat_map (Formula.conjuncts_list_of phi) ~f:(fun c ->
              PCSP.RecFunGraph.binder_instances ~fenv ~defs ~scope c) ))
  in
  let counts =
    List.sort ~compare:Int.compare
      (List.map insts ~f:(fun (_, _, is) -> List.length is))
  in
  check
    (sprintf "instance counts 0, 0, 1 (%s)"
       (String.concat ~sep:"," (List.map counts ~f:string_of_int)))
    (List.equal Int.equal counts [ 0; 0; 1 ]);
  List.iter insts ~f:(fun (scope, phi, is) ->
      match is with
      | [] ->
          check "no instance: the constraint itself, as the same value"
            (phys_equal
               (PCSP.RecFunGraph.with_binder_instances ~fenv ~defs ~scope phi)
               phi)
      | [ inst ] ->
          check "the instance mentions no binder"
            (Formula.is_quantifier_free inst);
          check "the instance mentions only the constraint's variables"
            (Set.is_subset (Formula.tvs_of inst) ~of_:scope);
          let disjuncts = Formula.disjuncts_list_of phi in
          let exists_disj, rest = List.partition_tf disjuncts ~f:Formula.is_exists in
          check "one existential disjunct" (List.length exists_disj = 1);
          check "the instance implies its existential disjunct"
            (valid (Formula.mk_imply inst (Formula.or_of exists_disj)));
          check "without the lemma, the instance proves the constraint"
            (valid (Formula.or_of (rest @ [ inst ])));
          check "without the lemma and the instance, not proved (needs induction)"
            (not (valid (Formula.or_of rest)));
          let phi' = PCSP.RecFunGraph.with_binder_instances ~fenv ~defs ~scope phi in
          check "with_binder_instances adds it"
            (not (phys_equal phi' phi));
          (* the abstracted weakening of the negation: unsatisfiable with
             the instance (a proof of the constraint without the lemma's
             quantifier or sum's definition), satisfiable without it *)
          let unsat_abstracted psi =
            match
              PCSP.RecFunGraph.abstracted_weakening ~defs ~keep:(fun _ -> true)
                psi
            with
            | None -> false
            | Some rest ->
                (not
                   (Set.exists (Formula.fvar_apps_of rest) ~f:(fun _ -> true)))
                && valid (Formula.negate rest)
          in
          check "the abstracted weakening proves the extended constraint"
            (unsat_abstracted phi');
          check "the abstracted weakening does not prove the original"
            (not (unsat_abstracted phi))
      | _ -> check "at most one instance" false);
  printf "%d ok, %d failed\n" !ok !bad;
  exit (if !bad = 0 then 0 else 1)
