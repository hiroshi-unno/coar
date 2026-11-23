(* Does the predicate template's [reconstructed_fun_terms] keep its contract?
 * The hypothesis space applies every function of the environment it is given
 * to the terms a predicate's parameters reach, so a function the
 * reconstruction pass adds enlarges every space; the field decides which of
 * those functions stay in that environment ([PredicateArrays.hspace_fenv]).
 * What is held, on each input given (by default a list-result and a
 * Bool-result reconstruction), for every unknown of the problem:
 *   - [All] (the default) hands over the environment itself, physically, so
 *     the space is the one built before the field existed;
 *   - [Excluded] gives the environment, and hence the qualifiers and terms,
 *     the same problem has without reconstruction;
 *   - [Scalar_result_only] gives a subset of the [All] space, every element
 *     it lacks applying a reconstructed function whose result is not [Int],
 *     [Real] or [Bool], and none of its own applying one; on an input whose
 *     reconstructed functions all have such a result it is the [All] space;
 *   - non-vacuity: on the list-result input the [All] space is strictly
 *     larger than the [Excluded] one, so the checks above can fail.
 *
 * Build and run from the repository root with
 *   dune build test/recon_hspace.exe && ./_build/default/test/recon_hspace.exe *)

open Core
open Ast
open Ast.LogicOld
module R = PCSatCommon.RecFunReconstruct
module PA = Template.PredicateArrays

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n%!" name)
  else (
    incr bad;
    printf "FAIL %s\n%!" name)

let parse file =
  PCSP.Parser.from_smt2_file
    ~print:(fun _ -> ())
    ~inline:true ~skolem_pred:true file

(* the hypothesis space of [params] built from [fenv], with the template's
   default switches *)
let space ~fenv params =
  HypSpace.qualifiers_of ~fenv ~add_bv_quals:true
    ~guarded_partial_selector_quals:true ~guarded_partial_selector_offset:1
    ~selector_path_quals:true 1
    {
      HypSpace.depth = 1;
      params;
      consts = Set.Poly.empty;
      terms = Set.Poly.empty;
      quals = Set.Poly.empty;
      qdeps = Map.Poly.empty;
    }

let fvar_names syms =
  Set.Poly.filter_map syms ~f:(function FVar (f, _, _) -> Some f | _ -> None)

let mentions_formula names phi =
  not (Set.is_empty (Set.inter names (fvar_names (Formula.funsyms_of phi))))

let mentions_term names t =
  not (Set.is_empty (Set.inter names (fvar_names (Term.funsyms_of t))))

let is_scalar s =
  Term.is_int_sort s || Term.is_real_sort s || Term.is_bool_sort s

let run_file ~expect_growth file =
  let base = Filename.basename file in
  let before = parse file in
  let fenv_off = PCSP.Problem.fenv_of before in
  let out = R.reconstruct ~functions:true ~replace:false ~lemmas:false before in
  let fenv_on = PCSP.Problem.fenv_of out.R.problem in
  let names =
    Set.Poly.of_list (List.map out.R.reconstructed ~f:(fun r -> r.R.fname))
  in
  check (base ^ ": something is reconstructed") (not (Set.is_empty names));
  let non_scalar =
    Set.filter names ~f:(fun f ->
        match Map.Poly.find fenv_on f with
        | Some (_, sret, _, _, _) -> not (is_scalar sret)
        | None -> false)
  in
  let env s = PA.hspace_fenv s ~reconstructed:names fenv_on in
  check
    (base ^ ": All hands over the environment itself")
    (phys_equal (env PA.Config.All) fenv_on);
  check
    (base ^ ": Excluded gives the environment without reconstruction")
    (Set.equal
       (Set.Poly.of_list (Map.Poly.keys (env PA.Config.Excluded)))
       (Set.Poly.of_list (Map.Poly.keys fenv_off)));
  let grew = ref false in
  Map.Poly.iteri (PCSP.Problem.senv_of out.R.problem) ~f:(fun ~key:x ~data:s ->
      let params =
        sort_env_list_of_sorts
          (List.map (Logic.Sort.args_of s) ~f:Logic.ExtTerm.to_old_sort)
      in
      let name = sprintf "%s %s" base (Ident.name_of_tvar x) in
      let all = space ~fenv:(env PA.Config.All) params in
      let excl = space ~fenv:(env PA.Config.Excluded) params in
      let off = space ~fenv:fenv_off params in
      let mid = space ~fenv:(env PA.Config.Scalar_result_only) params in
      printf
        "     %s: all %d/%d, scalar-only %d/%d, excluded %d/%d, off %d/%d\n"
        name (Set.length all.quals) (Set.length all.terms)
        (Set.length mid.quals) (Set.length mid.terms) (Set.length excl.quals)
        (Set.length excl.terms) (Set.length off.quals) (Set.length off.terms);
      if Set.length all.quals > Set.length excl.quals then grew := true;
      check
        (name ^ ": Excluded space = space without reconstruction")
        (Set.equal excl.quals off.quals && Set.equal excl.terms off.terms);
      check
        (name ^ ": Scalar_result_only space is within the All space")
        (Set.is_subset mid.quals ~of_:all.quals
        && Set.is_subset mid.terms ~of_:all.terms);
      check
        (name ^ ": what Scalar_result_only drops applies a non-scalar one")
        (Set.for_all
           (Set.diff all.quals mid.quals)
           ~f:(mentions_formula non_scalar)
        && Set.for_all
             (Set.diff all.terms mid.terms)
             ~f:(mentions_term non_scalar));
      check
        (name ^ ": Scalar_result_only applies no non-scalar one")
        (Set.for_all mid.quals ~f:(fun q -> not (mentions_formula non_scalar q))
        && Set.for_all mid.terms ~f:(fun t -> not (mentions_term non_scalar t))
        );
      if Set.is_empty non_scalar then
        check
          (name ^ ": all results scalar, so Scalar_result_only = All")
          (Set.equal mid.quals all.quals && Set.equal mid.terms all.terms));
  if expect_growth then
    check
      (base ^ ": the All space is larger than the Excluded one (non-vacuous)")
      !grew

let () =
  let args = List.tl_exn (Array.to_list (Sys.get_argv ())) in
  (match args with
  | [] ->
      run_file ~expect_growth:true
        "benchmarks/CHC/ADTs/list_x_append_base_5.smt2";
      run_file ~expect_growth:false
        "benchmarks/CHC/simple/recon_sorted_suffix_sat.smt2"
  | files -> List.iter files ~f:(run_file ~expect_growth:false));
  printf "%d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
