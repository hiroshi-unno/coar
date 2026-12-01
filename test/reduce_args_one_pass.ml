(* Does argument reduction's one-pass clausal form ([DimReducer.one_pass_clauses],
 * on by default) give the problem the per-formula form gives?
 *
 * The one-pass form reads a formula that is one clause already with
 * [Formula.cnf_of_clause_tree] instead of [Formula.cnf_of], converts the union
 * sort environment back to the first-order sorts once and builds each clause's
 * environment by lookup, and reads each clause's free variables through
 * [ClauseOld.reduce_sort_map_shared].  Each step has a contract of its own
 * (same clauses, same map); this test checks the composition end to end.
 *
 * Inputs: 400 random problems over three unknowns of two arguments (one
 * functional), half of them clauses made the way the elimination's clausal
 * form makes them -- [cnf_of] of a disjunction of conjunctions whose pure
 * conjuncts are physically shared -- written back one clause per formula, the
 * other half arbitrary formulas (implications, negated conjunctions, lets),
 * with arguments that occur nowhere else so that the reduction erases some.
 * Each problem is reduced with the switch off and on, every fresh-name counter
 * reset before each run; the printed formulas, the signature and the erasure
 * trail must be the same strings, and some problems must have arguments
 * erased (so the comparison is not vacuous).
 *
 *   dune build test/reduce_args_one_pass.exe && ./_build/default/test/reduce_args_one_pass.exe *)

open Core
open Ast
open Ast.LogicOld
module DR = Preprocessing.DimReducer.Make ((val Common.Debug.Config.disable))

let int_s = T_int.SInt
let v n = Term.mk_var (Ident.Tvar n) int_s
let num i = T_int.mk_int (Z.of_int i)
let vars = [| "x"; "y"; "z"; "w"; "u" |]
let pick a = a.(Random.int (Array.length a))
let un_sort = Sort.mk_arrow int_s (Sort.mk_arrow int_s T_bool.SBool)

let exi_old =
  Map.Poly.of_alist_exn
    [ (Ident.Tvar "P", un_sort); (Ident.Tvar "Q", un_sort); (Ident.Tvar "F", un_sort) ]

let exi_new = Logic.of_old_sort_env_map exi_old

let papp p args =
  Formula.mk_atom
    (Atom.mk_pvar_app (Ident.Pvar p) (List.map args ~f:(fun _ -> int_s)) args)

let unknown_lit () =
  let a =
    papp
      (pick [| "P"; "Q"; "F" |])
      [ v (pick vars); (if Random.bool () then v (pick vars) else num (Random.int 3)) ]
  in
  if Random.bool () then a else Formula.mk_neg a

let big_conj i =
  Formula.and_of
    (List.init 8 ~f:(fun j ->
         Formula.leq (T_int.mk_add (v vars.(j mod 3)) (num j)) (num (i + j))))

let rec pure depth =
  match Random.int (if depth > 2 then 4 else 7) with
  | 0 -> Formula.geq (v (pick vars)) (num (Random.int 4))
  | 1 -> Formula.mk_neg (Formula.eq (v (pick vars)) (num (Random.int 4)))
  | 2 -> big_conj (Random.int 4)
  | 3 -> Formula.leq (v (pick vars)) (v (pick vars))
  | 4 -> Formula.mk_or (pure (depth + 1)) (pure (depth + 1))
  | 5 -> Formula.mk_neg (Formula.mk_and (pure (depth + 1)) (pure (depth + 1)))
  | _ -> Formula.mk_and (pure (depth + 1)) (pure (depth + 1))

let product_clauses () =
  let shared = Array.init 3 ~f:(fun _ -> pure 0) in
  let conj () =
    Formula.and_of
      (List.init (1 + Random.int 2) ~f:(fun _ -> shared.(Random.int 3))
      @ List.init (1 + Random.int 2) ~f:(fun _ -> unknown_lit ()))
  in
  let phi = Formula.or_of (List.init (2 + Random.int 2) ~f:(fun _ -> conj ())) in
  Formula.cnf_of exi_old (Formula.nnf_of phi)
  |> Set.to_list
  |> List.map ~f:(fun (ps, ns, pure) ->
      Formula.or_of
        ((pure :: List.map (Set.to_list ps) ~f:Formula.mk_atom)
        @ List.map (Set.to_list ns) ~f:(fun a -> Formula.mk_neg (Formula.mk_atom a))))

let random_formula () =
  match Random.int 4 with
  | 0 -> Formula.mk_imply (pure 0) (unknown_lit ())
  | 1 -> Formula.mk_or (pure 0) (Formula.mk_and (unknown_lit ()) (pure 1))
  | 2 -> Formula.mk_or (unknown_lit ()) (Formula.mk_or (unknown_lit ()) (pure 1))
  | _ -> Formula.mk_neg (Formula.mk_and (pure 0) (unknown_lit ()))

let senv_of phi =
  Map.Poly.of_alist_exn
    (List.filter_map (Array.to_list vars) ~f:(fun x ->
         if Set.mem (Formula.tvs_of phi) (Ident.Tvar x) then
           Some (Ident.Tvar x, int_s)
         else None))

let reset_counters () =
  List.iter
    Ident.
      [
        tvar_count;
        dontcare_count;
        dummy_tvar_count;
        svar_count;
        evar_count;
        rvar_count;
        pvar_count;
        parameter_cout;
        head_arg_count;
      ]
    ~f:(fun c -> Atomic.set c 0)

let run one_pass phis =
  reset_counters ();
  Atomic.set Preprocessing.DimReducer.one_pass_clauses one_pass;
  let kind_map = Map.Poly.of_alist_exn [ (Ident.Tvar "F", Kind.FN) ] in
  let pcsp =
    PCSP.Problem.of_old_formulas
      ~params:(PCSP.Params.make ~kind_map exi_new)
      (Set.Poly.of_list (List.map phis ~f:(fun phi -> (senv_of phi, phi))))
  in
  let param_logs = DR.init_param_logs_of (PCSP.Problem.senv_of pcsp) in
  let res = DR.elim_pcsp_args ~keep_sequences:false param_logs pcsp in
  let senv = PCSP.Problem.senv_of res in
  ( List.map (Set.to_list (PCSP.Problem.old_formulas_of res)) ~f:Formula.str_of,
    Logic.str_of_sort_env_map Logic.ExtTerm.str_of_sort senv,
    Map.Poly.length (PCSP.Problem.params_of res).erasure_trail )

let () =
  Random.init 20261009;
  let total = 400 and failures = ref 0 and erased = ref 0 in
  for i = 1 to total do
    let phis =
      if i % 2 = 0 then product_clauses ()
      else List.init (3 + Random.int 4) ~f:(fun _ -> random_formula ())
    in
    let f_off, s_off, t_off = run false phis in
    let f_on, s_on, t_on = run true phis in
    if t_on > 0 then incr erased;
    if
      not
        (List.equal String.equal f_off f_on
        && String.equal s_off s_on && t_off = t_on)
    then (
      incr failures;
      printf "problem %d differs\n" i)
  done;
  Atomic.set Preprocessing.DimReducer.one_pass_clauses true;
  printf "%d problems, %d with an argument erased, %d differ\n" total !erased
    !failures;
  if !failures > 0 || !erased = 0 then (
    printf "FAILED\n";
    exit 1)
  else printf "OK\n"
