(* Quantifiers per array together with cells: do the template's columns, its
   quantified index variables and the celled truth table's parameter list keep
   apart?

   With [number_of_quantifiers_per_array] positive the array template is

     \ (params @ cells). forall qpa_idx_1 .. qpa_idx_k. <DNF>

   while its holes -- and so every qualifier -- are built over
   [params @ qpa_idx @ cells]: the index variables are in the generator's
   scope and closed again by the [forall], and they are not parameters of the
   predicate.  Two consumers read the template and both must count only its
   LEADING lambda binders.  The number of cell columns a celled atom carries is
   (leading lambda binders - arity); counting every binder of the term takes
   the [forall] binders for cell columns and builds a sort the celled atoms
   disagree with.  And the celled truth table's parameter list is the first
   hole's environment restricted to the leading lambda binders, because those
   are what a celled atom's arguments are substituted for; left unrestricted
   it is one entry per index variable longer than every celled atom and the
   substitution refuses.  Both were once wrong together and the combination
   crashed the synthesizer on its first atom.

   Stated on the templates themselves, so no solver is run, for a predicate
   over one array and one over two (two index variables, two cell groups):
     (0) the premise: the template quantifies over index variables and carries
         cell columns, or the rest is vacuous;
     (1) no index variable is a leading lambda binder, and the leading lambda
         binders are exactly the predicate's parameters followed by the cell
         columns, as many as the cell width says;
     (2) the celled table's list, computed as the synthesizer computes it,
         equals the leading lambda binders (names and sorts, in order), and
         the list NOT restricted to them differs from it -- so the restriction
         is doing something here;
     (3) the plain template and an unsat-core template bind the same cell
         columns and quantify over the same index variables, since one truth
         table serves both;
     (4) every qualifier mentions only the hole environment's variables.
   The restriction in (2) and the column count in (1) are re-stated here
   rather than called: in the synthesizer both sit inside its functor, which
   cannot be instantiated without a whole problem.  What this test reaches in
   the library is the template generator, which decides where the index
   variables and the cell columns go.

   No shipped benchmark states this -- an input records a problem, not the
   binders a run draws for it -- and the one shipped chain setting both fields
   exercises it only as far as one run on one input reaches.
     dune build test/qpa_cells.exe && ./_build/default/test/qpa_cells.exe *)
open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    print_endline ("VIOLATION " ^ name))

let cells_per_array = 2
let qpa = 1

let config =
  (* the shipped cell configuration with quantifiers per array switched on,
     two cells per array and the pair qualifiers on, so that there are several
     columns of each kind *)
  match
    Template.PredicateArrays.Config.of_yojson @@ Yojson.Safe.from_string
    @@ sprintf
         {|{ "verbose": false, "number_of_disj": 2, "number_of_qpa": 1,
             "bounds": { "atom": { "coeff": { "initial": 1,
             "per_coefficient": null, "unbounded_above": null },
             "const": { "initial": 0, "unbounded_above": 3, "seeds": null } } },
             "add_mod2_quals": false,
             "number_of_quantifiers_per_array": %d,
             "cells": { "number_of_cells_per_array": %d,
             "replace_array_terms": true, "boundary_quals": true,
             "pair_quals": true, "quals_only": true,
             "cross_array_quals": false } }|}
         qpa cells_per_array
  with
  | Ok c -> c
  | Error e -> failwith ("config: " ^ e)

let int = T_int.SInt
let arr = T_array.mk_array_sort int int
let names env = List.map env ~f:(fun (x, _) -> Ident.name_of_tvar x)

let same_env e1 e2 =
  List.equal
    (fun (x1, s1) (x2, s2) ->
      Ident.tvar_equal x1 x2
      && String.equal (Term.str_of_sort s1) (Term.str_of_sort s2))
    e1 e2

let is_qpa x = String.is_prefix (Ident.name_of_tvar x) ~prefix:"qpa_idx"

(* every (parameter list, qualifier) the template's holes carry *)
let hole_quals (_, _, _, holes) =
  List.concat_map holes ~f:(fun (_, qs) -> List.map qs ~f:snd)

let hole_env t = match hole_quals t with (env, _) :: _ -> env | [] -> []
let tmpl_of ((_, t), _, _, _) = t

(* the leading lambda binders, as sorts of the first-order language *)
let lambda_binders t =
  Logic.to_old_sort_env_list (fst (Logic.Term.let_lam (tmpl_of t)))

(* the quantifier prefix under the lambdas *)
let forall_binders t =
  List.map ~f:(fun (_, x, _) -> x)
  @@ fst @@ Logic.Term.let_quants @@ snd
  @@ Logic.Term.let_lam (tmpl_of t)

(* the celled truth table's list, as the synthesizer computes it: the first
   hole's environment restricted to the leading lambda binders *)
let celled_table_params t =
  let lam = List.map ~f:fst (lambda_binders t) in
  List.filter (hole_env t) ~f:(fun (x, _) ->
      List.mem lam x ~equal:Ident.tvar_equal)

let run_for label params =
  let module FT =
    Template.PredicateArrays.Make
      (struct
        let config = config
      end)
      (struct
        let name = Ident.Tvar label
        let sorts = List.map ~f:snd params
        let fenv = FunEnv.mk_empty ()
        let sol_space = Map.Poly.empty
        let id = None
        let problem_int_consts = lazy []
        let problem_formulas = lazy []
        let declared_atoms = lazy []
        let problem_clauses = lazy []
        let problem_has_wf = lazy false
        let sequence_cells = true
        let sequence_sentinel_cell = true
        let hidden_positions () = []
      end)
  in
  let hspace : HypSpace.hspace =
    {
      depth = 0;
      params;
      consts = Set.Poly.empty;
      terms = Set.Poly.empty;
      quals = Set.Poly.empty;
      qdeps = Map.Poly.empty;
    }
  in
  let arity = List.length params in
  let nr_arrays = List.count params ~f:(fun (_, s) -> Term.is_array_sort s) in
  let paths = PCSatCommon.CellQual.array_paths (List.map ~f:snd params) in
  let width = PCSatCommon.CellQual.total_cell_width paths in
  let plain = FT.gen_template ~ucore:None hspace in
  let ucore = FT.gen_template ~ucore:(Some ([ 1 ], false, false, true)) hspace in
  let c s = sprintf "[%s] %s" label s in
  List.iter
    [ ("plain", plain); ("ucore", ucore) ]
    ~f:(fun (which, t) ->
      let c s = c (which ^ ": " ^ s) in
      let lam = lambda_binders t in
      let qs = forall_binders t in
      let env = hole_env t in
      let env_qpa = List.filter env ~f:(fun (x, _) -> is_qpa x) in
      (* (0) *)
      check
        (c "(0) the template quantifies over one index variable per array")
        (List.length qs = qpa * nr_arrays && List.for_all qs ~f:is_qpa);
      check
        (c "(0) the holes are built over the index variables")
        (List.length env_qpa = qpa * nr_arrays
        && List.equal Ident.tvar_equal (List.map ~f:fst env_qpa) qs);
      check (c "(0) the template carries cell columns") (List.length lam > arity);
      (* (1) *)
      check
        (c "(1) no index variable is a leading lambda binder")
        (not (List.exists lam ~f:(fun (x, _) -> is_qpa x)));
      check
        (c "(1) the leading lambda binders begin with the parameters")
        (same_env (List.take lam arity) params);
      check
        (c
           (sprintf
              "(1) the cell columns number cells x width (%d binders, arity \
               %d, width %d)"
              (List.length lam) arity width))
        (List.length lam - arity = cells_per_array * width);
      check
        (c "(1) counting every binder would miscount the columns")
        (List.length lam + List.length qs - arity <> cells_per_array * width);
      (* (2) *)
      let tp = celled_table_params t in
      check
        (c
           (sprintf
              "(2) the celled table's list is the lambda binders (%s vs %s)"
              (String.concat ~sep:"," (names tp))
              (String.concat ~sep:"," (names lam))))
        (same_env tp lam);
      check
        (c "(2) the unrestricted hole environment is longer")
        (List.length env = List.length lam + List.length qs);
      (* (4) *)
      let vs = Set.Poly.of_list (List.map env ~f:fst) in
      let quals = hole_quals t in
      check (c "(4) there are qualifiers") (not (List.is_empty quals));
      List.iter quals ~f:(fun (env', q) ->
          check
            (c "(4) every hole is built over the same environment")
            (same_env env' env);
          check
            (c
               (sprintf "(4) qualifier %s is over the hole environment"
                  (Formula.str_of q)))
            (Set.is_subset (Formula.tvs_of q) ~of_:vs)));
  (* (3) *)
  check
    (c "(3) plain and unsat-core bind the same columns")
    (same_env (lambda_binders plain) (lambda_binders ucore));
  check
    (c "(3) plain and unsat-core quantify over the same index variables")
    (List.equal Ident.tvar_equal (forall_binders plain) (forall_binders ucore));
  check
    (c "(3) plain and unsat-core give the celled table the same list")
    (same_env (celled_table_params plain) (celled_table_params ucore))

let () =
  run_for "P" [ (Ident.Tvar "a", arr); (Ident.Tvar "n", int) ];
  run_for "Q"
    [ (Ident.Tvar "a", arr); (Ident.Tvar "b", arr); (Ident.Tvar "n", int) ]

let () =
  printf "qpa cells: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
