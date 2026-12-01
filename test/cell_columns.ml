(* Do all the templates generated for one predicate name the SAME cell
   columns?

   With cells configured, the array template extends a predicate's parameter
   list by index/value columns and builds its qualifiers over them.  One
   predicate gets several templates -- the plain one and one per unsat-core
   shape, regenerated after every hypothesis-space update -- while the
   predicate's truth table holds a single parameter list, taken from whichever
   template was generated last, and evaluates every qualifier at an atom by
   substituting the atom's arguments for that one list.  A qualifier built
   over columns that are not in the list keeps them free, so it is recorded
   undecided at every atom: no constraint on a body atom, a forced-off
   selector on a head atom.  Nothing reports it -- the run goes on and a query
   that one cell qualifier would have made satisfiable comes back unsat.

   The property is stated on the templates themselves, so no solver is run:
     (a) the plain and the unsat-core template are lambdas over the same
         binders, and every hole of either is built over the same list;
     (b) every qualifier of each template mentions only variables of the list
         the OTHER template would install in the table, which is what makes
         substituting an atom's arguments decide it.
   No benchmark can state this, since an input records a problem and not the
   names a run draws for it.
     dune build test/cell_columns.exe && ./_build/default/test/cell_columns.exe *)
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

let config =
  (* the shipped cell configuration with two cells per array and the pair
     qualifiers on, so that there are several columns of each kind *)
  match
    Template.PredicateArrays.Config.of_yojson
    @@ Yojson.Safe.from_string
         {|{ "verbose": false, "number_of_disj": 2, "number_of_qpa": 1,
             "bounds": { "atom": { "coeff": { "initial": 1,
             "per_coefficient": null, "unbounded_above": null },
             "const": { "initial": 0, "unbounded_above": 3, "seeds": null } } },
             "add_mod2_quals": false,
             "cells": { "number_of_cells_per_array": 2,
             "replace_array_terms": true, "boundary_quals": true,
             "pair_quals": true, "quals_only": true,
             "cross_array_quals": false } }|}
  with
  | Ok c -> c
  | Error e -> failwith ("config: " ^ e)

let int = T_int.SInt
let arr = T_array.mk_array_sort int int
let a = Ident.Tvar "a"
let n = Ident.Tvar "n"
let params = [ (a, arr); (n, int) ]

module FT =
  Template.PredicateArrays.Make
    (struct
      let config = config
    end)
    (struct
      let name = Ident.Tvar "P"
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

let hspace : HypSpace.hspace =
  {
    depth = 0;
    params;
    consts = Set.Poly.empty;
    terms = Set.Poly.empty;
    quals = Set.Poly.empty;
    qdeps = Map.Poly.empty;
  }

let names env = List.map env ~f:(fun (x, _) -> Ident.name_of_tvar x)

let binders tmpl =
  let env, _ = Logic.Term.let_lam tmpl in
  names (Logic.to_old_sort_env_list env)

(* every (parameter list, qualifier) the template's holes carry *)
let hole_quals (_, _, _, holes) =
  List.concat_map holes ~f:(fun (_, qs) -> List.map qs ~f:snd)

(* what [initialize_templates] installs as the table's parameter list *)
let table_params holes =
  match hole_quals holes with (env, _) :: _ -> env | [] -> []

let plain = FT.gen_template ~ucore:None hspace
let ucore = FT.gen_template ~ucore:(Some ([ 1 ], false, false, true)) hspace
let tmpl_of ((_, t), _, _, _) = t

let () =
  let pb = binders (tmpl_of plain) and ub = binders (tmpl_of ucore) in
  (* the premise: cells were generated at all, or the rest is vacuous *)
  check "the template carries cell columns beyond the predicate's parameters"
    (List.length pb > List.length params);
  check "(a) plain and unsat-core template bind the same columns"
    (List.equal String.equal pb ub);
  let penv = names (table_params plain) in
  List.iter [ ("plain", plain); ("ucore", ucore) ] ~f:(fun (which, t) ->
      List.iter (hole_quals t) ~f:(fun (env, _) ->
          check
            (sprintf "(a) a %s hole is built over the table's list" which)
            (List.equal String.equal (names env) penv)))

let () =
  let covered ~table t which =
    let vs =
      Set.Poly.of_list @@ List.map (table_params table) ~f:(fun (x, _) -> x)
    in
    let quals = hole_quals t in
    check (sprintf "(b) %s has qualifiers" which) (not (List.is_empty quals));
    List.iter quals ~f:(fun (_, q) ->
        let free = Set.diff (Formula.tvs_of q) vs in
        check
          (sprintf "(b) %s qualifier %s decided by the other's table (free: %s)"
             which (Formula.str_of q)
             (String.concat ~sep:","
             @@ List.map (Set.to_list free) ~f:Ident.name_of_tvar))
          (Set.is_empty free))
  in
  covered ~table:ucore plain "plain";
  covered ~table:plain ucore "ucore"

let () =
  printf "cell columns: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
