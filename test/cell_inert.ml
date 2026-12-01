(* Are the cell settings inert on a predicate with no cell path?

   A cell is an (index, value) column read off an array or a sequence the
   predicate's parameters reach.  A predicate that reaches none gets no cell
   columns, and the cell settings are meant to be switchable on for a whole
   problem without changing anything about such a predicate: the celled steps
   are driven by configuration switches, so each must ask the predicate first.
   One of them did not -- the celled example expansion split and instantiated
   every parametric example atom, so an example over lists that meant "for
   every element" became its instance at one default element -- and a problem
   the plain configuration answers in under a second went unanswered.

   Held here, with no solver run:
     (1) the template generated for a predicate over integers alone is the
         same with the cell settings on as with them off: no cell columns, the
         same binders, the same qualifiers in its holes (a control predicate
         over an array does get cells, so the comparison is not vacuous);
     (2) the celled expansion leaves an example clause none of whose atoms
         belongs to a celled predicate exactly as it is, parameters included,
         and does expand a clause that has one;
     (3) such a predicate's rows stay in its ordinary truth table;
     (4) generating that template draws exactly as many fresh names with the
         cell settings on as with them off.  Every fresh name comes from one
         process-wide counter and collections of terms are ordered by the
         names inside them, so one extra draw on an inert path renames
         everything generated after it and reorders what the solver is
         asked: the run changes although no step did.
   No benchmark can state this: an input records a problem, not the templates
   and example clauses a run derives from it.
     dune build test/cell_inert.exe && ./_build/default/test/cell_inert.exe *)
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

(* [cut] governs the two settings that shrink the hypothesis space around the
   cells (array terms replaced by cell columns, qualifiers cut to those that
   mention a cell); a chain may turn the other cell settings on without them. *)
let config_of ?(cut = true) ~cells () =
  let cut = cells && cut in
  let json =
    sprintf
      {|{ "verbose": false, "number_of_disj": 2, "number_of_qpa": 1,
          "bounds": { "atom": { "coeff": { "initial": 1,
          "per_coefficient": null, "unbounded_above": null },
          "const": { "initial": 0, "unbounded_above": 3, "seeds": null } } },
          "add_mod2_quals": false,
          "cells": { "number_of_cells_per_array": %d,
          "replace_array_terms": %b, "boundary_quals": %b,
          "pair_quals": false, "quals_only": %b,
          "cross_array_quals": false }, "cell_guard_disjuncts": %b }|}
      (if cells then 1 else 0)
      cut cells cut cells
  in
  match
    Template.PredicateArrays.Config.of_yojson @@ Yojson.Safe.from_string json
  with
  | Ok c -> c
  | Error e -> failwith ("config: " ^ e)

let int = T_int.SInt
let x = Ident.Tvar "x"
let y = Ident.Tvar "y"

let template ?cut ~cells params quals =
  let module FT =
    Template.PredicateArrays.Make
      (struct
        let config = config_of ?cut ~cells ()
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
  in
  FT.gen_template ~ucore:None
    {
      HypSpace.depth = 0;
      params;
      consts = Set.Poly.empty;
      terms = Set.Poly.empty;
      quals = Set.Poly.of_list quals;
      qdeps = Map.Poly.empty;
    }

let binders ((_, t), _, _, _) =
  List.map ~f:(fun (v, _) -> Ident.name_of_tvar v) @@ fst @@ Logic.Term.let_lam t

let term_of ((_, t), _, _, _) = t

(* the qualifiers the holes carry, as printed formulas; the hole names are
   drawn fresh per template and so are not compared *)
let hole_quals (_, _, _, holes) =
  List.sort ~compare:String.compare
  @@ List.concat_map holes ~f:(fun (_, qs) ->
         List.map qs ~f:(fun (_, (_, q)) -> Formula.str_of q))

(* (1) the template of a predicate with no cell path *)
let () =
  let params = [ (x, int); (y, int) ] in
  let vx = Term.mk_var x int and vy = Term.mk_var y int in
  let quals =
    [ Formula.geq vx (T_int.zero ()); Formula.leq vx vy; Formula.eq vx vy ]
  in
  let on = template ~cells:true params quals in
  let off = template ~cells:false params quals in
  check "(1) no cell columns with the cells on"
    (not (PCSatCommon.CellArray.has_cell_columns ~arity:2 (term_of on)));
  check "(1) the same binders on and off"
    (List.length (binders on) = List.length (binders off));
  check "(1) the same qualifiers on and off"
    (List.equal String.equal (hole_quals on) (hole_quals off));
  check "(1) the qualifiers survive the cell cut" (not (List.is_empty (hole_quals on)));
  (* control: over an array the same settings do give cell columns *)
  let a = Ident.Tvar "a" in
  let arr = T_array.mk_array_sort int int in
  let with_array = template ~cells:true [ (a, arr); (x, int) ] [] in
  check "(1) control: an array parameter gets cell columns"
    (PCSatCommon.CellArray.has_cell_columns ~arity:2 (term_of with_array))

(* (2) the celled expansion, guarded *)
let () =
  let p = Ident.Pvar "P" and q = Ident.Pvar "Q" in
  let e = Ident.Tvar "e" in
  (* a parametric atom: P holds at (e, e) for every e *)
  let param_atom pvar =
    ExAtom.mk_ppapp
      (Map.Poly.singleton e int, Formula.mk_true ())
      pvar [ int; int ]
      [ Term.mk_var e int; Term.mk_var e int ]
  in
  let clause atoms =
    ExClause.canon
      { ExClause.positive = Set.Poly.of_list atoms; negative = Set.Poly.empty }
  in
  let cl = clause [ param_atom p ] in
  (* an expansion that visibly changes the clause, as instantiating it does *)
  let expanded = ref 0 in
  let expand c =
    incr expanded;
    [ clause [ ExAtom.instantiate (Set.min_elt_exn c.ExClause.positive) ] ]
  in
  let result =
    PCSatCommon.CellArray.expand_if_celled ~celled:(fun _ -> false) ~expand cl
  in
  check "(2) a clause with no celled atom is not expanded" (!expanded = 0);
  check "(2) ... and comes back as itself, parameters included"
    (match result with
    | [ c ] -> ExClause.equal c cl && not (Map.Poly.is_empty (ExClause.params_of c))
    | _ -> false);
  let mixed = clause [ param_atom p; param_atom q ] in
  let _ =
    PCSatCommon.CellArray.expand_if_celled
      ~celled:(fun v -> Ident.pvar_equal v q)
      ~expand mixed
  in
  check "(2) a clause with a celled atom is expanded" (!expanded = 1)

(* (4) no extra fresh-name draw on the inert path.  Hole names are drawn
   per template whatever the settings, so what is compared is how far the
   counter moves, not where it ends. *)
let draws f =
  let before = Atomic.get Ident.tvar_count in
  ignore (f ());
  Atomic.get Ident.tvar_count - before

let () =
  let params = [ (x, int); (y, int) ] in
  let vx = Term.mk_var x int and vy = Term.mk_var y int in
  let quals = [ Formula.geq vx (T_int.zero ()); Formula.leq vx vy ] in
  let on = draws (fun () -> template ~cells:true params quals) in
  let off = draws (fun () -> template ~cells:false params quals) in
  check
    (sprintf "(4) the same fresh-name draws on and off (%d on, %d off)" on off)
    (on = off);
  let uncut = draws (fun () -> template ~cut:false ~cells:true params quals) in
  check
    (sprintf
       "(4) the same draws with the cells on but not cut (%d, %d off)" uncut off)
    (uncut = off);
  check "(4) the same qualifiers with the cells on but not cut"
    (List.equal String.equal
       (hole_quals (template ~cut:false ~cells:true params quals))
       (hole_quals (template ~cells:false params quals)));
  (* control: over an array the cell settings do draw the cell columns *)
  let a = Ident.Tvar "a" in
  let arr = T_array.mk_array_sort int int in
  let params = [ (a, arr); (x, int) ] in
  let aon = draws (fun () -> template ~cells:true params []) in
  let aoff = draws (fun () -> template ~cells:false params []) in
  check
    (sprintf
       "(4) control: an array parameter draws more with cells (%d on, %d off)"
       aon aoff)
    (aon > aoff)

(* (3) the table a predicate's rows live in *)
let () =
  let p = Ident.Pvar "P" in
  let named_like_old_internal_key = Ident.Pvar "P#cells" in
  let key = PCSatCommon.CellArray.table_key in
  check "(3) no cells: the ordinary table"
    (PCSatCommon.CellArray.equal_table_key
       (key ~celled_examples:1 ~celled:false p)
       (PCSatCommon.CellArray.ordinary_table_key p));
  check "(3) cells: the extended table"
    (not
       (PCSatCommon.CellArray.equal_table_key
          (key ~celled_examples:1 ~celled:true p)
          (PCSatCommon.CellArray.ordinary_table_key p)));
  check "(3) celled examples off: the ordinary table"
    (PCSatCommon.CellArray.equal_table_key
       (key ~celled_examples:0 ~celled:true p)
       (PCSatCommon.CellArray.ordinary_table_key p));
  check "(3) a celled P does not alias an ordinary P#cells"
    (not
       (PCSatCommon.CellArray.equal_table_key
          (key ~celled_examples:1 ~celled:true p)
          (PCSatCommon.CellArray.ordinary_table_key named_like_old_internal_key)));
  check "(3) the same view has a stable key"
    (PCSatCommon.CellArray.equal_table_key
       (key ~celled_examples:1 ~celled:true p)
       (key ~celled_examples:1 ~celled:true p));
  let tables = PCSatCommon.TruthTable.create () in
  let celled =
    PCSatCommon.TruthTable.get_table_by_key tables
      (key ~celled_examples:1 ~celled:true p)
  in
  let ordinary_named_like_old_key =
    PCSatCommon.TruthTable.get_table tables named_like_old_internal_key
  in
  check "(3) distinct keys create distinct mutable tables"
    (not (phys_equal celled ordinary_named_like_old_key));
  check "(3) repeated lookup returns the same mutable table"
    (phys_equal celled
       (PCSatCommon.TruthTable.get_table_by_key tables
          (key ~celled_examples:1 ~celled:true p)))

let () =
  printf "cell inert: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
