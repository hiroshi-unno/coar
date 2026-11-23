(* An instrument, not a check: where can [cells.store_index_anchor_quals] act?
   Solver-free.  The input is read and preprocessed as the constraint solver
   does before its coordinator sees it (the preprocessor configuration given,
   [config/pcsat/preprocessor/enable.json] by default), and for every unknown
   of the preprocessed problem the write indices ([store_index_terms]) and
   their anchors ([store_index_anchor_terms]) are computed over the problem's
   formulas with the template's default limit of 8, exactly as the array
   template computes them, over parameters named [x1 .. xn].  The cell
   qualifiers [j <= t], [j >= t] are then formed for one cell per cellable
   array path ([CellQual.array_paths], sequences off as by default) with the
   writes alone and with the writes and anchors; the difference is the set
   of qualifiers the switch adds to the base holes (the guard holes get the
   same terms under [cells.guard_store_index_bounds]).

   Per unknown with a cellable path:
     PRED <name> paths=<n> writes=<w> anchors=<a> new_quals=<q> [<anchors>]
   and per file
     FILE <path> acts=<yes|no> preds=<unknowns with new qualifiers> new_quals=<sum>

   Approximation: the template reads the formulas of the problem the
   synthesizer is given, which is this preprocessed problem up to the
   coordinator's own normalisation; a predicate whose cells are switched on
   only after [plain_first]'s [failures] (a sort-variable predicate under
   [plain_first = Sort_var_only _]) is counted as if it had them.

   ONE FILE PER PROCESS (the term environments are process globals).

     dune build test/anchor_census.exe
     for f in benchmarks/CHC/quantified-inv/*.smt2; do \
       ./_build/default/test/anchor_census.exe "$f"; done *)
open Core
open Common.Ext
open Ast
open Ast.LogicOld
module PA = Template.PredicateArrays
module CellQual = PCSatCommon.CellQual

let () =
  let args = Sys.get_argv () in
  let file = args.(1) in
  let pre_cfg =
    if Array.length args > 2 then args.(2)
    else "./config/pcsat/preprocessor/enable.json"
  in
  SMT.Smtlib2.law_reaches_dependents := true;
  let pcsp =
    PCSP.Parser.from_smt2_file
      ~print:(fun _ -> ())
      ~inline:true ~skolem_pred:true file
  in
  let cfg =
    match
      Preprocessing.Preprocessor.Config.load_ext_file
        (Common.Util.ExtFile.Filename pre_cfg)
    with
    | Ok (Common.Util.ExtFile.Instance c) -> c
    | Ok _ -> failwith "config not loaded"
    | Error e -> failwith (Error.to_string_hum e)
  in
  let (module P) = Preprocessing.Preprocessor.make cfg in
  let pcsp =
    if cfg.clauses.relativise_prop_positions then
      PCSP.Problem.relativise_prop_positions pcsp
    else pcsp
  in
  let _, pcsp = P.preprocess ~normalize_params:true pcsp in
  let phis = Set.to_list (PCSP.Problem.old_formulas_of pcsp) in
  let senv = PCSP.Problem.senv_of pcsp in
  let npreds = ref 0 and nquals = ref 0 in
  Map.Poly.iteri senv ~f:(fun ~key:tvar ~data ->
      let sorts =
        List.map ~f:Logic.ExtTerm.to_old_sort @@ Logic.Sort.args_of data
      in
      let params =
        List.mapi sorts ~f:(fun i s -> (Ident.Tvar (sprintf "x%d" (i + 1)), s))
      in
      let paths = CellQual.array_paths sorts in
      if not (List.is_empty paths) then (
        let pvar = Ident.tvar_to_pvar tvar in
        let writes = PA.store_index_terms ~limit:8 ~pvar ~params phis in
        let anchors =
          PA.store_index_anchor_terms ~limit:8 ~pvar ~params phis writes
        in
        let celled =
          List.mapi paths ~f:(fun i p ->
              let idxs =
                List.map p.CellQual.index_sorts ~f:(fun s ->
                    Term.mk_var (Ident.Tvar (sprintf "#j%d" i)) s)
              in
              ( p,
                ( (),
                  [
                    ( idxs,
                      Term.mk_var
                        (Ident.Tvar (sprintf "#v%d" i))
                        p.CellQual.elem_sort );
                  ] ) ))
        in
        let q0 = PA.cell_store_index_quals ~writes celled in
        let q1 = PA.cell_store_index_quals ~writes:(writes @ anchors) celled in
        let added =
          List.count q1 ~f:(fun q -> not (List.mem q0 q ~equal:Stdlib.( = )))
        in
        if added > 0 then (
          incr npreds;
          nquals := !nquals + added);
        printf "PRED %s paths=%d writes=%d anchors=%d new_quals=%d [%s]\n%!"
          (Ident.name_of_tvar tvar) (List.length paths) (List.length writes)
          (List.length anchors) added
          (String.concat_map_list ~sep:", " anchors ~f:(fun (_, t) ->
               Term.str_of t))));
  printf "FILE %s acts=%s preds=%d new_quals=%d\n%!" file
    (if !npreds > 0 then "yes" else "no")
    !npreds !nquals
