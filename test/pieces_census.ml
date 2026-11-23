(* How a problem's clauses split into [ClausePieces]: a census, not a check.
 * Each input is read as the constraint solver reads it (no preprocessing),
 * and for every clause, taken as the formula the zero-unknown verdict asks
 * (pure part and atoms as one disjunction, free variables universal), one
 * line is printed:
 *   CLAUSE <i> size <ast size> pieces <n> top <connective of the negation
 *   normal form> disjuncts <top-level disjuncts>
 * and per input a line [FILE <file> clauses <n> pieces <total>].
 * With CENSUS_ELIM_LET set, each clause's lets are inlined first.
 *   dune build test/pieces_census.exe && ./_build/default/test/pieces_census.exe FILE... *)

open Core
open Ast
open Ast.LogicOld

let top = function
  | Formula.BinaryOp (Formula.And, _, _, _) -> "and"
  | Formula.BinaryOp (Formula.Or, _, _, _) -> "or"
  | Formula.Bind (Formula.Forall, _, _, _) -> "forall"
  | Formula.Bind (Formula.Exists, _, _, _) -> "exists"
  | Formula.Atom _ -> "atom"
  | Formula.UnaryOp _ -> "not"
  | _ -> "other"

let () =
  let files = List.tl_exn (Array.to_list (Sys.get_argv ())) in
  List.iter files ~f:(fun file ->
      match
        PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true
          ~skolem_pred:true file
      with
      | exception e -> printf "ERROR %s %s\n%!" file (Exn.to_string e)
      | pcsp ->
          (* the conversion reads each predicate application's sort from the
             problem's unknowns, so it is given them; an empty map fails on
             the first clause that applies one *)
          let formulas =
            Set.to_list @@ ClauseSetOld.to_formulas
            @@ ClauseSet.to_old_clause_set (PCSP.Problem.senv_of pcsp)
            @@ PCSP.Problem.clauses_of (PCSP.Problem.to_cnf (PCSP.Problem.to_nnf pcsp))
          in
          let total = ref 0 in
          List.iteri formulas ~f:(fun i c ->
              let c =
                if Option.is_some (Sys.getenv "CENSUS_ELIM_LET") then
                  Formula.elim_let c
                else c
              in
              let n = List.length (PCSatCommon.ClausePieces.of_clause c) in
              total := !total + n;
              let nnf = Formula.nnf_of c in
              let ds = Formula.disjuncts_list_of nnf in
              printf "CLAUSE %d size %d pieces %d top %s disjuncts %d (%s)\n%!"
                i (Formula.ast_size c) n (top nnf) (List.length ds)
                (String.concat ~sep:" " (List.map ds ~f:top)));
          printf "FILE %s clauses %d pieces %d\n%!" file (List.length formulas)
            !total)
