(* The qualifier generator's [declared_atoms = Houdini_only]: with it, the
 * candidate atoms an input declares ([(set-info :candidates ...)]) are kept
 * out of the qualifiers the generator offers, so the hypothesis space is the
 * one extraction gives without the declaration; under [Own_unknown] and
 * [Propagated] they are qualifiers of their unknown, as before.  What is held:
 *
 *   off:      a declared atom that occurs in no clause is a qualifier of its
 *             unknown, with and without propagation of declared atoms;
 *   on:       it is not (the test's two propagation settings give the one
 *             configuration [Houdini_only]), and the qualifiers of
 *             every unknown are exactly those of the same problem parsed
 *             without the declaration;
 *   pre-pass: the declaration is still in the problem's parameters, where the
 *             validator's Houdini-style pre-pass reads it;
 *   later:    with the array template's [declared_atoms_after_failures] at 2,
 *             the declared atoms are not among the qualifiers the template's
 *             [update_hspace] returns before any failure, after a failure that
 *             asks for no growth or after one growth failure, and are there
 *             (renamed onto the template's parameters) after the second and
 *             from then on; at 0 they never are.
 *
 * No solver is run beyond what the generator's extraction asks.  Build and run
 * from the repository root (the generator's configuration is read by relative
 * path) with
 *   dune build test/declared_houdini_only.exe && ./_build/default/test/declared_houdini_only.exe *)

open Core
open Ast
open Ast.LogicOld
open Common.Ext

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

let parse_exn text =
  let file = Filename_unix.temp_file "declared_houdini_only" ".smt2" in
  Out_channel.write_all file ~data:text;
  let res = PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true file in
  Sys_unix.remove file;
  PCSP.Problem.to_cnf res

let problem decl =
  sprintf
    {|(set-logic HORN)
(declare-fun P (Int) Bool)
(declare-fun Q (Int) Bool)
%s
(assert (forall ((x Int)) (=> (= x 0) (P x))))
(assert (forall ((x Int)) (=> (and (P x) (< x 5)) (P (+ x 1)))))
(assert (forall ((x Int)) (=> (P x) (Q x))))
(assert (forall ((x Int)) (=> (and (Q x) (< x 3)) (Q (+ x 2)))))
(assert (forall ((x Int)) (=> (and (Q x) (> x 20)) false)))
(check-sat)
|}
    decl

let decl = "(set-info :candidates (P ((x Int)) ((<= x 7))))"

let base_cfg =
  match
    Qualifier.Generator.Config.load_ext_file
      (Common.Util.ExtFile.Filename "./config/pcsat/qualifier/tb_cell_seq3.json")
  with
  | Ok (Common.Util.ExtFile.Instance c) -> c
  | Ok _ -> failwith "config not loaded"
  | Error e -> failwith (Error.to_string_hum e)

let quals ~only ~propagate pcsp name =
  let module G =
    Qualifier.Generator.Make
      (struct
        let config =
          {
            base_cfg with
            Qualifier.Generator.Config.declared_atoms =
              (if only then Houdini_only
               else if propagate then Propagated
               else Own_unknown);
          }
      end)
      (struct
        let problem = pcsp
      end)
  in
  Set.Poly.map ~f:(fun (_, phi) -> Formula.str_of phi)
  @@ G.generate (Ident.Pvar name)
       [ (Ident.Tvar "x1", T_int.SInt) ]
       Set.Poly.empty
       (Map.Poly.empty, ClauseGraph.create ())
       0

let mentions_seven =
  Set.exists ~f:(fun s -> String.is_substring s ~substring:"7")

let () =
  let with_decl = parse_exn (problem decl) in
  let without = parse_exn (problem "") in
  List.iter [ false; true ] ~f:(fun propagate ->
      let tag = if propagate then " (propagated)" else "" in
      check ("off: the declared atom is a qualifier of P" ^ tag)
        (mentions_seven (quals ~only:false ~propagate with_decl "P"));
      check ("on: it is not" ^ tag)
        (not (mentions_seven (quals ~only:true ~propagate with_decl "P")));
      List.iter [ "P"; "Q" ] ~f:(fun p ->
          check
            (sprintf "on: %s's qualifiers are those without the declaration%s"
               p tag)
            (Set.equal
               (quals ~only:true ~propagate with_decl p)
               (quals ~only:true ~propagate without p))));
  check "pre-pass: the declaration is still in the problem's parameters"
    (Option.is_some
       (PCSP.Params.candidate_atoms_at
          (PCSP.Problem.params_of with_decl)
          (Ident.Tvar "P") [ T_int.SInt ]))

(* ---- later: the array template ---- *)

let template_config after =
  match
    Template.PredicateArrays.Config.of_yojson @@ Yojson.Safe.from_string
    @@ sprintf
         {|{ "verbose": false, "number_of_disj": 1, "number_of_qpa": 1,
             "bounds": { "atom": { "coeff": { "initial": 1,
             "per_coefficient": null, "unbounded_above": null },
             "const": { "initial": 0, "unbounded_above": 3, "seeds": null } } },
             "add_mod2_quals": false,
             "cells": { "number_of_cells_per_array": 0,
             "replace_array_terms": false, "boundary_quals": true,
             "pair_quals": false, "quals_only": false,
             "cross_array_quals": false },
             "declared_atoms_after_failures": %d }|}
         after
  with
  | Ok c -> c
  | Error e -> failwith ("config: " ^ e)

let v = Ident.Tvar "v"
let declared_atom = Formula.geq (Term.mk_var (Ident.Tvar "x1") T_int.SInt) (T_int.mk_int (Z.of_int 5))
let expected = Formula.str_of (Formula.geq (Term.mk_var v T_int.SInt) (T_int.mk_int (Z.of_int 5)))

let template after : (module Template.Function.Type) =
  (module Template.PredicateArrays.Make
            (struct
              let config = template_config after
            end)
            (struct
              let name = Ident.Tvar "I"
              let sorts = [ T_int.SInt ]
              let fenv = FunEnv.mk_empty ()
              let sol_space = Map.Poly.empty
              let id = None
              let problem_int_consts = lazy []
              let problem_formulas = lazy []
              let declared_atoms = lazy [ declared_atom ]
              let problem_clauses = lazy []
              let problem_has_wf = lazy false
              let sequence_cells = true
              let sequence_sentinel_cell = true
              let hidden_positions () = []
            end))

let hspace : HypSpace.hspace =
  {
    depth = 0;
    params = [ (v, T_int.SInt) ];
    consts = Set.Poly.empty;
    terms = Set.Poly.empty;
    quals = Set.Poly.empty;
    qdeps = Map.Poly.empty;
  }

let offers (module FT : Template.Function.Type) =
  Set.exists (FT.update_hspace hspace).quals ~f:(fun q ->
      String.equal (Formula.str_of q) expected)

let () =
  let shape = Set.Poly.singleton Template.Function.Shape in
  let ((module T2) as t2) = template 2 in
  check "later: not offered before any failure" (not (offers t2));
  T2.update_with_labels (Set.Poly.singleton Template.Function.TimeOut);
  check "later: not after a failure asking for no growth" (not (offers t2));
  T2.update_with_labels shape;
  check "later: not after one growth failure" (not (offers t2));
  T2.update_with_labels shape;
  check "later: offered after the second" (offers t2);
  T2.update_with_labels shape;
  check "later: and from then on" (offers t2);
  let ((module T0) as t0) = template 0 in
  T0.update_with_labels shape;
  T0.update_with_labels shape;
  T0.update_with_labels shape;
  check "later: never at 0" (not (offers t0))

let () =
  printf "declared_houdini_only: %d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
