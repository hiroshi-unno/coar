(* Does the cell expansion keep the guard of an example atom whose parameters the default instance
 * turned into dummy constants?
 *
 * An example atom [cond => P(t)] over parameters of a sort variable is instantiated at one dummy
 * constant per parameter before its arrays are read as cells.  A dummy constant stands for ANY
 * element of its sort, so a guard such as [q[$1]] with [q = store (const true) $2 false] -- that
 * is, [$1 <> $2] -- is still undecided at the instance: [(store (const true) d2 false)[d1]].
 * Splitting the instance into its bare application and nothing else drops the guard, and the
 * expansion then demands [P] where [d1 = d2] as well, which the example does not say: a true
 * solution ([P(q, x, y) := q[x]]) violates it.
 *
 * What is held:
 *   - the hazard: at the instance the guard is neither true nor false, and the split with the
 *     switch off rebuilds the bare application (the guard is gone);
 *   - the repair: with [keep_instance_guards] the split is of the parametric form, its parameters
 *     are the atom's, and rebuilding the core gives back the atom itself, guard included;
 *   - an atom whose parameters the instance keeps, and one with no guard, split the same way with
 *     the switch on and off;
 *   - a guard over no parameter at all (the parametric form has none either) is carried by [wrap]
 *     alone.
 *
 * No solver runs.  Build and run with
 *   dune build test/celled_instance_guard.exe && ./_build/default/test/celled_instance_guard.exe *)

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

let s = Sort.SVar (Ident.Svar "a8")
let sq = T_array.mk_array_sort s T_bool.SBool
let p1 = Ident.mk_dontcare "1"
let p2 = Ident.mk_dontcare "2"
let v1 = Term.mk_var p1 s
let v2 = Term.mk_var p2 s
let q = T_array.mk_store s T_bool.SBool (T_array.mk_const_array s T_bool.SBool (T_bool.mk_true ())) v2 (T_bool.mk_false ())
let guard = Formula.eq (T_bool.mk_true ()) (T_array.mk_select s T_bool.SBool q v1)
let pvar = Ident.Pvar "P"
let params = Map.Poly.of_alist_exn [ (p1, s); (p2, s) ]
let atom = ExAtom.mk_ppapp (params, guard) pvar [ sq; s; s ] [ q; v1; v2 ]
let str = ExAtom.str_of

let () =
  let inst = ExAtom.(normalize @@ instantiate atom) in
  (match inst with
  | ExAtom.PPApp ((senv, cond), _) ->
      check "the instance has no parameter left" (Map.Poly.is_empty senv);
      check "the instance's guard is undecided (neither true nor false)"
        ((not (Formula.is_true cond)) && not (Formula.is_false cond))
  | a -> check ("the instance stays guarded: " ^ str a) false);
  (* switch off: the guard is dropped *)
  let core, wrap, ps = PCSatCommon.CellArray.split_example_atom atom in
  check "off: the core is a bare application" (ExAtom.is_papp core);
  check "off: rebuilding the core gives the bare application (the hazard)"
    (ExAtom.is_papp (wrap core));
  check "off: no parameter" (Map.Poly.is_empty ps);
  (* switch on: the parametric form, guard and parameters kept *)
  let core, wrap, ps = PCSatCommon.CellArray.split_example_atom ~keep_instance_guards:true atom in
  check "on: the core is a bare application" (ExAtom.is_papp core);
  check "on: the parameters are the atom's"
    (Set.equal (Map.key_set ps) (Set.Poly.of_list [ p1; p2 ]));
  let back = wrap core in
  printf "     rebuilt: %s\n     atom:    %s\n" (str back) (str (ExAtom.normalize atom));
  check "on: rebuilding the core gives back the atom, guard included"
    (ExAtom.equal back (ExAtom.normalize atom));
  (* an atom whose instance keeps a parameter: unchanged by the switch *)
  let pi = Ident.mk_dontcare "3" in
  let vi = Term.mk_var pi T_int.SInt in
  let atom_seq =
    let sseq = T_seq.SSeq T_int.SInt in
    let pseq = Ident.mk_dontcare "4" in
    ExAtom.mk_ppapp
      (Map.Poly.of_alist_exn [ (pseq, sseq) ], Formula.mk_true ())
      pvar [ sseq ] [ Term.mk_var pseq sseq ]
  in
  let same a =
    let c0, w0, p0 = PCSatCommon.CellArray.split_example_atom a in
    let c1, w1, p1 = PCSatCommon.CellArray.split_example_atom ~keep_instance_guards:true a in
    ExAtom.equal c0 c1 && ExAtom.equal (w0 c0) (w1 c1) && Map.Poly.equal Stdlib.( = ) p0 p1
  in
  check "an unguarded atom splits the same way with the switch on and off" (same atom_seq);
  let atom_true = ExAtom.mk_ppapp (Map.Poly.singleton pi T_int.SInt, Formula.mk_true ()) pvar [ T_int.SInt ] [ vi ] in
  check "an unguarded integer atom splits the same way with the switch on and off" (same atom_true);
  let atom_ground = ExAtom.PApp ((pvar, [ T_int.SInt ]), [ T_int.zero () ]) in
  check "a ground application splits the same way with the switch on and off" (same atom_ground);
  (* a guard over no parameter: carried by [wrap] alone *)
  let d = Term.mk_var (Ident.Tvar "dummy_a8") s in
  LogicOld.add_dummy_term (Ident.Tvar "dummy_a8") s;
  let e = Term.mk_var (Ident.Tvar "dummy_a8_x") s in
  LogicOld.add_dummy_term (Ident.Tvar "dummy_a8_x") s;
  let g0 = Formula.neq d e in
  let atom0 = ExAtom.mk_ppapp (Map.Poly.empty, g0) pvar [ s; s ] [ d; e ] in
  let core, wrap, ps = PCSatCommon.CellArray.split_example_atom ~keep_instance_guards:true atom0 in
  check "a guard over no parameter: the core is bare" (ExAtom.is_papp core);
  check "a guard over no parameter: no parameter" (Map.Poly.is_empty ps);
  (match wrap core with
  | ExAtom.PPApp ((_, cond), _) ->
      check "a guard over no parameter: [wrap] carries it" (not (Formula.is_true cond))
  | a -> check ("a guard over no parameter: [wrap] carries it, got " ^ str a) false);
  printf "celled_instance_guard: %d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
