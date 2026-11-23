(* Does replacing a clause's defined sequence-valued projection of a variable by
 * its definition ([Evaluator.subst_seq_projection_definitions]) keep the
 * clause's meaning, and fire exactly where it may?  A clause
 *   p ++ u != sel(x)  \/  R(sel(x))
 * becomes
 *   p ++ u != sel(x)  \/  R(p ++ u)
 * with the defining disjunct kept, which is equivalent in every model: where
 * the disjunct fails the two terms are equal.  Checked below:
 *   - equivalence, asked of Z3 as the unsatisfiability of [not (phi <=> phi')],
 *     on each formula, and that the rewrite fired where it should;
 *   - a projection under a binder that binds nothing it depends on is
 *     replaced; under a binder that shadows [x], or binds a variable of the
 *     definition, it is left (so nothing is captured);
 *   - two negative controls show the equivalence check can fail;
 *   - a definition by a term that is not a sequence constructor, or one whose
 *     definition mentions the projection itself, changes nothing;
 *   - with the coordinator's switch off (its default) the call site does not
 *     rewrite: the field is read as [false] from the shipped coordinator
 *     configuration, which does not mention it.  Run from the repository root.
 *
 * Build and run with
 *   dune build test/seq_proj_def.exe && ./_build/default/test/seq_proj_def.exe *)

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

let si = T_seq.SSeq T_int.SInt
let tup_sorts = [ T_int.SInt; si ]
let tup = T_tuple.STuple tup_sorts
let svar n = Term.mk_var (Ident.Tvar n) si
let tvar n = Term.mk_var (Ident.Tvar n) tup
let ivar n = Term.mk_var (Ident.Tvar n) T_int.SInt
let int n = T_int.mk_int (Z.of_int n)
let cat a b = T_seq.mk_concat T_int.SInt a b
let len = T_seq.mk_len T_int.SInt
let nth = T_seq.mk_nth T_int.SInt
let sel x = T_tuple.mk_tuple_sel tup_sorts x 1
let x = tvar "x"
let p = svar "p"
let u = svar "u"
let def = Formula.neq (cat p u) (sel x)
let rw = Evaluator.subst_seq_projection_definitions

let equivalent phi phi' =
  match
    Z3Smt.Z3interface.check_sat ~timeout:(Some 10000) ~id:None Map.Poly.empty
      [ Formula.mk_neg (Formula.mk_iff phi phi') ]
  with
  | `Unsat -> true
  | _ -> false

let rec occurs s t =
  Stdlib.(s = t)
  ||
  match t with
  | Term.FunApp (T_bool.Formula f, [], _) -> formula_occurs s f
  | Term.FunApp (_, args, _) -> List.exists args ~f:(occurs s)
  | Term.LetTerm (_, _, d, b, _) -> occurs s d || occurs s b
  | Term.Var _ -> false

and formula_occurs s f =
  Set.exists (Formula.terms_of f) ~f:(occurs s)

let case name ~fires phi =
  let phi' = rw phi in
  check (name ^ ": equivalent (Z3)") (equivalent phi phi');
  check
    (name ^ if fires then ": rewritten" else ": left as it is")
    (Bool.equal fires (not (Stdlib.( = ) phi phi')))

let boolean_scope () =
  let b = Ident.Tvar "projection_scope_b" in
  let alias = Formula.mk_atom (Atom.mk_pvar_app (Ident.tvar_to_pvar b) [] []) in
  let value = T_bool.of_formula alias in
  let sb = T_seq.SSeq T_bool.SBool in
  let sorts = [ sb ] in
  let d = Ident.Tvar "projection_scope_d" in
  let projection =
    T_tuple.mk_tuple_sel sorts (Term.mk_var d (T_tuple.STuple sorts)) 0
  in
  let unit = T_seq.mk_unit T_bool.SBool value in
  let definition = Formula.neq projection unit in
  let shadow = Formula.mk_forall [ b, T_bool.SBool ] (Formula.eq projection unit) in
  let original = Formula.mk_or definition shadow in
  let rewritten = rw original in
  let mutant =
    Formula.mk_or definition
      (Formula.mk_forall [ b, T_bool.SBool ] (Formula.eq unit unit))
  in
  let closed phi =
    Formula.mk_forall [ d, T_tuple.STuple sorts; b, T_bool.SBool ] phi
  in
  let verdict phi =
    match Z3Smt.Z3interface.check_valid ~timeout:(Some 10000) ~fresh_solver:true
            ~id:None (get_fenv ()) (closed phi) with
    | `Valid -> `Valid
    | `Invalid _ -> `Invalid
    | _ -> `Undecided
  in
  (* Choose the projected singleton to contain the outer Boolean. The defining
     disequality is false, and the inner Boolean can choose its opposite. *)
  check "Boolean projection: independent two-value counterexample"
    (List.for_all [ false; true ] ~f:(fun outer ->
         not (List.for_all [ false; true ] ~f:(Bool.equal outer))));
  check "Boolean projection: original is natively invalid"
    (Poly.equal (verdict original) `Invalid);
  check "Boolean projection: old capture mutant is natively valid"
    (Poly.equal (verdict mutant) `Valid);
  check "Boolean projection: shadowed alias prevents insertion"
    (Poly.equal rewritten original);
  check "Boolean projection: repaired form is equivalent"
    (equivalent (closed original) (closed rewritten));
  check "Boolean projection: capture mutant changes meaning"
    (Poly.equal (verdict (Formula.mk_iff original mutant)) `Invalid);
  let independent =
    Formula.mk_forall [ Ident.Tvar "projection_scope_other", T_bool.SBool ]
      (Formula.eq projection unit)
  in
  case "Boolean projection under an independent binder" ~fires:true
    (Formula.mk_or definition independent)

let () =
  boolean_scope ();
  if Array.exists (Sys.get_argv ()) ~f:(String.equal "--scope-only") then (
    printf "%d ok, %d failed\n" !ok !bad;
    exit (if !bad = 0 then 0 else 1));
  (* plain: a read of the projection, at the top level *)
  let r1 = Formula.geq (len (sel x)) (int 3) in
  case "top level" ~fires:true (Formula.mk_or def r1);
  check "top level: the other disjunct no longer mentions sel(x)"
    (match Formula.disjuncts_list_of (rw (Formula.mk_or def r1)) with
    | [ _; d ] -> not (formula_occurs (sel x) d)
    | _ -> false);
  (* sides either way round *)
  case "sides swapped" ~fires:true
    (Formula.mk_or (Formula.neq (sel x) (cat p u)) r1);
  (* under a binder that binds nothing it depends on *)
  let under =
    Formula.mk_exists
      [ (Ident.Tvar "s", si) ]
      (Formula.and_of
         [
           Formula.eq (cat p (svar "s")) (sel x);
           Formula.geq (len (svar "s")) (int 1);
         ])
  in
  case "projection under a binder" ~fires:true (Formula.mk_or def under);
  (* a binder that shadows x: inside, sel(x) is a different term *)
  let shadow =
    Formula.mk_forall
      [ (Ident.Tvar "x", tup) ]
      (Formula.geq (len (sel x)) (int 2))
  in
  case "binder shadowing x" ~fires:false (Formula.mk_or def shadow);
  (* a binder that binds a variable of the definition ([u]): replacing would
     capture it *)
  let capture =
    Formula.mk_exists
      [ (Ident.Tvar "u", si) ]
      (Formula.and_of
         [
           Formula.eq (sel x) u;
           Formula.eq (nth u (int 0)) (ivar "k");
         ])
  in
  case "binder binding a variable of the definition" ~fires:false
    (Formula.mk_or def capture);
  (* both at once: shadowed part left, free part replaced *)
  case "shadowed and free occurrences together" ~fires:true
    (Formula.or_of [ def; shadow; r1 ]);
  (* not a constructor term on the other side *)
  case "definition by a variable" ~fires:false
    (Formula.mk_or (Formula.neq (svar "v") (sel x)) r1);
  (* the projection inside its own definition *)
  case "definition mentioning the projection" ~fires:false
    (Formula.mk_or (Formula.neq (cat p (sel x)) (sel x)) r1);
  (* nested inside a conjunct of the clause *)
  case "definition inside a conjunct" ~fires:true
    (Formula.mk_and (Formula.geq (ivar "k") (int 0)) (Formula.mk_or def r1));
  (* negative control: the check can fail -- dropping the defining disjunct,
     or replacing inside the shadowing binder, is not equivalent *)
  let rewritten = rw (Formula.mk_or def r1) in
  (match Formula.disjuncts_list_of rewritten with
  | [ _; d ] ->
      check "control: the rewrite without its equation is not equivalent"
        (not (equivalent (Formula.mk_or def r1) d))
  | _ -> check "control: shape" false);
  let wrong_shadow =
    Formula.mk_or def
      (Formula.mk_forall
         [ (Ident.Tvar "x", tup) ]
         (Formula.geq (len (cat p u)) (int 2)))
  in
  check "control: replacing under a shadowing binder is not equivalent"
    (not (equivalent (Formula.mk_or def shadow) wrong_shadow));
  (match Formula.disjuncts_list_of (rw (Formula.or_of [ def; shadow; r1 ])) with
  | [ _; d; _ ] ->
      check "shadowed disjunct kept as it is" (Stdlib.( = ) d shadow)
  | _ -> check "shadowed disjunct kept as it is (shape)" false);
  (* switch off: the coordinator's field defaults to false *)
  (match
     Coordination.Coordinator.Config.of_yojson
     @@ Yojson.Safe.from_file "./config/pcsat/coordinator/tbq_ar.json"
   with
  | Ok c ->
      check "switch off by default"
        (not c.zero_unknown.rewrites.subst_projection_definitions)
  | Error e -> check ("switch off by default (config: " ^ e ^ ")") false);
  printf "%d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
