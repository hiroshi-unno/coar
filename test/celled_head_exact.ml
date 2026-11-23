(* The exact statement of a parametric head under the cell reading, against
   the statement constraint generation used to make of it.

   A candidate [phi] over cell columns is read back as
   [P(x..) := forall j. phi(x.., j, a[j])], so a parametric head example
   [forall p. P(t(p))] holds of it exactly when [forall p j. phi(t(p), j,
   t(p)[j])] is valid.  Constraint generation evaluates a template hole at an
   atom's truth-table ROW, and the row of a parametric atom is taken after
   [ExAtom.instantiate] has put every parameter at its default -- so what a
   candidate had to satisfy was [phi] at one point: every cell index 0, every
   array a constant.  A candidate true there and false elsewhere satisfied it,
   the validator returned the same example, and the loop repeated it.

   Pinned here, on the base clause of a slice walk, [I(a, b, i, 0)] with [a],
   [b], [i] parameters and one cell per array:
   - the default instance of the exact atom puts every cell index at 0, and two
     candidates the example rules out -- [j_a <= n \/ j_b <> j_a], and the value
     relation [v_a = v_b] -- both hold there;
   - the exact atom, with its variables read universally, rejects both and
     accepts the intended invariant [0 <= j_a < n /\ j_b = j_a + i => v_a =
     v_b];
   - the two forms of the value column, the [select] chain and a fresh value,
     agree on every candidate here, and two cells of one array get the premise
     that equal indices hold equal values, without which a true statement about
     every array is rejected.
   Built directly: no input states the atom constraint generation builds.
     dune build test/celled_head_exact.exe && ./_build/default/test/celled_head_exact.exe *)
open Core
open Ast
open Ast.LogicOld
module A = PCSatCommon.CellArray
module Q = PCSatCommon.CellQual

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    print_endline ("VIOLATION " ^ name))

let int = T_int.SInt
let arr = T_array.mk_array_sort int int
let i n = T_int.mk_int (Z.of_int n)
let var x s = Term.mk_var (Ident.Tvar x) s
let valid phi = Z3Smt.Z3interface.is_valid ~id:None Map.Poly.empty phi
let sorts = [ arr; arr; int; int ]
let paths = Q.array_paths sorts
let a = var "$1" arr
let b = var "$2" arr
let iv = var "$3" int
let orig_args = [ a; b; iv; i 0 ]

let senv =
  Map.Poly.of_alist_exn
    [ (Ident.Tvar "$1", arr); (Ident.Tvar "$2", arr); (Ident.Tvar "$3", int) ]

(* the atom's appended arguments and premises, one form of the value column *)
let cells ~fresh_values ~qpa =
  List.map paths ~f:(fun path ->
      Option.value_exn
        (A.exact_parametric_cells ~fresh_values ~path
           (List.nth_exn orig_args path.Q.param)
           ~qpa))

let appended cs = List.concat_map cs ~f:(fun (_, _, args, _) -> args)
let premises cs = List.concat_map cs ~f:(fun (_, _, _, conds) -> conds)

(* candidates as functions of (i, n, j_a, v_a, j_b, v_b) *)
let looped ~i:_ ~n ~ja ~va:_ ~jb ~vb:_ =
  Formula.or_of [ Formula.leq ja n; Formula.neq jb ja ]

let value_rel ~i:_ ~n:_ ~ja:_ ~va ~jb:_ ~vb = Formula.eq va vb

let intended ~i ~n ~ja ~va ~jb ~vb =
  Formula.mk_imply
    (Formula.and_of
       [ Formula.leq (T_int.zero ()) ja; Formula.lt ja n; Formula.eq jb (T_int.mk_add ja i) ])
    (Formula.eq va vb)

let apply cand args =
  match args with
  | [ _; _; i; n; ja; va; jb; vb ] -> cand ~i ~n ~ja ~va ~jb ~vb
  | _ -> failwith "apply: unexpected arity"

(* the exact demand: premises imply the candidate at the atom *)
let exact_demand ~fresh_values cand =
  let cs = cells ~fresh_values ~qpa:1 in
  Formula.mk_imply (Formula.and_of (premises cs)) (apply cand (orig_args @ appended cs))

(* --- 1. what the truth-table row sees: every cell index at its default --- *)
let () =
  let cs = cells ~fresh_values:false ~qpa:1 in
  let params =
    List.fold cs ~init:senv ~f:(fun acc (vars, _, _, _) ->
        List.fold vars ~init:acc ~f:(fun acc (x, s) -> Map.Poly.set acc ~key:x ~data:s))
  in
  let atom =
    ExAtom.mk_ppapp
      (params, Formula.and_of (premises cs))
      (Ident.Pvar "I")
      (sorts @ List.concat_map cs ~f:(fun (_, ss, _, _) -> ss))
      (orig_args @ appended cs)
  in
  match ExAtom.instantiate atom with
  | ExAtom.PApp (_, args) ->
      let args = List.map args ~f:Evaluator.simplify_term in
      let idx k = List.nth_exn args k in
      check "instance: cell index of a at 0"
        (Stdlib.( = ) (T_int.let_int (idx 4)) Z.zero);
      check "instance: cell index of b at 0"
        (Stdlib.( = ) (T_int.let_int (idx 6)) Z.zero);
      let holds cand = Evaluator.eval (Evaluator.simplify (apply cand args)) in
      check "instance: the looped candidate holds at the row" (holds looped);
      check "instance: the value relation holds at the row" (holds value_rel);
      check "instance: the intended invariant holds at the row" (holds intended)
  | a -> check ("instance: ground, got " ^ ExAtom.str_of a) false

(* --- 2. the exact demand rejects both and accepts the invariant --- *)
let () =
  List.iter [ false; true ] ~f:(fun fresh_values ->
      let tag = if fresh_values then "fresh" else "select" in
      check (tag ^ ": looped candidate rejected")
        (not (valid (exact_demand ~fresh_values looped)));
      check (tag ^ ": value relation rejected")
        (not (valid (exact_demand ~fresh_values value_rel)));
      check (tag ^ ": intended invariant accepted")
        (valid (exact_demand ~fresh_values intended)))

(* --- 3. shapes: one cell per array appends (index, value) twice, and a
   fresh value is bound while a select form binds only the index --- *)
let () =
  let sel = cells ~fresh_values:false ~qpa:1 and fr = cells ~fresh_values:true ~qpa:1 in
  check "shape: four appended columns" (List.length (appended sel) = 4);
  check "shape: select binds indices only"
    (List.for_all sel ~f:(fun (vars, _, _, _) -> List.length vars = 1));
  check "shape: fresh binds index and value"
    (List.for_all fr ~f:(fun (vars, _, _, _) -> List.length vars = 2));
  check "shape: no premise with one cell per array" (List.is_empty (premises fr))

(* --- 4. two cells of one array: the premise is what makes the forms agree --- *)
let () =
  let path = List.hd_exn paths in
  let vars, _, args, conds =
    Option.value_exn (A.exact_parametric_cells ~fresh_values:true ~path a ~qpa:2)
  in
  check "two cells: one premise" (List.length conds = 1);
  check "two cells: four bound variables" (List.length vars = 4);
  let functional = function
    | [ j1; v1; j2; v2 ] -> Formula.mk_imply (Formula.eq j1 j2) (Formula.eq v1 v2)
    | _ -> Formula.mk_false ()
  in
  check "two cells: fresh with premise accepts functionality"
    (valid (Formula.mk_imply (Formula.and_of conds) (functional args)));
  check "two cells: fresh without premise would reject it"
    (not (valid (functional args)));
  let _, _, sargs, sconds =
    Option.value_exn (A.exact_parametric_cells ~fresh_values:false ~path a ~qpa:2)
  in
  check "two cells: select form needs no premise" (List.is_empty sconds);
  check "two cells: select form accepts functionality" (valid (functional sargs))

let () =
  printf "celled_head_exact: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
