(* Does the select-only array query, asked with each array an uninterpreted
 * function, keep its contract?
 *
 * [Ast.ArrayAsFun.translate] claims that a formula reading its array variables
 * only through full [select] chains (after read over write) is equisatisfiable
 * with the formula where each array is a fresh function symbol, and
 * [Z3interface.check_sat_arrays_as_functions] that its answer is the array
 * query's answer, a [sat] model reading back to arrays.  What is checked:
 *   - the fragment test accepts select-only formulas (reads under a binder,
 *     a curried array read in full, a read of a write) and refuses a write
 *     that is compared, an array equality, an array bound by a quantifier, an
 *     array literal, a lambda, a partial read of a curried array, an array
 *     passed to an [ite] outside a read, and a formula with no array;
 *   - on eight recorded counterexample queries of a candidate over two arrays
 *     (benchmarks/SMT/simple/two_arrays_cand_*_sat.smt2), which Z3 leaves
 *     undecided as arrays at 11 s when each is asked alone, the function query
 *     decides [sat] within a 2 s budget; how many the array query decides at
 *     2 s in this process is printed, not asserted, since a pooled context can
 *     decide one of them;
 *   - every [sat] model read back is a model of the ORIGINAL array formula:
 *     with every value the model gives substituted, the array formula is asked
 *     again and must be [sat];
 *   - [unsat] stays [unsat]: two recorded queries both encodings refute, and
 *     two small ones, one of them through read over write;
 *   - a function interpretation whose default depends on its argument, and one
 *     with a closed default, read back to arrays that agree with the function
 *     at the indices asked about.
 *
 * Run from the repository root (the recorded queries are read by path):
 *   dune build test/arrays_as_functions.exe && ./_build/default/test/arrays_as_functions.exe *)

open Core
open Ast
open Ast.LogicOld
module Zi = Z3Smt.Z3interface
module AF = Ast.ArrayAsFun

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

let ii = T_int.SInt
let arr = T_array.SArray (ii, ii)
let arr2 = T_array.SArray (ii, arr)
let var n srt = Term.mk_var (Ident.Tvar n) srt
let int n = T_int.mk_int (Z.of_int n)
let sel a i = T_array.mk_select ii ii a i
let store a i v = T_array.mk_store ii ii a i v
let a = var "a" arr
let b = var "b" arr
let c2 = var "c2" arr2
let i = var "i" ii
let j = var "j" ii
let v = var "v" ii
let fenv () = get_fenv ()

let accepts name phi =
  match AF.translate phi with
  | Ok _ -> check ("fragment accepts " ^ name) true
  | Error r ->
      printf "     refused: %s\n" r;
      check ("fragment accepts " ^ name) false

let refuses name phi =
  match AF.translate phi with
  | Ok tr ->
      printf "     translated: %s\n" (Formula.str_of tr.formula);
      check ("fragment refuses " ^ name) false
  | Error r ->
      printf "     reason: %s\n" r;
      check ("fragment refuses " ^ name) true

let fragment () =
  let k = Ident.Tvar "k" in
  let kv = Term.mk_var k ii in
  accepts "a read of two arrays"
    (Formula.eq (sel a i) (T_int.mk_add (sel b j) (int 1)));
  accepts "a read of a free array under a binder"
    (Formula.forall
       [ (k, ii) ]
       (Formula.geq (sel a kv) (sel b (T_int.mk_add kv i))));
  accepts "a curried array read at both indices"
    (Formula.eq
       (T_array.mk_select ii ii (T_array.mk_select ii arr c2 i) j)
       (int 0));
  accepts "a read of a write (read over write)"
    (Formula.gt (sel (store a j v) i) (int 0));
  accepts "a read of an array-valued ite (pushed into the branches)"
    (Formula.eq (sel (T_bool.ifte (Formula.gt i (int 0)) a b) j) (int 1));
  (* each refused formula also reads the array it misuses, so that it is not
     refused merely for reading nothing: replacing the read and leaving the
     misuse would disconnect the function from the array *)
  let with_read phi = Formula.mk_and (Formula.gt (sel a i) (int 0)) phi in
  refuses "a write that is compared" (with_read (Formula.eq (store a j v) b));
  refuses "an array equality" (with_read (Formula.eq a b));
  refuses "an array bound by a quantifier"
    (Formula.forall
       [ (Ident.Tvar "d", arr) ]
       (Formula.eq (sel (var "d" arr) (int 0)) (sel a i)));
  refuses "an array literal read"
    (Formula.eq (sel (T_array.mk_const_array ii ii (int 0)) i) (sel a i));
  refuses "a lambda read"
    (Formula.eq (sel (T_array.mk_lambda (k, ii) ii kv) i) (sel a i));
  refuses "a partial read of a curried array"
    (with_read (Formula.eq (T_array.mk_select ii arr c2 i) a));
  refuses "an array-valued ite outside a read"
    (with_read (Formula.eq (T_bool.ifte (Formula.gt i (int 0)) a b) a));
  refuses "a formula with no array" (Formula.gt i (int 0))

let parse file =
  SMT.Smtlib2.from_smt2_file ~print:(fun _ -> ()) ~inline:true file

let dir = "benchmarks/SMT/simple/"

(* the model's values substituted into the array formula, asked again: a
   read-back model must satisfy the formula it claims to be a model of *)
let model_satisfies phi model =
  let sub =
    Map.Poly.of_alist_reduce ~f:(fun x _ -> x)
    @@ List.filter_map model ~f:(fun ((x, _), t) ->
        Option.map t ~f:(fun t -> (x, t)))
  in
  match
    Zi.check_sat ~timeout:(Some 10000) ~id:None (fenv ())
      [ Formula.subst sub phi ]
  with
  | `Sat _ -> true
  | _ -> false

let arrays_of model =
  List.filter_map model ~f:(fun ((x, s), t) ->
      match (s, t) with
      | T_array.SArray _, Some t ->
          Some (Ident.name_of_tvar x ^ " = " ^ Term.str_of t)
      | _ -> None)

let arrays_decided = ref 0

let recorded () =
  let budget = Some 2000 in
  List.iter
    [
      "l1043_step";
      "l1043_goal";
      "l1221_step";
      "l1221_goal";
      "l1424_step";
      "l1424_goal";
      "l1609_step";
      "l1609_goal";
    ] ~f:(fun q ->
      let file = dir ^ "two_arrays_cand_" ^ q ^ "_sat.smt2" in
      let phi = parse file in
      let t0 = Time_float.now () in
      let as_arrays = Zi.check_sat ~timeout:budget ~id:None (fenv ()) [ phi ] in
      let t1 = Time_float.now () in
      let res, outcome =
        Zi.check_sat_arrays_as_functions ~timeout:budget ~id:None (fenv ())
          [ phi ]
      in
      let t2 = Time_float.now () in
      printf "     %s: arrays %s in %.2f s, functions %s in %.2f s\n" q
        (match as_arrays with
        | `Sat _ -> "sat"
        | `Unsat -> "unsat"
        | `Timeout -> "timeout"
        | `Unknown r -> "unknown " ^ r)
        (Time_float.Span.to_sec (Time_float.diff t1 t0))
        (match (res, outcome) with
        | `Sat _, `Decided -> "sat"
        | `Unsat, `Decided -> "unsat"
        | _, `Fallback r -> "fell back (" ^ r ^ ")"
        | _, `Outside r -> "outside (" ^ r ^ ")"
        | _ -> "?")
        (Time_float.Span.to_sec (Time_float.diff t2 t1));
      (match as_arrays with `Sat _ | `Unsat -> incr arrays_decided | _ -> ());
      match (res, outcome) with
      | `Sat model, `Decided ->
          check (q ^ ": the function query decides sat") true;
          List.iter (arrays_of model) ~f:(printf "       %s\n");
          check
            (q ^ ": both arrays are read back")
            (List.length (arrays_of model) = 2);
          check
            (q ^ ": the read-back model satisfies the array formula")
            (model_satisfies phi model)
      | _ -> check (q ^ ": the function query decides sat") false)

let stays_unsat () =
  let ask name phi =
    let res, outcome =
      Zi.check_sat_arrays_as_functions ~timeout:(Some 10000) ~id:None (fenv ())
        [ phi ]
    in
    check
      (name ^ " stays unsat, decided as functions")
      (match (res, outcome) with `Unsat, `Decided -> true | _ -> false)
  in
  List.iter [ "l444_goal"; "l350_step" ] ~f:(fun q ->
      ask ("recorded " ^ q)
        (parse (dir ^ "two_arrays_cand_" ^ q ^ "_unsat.smt2")));
  ask "a[i] > 0 /\\ a[i] < 0"
    (Formula.mk_and
       (Formula.gt (sel a i) (int 0))
       (Formula.lt (sel a i) (int 0)));
  ask "store(a, i, 1)[i] = 0" (Formula.eq (sel (store a i (int 1)) i) (int 0));
  (* sat through read over write: the other index keeps a's value *)
  let phi =
    Formula.and_of
      [
        Formula.neq i j;
        Formula.eq (sel (store a i (int 7)) j) (int 3);
        Formula.eq (sel a i) (int 5);
      ]
  in
  let res, outcome =
    Zi.check_sat_arrays_as_functions ~timeout:(Some 10000) ~id:None (fenv ())
      [ phi ]
  in
  match (res, outcome) with
  | `Sat model, `Decided ->
      List.iter (arrays_of model) ~f:(printf "       %s\n");
      check "a read of a write: sat, and the read-back model satisfies it"
        (model_satisfies phi model)
  | _ ->
      check "a read of a write: sat, and the read-back model satisfies it" false

(* [array_of_fun_value] against the function it writes down, at a few
   indices: the entries, and an index covered only by the default *)
let read_back_shapes () =
  let x = Ident.mk_fresh_tvar () in
  let xv = Term.mk_var x ii in
  let at t k = Evaluator.simplify_term (T_array.mk_select ii ii t (int k)) in
  let agrees name fv t ks =
    check name
      (List.for_all ks ~f:(fun k ->
           let want = Evaluator.simplify_term (FunValue.apply fv [ int k ]) in
           let got = at t k in
           let same = Stdlib.(want = got) in
           if not same then
             printf "     at %d: want %s, got %s\n" k (Term.str_of want)
               (Term.str_of got);
           same))
  in
  let fv_dep =
    {
      FunValue.params = [ (x, ii) ];
      entries = [ ([ int 3 ], int 9) ];
      default = T_bool.ifte (Formula.leq (int 1) xv) (int 5) (int 0);
    }
  in
  let t = AF.array_of_fun_value ~index_sorts:[ ii ] ~elem_sort:ii fv_dep in
  printf "     argument-dependent default: %s\n" (Term.str_of t);
  agrees
    "an argument-dependent default reads back as a lambda agreeing with the \
     function"
    fv_dep t [ -2; 0; 1; 3; 4 ];
  let fv_closed =
    {
      FunValue.params = [ (Ident.mk_fresh_tvar (), ii) ];
      entries = [ ([ int 3 ], int 9); ([ int 3 ], int 8); ([ int 0 ], int 1) ];
      default = int 4;
    }
  in
  let t = AF.array_of_fun_value ~index_sorts:[ ii ] ~elem_sort:ii fv_closed in
  printf "     closed default: %s\n" (Term.str_of t);
  check "a closed default reads back as writes over a constant array"
    (T_array.is_store t);
  agrees "the writes agree with the function, first entry winning" fv_closed t
    [ -1; 0; 3; 7 ]

let () =
  fragment ();
  read_back_shapes ();
  stays_unsat ();
  recorded ();
  printf "info the array query decided %d of the 8 recorded queries at 2 s\n"
    !arrays_decided;
  printf "%s\n" (Zi.arrays_as_functions_report ());
  printf "arrays_as_functions: %d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
