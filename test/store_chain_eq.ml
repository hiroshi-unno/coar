(* Does [Ast.StoreChainEq.solve] (the resolution rules' [store_chain_eqs])
   keep its contract?

   - Exactness, on random equations [store (.. store (x, c1, v1) ..) cn vn = A]
     with literal indices (repeats included), literal or variable written
     values and [A] a chain of writes into a constant array, both orientations:
     the rewritten conjunct implies the original (Z3: rewritten /\ not original
     unsat, the fresh variables free), and the original implies the rewritten
     with each fresh variable [y_c] read as [x[c]] (Z3: original /\ not that
     instance unsat).  Every question here is quantifier-free.
   - The shape: no rewrite under a disjunction or a negation, with a variable
     index, when [x] occurs in [A] or in a written value, for a bare [x = A];
     the other conjuncts of a rewritten formula kept; the value at a repeated
     index is the last one written.
   - The question that motivated it, [store x1 2 2 = lambda k. ...] as the
     resolution phase asked it: the rewritten form is answered [sat] within
     2 s; the original form's answer at 2 s is printed, not asserted (it is a fact about Z3).
   - [StoreChainEq.solve_contextual] ([store_chain_eqs = Contextual]): on
     random questions [v = c /\ true = ite (v = d) (chain1 = A) (chain2 = A)]
     (either orientation of the definition, [d] equal to [c] or not), the
     equation of the branch the definition selects is rewritten and the result
     is exact both ways, as above; with the condition left undecided (no
     definition of [v]) the answer is [solve]'s, physically; and the question
     the resolution phase left undecided on chc-lia-lin-arr-0000_goal_variant_sat (as its SMT-LIB
     dump reads), is rewritten and answered [sat] within a 2 s solver budget
     when its remaining lambda equation is asked as an array equation; asked
     extensionally, as the solver interface asks every equality containing a
     lambda, Z3 does not decide it, and only a non-[unsat] answer is
     required.
   Prints one line per check and exits 1 on any failure. *)

open Core
open Ast
open Ast.LogicOld
module Zi = Z3Smt.Z3interface

let failures = ref 0

let check name ok detail =
  printf "%-52s %s  %s\n" name (if ok then "ok" else "FAIL") detail;
  Out_channel.flush stdout;
  if not ok then incr failures

let si = T_int.SInt
let sa = T_array.SArray (si, si)
let lit n = T_int.mk_int (Z.of_int n)
let var name s = Term.mk_var (Ident.Tvar name) s
let x = var "x" sa
let store a i v = T_array.mk_store si si a (lit i) v
let select a i = T_array.mk_select si si a i
let fenv = Map.Poly.empty

let unsat phis =
  match Zi.check_sat ~id:None ~timeout:(Some 5000) fenv phis with
  | `Unsat -> true
  | _ -> false

(* the instance of the rewritten formula at [y_c := x[c]], for each fresh [y]
   and the index of the write it stands for (read off the rewritten equation
   [x = store (.. (A, c, y) ..)]) *)
let instance_at_x rewritten =
  let rec ys acc = function
    | Term.FunApp (T_array.AStore _, [ a; i; Term.Var (y, _, _) ], _) ->
        ys ((y, select x i) :: acc) a
    | _ -> acc
  in
  let sub =
    List.concat_map (Formula.conjuncts_list_of rewritten) ~f:(function
      | Formula.Atom
          (Atom.App (Predicate.Psym T_bool.Eq, [ Term.Var _; rhs ], _), _) ->
          ys [] rhs
      | _ -> [])
  in
  Formula.subst (Map.Poly.of_alist_exn sub) rewritten

let exactness () =
  Random.init 20261011;
  let ok = ref 0 and rewrote = ref 0 and bad = ref [] in
  for trial = 1 to 300 do
    let n = 1 + Random.int 4 in
    let value () =
      if Random.bool () then lit (Random.int 4)
      else var (sprintf "v%d" (Random.int 3)) si
    in
    let chain =
      List.fold (List.init n ~f:Fn.id) ~init:x ~f:(fun acc _ ->
          store acc (Random.int 4) (value ()))
    in
    let a =
      List.fold
        (List.init (Random.int 4) ~f:Fn.id)
        ~init:(T_array.mk_const_array si si (lit (Random.int 3)))
        ~f:(fun acc _ -> store acc (Random.int 5) (lit (Random.int 4)))
    in
    let orig =
      if Random.bool () then Formula.eq chain a else Formula.eq a chain
    in
    match StoreChainEq.solve [ orig ] with
    | [ rewritten ], fresh when not (List.is_empty fresh) ->
        incr rewrote;
        let fwd = unsat [ rewritten; Formula.negate orig ] in
        let bwd = unsat [ orig; Formula.negate (instance_at_x rewritten) ] in
        if fwd && bwd then incr ok
        else
          bad :=
            sprintf "trial %d (%s,%s): %s" trial (Bool.to_string fwd)
              (Bool.to_string bwd) (Formula.str_of orig)
            :: !bad
    | _ -> bad := sprintf "trial %d not rewritten" trial :: !bad
  done;
  check "random equations rewritten and exact (both ways)"
    (!ok = 300 && !rewrote = 300)
    (sprintf "%d/%d exact, %d rewritten%s" !ok 300 !rewrote
       (match !bad with [] -> "" | b :: _ -> "; first: " ^ b))

let unchanged name phi =
  let phis', fresh = StoreChainEq.solve [ phi ] in
  check name
    (List.is_empty fresh && phys_equal (List.hd_exn phis') phi)
    (Formula.str_of phi)

let shape () =
  let a = T_array.mk_const_array si si (lit 0) in
  let eq = Formula.eq (store x 1 (lit 1)) a in
  unchanged "no rewrite under a disjunction"
    (Formula.or_of [ eq; Formula.eq (var "z" si) (lit 0) ]);
  unchanged "no rewrite under a negation" (Formula.negate eq);
  unchanged "no rewrite with a variable index"
    (Formula.eq (T_array.mk_store si si x (var "i" si) (lit 1)) a);
  unchanged "no rewrite when x occurs in A"
    (Formula.eq (store x 1 (lit 1)) (store x 2 (lit 0)));
  unchanged "no rewrite when x occurs in a written value"
    (Formula.eq (store x 1 (select x (lit 0))) a);
  unchanged "no rewrite of a bare x = A" (Formula.eq x a);
  let other = Formula.eq (var "z" si) (lit 3) in
  let phis', fresh =
    StoreChainEq.solve
      [ Formula.and_of [ other; Formula.eq (store (store x 1 (lit 5)) 1 (lit 7)) a ] ]
  in
  let cs = Formula.conjuncts_list_of (List.hd_exn phis') in
  check "other conjuncts kept, one fresh variable per index"
    (List.length fresh = 1 && List.mem cs other ~equal:Stdlib.( = ))
    (Formula.str_of (List.hd_exn phis'));
  check "the last write at a repeated index is the one read"
    (List.mem cs (Formula.eq (select a (lit 1)) (lit 7)) ~equal:Stdlib.( = ))
    ""

let motivating () =
  let text =
    {|(declare-fun x1 () (Array Int Int))
(assert (= (store x1 2 2) (lambda ((k Int)) (ite (<= 2 k) (ite (and (< k 3) (>= k 2)) 2 11) 0))))
|}
  in
  let file = Filename_unix.temp_file "store_chain_eq" ".smt2" in
  Out_channel.write_all file ~data:text;
  let phi = SMT.Smtlib2.from_smt2_file ~print:(fun _ -> ()) ~inline:true file in
  Core_unix.unlink file;
  let phis', fresh = StoreChainEq.solve [ phi ] in
  check "the motivating equation is rewritten" (List.length fresh = 1)
    (Formula.str_of (Formula.and_of phis'));
  let t0 = Time_float.now () in
  let r = Zi.check_sat ~id:None ~timeout:(Some 2000) fenv phis' in
  let dt = Time_float.Span.to_sec (Time_float.diff (Time_float.now ()) t0) in
  check "rewritten form sat within 2 s"
    (match r with `Sat _ -> true | _ -> false)
    (sprintf "%.3f s" dt);
  let r0 = Zi.check_sat ~id:None ~timeout:(Some 2000) fenv [ phi ] in
  printf "%-52s info  %s\n" "original form at 2 s (not asserted)"
    (match r0 with
    | `Sat _ -> "sat"
    | `Unsat -> "unsat"
    | `Unknown s -> "unknown (" ^ s ^ ")"
    | `Timeout -> "timeout")

let contextual () =
  Random.init 20261012;
  let v = var "v" si in
  let ok = ref 0 and rewrote = ref 0 and bad = ref [] in
  for trial = 1 to 200 do
    let c = Random.int 8 and d = Random.int 8 in
    let d = if Random.bool () then c else d in
    let a =
      List.fold
        (List.init (Random.int 3) ~f:Fn.id)
        ~init:(T_array.mk_const_array si si (lit (Random.int 3)))
        ~f:(fun acc _ -> store acc (Random.int 5) (lit (Random.int 4)))
    in
    let chain k = store x k (lit (Random.int 4)) in
    let branch k = T_bool.of_formula (Formula.eq (chain k) a) in
    let cond = T_bool.of_formula (Formula.eq v (lit d)) in
    let def =
      if Random.bool () then Formula.eq v (lit c)
      else Formula.eq (lit 0) (T_int.mk_sub (lit c) v)
    in
    let orig =
      Formula.and_of
        [
          def;
          Formula.eq (T_bool.mk_true ())
            (T_bool.ifte (Formula.of_bool_term cond) (branch d) (branch c));
        ]
    in
    match StoreChainEq.solve_contextual [ orig ] with
    | [ rewritten ], fresh when not (List.is_empty fresh) ->
        incr rewrote;
        let fwd = unsat [ rewritten; Formula.negate orig ] in
        let bwd = unsat [ orig; Formula.negate (instance_at_x rewritten) ] in
        if fwd && bwd then incr ok
        else
          bad :=
            sprintf "trial %d (%s,%s): %s" trial (Bool.to_string fwd)
              (Bool.to_string bwd) (Formula.str_of orig)
            :: !bad
    | _ -> bad := sprintf "trial %d not rewritten: %s" trial (Formula.str_of orig) :: !bad
  done;
  check "decided ite: branch equation rewritten and exact"
    (!ok = 200 && !rewrote = 200)
    (sprintf "%d/%d exact, %d rewritten%s" !ok 200 !rewrote
       (match !bad with [] -> "" | b :: _ -> "; first: " ^ b));
  let undecided =
    Formula.eq (T_bool.mk_true ())
      (T_bool.ifte
         (Formula.eq (var "v" si) (lit 1))
         (T_bool.of_formula
            (Formula.eq (store x 1 (lit 0)) (T_array.mk_const_array si si (lit 0))))
         (T_bool.of_formula
            (Formula.eq (store x 1 (lit 1)) (T_array.mk_const_array si si (lit 0)))))
  in
  let phis', fresh = StoreChainEq.solve_contextual [ undecided ] in
  check "undecided ite: solve's answer, unchanged"
    (List.is_empty fresh && phys_equal (List.hd_exn phis') undecided)
    (Formula.str_of undecided);
  (* built as the resolution phase builds it (no [let]) *)
  let x1 = var "x1" sa and x4 = var "x4" si in
  let t = var "t" si in
  let l =
    T_array.mk_lambda (Ident.Tvar "t", si) si
      (T_bool.ifte (Formula.eq t (lit 0)) (lit 1) t)
  in
  let beq k = T_bool.of_formula (Formula.eq l (store x1 6 (lit k))) in
  let phi =
    Formula.and_of
      [
        Formula.eq (lit 0) (T_int.mk_sub (lit 7) x4);
        Formula.eq (T_bool.mk_true ())
          (T_bool.ifte (Formula.eq x4 (lit 6)) (beq 0) (beq 6));
      ]
  in
  let _, fresh0 = StoreChainEq.solve [ phi ] in
  let phis', fresh = StoreChainEq.solve_contextual [ phi ] in
  check "chc-lia-lin-arr-0000_goal_variant_sat's question: solve alone leaves it"
    (List.is_empty fresh0) "";
  check "chc-lia-lin-arr-0000_goal_variant_sat's question: rewritten in context"
    (List.length fresh = 1)
    (Formula.str_of (Formula.and_of phis'));
  (* The rewritten form leaves [x1 = store (lambda ..) 6 y], an equality
     with a [lambda] in it, which the solver interface asks extensionally
     ([Zi.lambda_array_eq_rewrite], a workaround for a Z3 defect on such
     equalities): [forall k. x1[k] = ...], which Z3 5.1.0 does not decide
     (unknown, incomplete quantifiers, after 30 s).  So what the rewrite is
     for -- a question the array theory decides -- is checked with that
     workaround off, where the answer [sat] is right by construction
     ([x4 = 7], [x1] the stored array, and the lambda reads 6 at 6); with
     it on, the answer is only required not to be [unsat], and is printed. *)
  let ask ~workaround =
    Atomic.set Zi.lambda_array_eq_rewrite workaround;
    let t0 = Time_float.now () in
    let r =
      Exn.protect
        ~f:(fun () -> Zi.check_sat ~id:None ~timeout:(Some 2000) fenv phis')
        ~finally:(fun () -> Atomic.set Zi.lambda_array_eq_rewrite true)
    in
    let dt = Time_float.Span.to_sec (Time_float.diff (Time_float.now ()) t0) in
    let str =
      match r with
      | `Sat _ -> "sat"
      | `Unsat -> "unsat"
      | `Timeout -> "timeout"
      | `Unknown s -> "unknown " ^ s
    in
    (r, sprintf "%s, %.3f s" str dt)
  in
  let r, detail = ask ~workaround:false in
  check
    "chc-lia-lin-arr-0000_goal_variant_sat's question: sat as arrays (2 s budget)"
    (match r with `Sat _ -> true | _ -> false)
    detail;
  let r, detail = ask ~workaround:true in
  check
    "chc-lia-lin-arr-0000_goal_variant_sat's question: never unsat extensionally"
    (match r with `Unsat -> false | _ -> true)
    detail

let () =
  exactness ();
  shape ();
  motivating ();
  contextual ();
  printf "failures %d\n" !failures;
  if !failures > 0 then exit 1
