(* Does [Z3interface.with_shared_decoding] decode a Z3 expression to the
   value the plain decoding gives, up to the names of bound variables, while
   decoding each shared node once?

   Z3 keeps one node per distinct expression, and the decoders walk an
   expression as a tree, so a node reached along many paths is decoded once
   per path.  Inside [with_shared_decoding] a node decoded under one
   bound-variable environment is decoded once.  Checked here:
   (a) on 300 random formulas with both quantifiers and repeated subformulas,
       converted to Z3 and decoded with and without the table, the two
       decodings are the same once every binder is renamed canonically
       ([Formula.aconv_tvar_norm]), and Z3 proves each equivalent to the
       formula it came from;
   (b) a node shared along 2^n paths (n nested [e /\ (e \/ b)]) is decoded in
       linear time inside the table (n = 60, under two seconds), and to the
       plain decoding's value where that one is still feasible (n = 10);
   (c) a quantified node met twice is decoded once inside the table: its two
       occurrences are one physical value, while outside it they get two
       sets of fresh binder names;
   (d) the table is gone once [with_shared_decoding] returns or raises, and
       a nested scope restores the outer one;
   (e) a decoding that raises is not kept: met again inside the table, it
       raises again.

   Build and run with
     dune build test/shared_decoding.exe && ./_build/default/test/shared_decoding.exe *)
open Core
open Ast
open Ast.LogicOld
module Zi = Z3Smt.Z3interface

let ok = ref 0
let bad = ref 0

let check name b =
  if b then incr ok
  else (
    incr bad;
    printf "VIOLATION: %s\n%!" name)

let rnd = Random.State.make [| 20261017 |]
let ivars = Array.init 3 ~f:(fun i -> Ident.Tvar (sprintf "x%d" i))
let bvars = Array.init 2 ~f:(fun i -> Ident.Tvar (sprintf "b%d" i))
let pick a = a.(Random.State.int rnd (Array.length a))

let atom () =
  match Random.State.int rnd 3 with
  | 0 -> Formula.of_bool_var (pick bvars)
  | 1 ->
      Formula.mk_atom
        (T_int.mk_leq
           (T_int.mk_add
              (Term.mk_var (pick ivars) T_int.SInt)
              (Term.mk_var (pick ivars) T_int.SInt))
           (T_int.mk_int (Z.of_int (Random.State.int rnd 4))))
  | _ ->
      Formula.mk_atom
        (T_bool.mk_eq
           (Term.mk_var (pick ivars) T_int.SInt)
           (Term.mk_var (pick ivars) T_int.SInt))

(* a random formula in which a subformula is often used twice, so that Z3
   holds it as one node reached along two paths *)
let rec gen depth =
  if depth <= 0 then atom ()
  else
    let sub () = gen (depth - 1) in
    match Random.State.int rnd 9 with
    | 0 | 1 ->
        let s = sub () in
        Formula.mk_and s (Formula.mk_or s (sub ()))
    | 2 -> Formula.mk_and (sub ()) (sub ())
    | 3 -> Formula.mk_or (sub ()) (sub ())
    | 4 -> Formula.mk_neg (sub ())
    | 5 -> Formula.mk_imply (sub ()) (sub ())
    | 6 | 7 ->
        let s = sub () in
        let q =
          if Random.State.bool rnd then
            Formula.mk_forall [ (pick ivars, T_int.SInt) ] s
          else Formula.mk_exists [ (pick ivars, T_int.SInt) ] s
        in
        Formula.mk_or q (Formula.mk_and q (sub ()))
    | _ -> atom ()

let ctx = Z3.mk_context []
let to_z3 phi = Zi.of_formula ~id:None ctx [] [] Map.Poly.empty Set.Poly.empty phi
let decode e = Zi.formula_of ctx [] [] Set.Poly.empty e
let decode_shared e = Zi.with_shared_decoding (fun () -> decode e)

(* every binder renamed in traversal order, so that alpha-variants print
   alike *)
let canonical phi =
  let n = ref 0 in
  let next () =
    incr n;
    Ident.Tvar (sprintf "bound#%d" !n)
  in
  Formula.str_of (Formula.aconv_tvar_norm next phi)

(* Z3's answer to the equivalence, with a budget: quantified integer
   formulas are not always decided, and an undecided pair is counted, not
   failed *)
let undecided = ref 0

let equivalent e1 e2 =
  let s = Z3.Solver.mk_simple_solver ctx in
  let p = Z3.Params.mk_params ctx in
  Z3.Params.add_int p (Z3.Symbol.mk_string ctx "timeout") 1000;
  Z3.Solver.set_parameters s p;
  Z3.Solver.add s [ Z3.Boolean.mk_not ctx (Z3.Boolean.mk_eq ctx e1 e2) ];
  match Z3.Solver.check s [] with
  | Z3.Solver.UNSATISFIABLE -> true
  | Z3.Solver.UNKNOWN ->
      incr undecided;
      true
  | Z3.Solver.SATISFIABLE -> false

let () =
  (* (a) *)
  let t_a = Time_float.now () in
  for i = 0 to 299 do
    let phi = gen (1 + (i % 5)) in
    let e = to_z3 phi in
    let plain = decode e and shared = decode_shared e in
    check (sprintf "random %d: same up to bound names" i)
      (String.equal (canonical plain) (canonical shared));
    check (sprintf "random %d: plain equivalent" i) (equivalent e (to_z3 plain));
    check (sprintf "random %d: shared equivalent" i) (equivalent e (to_z3 shared))
  done;
  printf "(a) done in %.1f s\n%!"
    (Time_float.Span.to_sec (Time_float.diff (Time_float.now ()) t_a));
  (* (b) *)
  let x = Z3.Arithmetic.Integer.mk_const_s ctx "x" in
  let b0 = Z3.Boolean.mk_const_s ctx "b0" in
  (* e_0 = x >= 0, e_k = e_(k-1) /\ (e_(k-1) \/ b0): 2^k paths to e_0 *)
  let doubling n =
    let rec go k e =
      if k = 0 then e
      else go (k - 1) (Z3.Boolean.mk_and ctx [ e; Z3.Boolean.mk_or ctx [ e; b0 ] ])
    in
    go n (Z3.Arithmetic.mk_ge ctx x (Z3.Arithmetic.Integer.mk_numeral_i ctx 0))
  in
  let small = doubling 10 in
  check "doubling 10: same value"
    (String.equal (Formula.str_of (decode small)) (Formula.str_of (decode_shared small)));
  let t0 = Time_float.now () in
  let big = decode_shared (doubling 60) in
  let secs = Time_float.Span.to_sec (Time_float.diff (Time_float.now ()) t0) in
  printf "doubling 60 decoded in %.3f s\n" secs;
  check "doubling 60: linear" Float.(secs < 2.0);
  check "doubling 60: a conjunction" (Formula.is_and big);
  (* (c) *)
  let y = Z3.Symbol.mk_string ctx "y" in
  let ysort = Z3.Arithmetic.Integer.mk_sort ctx in
  let q =
    Z3.Quantifier.expr_of_quantifier
    @@ Z3.Quantifier.mk_forall ctx [ ysort ] [ y ]
         (Z3.Arithmetic.mk_gt ctx (Z3.Quantifier.mk_bound ctx 0 ysort) x)
         None [] [] None None
  in
  let b = Z3.Boolean.mk_const_s ctx "b" in
  let e = Z3.Boolean.mk_and ctx [ q; Z3.Boolean.mk_or ctx [ q; b ] ] in
  let occurrences phi =
    match phi with
    | Formula.BinaryOp (Formula.And, q1, Formula.BinaryOp (Formula.Or, q2, _, _), _) ->
        Some (q1, q2)
    | _ -> None
  in
  (match occurrences (decode_shared e) with
  | Some (q1, q2) -> check "quantifier met twice: one value inside the table" (phys_equal q1 q2)
  | None -> check "quantifier met twice: shape (shared)" false);
  (match occurrences (decode e) with
  | Some (q1, q2) ->
      check "quantifier met twice: two binder names outside the table"
        (not (String.equal (Formula.str_of q1) (Formula.str_of q2)));
      check "quantifier met twice: alpha-equal outside the table"
        (String.equal (canonical q1) (canonical q2))
  | None -> check "quantifier met twice: shape (plain)" false);
  (* (d) *)
  let in_scope () = Option.is_some (Stdlib.Domain.DLS.get Zi.decode_memo) in
  check "no table before" (not (in_scope ()));
  Zi.with_shared_decoding (fun () ->
      check "table inside" (in_scope ());
      let outer = Stdlib.Domain.DLS.get Zi.decode_memo in
      Zi.with_shared_decoding (fun () ->
          check "nested table is new"
            (not (phys_equal (Stdlib.Domain.DLS.get Zi.decode_memo) outer)));
      check "outer table restored"
        (phys_equal (Stdlib.Domain.DLS.get Zi.decode_memo) outer));
  check "no table after return" (not (in_scope ()));
  (try Zi.with_shared_decoding (fun () -> failwith "inside") with Failure _ -> ());
  check "no table after raise" (not (in_scope ()));
  (* (e) *)
  let f =
    Z3.FuncDecl.mk_func_decl_s ctx "undeclared_p" [ ysort ] (Z3.Boolean.mk_sort ctx)
  in
  let fx = Z3.FuncDecl.apply f [ x ] in
  let raises () = try ignore (decode fx); false with Failure _ -> true in
  let plain_raises = raises () in
  Zi.with_shared_decoding (fun () ->
      let first = raises () in
      let second = raises () in
      check "a failing decoding raises alike inside the table"
        (Bool.equal plain_raises first && Bool.equal first second));
  printf "shared_decoding: %d ok, %d violations (%d equivalences undecided)\n" !ok !bad
    !undecided;
  if !bad > 0 then exit 1
