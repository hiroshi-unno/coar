(* Does creating the Z3 terms of every operand from the first to the last
   ([Z3interface.set_left_to_right_creation]) change the creation order and
   nothing else?

   Z3 hash-conses its terms, so a term built twice in one context is one term,
   and its creation number is the only thing the two conversion orders can
   change.  For random formulas over integer and real arithmetic (division,
   remainder, divisibility, [abs], [ite]), every Boolean connective and both
   quantifiers, and for one formula per conversion arm the switch touches:

   - [same term]: in one context, the term built with the switch on is
     [Z3.Expr.equal] to the one built with it off (hash-consing), and the two
     built in two fresh contexts print alike;
   - [order]: in a fresh context with the switch on, the free constants are
     created in the order they first occur reading the formula left to right
     (their ids increase), and with it off that fails on some formula, so the
     switch does change the order;
   - [answers]: a satisfiability question asked in a fresh context gets no
     opposite answers (sat against unsat) off and on;
   - [decoding]: the term decodes to the same formula off and on (structurally,
     or up to the names of binders, or else by Z3 equivalence).

   Build and run with
     dune build test/z3_creation_order.exe && ./_build/default/test/z3_creation_order.exe *)

open Core
open Ast
open Ast.LogicOld
module ZI = Z3Smt.Z3interface

let ok = ref 0
let violations = ref 0

let report name pass detail =
  if pass then incr ok else incr violations;
  printf "%s %s%s\n%!"
    (if pass then "ok   " else "FAIL ")
    name
    (if String.is_empty detail then "" else ": " ^ detail)

let v x s = Term.mk_var (Ident.Tvar x) s
let i n = T_int.from_int n
let ix = v "x" T_int.SInt
let iy = v "y" T_int.SInt
let iz = v "z" T_int.SInt
let rr = v "r" T_real.SReal
let bb = v "b" T_bool.SBool

let with_switch b f =
  ZI.with_left_to_right_creation b f

let enc ctx phi =
  ZI.of_formula ~id:None ctx [] [] Map.Poly.empty Set.Poly.empty phi

let fresh_ctx () = Z3.mk_context [ ("model", "true") ]

(* ------------------------------------------------------------ generator *)

let rng = Random.State.make [| 20261021 |]
let pick l = List.nth_exn l (Random.State.int rng (List.length l))

let rec gen_int d bound =
  if d <= 0 || Random.State.int rng 4 = 0 then
    pick
      ([ ix; iy; iz; i (Random.State.int rng 7 - 3) ]
      @ List.map bound ~f:(fun q -> v q T_int.SInt))
  else
    let a () = gen_int (d - 1) bound in
    match Random.State.int rng 8 with
    | 0 -> T_int.mk_add (a ()) (a ())
    | 1 -> T_int.mk_sub (a ()) (a ())
    | 2 -> T_int.mk_mul (i (Random.State.int rng 5 - 2)) (a ())
    | 3 -> T_int.mk_div Value.Euclidean (a ()) (i (1 + Random.State.int rng 3))
    | 4 -> T_int.mk_rem Value.Truncated (a ()) (i (1 + Random.State.int rng 3))
    | 5 -> T_int.mk_abs (a ())
    | 6 -> T_int.mk_neg (a ())
    | _ ->
        T_bool.mk_if_then_else
          (T_bool.of_formula (gen_formula (d - 1) bound))
          (a ()) (a ())

and gen_real d bound =
  if d <= 0 || Random.State.int rng 3 = 0 then
    pick [ rr; T_real.mk_real (Q.of_ints (Random.State.int rng 5) 2) ]
  else
    let a () = gen_real (d - 1) bound in
    match Random.State.int rng 3 with
    | 0 -> T_real.mk_radd (a ()) (a ())
    | 1 -> T_real.mk_rdiv (a ()) (T_irb.mk_int_to_real (gen_int (d - 1) bound))
    | _ -> T_irb.mk_int_to_real (gen_int (d - 1) bound)

and gen_formula d bound =
  if d <= 0 || Random.State.int rng 5 = 0 then
    match Random.State.int rng 6 with
    | 0 -> Formula.mk_atom (T_int.mk_leq (gen_int 1 bound) (gen_int 1 bound))
    | 1 -> Formula.mk_atom (T_int.mk_lt (gen_int 1 bound) (gen_int 1 bound))
    | 2 -> Formula.eq (gen_int 1 bound) (gen_int 1 bound)
    | 3 ->
        Formula.mk_atom
          (T_int.mk_pdiv (i (2 + Random.State.int rng 2)) (gen_int 1 bound))
    | 4 -> Formula.of_bool_term bb
    | _ -> Formula.mk_atom (T_real.mk_rleq (gen_real 1 bound) (gen_real 1 bound))
  else
    let a () = gen_formula (d - 1) bound in
    match Random.State.int rng 9 with
    | 0 | 1 -> Formula.mk_and (a ()) (a ())
    | 2 | 3 -> Formula.mk_or (a ()) (a ())
    | 4 -> Formula.mk_iff (a ()) (a ())
    | 5 -> Formula.mk_xor (a ()) (a ())
    | 6 -> Formula.mk_imply (a ()) (a ())
    | 7 -> Formula.mk_neg (a ())
    | _ ->
        let q = sprintf "q%d" (List.length bound) in
        let body = gen_formula (d - 1) (q :: bound) in
        (if Random.State.bool rng then Formula.mk_forall else Formula.mk_exists)
          [ (Ident.Tvar q, T_int.SInt) ]
          body

(* one formula per arm whose order the switch decides *)
let arm_cases =
  [
    ( "and/or",
      Formula.mk_or (Formula.eq ix (i 1)) (Formula.mk_and (Formula.eq iy (i 2)) (Formula.eq iz (i 3))) );
    ("iff", Formula.mk_iff (Formula.eq ix (i 1)) (Formula.eq iy (i 2)));
    ("xor", Formula.mk_xor (Formula.eq ix (i 1)) (Formula.eq iy (i 2)));
    ("imply", Formula.mk_imply (Formula.eq ix (i 1)) (Formula.eq iy (i 2)));
    ( "divisibility",
      Formula.mk_and
        (Formula.mk_atom (T_int.mk_pdiv (i 3) ix))
        (Formula.mk_neg (Formula.mk_atom (T_int.mk_pdiv (i 5) iy))) );
    ( "real division of integers",
      Formula.mk_atom
        (T_real.mk_rleq (T_real.mk_rdiv (T_irb.mk_int_to_real ix) (T_irb.mk_int_to_real iy)) rr) );
    ( "real infinity",
      Formula.eq rr (T_real.mk_real Q.inf) );
  ]

(* --------------------------------------------------------------- checks *)

(* the free constants of [e] in the order they first occur reading [e] left to
   right, with their creation ids *)
let constants_in_reading_order e =
  let seen = Hash_set.Poly.create () in
  let out = ref [] in
  let rec go e =
    if Z3.AST.is_quantifier (Z3.Expr.ast_of_expr e) then
      go (Z3.Quantifier.get_body (Z3.Quantifier.quantifier_of_expr e))
    else if Stdlib.(Z3.AST.get_ast_kind (Z3.Expr.ast_of_expr e) = Z3enums.APP_AST) then
      if
        Z3.Expr.is_const e
        && Stdlib.(
             Z3.FuncDecl.get_decl_kind (Z3.Expr.get_func_decl e)
             = Z3enums.OP_UNINTERPRETED)
      then (
        let s = Z3.Expr.to_string e in
        if not (Hash_set.mem seen s) then (
          Hash_set.add seen s;
          out := Z3.AST.get_id (Z3.Expr.ast_of_expr e) :: !out))
      else List.iter (Z3.Expr.get_args e) ~f:go
  in
  go e;
  List.rev !out

let increasing ids =
  let rec loop = function
    | a :: (b :: _ as rest) -> a < b && loop rest
    | _ -> true
  in
  loop ids

let policy_phi = Formula.mk_iff (Formula.eq ix (i 1)) (Formula.eq iy (i 2))

let policy_order_is_left_to_right () =
  let ctx = fresh_ctx () in
  increasing (constants_in_reading_order (enc ctx policy_phi))

let check_scoped_policy () =
  ZI.set_left_to_right_creation false;
  report "policy fallback is off" (not (policy_order_is_left_to_right ())) "";
  let outer_on, child_on, inner_off, restored_on =
    ZI.with_left_to_right_creation true (fun () ->
        let outer_on = policy_order_is_left_to_right () in
        let child = Domain.spawn policy_order_is_left_to_right in
        let child_on = Domain.join child in
        let inner_off =
          ZI.with_left_to_right_creation false (fun () ->
              not (policy_order_is_left_to_right ()))
        in
        (outer_on, child_on, inner_off, policy_order_is_left_to_right ()))
  in
  report "policy owns on" outer_on "";
  report "policy is inherited by a child domain" child_on "";
  report "nested policy owns off" inner_off "";
  report "nested policy restores outer on" restored_on "";
  let raised =
    try
      ZI.with_left_to_right_creation true (fun () -> raise Exit)
    with Exit -> ()
  in
  report "policy restores off after an exception"
    (Stdlib.(raised = ()) && not (policy_order_is_left_to_right ())) ""

let answer ctx e =
  let s = Z3.Solver.mk_solver ctx None in
  let p = Z3.Params.mk_params ctx in
  Z3.Params.add_int p (Z3.Symbol.mk_string ctx "timeout") 2000;
  Z3.Solver.set_parameters s p;
  Z3.Solver.add s [ e ];
  match Z3.Solver.check s [] with
  | Z3.Solver.SATISFIABLE -> `Sat
  | Z3.Solver.UNSATISFIABLE -> `Unsat
  | Z3.Solver.UNKNOWN -> `Unknown

(* the formula printed with its binders renamed by a counter in traversal
   order, so that two decodings differing only in the fresh names the decoder
   gave their binders print alike *)
let alpha_key phi =
  let cnt = ref 0 in
  Formula.str_of
    (Formula.aconv_tvar_norm
       (fun () ->
         Int.incr cnt;
         Ident.Tvar (sprintf "#ck%d" !cnt))
       phi)

let off_not_increasing = ref 0
let decided = ref 0

let check name phi =
  (* same term *)
  let ctx = fresh_ctx () in
  let e_off = with_switch false (fun () -> enc ctx phi) in
  let e_on = with_switch true (fun () -> enc ctx phi) in
  let ctx_off = fresh_ctx () and ctx_on = fresh_ctx () in
  let f_off = with_switch false (fun () -> enc ctx_off phi) in
  let f_on = with_switch true (fun () -> enc ctx_on phi) in
  let same =
    Z3.Expr.equal e_off e_on
    && String.equal (Z3.Expr.to_string f_off) (Z3.Expr.to_string f_on)
  in
  (* order *)
  let ids_on = constants_in_reading_order f_on in
  let ids_off = constants_in_reading_order f_off in
  if not (increasing ids_off) then incr off_not_increasing;
  (* answers *)
  let a_off = answer ctx_off f_off and a_on = answer ctx_on f_on in
  let opposite =
    match (a_off, a_on) with
    | `Sat, `Unsat | `Unsat, `Sat -> true
    | _ -> false
  in
  (match (a_off, a_on) with `Unknown, _ | _, `Unknown -> () | _ -> incr decided);
  (* decoding *)
  let d_off = ZI.formula_of ctx_off [] [] Set.Poly.empty f_off in
  let d_on = ZI.formula_of ctx_on [] [] Set.Poly.empty f_on in
  let dec_same =
    Stdlib.(d_off = d_on)
    || String.equal (alpha_key d_off) (alpha_key d_on)
    ||
      (let c = fresh_ctx () in
       Stdlib.(
        answer c (Z3.Boolean.mk_not c (Z3.Boolean.mk_iff c (enc c d_off) (enc c d_on)))
        = `Unsat))
  in
  let pass = same && increasing ids_on && (not opposite) && dec_same in
  if not pass then
    report name false
      (sprintf "same=%b on-order=%b opposite=%b decoding=%b: %s" same
         (increasing ids_on) opposite dec_same (Formula.str_of phi))
  else incr ok

let () =
  check_scoped_policy ();
  List.iter arm_cases ~f:(fun (name, phi) -> check ("arm " ^ name) phi);
  report "arms" (!violations = 0) (sprintf "%d arms" (List.length arm_cases));
  let n = 300 in
  for k = 1 to n do
    check (sprintf "random %d" k) (gen_formula (2 + (k mod 4)) [])
  done;
  report "random formulas: same term, left-to-right order, answers, decoding"
    (!violations = 0)
    (sprintf "%d formulas, %d decided both ways" n !decided);
  report "the switch changes the creation order (off is not left to right somewhere)"
    (!off_not_increasing > 0)
    (sprintf "%d of %d formulas" !off_not_increasing (n + List.length arm_cases));
  printf "%d ok, %d violations\n" !ok !violations;
  exit (if !violations = 0 then 0 else 1)
