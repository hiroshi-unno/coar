(* Does a binder given a fresh name keep clear of the names already in scope?

   A prefixed fresh name is the prefix followed by a process-global counter.  It
   is fresh against the names this process has drawn, NOT against the names an
   input spells, so an input variable spelled like the next draw was captured
   by the binder that received it.  Two places draw such names for binders:
   [Formula.aconv_tvar], which renames every binder of a formula and renames
   each body with the non-capture-avoiding [Formula.rename], and the Z3 decoder,
   which turns a de Bruijn binder into its symbol followed by the counter.

   Each case reads the counter, so the name the next draw would produce is known,
   and builds an input that spells exactly that name:
   - a free variable under a renamed binder, and an enclosing binder's own name
     under a renamed inner binder ([aconv_tvar]);
   - a free constant in the body of a decoded lambda and of a decoded
     quantifier (the Z3 decoder).
   The property is that the free name stays free (or the enclosing binder keeps
   its own occurrences) and the binder receives some other name.  The converse
   is checked too: with no collision the binder gets exactly the first draw, so
   the guard changes no name on an input that does not need it.

   No benchmark can state this -- the collision depends on the counter's value
   at the moment of the draw -- so the inputs are built against the counter.

   Build and run with
     dune build test/fresh_binder_capture.exe && ./_build/default/test/fresh_binder_capture.exe *)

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

let next_name prefix = prefix ^ string_of_int (Atomic.get Ident.tvar_count)
let ivar name = Term.mk_var (Ident.Tvar name) T_int.SInt
let has_free phi name = Set.mem (Formula.fvs_of phi) (Ident.Tvar name)

let bound_names = function
  | Formula.Bind (_, senv, body, _) -> (List.map senv ~f:fst, body)
  | _ -> ([], Formula.mk_true ())

(* forall y. y > x<c>, with x<c> the next draw under the prefix x *)
let () =
  let clash = next_name "x" in
  let phi =
    Formula.mk_forall
      [ (Ident.Tvar "y", T_int.SInt) ]
      (Formula.mk_atom @@ T_int.mk_gt (ivar "y") (ivar clash))
  in
  let phi' = Formula.aconv_tvar ~prefix:(Some "x") phi in
  let bs, _ = bound_names phi' in
  check "aconv_tvar: the free variable stays free" (has_free phi' clash);
  check "aconv_tvar: the binder is not given the free variable's name"
    (not (List.mem bs (Ident.Tvar clash) ~equal:Ident.tvar_equal))

(* forall x<c>. forall y. y > x<c>: the inner binder is renamed first, and its
   first draw is the enclosing binder's own name *)
let () =
  let clash = next_name "x" in
  let phi =
    Formula.mk_forall
      [ (Ident.Tvar clash, T_int.SInt) ]
      (Formula.mk_forall
         [ (Ident.Tvar "y", T_int.SInt) ]
         (Formula.mk_atom @@ T_int.mk_gt (ivar "y") (ivar clash)))
  in
  let phi' = Formula.aconv_tvar ~prefix:(Some "x") phi in
  match phi' with
  | Formula.Bind (_, [ (outer, _) ], Formula.Bind (_, [ (inner, _) ], atom, _), _)
    ->
      check "aconv_tvar: inner and enclosing binders stay distinct"
        (not (Ident.tvar_equal outer inner));
      check "aconv_tvar: the atom still mentions both binders"
        (Set.equal (Formula.fvs_of atom) (Set.Poly.of_list [ outer; inner ]))
  | _ -> check "aconv_tvar: shape of the renamed nest" false

(* no collision: the binder receives exactly the first draw *)
let () =
  let expected = next_name "x" in
  let phi =
    Formula.mk_forall
      [ (Ident.Tvar "y", T_int.SInt) ]
      (Formula.mk_atom @@ T_int.mk_gt (ivar "y") (ivar "z"))
  in
  let bs, _ = bound_names (Formula.aconv_tvar ~prefix:(Some "x") phi) in
  check "aconv_tvar: without a collision the name is the first draw"
    (match bs with [ b ] -> String.(Ident.name_of_tvar b = expected) | _ -> false)

let ctx = Z3.mk_context []
let isort = Z3.Arithmetic.Integer.mk_sort ctx
let const name = Z3.Arithmetic.Integer.mk_const_s ctx name
let dtenv = Set.Poly.empty

let lambda sym body =
  Z3.Quantifier.expr_of_quantifier
  @@ Z3.Quantifier.mk_lambda ctx [ (Z3.Symbol.mk_string ctx sym, isort) ] body

let lambda_binder t =
  match t with
  | Term.FunApp (T_array.ALambda ((x, _), _), _, _) -> Some x
  | _ -> None

(* lambda x. x + x<c> decodes with the binder named x<counter> *)
let () =
  let clash = next_name "x" in
  let e =
    lambda "x"
      (Z3.Arithmetic.mk_add ctx [ Z3.Quantifier.mk_bound ctx 0 isort; const clash ])
  in
  let t = Z3Smt.Z3interface.term_of ctx [] [] dtenv e in
  check "Z3 lambda: the free constant stays free"
    (Set.mem (Term.fvs_of t) (Ident.Tvar clash));
  check "Z3 lambda: the binder is not given the constant's name"
    (match lambda_binder t with
    | Some x -> not (Ident.tvar_equal x (Ident.Tvar clash))
    | None -> false)

let () =
  let expected = next_name "x" in
  let e =
    lambda "x"
      (Z3.Arithmetic.mk_add ctx [ Z3.Quantifier.mk_bound ctx 0 isort; const "z" ])
  in
  let t = Z3Smt.Z3interface.term_of ctx [] [] dtenv e in
  check "Z3 lambda: without a collision the name is the first draw"
    (match lambda_binder t with
    | Some x -> String.(Ident.name_of_tvar x = expected)
    | None -> false)

(* forall y. y > y_<c> decodes with the binder named y_<counter> *)
let forall sym body =
  Z3.Quantifier.expr_of_quantifier
  @@ Z3.Quantifier.mk_forall ctx [ isort ] [ Z3.Symbol.mk_string ctx sym ] body
       None [] [] None None

let () =
  let clash = next_name "y_" in
  let e =
    forall "y"
      (Z3.Arithmetic.mk_gt ctx (Z3.Quantifier.mk_bound ctx 0 isort) (const clash))
  in
  let phi = Z3Smt.Z3interface.formula_of ctx [] [] dtenv e in
  let bs, _ = bound_names phi in
  check "Z3 quantifier: the free constant stays free" (has_free phi clash);
  check "Z3 quantifier: the binder is not given the constant's name"
    (not (List.mem bs (Ident.Tvar clash) ~equal:Ident.tvar_equal))

let () =
  let expected = next_name "y_" in
  let e =
    forall "y"
      (Z3.Arithmetic.mk_gt ctx (Z3.Quantifier.mk_bound ctx 0 isort) (const "z"))
  in
  let bs, _ = bound_names (Z3Smt.Z3interface.formula_of ctx [] [] dtenv e) in
  check "Z3 quantifier: without a collision the name is the first draw"
    (match bs with [ b ] -> String.(Ident.name_of_tvar b = expected) | _ -> false)

(* The reader can reach the machine-integer boundary with one source symbol,
   rather than by drawing billions of names. Restore the shared counter even
   when a control fails, since the earlier binder checks use the same allocator. *)
let () =
  let saved = Atomic.get Ident.tvar_count in
  let refuses f =
    try
      f ();
      false
    with Failure _ -> true
  in
  Fun.protect ~finally:(fun () -> Atomic.set Ident.tvar_count saved) (fun () ->
      let at n = Ident.Tvar ("#tvar" ^ Int.to_string n) in
      Atomic.set Ident.tvar_count 7;
      check "reservation: max counter name refuses before mutation"
        (refuses (fun () -> Ident.avoid_tvar (at Int.max_value)));
      check "reservation: refused max name leaves counter intact"
        (Atomic.get Ident.tvar_count = 7);
      Ident.avoid_tvar (at (Int.max_value - 1));
      check "reservation: penultimate name reaches exhaustion without wrapping"
        (Atomic.get Ident.tvar_count = Int.max_value);
      check "fresh draw: exhausted counter refuses"
        (refuses (fun () -> ignore (Ident.mk_fresh_tvar ())));
      check "prefixed draw: exhausted counter refuses"
        (refuses (fun () ->
             ignore (Ident.mk_fresh_tvar ~prefix:(Some "scope") ())));
      check "replay scope: exhausted counter refuses"
        (refuses (fun () -> ignore (Ident.fresh_replay_scope ())));
      check "fresh draws: exhausted counter remains stable"
        (Atomic.get Ident.tvar_count = Int.max_value);
      Atomic.set Ident.tvar_count (Int.max_value - 1);
      check "fresh draw: last supported id keeps its spelling"
        (Ident.tvar_equal (Ident.mk_fresh_tvar ()) (at (Int.max_value - 1)));
      check "fresh draw: last supported id does not wrap"
        (Atomic.get Ident.tvar_count = Int.max_value);
      Atomic.set Ident.tvar_count 7;
      Ident.avoid_tvar (at 10);
      check "reservation: ordinary names retain the next-id behavior"
        (Ident.tvar_equal (Ident.mk_fresh_tvar ()) (at 11)))

let () =
  printf "%d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
