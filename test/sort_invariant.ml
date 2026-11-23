(* Does the sort invariant report an ill-sorted constructor application?

   Nothing in the term representation prevents one: a variable carries whatever
   sort it was built with, a substitution is keyed by name and does not compare
   sorts, and an equation between two terms does not either.  So a term that puts
   a list where an element belongs is an ordinary value until a solver sees it,
   and the run then ends with "Sort mismatch at argument #1 for function
   (declare-fun cons ...)" raised by the conversion, far from the producer.  A
   resolution phase did exactly that on a shipped benchmark: a substitution built
   from a solver's model replaced a variable of the element sort by `nil`.

   The checker is what located it, and this test is what says it still works.
   The corpus cannot state this -- the defect was in what a solving run builds
   from a solver model, not in a term any input contains -- so the terms here are
   built by hand: one well-sorted, one with the argument sorts swapped, one where
   the bad application is nested inside a well-sorted one, and the same three
   through an atom and a formula.

   Build and run with
     dune build test/sort_invariant.exe && ./_build/default/test/sort_invariant.exe *)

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

(* a list datatype over one element sort, built the way a front end builds one *)
let elem = T_dt.SUS ("X", [])

let list_dt =
  let dt =
    Datatype.make "List" [ Datatype.mk_dt "List" [] ] Datatype.FDt
  in
  let nil = Datatype.mk_cons "nil" in
  let cons =
    Datatype.mk_cons "cons"
      ~sels:
        [ Datatype.mk_sel "hd" elem;
          Datatype.mk_insel "tl" "List" [] ]
  in
  Datatype.add_cons (Datatype.add_cons dt nil) cons

let nil = T_dt.mk_cons list_dt "nil" []
let cons hd tl = T_dt.mk_cons list_dt "cons" [ hd; tl ]
let x_elem = Term.mk_var (Ident.Tvar "x") elem

let () =
  (* well sorted: cons (x : X) nil *)
  check "well-sorted cons is not reported"
    (Option.is_none @@ ill_sorted_cons_in_term (cons x_elem nil));
  (* ill sorted: cons (nil : X List) nil -- a list where an element belongs,
     which is exactly the shape the resolution phase produced *)
  (match ill_sorted_cons_in_term (cons nil nil) with
  | Some msg ->
      check "ill-sorted cons is reported" true;
      printf "     %s\n" msg
  | None -> check "ill-sorted cons is reported" false);
  (* nested: the outer application is fine and the inner one is not *)
  check "a bad application nested in a good one is found"
    (Option.is_some @@ ill_sorted_cons_in_term (cons x_elem (cons nil nil)));
  (* through an atom *)
  let eq_atom t = Formula.let_atom (Formula.eq t nil) |> fst in
  check "well-sorted atom is not reported"
    (Option.is_none @@ ill_sorted_cons_in_atom (eq_atom (cons x_elem nil)));
  check "ill-sorted atom is reported"
    (Option.is_some @@ ill_sorted_cons_in_atom (eq_atom (cons nil nil)));
  (* through a formula, including under a binder, since an example's guard can
     carry one *)
  let bound phi = Formula.mk_forall [ (Ident.Tvar "y", elem) ] phi in
  check "well-sorted formula under a binder is not reported"
    (Option.is_none
    @@ ill_sorted_cons_in_formula (bound (Formula.eq (cons x_elem nil) nil)));
  check "ill-sorted formula under a binder is reported"
    (Option.is_some
    @@ ill_sorted_cons_in_formula (bound (Formula.eq (cons nil nil) nil)));
  printf "\n%d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
