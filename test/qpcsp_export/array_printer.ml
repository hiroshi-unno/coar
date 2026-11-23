(* Emit native SMT counterexample checks of array terms printed by SyGuS.Printer.
   Pipe stdout into z3 -in; expected answers: unsat, sat, unsat. *)
open Core
open Ast
open Ast.LogicOld

let () =
  (* This printer also exports non-SyGuS PCSP solutions: never erase their
     integer rounding mode by spelling every operation div/mod. *)
  List.iter [ Value.Truncated; Value.Flooring; Value.Ceiling ] ~f:(fun mode ->
      List.iter [ T_int.Div mode; T_int.Rem mode ] ~f:(fun op ->
          let rejected =
            try
              ignore (SyGuS.Printer.str_of_term
                (Term.mk_fsym_app op [ T_int.from_int (-7); T_int.from_int 2 ]));
              false
            with Failure _ -> true
          in
          assert rejected));
  let si = T_int.SInt and sb = T_bool.SBool in
  let sa = T_array.SArray (si, sb) in
  let a = Term.mk_var (Ident.Tvar "a") sa in
  let i = Term.mk_var (Ident.Tvar "i") si in
  let j = Term.mk_var (Ident.Tvar "j") si in
  let yes = T_bool.of_formula (Formula.mk_true ()) in
  let no = T_bool.of_formula (Formula.mk_false ()) in
  let updated = T_array.mk_store si sb a i yes in
  let constant = T_array.mk_const_array si sb no in
  let nested = T_array.mk_const_array si sa constant in
  let obligations =
    [ Formula.eq
        (T_int.mk_div Value.Euclidean (T_int.from_int (-7)) (T_int.from_int 2))
        (T_int.from_int (-4));
      Formula.eq
        (T_int.mk_rem Value.Euclidean (T_int.from_int (-7)) (T_int.from_int 2))
        (T_int.from_int 1);
      Formula.eq (T_array.mk_select si sb updated i) yes;
      Formula.mk_imply (Formula.mk_neg (Formula.eq i j))
        (Formula.eq (T_array.mk_select si sb updated j)
           (T_array.mk_select si sb a j));
      Formula.eq (T_array.mk_select si sb constant i) no;
      Formula.eq
        (T_array.mk_select si sb (T_array.mk_select si sa nested i) j) no ]
  in
  let ai = Ident.Tvar "array#arg" and ii = Ident.Tvar "index#arg" in
  let definition =
    SyGuS.Printer.str_of_solution
      (Map.Poly.empty,
       Set.Poly.singleton
         (Ident.Pvar "probe#array",
          ([ (ai, sa); (ii, si) ],
           Formula.eq
             (T_array.mk_select si sb (Term.mk_var ai sa) (Term.mk_var ii si)) no)))
  in
  printf "(set-logic ALL)\n%s\n" definition;
  printf "(declare-const a %s)\n" (SyGuS.Printer.str_of_sort sa);
  printf "(declare-const i Int)\n(declare-const j Int)\n";
  printf "(push 1)\n(assert (not %s))\n(check-sat)\n(pop 1)\n"
    (SyGuS.Printer.str_of_formula (Formula.and_of obligations));
  (* The printer must not erase a read into a constant truth value. *)
  printf "(assert %s)\n(check-sat)\n"
    (SyGuS.Printer.str_of_formula
       (Formula.eq (T_array.mk_select si sb a i) no));
  printf "(assert (not (= (|probe#array| a i) (not (select a i)))))\n(check-sat)\n"
