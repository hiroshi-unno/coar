open Core
open Ast
open Ast.Logic

(* Exercise answer rendering directly: no search or verdict draw is involved.
   Open definitions must be refused, closed ones retained, and unsupported
   printing must return the format's no-answer line without a partial answer.
   Without a signature every entry is printed by the sort of its own body: a
   function entry (an integer or real term, nullary or not) as a term of that
   sort, a predicate with real or datatype parameters with those parameters'
   sorts written as the input declares them. *)
let () =
  let p = Ident.Tvar "P" in
  let q = Ident.Tvar "Q" in
  let x = Ident.Tvar "x" in
  let y = Ident.Tvar "y" in
  let lambda body = ExtTerm.mk_lambda [ (x, IntTerm.SInt) ] body in
  let positive v = ExtTerm.leq_of (IntTerm.mk_int Z.zero) (ExtTerm.mk_var v) in
  let signature =
    Map.Poly.singleton p (Sort.mk_fun [ IntTerm.SInt; BoolTerm.SBool ])
  in
  let checks = ref 0 in
  let check label expected actual =
    incr checks;
    if not (expected actual) then
      failwith (sprintf "%s: unexpected output %S" label actual)
  in
  let no_answer = String.equal (SyGuS.Printer.str_of_unknown ()) in
  let definition s = String.is_prefix s ~prefix:"(define-fun |P|" in
  let print ?signature sol =
    PCSP.Problem.str_of_sygus_solution ?signature (PCSP.Problem.Sat sol)
  in
  List.iter [ None; Some signature ] ~f:(fun signature ->
      check "free variable refused" no_answer
        (print ?signature (Map.Poly.singleton p (lambda (positive y))));
      check "own parameter retained" definition
        (print ?signature (Map.Poly.singleton p (lambda (positive x))));
      (* A dependency is legal once its own definition has been substituted. *)
      check "dependency closed" definition
        (print ?signature
           (Map.Poly.of_alist_exn
              [
                (p, lambda (ExtTerm.mk_var_app q [ ExtTerm.mk_var x ]));
                (q, lambda (positive x));
              ]));
      check "cycle refused" no_answer
        (print ?signature
           (Map.Poly.singleton p
              (lambda (ExtTerm.mk_var_app p [ ExtTerm.mk_var x ])))));
  (* A string parameter is outside this printer's sorts.  This closed Boolean
     definition must not raise; a printable definition beside it checks that
     the rendering is all or nothing. *)
  let unsupported =
    Map.Poly.of_alist_exn
      [
        (p, lambda (positive x));
        (q, ExtTerm.mk_lambda [ (y, StringTerm.SString) ] (ExtTerm.mk_bool true));
      ]
  in
  check "unsupported sort contained" no_answer (print unsupported);
  (* a predicate whose body is a quantified formula, at the top and under a
     connective: its sort is read as Boolean, where the full sort computation
     refuses a quantifier binder and the closed answer was lost *)
  check "quantified body retained" definition
    (print
       (Map.Poly.singleton p
          (lambda (ExtTerm.mk_forall [ (y, IntTerm.SInt) ] (positive y)))));
  check "quantified argument retained" definition
    (print
       (Map.Poly.singleton p
          (lambda
             (ExtTerm.and_of
                [ positive x;
                  ExtTerm.mk_exists [ (y, IntTerm.SInt) ] (positive y) ]))));
  let f = Ident.Tvar "F" in
  let exact label want sol = check label (String.equal want) (print sol) in
  let suffix label want sol =
    check label (String.is_suffix ~suffix:want) (print sol)
  in
  (* function entries without a signature: printed as terms of their sort,
     where every entry used to be read as a predicate and refused *)
  exact "nullary integer function" "(define-fun |F| () Int 5)"
    (Map.Poly.singleton f (IntTerm.mk_int (Z.of_int 5)));
  suffix "unary integer function" ") Int 5)"
    (Map.Poly.singleton f (lambda (IntTerm.mk_int (Z.of_int 5))));
  check "open function refused" no_answer
    (print (Map.Poly.singleton f (lambda (ExtTerm.mk_var y))));
  (* real-sorted entries: a real constant is a decimal, never an integer
     numeral, and a real parameter is declared [Real] *)
  exact "real function" "(define-fun |F| () Real (/ 1.0 2.0))"
    (Map.Poly.singleton f (RealTerm.mk_real (Q.of_ints 1 2)));
  exact "negative real" "(define-fun |F| () Real (- 3.0))"
    (Map.Poly.singleton f (RealTerm.mk_real (Q.of_int (-3))));
  suffix "real parameter" " Real)) Bool true)"
    (Map.Poly.singleton q
       (ExtTerm.mk_lambda [ (y, RealTerm.SReal) ] (ExtTerm.mk_bool true)));
  (* a datatype parameter ([unit], as the OCaml frontends declare it) is
     written by its declared name, quoted *)
  let unit_dt =
    LogicOld.Datatype.make "unit"
      [ { (LogicOld.Datatype.mk_dt "unit" []) with
          LogicOld.Datatype.conses = [ LogicOld.Datatype.mk_cons "()" ] } ]
      LogicOld.Datatype.FDt
  in
  let unit_sort = ExtTerm.of_old_sort (LogicOld.T_dt.SDT unit_dt) in
  suffix "unit parameter" " |unit|)) Bool true)"
    (Map.Poly.singleton q
       (ExtTerm.mk_lambda [ (x, IntTerm.SInt); (y, unit_sort) ]
          (ExtTerm.mk_bool true)));
  (* the printer's own sort and symbol cases, without the simplifier: a
     datatype whose declared name holds a space, a sort variable (a sort of
     [declare-forall-sort]), testers, a constant constructor *)
  let result_dt =
    LogicOld.Datatype.make "result Int"
      [ { (LogicOld.Datatype.mk_dt "result Int" []) with
          LogicOld.Datatype.conses =
            [ LogicOld.Datatype.mk_cons "Ok"; LogicOld.Datatype.mk_cons "Err" ] } ]
      LogicOld.Datatype.FDt
  in
  let r = LogicOld.Term.mk_var x (LogicOld.T_dt.SDT result_dt) in
  let direct label want got = check label (String.equal want) got in
  direct "datatype sort" "|result Int|"
    (SyGuS.Printer.str_of_sort (LogicOld.T_dt.SDT result_dt));
  direct "sort variable" "|T|"
    (SyGuS.Printer.str_of_sort (LogicOld.Sort.SVar (Ident.Svar "T")));
  direct "tester" "((_ is |Ok|) |x|)"
    (SyGuS.Printer.str_of_formula
       (LogicOld.Formula.mk_atom (LogicOld.T_dt.mk_is_cons result_dt "Ok" r)));
  direct "negated tester" "(not ((_ is |Ok|) |x|))"
    (SyGuS.Printer.str_of_formula
       (LogicOld.Formula.mk_atom
          (LogicOld.T_dt.mk_is_not_cons result_dt "Ok" r)));
  direct "constant constructor" "|Err|"
    (SyGuS.Printer.str_of_term (LogicOld.T_dt.mk_cons result_dt "Err" []));
  (* the reader keeps the bars of a quoted symbol that would read as a
     keyword ([|::|] begins with a colon): it is written as it is, never
     refused nor quoted twice *)
  let colon_dt =
    LogicOld.Datatype.make "list Int"
      [ { (LogicOld.Datatype.mk_dt "list Int" []) with
          LogicOld.Datatype.conses = [ LogicOld.Datatype.mk_cons "|::|" ] } ]
      LogicOld.Datatype.FDt
  in
  direct "pre-quoted constructor" "|::|"
    (SyGuS.Printer.str_of_term (LogicOld.T_dt.mk_cons colon_dt "|::|" []));
  printf "DONE: %d SyGuS solution checks\n%!" !checks
