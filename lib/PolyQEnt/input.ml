(* Reader of a system of polynomial quantified entailments written in the
   input language of the PolyQEnt tool (Chatterjee, Goharshady, Goharshady,
   Karrabi, Saadat, Seeliger and Zikelic, "PolyQEnt: A Polynomial Quantified
   Entailment Solver", ATVA 2025): SMT-LIB with

     (declare-const c Real)                      an unknown to find a value for
     (assert phi)                                phi over the unknowns only
     (assert (forall ((x Real) ...) (=> phi psi)))   an entailment
     (check-sat) (get-model)

   where [phi] and [psi] are Boolean combinations of polynomial comparisons.
   The problem asks for real values of the unknowns under which every
   assertion is valid.

   What is read: the file goes through this tool's SMT-LIB reader under the
   synthesis reading, so a [declare-const] (or [declare-fun] with no
   argument) is an unknown, and the reader's whole term language is accepted
   ([let], [ite], [not], [define-fun] inlined, [to_real], ...), a superset of
   what PolyQEnt reads.  The solver decides afterwards which constraints it can
   encode and answers an [Error] for the others, as PolyQEnt does with a parse
   error.  Each assertion's outermost [forall] binders (directly nested ones
   too) become the universals of that constraint; the body is kept as
   written, so the split of an entailment into hypotheses and conclusion is
   the one the file states.

   Sorts are kept as declared.  An unknown of sort Int stays one, so an
   answer must give it an integer value (PolyQEnt's README declares only real
   unknowns, but its reader takes Int ones too and, unless asked for integer
   arithmetic, solves them as reals; the input as written asks for an
   integer).  A universal of sort Int is kept as one: the solver's
   certificates are proofs over the reals, valid at every integer point, and
   its answer check asks validity over the declared sorts.  Refused, with an
   error naming the declaration: an unknown of any other sort, and a
   universal of a sort other than Int and Real.

   With [~int_as_real], every declared Int (of an unknown or a universal) is
   read as Real ([as_real]), the PolyQEnt tool's own reading; the answer then
   holds over the reals only.

   Contract: [from_file ~print filename] is [Ok p] where [p]'s unknowns are
   exactly the file's declared constants, each of sort Real (kind [RealFun])
   or Int (kind [IntFun]), and [p]'s constraints are the file's assertions, each paired with the
   sorts of its outermost universally quantified variables; the conjunction
   of the constraints, universally closed per constraint, is the conjunction
   of the file's assertions. *)
open Core
open Common.Ext
open Ast
open Ast.LogicOld

(* [strip_foralls phi]: the variables of [phi]'s outermost [forall]s, directly
   nested ones included, with the body under them.  An inner binder that
   reuses a name shadows the outer one, so the inner sort is kept. *)
let strip_foralls phi =
  let rec go acc = function
    | Formula.Bind (Formula.Forall, xs, body, _) -> go (acc @ xs) body
    | phi -> (acc, phi)
  in
  let xs, body = go [] phi in
  (Map.Poly.of_alist_reduce xs ~f:(fun _ inner -> inner), body)

(* [as_real sexps]: [sexps] with every declared sort Int read as Real -- the
   sort of a [declare-const], of a nullary [declare-fun], and of a variable
   bound by [forall] or [exists] -- and nothing else changed.  This is the
   PolyQEnt tool's reading of its input (it declares every variable Real
   unless asked for integer arithmetic).  An integer literal or operator left
   in a term is read by the reader's mixed-sort rules (an integer operand of
   a real operation is converted), so the result reads as written over the
   reals. *)
let as_real sexps =
  let real = function Sexp.Atom "Int" -> Sexp.Atom "Real" | s -> s in
  let binder = function
    | Sexp.List [ x; s ] -> Sexp.List [ x; real s ]
    | b -> b
  in
  let rec go = function
    | Sexp.List [ (Sexp.Atom ("forall" | "exists") as q); Sexp.List bs; body ] ->
        Sexp.List [ q; Sexp.List (List.map bs ~f:binder); go body ]
    | Sexp.List [ (Sexp.Atom "declare-const" as d); x; s ] ->
        Sexp.List [ d; x; real s ]
    | Sexp.List [ (Sexp.Atom "declare-fun" as d); x; Sexp.List []; s ] ->
        Sexp.List [ d; x; Sexp.List []; real s ]
    | Sexp.List l -> Sexp.List (List.map l ~f:go)
    | a -> a
  in
  List.map sexps ~f:go

let from_file ?(int_as_real = false) ~print filename =
  match SMT.Smtlib2.read_smt2_sexps filename with
  | exception exn_ when not (Common.Timer.is_async exn_) ->
      Or_error.errorf "PQE input %s: cannot be parsed as SMT-LIB (%s)" filename
        (Exn.to_string exn_)
  | sexps -> (
      let sexps = if int_as_real then as_real sexps else sexps in
      SMT.Smtlib2.warn_if_several_checks ~filename sexps;
      let phis, envs =
        SMT.Smtlib2.toplevel ~print ~inline:true []
          {
            SMT.Problem.decl_reading = SMT.Problem.Synthesize;
            lifted_universals = Map.Poly.empty;
            candidates = Map.Poly.empty;
            uni_sort = Set.Poly.empty;
            uni_senv = Map.Poly.empty;
            exi_senv = Map.Poly.empty;
            dep_map = Map.Poly.empty;
            kind_map = Map.Poly.empty;
            fenv = Map.Poly.empty;
            dtenv = Map.Poly.empty;
          }
          sexps
      in
      (* a sort the inference cannot resolve becomes [Int], as for every
         SMT-LIB input this tool reads; in this language every symbol is
         declared, so only a bare numeral can be left unresolved *)
      let phis =
        Typeinf.typeinf ~print
          ~rigid:(SMT.Smtlib2.rigid_of envs.uni_sort)
          ~default:(Some T_int.SInt) ~to_sus:true phis
      in
      let non_numeric =
        Map.Poly.to_alist envs.exi_senv
        |> List.find ~f:(fun (_, sort) ->
               not (Term.is_real_sort sort || Term.is_int_sort sort))
      in
      match non_numeric with
      | Some (c, sort) ->
          Or_error.errorf
            "PQE input %s: the unknown %s has sort %s; only Real and Int \
             unknowns are read"
            filename (Ident.name_of_tvar c) (Term.str_of_sort sort)
      | None -> (
          let constraints = List.map phis ~f:strip_foralls in
          let bad_universal =
            List.find_map constraints ~f:(fun (uni, _) ->
                Map.Poly.to_alist uni
                |> List.find ~f:(fun (_, sort) ->
                       not (Term.is_real_sort sort || Term.is_int_sort sort)))
          in
          match bad_universal with
          | Some (x, sort) ->
              Or_error.errorf
                "PQE input %s: the universally quantified %s has sort %s; only \
                 Int and Real are read"
                filename (Ident.name_of_tvar x) (Term.str_of_sort sort)
          | None ->
              let senv =
                Map.Poly.map envs.exi_senv ~f:Logic.ExtTerm.of_old_sort
              in
              let kind_map =
                Map.Poly.map envs.exi_senv ~f:(fun sort ->
                    if Term.is_int_sort sort then Kind.IntFun else Kind.RealFun)
              in
              let params = PCSP.Params.make ~kind_map senv in
              Ok
                (PCSP.Problem.of_old_formulas ~params
                   (Set.Poly.of_list constraints))))
