(* The answer of a standalone PQE run, printed on standard output in the shape
   of the PolyQEnt tool's own report: the verdict on the first line ([sat],
   [unsat] or [unknown]; [timeout] when the run's budget stopped it), and
   for [sat] the line [Model:] followed by one line [name: value] per unknown
   of the input, in the order of their names, each value an SMT-LIB constant
   of the unknown's sort ([3.0], [(- 3.0)], [(/ 1.0 2.0)], [(- (/ 1.0 2.0))]
   for a real, [3], [(- 3)] for an integer), the form PolyQEnt passes on from
   its SMT solver's model.  PolyQEnt writes the verdict as
   [The system is sat]; the bare word is printed here instead because this
   tool's runners read the verdict from the first word of the first line.
   An unknown the model leaves out gets 0: it is not mentioned by any
   constraint the solver kept, so every value satisfies them (the solver
   checks the model with that convention before answering).  An irrational
   value is printed as SMT-LIB's [(root-obj p n)], as Z3 prints it. *)
open Core
open Ast

(* [str_of_rational ~int q]: [q] as an SMT-LIB real constant, or as an
   integer constant when [int] (pre: [q] is then an integer) *)
let str_of_rational ?(int = false) q =
  let abs_text q =
    let num = Z.abs (Q.num q) and den = Q.den q in
    if Z.equal den Z.one then Z.to_string num ^ if int then "" else ".0"
    else sprintf "(/ %s.0 %s.0)" (Z.to_string num) (Z.to_string den)
  in
  if Q.sign q < 0 then sprintf "(- %s)" (abs_text q) else abs_text q

(* [value_of t]: the rational a model gives an unknown, if [t] is a numeral *)
let value_of t =
  match Logic.ExtTerm.to_old_term Map.Poly.empty Map.Poly.empty t [] with
  | LogicOld.Term.FunApp (LogicOld.T_real.Real q, [], _) -> Some q
  | LogicOld.Term.FunApp (LogicOld.T_int.Int n, [], _) -> Some (Q.of_bigint n)
  | _ -> None
  | exception exn_ when not (Common.Timer.is_async exn_) -> None

(* [algebraic_of t]: [t] as SMT-LIB's [(root-obj p n)] -- the [n]-th real
   root, counted from 1 in increasing order, of the polynomial [p] in [x], the
   form Z3 prints an irrational model value in -- if [t] is a real algebraic
   number whose polynomial has only the shapes Z3's [root-obj] is read into
   (the variable [x], numerals, negation, sums, products, powers) *)
let algebraic_of t =
  let open LogicOld in
  let rec pr = function
    | Term.Var (Ident.Tvar "x", _, _) -> "x"
    | Term.FunApp (T_real.Real q, [], _) ->
        (* integral as Z3 prints them: the exponents must be numerals *)
        str_of_rational ~int:(Z.equal (Q.den q) Z.one) q
    | Term.FunApp (T_int.Int z, [], _) -> str_of_rational ~int:true (Q.of_bigint z)
    | Term.FunApp (T_real.RNeg, [ t ], _) -> sprintf "(- %s)" (pr t)
    | Term.FunApp (T_real.RAdd, [ t1; t2 ], _) -> sprintf "(+ %s %s)" (pr t1) (pr t2)
    | Term.FunApp (T_real.RMul, [ t1; t2 ], _) -> sprintf "(* %s %s)" (pr t1) (pr t2)
    | Term.FunApp (T_real.RPower, [ t1; t2 ], _) -> sprintf "(^ %s %s)" (pr t1) (pr t2)
    | _ -> raise Exit
  in
  match Logic.ExtTerm.to_old_term Map.Poly.empty Map.Poly.empty t [] with
  | Term.FunApp (T_real.Alge (p, n), [], _) -> (
      try Some (sprintf "(root-obj %s %d)" (pr p) n) with Exit -> None)
  | _ -> None
  | exception exn_ when not (Common.Timer.is_async exn_) -> None

(* [str_of_solution pqe sol]: the report of [sol] for the problem [pqe] *)
let str_of_solution pqe = function
  | PCSP.Problem.Sat model ->
      let senv = PCSP.Problem.senv_of pqe in
      let unknowns =
        List.sort ~compare:String.compare
        @@ List.map ~f:Ident.name_of_tvar
        @@ Map.Poly.keys senv
      in
      let line x =
        let int =
          match Map.Poly.find senv (Ident.Tvar x) with
          | Some s -> Logic.ExtTerm.is_int_sort s
          | None -> false
        in
        let text =
          match Map.Poly.find model (Ident.Tvar x) with
          | None -> str_of_rational ~int Q.zero
          | Some t -> (
              match value_of t with
              | Some q -> str_of_rational ~int q
              | None -> (
                  match algebraic_of t with
                  | Some text -> text
                  | None -> Logic.ExtTerm.str_of t))
        in
        sprintf "%s: %s" x text
      in
      String.concat ~sep:"\n" ("sat" :: "Model:" :: List.map unknowns ~f:line)
  | Unsat _ -> "unsat"
  | Unknown | OutSpace _ -> "unknown"
  | Timeout -> "timeout"
