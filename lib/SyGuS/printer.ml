(* Printing of answers in the SyGuS output format: a solution as one
   [define-fun] per synthesised function (simplified first, with
   disequalities expanded since the format has none), and the [fail] or
   [infeasible] lines that the selected version of the format uses for an
   unsatisfiable or undecided problem. *)
open Core
open Common.Ext
open Ast
open Ast.LogicOld

type mode = SyGuS_IF1 | SyGuS_IF2

let mode = SyGuS_IF1

(* The functions a SyGuS input asks for -- each [synth-fun] and [synth-inv]
   with its declared sort.  The solution a solver returns is a map over the
   predicates of the problem it finally solved, which after preprocessing
   includes auxiliaries the input never declared (a copy of a predicate with
   its constant arguments dropped, for one); the SyGuS answer must define
   exactly the requested functions, so the answer printer is given this
   signature with the solution, and needs each one's return sort to know
   whether its body is a formula or a term. *)
type signature = (Ident.tvar, Logic.Sort.t) Map.Poly.t

(* Generated identifiers contain '#'; quote names at both binding and use sites.
   SMT-LIB has no escape for a bar or backslash inside a quoted symbol.
   The SMT-LIB reader keeps the bars of a quoted symbol whose content would
   read as a literal, a keyword or a reserved word ([|::|], [|-1|],
   [|assert|]), so such a name is already its own quoted symbol and is
   written as it is. *)
let str_of_ident name =
  let bad c = Char.equal c '|' || Char.equal c '\\' in
  let n = String.length name in
  if
    n >= 2
    && Char.equal name.[0] '|'
    && Char.equal name.[n - 1] '|'
    && not (String.exists (String.sub name ~pos:1 ~len:(n - 2)) ~f:bad)
  then name
  else if String.exists name ~f:bad then
    failwith
      (sprintf "identifier %S cannot be represented as an SMT-LIB quoted symbol"
         name)
  else "|" ^ name ^ "|"

(* A sort as the input that declared it names it.  A datatype, a sort of
   [declare-sort] and a sort variable (a sort of [declare-forall-sort], which
   the solver keeps uninstantiated) are written by their declared names,
   quoted, applied to their parameters when they have any: the SMT-LIB reader
   keeps a declared name verbatim (the bars removed), so the printed name is
   the one the input declared.  Raises on a sort SMT-LIB cannot name (a
   function sort, a sort this printer does not know), so no definition is
   printed with a sort the reader of the answer would not recognise. *)
let rec str_of_sort = function
  | T_int.SInt -> "Int"
  | T_bool.SBool -> "Bool"
  | T_real.SReal -> "Real"
  | T_array.SArray (index, value) ->
      sprintf "(Array %s %s)" (str_of_sort index) (str_of_sort value)
  | T_dt.SDT dt -> str_of_sort_app (Datatype.name_of dt) (Datatype.params_of dt)
  | T_dt.SUS (name, params) -> str_of_sort_app name params
  | Sort.SVar (Ident.Svar name) -> str_of_ident name
  | s ->
      failwith (sprintf "[str_of_sort] %s not supported" (Term.str_of_sort s))

and str_of_sort_app name params =
  if List.is_empty params then str_of_ident name
  else
    sprintf "(%s %s)" (str_of_ident name)
      (String.concat_map_list ~sep:" " params ~f:str_of_sort)

let str_of_params params =
  String.concat_map_list ~sep:" " params ~f:(fun (Ident.Tvar name, sort) ->
      sprintf "(%s %s)" (str_of_ident name) (str_of_sort sort))

let rec str_of_formula = function
  | Formula.Atom (atom, _) -> str_of_atom atom
  | Formula.UnaryOp (Not, phi, _) -> sprintf "(not %s)" (str_of_formula phi)
  | Formula.BinaryOp (And, phi1, phi2, _) ->
      sprintf "(and %s %s)" (str_of_formula phi1) (str_of_formula phi2)
  | Formula.BinaryOp (Or, phi1, phi2, _) ->
      sprintf "(or %s %s)" (str_of_formula phi1) (str_of_formula phi2)
  | Formula.BinaryOp (Imply, phi1, phi2, _) ->
      sprintf "(=> %s %s)" (str_of_formula phi1) (str_of_formula phi2)
  | Formula.BinaryOp (Iff, phi1, phi2, _) ->
      sprintf "(= %s %s)" (str_of_formula phi1) (str_of_formula phi2)
  | Formula.BinaryOp (Xor, phi1, phi2, _) ->
      sprintf "(xor %s %s)" (str_of_formula phi1) (str_of_formula phi2)
  | Formula.Bind (Forall, params, phi, _) ->
      sprintf "(forall (%s) %s)"
        (str_of_params params)
        (str_of_formula phi)
  | Formula.Bind (Exists, params, phi, _) ->
      sprintf "(exists (%s) %s)"
        (str_of_params params)
        (str_of_formula phi)
  | Formula.Bind (Random _, _, _, _) -> failwith "'Random' is not supported"
  | Formula.LetRec (_, _, _) -> failwith "'LetRec' is not supported yet"
  | Formula.LetFormula _ -> failwith "'LetFormula' is not supported yet"

and str_of_atom = function
  | Atom.True _ -> "true"
  | Atom.False _ -> "false"
  | Atom.App (Predicate.Psym T_bool.Eq, [ t1; t2 ], _) when T_bool.is_true t2 ->
      sprintf "%s" (str_of_term t1)
  | Atom.App (Predicate.Psym T_bool.Eq, [ t1; t2 ], _) when T_bool.is_false t2
    ->
      sprintf "(not %s)" (str_of_term t1)
  | Atom.App (Predicate.Psym (T_dt.IsCons (name, _)), [ t ], _) ->
      sprintf "((_ is %s) %s)" (str_of_ident name) (str_of_term t)
  | Atom.App (Predicate.Psym (T_dt.NotIsCons (name, _)), [ t ], _) ->
      sprintf "(not ((_ is %s) %s))" (str_of_ident name) (str_of_term t)
  | Atom.App (Predicate.Psym T_irb.IsInt, [ t ], _) ->
      sprintf "(is_int %s)" (str_of_term t)
  | Atom.App (Predicate.Psym op, [ t1; t2 ], _) ->
      sprintf "(%s %s %s)" (str_of_psym op) (str_of_term t1) (str_of_term t2)
  | Atom.App (pred, args, _) ->
      if List.length args = 0 then str_of_pred pred
      else
        sprintf "(%s %s)" (str_of_pred pred)
          (String.concat_map_list ~sep:" " ~f:str_of_term args)

and str_of_pred = function
  | Predicate.Var (Ident.Pvar _pvar, _sorts) ->
      failwith "predicate variable application not supported"
  (*sprintf "(%s : [%s])" pvar (String.concat_map_list ~sep:";" ~f:str_of_sort sorts)*)
  | Predicate.Psym sym -> str_of_psym sym
  | _ -> failwith "unsupported predicate symbol"

and str_of_term = function
  | Term.Var (Ident.Tvar tvar, _, _) -> str_of_ident tvar
  | Term.FunApp (T_bool.Formula phi, [], _) -> str_of_formula phi
  | Term.FunApp (T_bool.IfThenElse, [ cond; then_; else_ ], _) ->
      sprintf "(ite %s %s %s)" (str_of_term cond) (str_of_term then_)
        (str_of_term else_)
  | Term.FunApp (T_int.Int n, [], _) ->
      if Z.sign n < 0 then sprintf "(- %s)" (Z.to_string (Z.neg n))
      else Z.to_string n
  | Term.FunApp (T_real.Real q, [], _) ->
      (* a decimal, since a numeral is an [Int] in SMT-LIB *)
      let dec z = Z.to_string (Z.abs z) ^ ".0" in
      let mag =
        if Z.equal (Q.den q) Z.one then dec (Q.num q)
        else sprintf "(/ %s %s)" (dec (Q.num q)) (dec (Q.den q))
      in
      if Q.sign q < 0 then sprintf "(- %s)" mag else mag
  | Term.FunApp (T_dt.DTCons (name, _, dt), [], _) ->
      (* a constant constructor of a parametric datatype does not determine
         its sort, so SMT-LIB writes it with [as] *)
      if List.is_empty (Datatype.params_of dt) then str_of_ident name
      else sprintf "(as %s %s)" (str_of_ident name) (str_of_sort (T_dt.SDT dt))
  | Term.FunApp (T_dt.DTCons (name, _, _), args, _)
  | Term.FunApp (T_dt.DTSel (name, _, _), args, _) ->
      sprintf "(%s %s)" (str_of_ident name)
        (String.concat_map_list ~sep:" " ~f:str_of_term args)
  | Term.FunApp (FVar (Ident.Tvar name, _, _), [], _) -> str_of_ident name
  | Term.FunApp (FVar (Ident.Tvar name, _, _), args, _) ->
      sprintf "(%s %s)" (str_of_ident name)
        (String.concat_map_list ~sep:" " ~f:str_of_term args)
  | Term.FunApp (T_real.RNeg, [ t ], _) -> sprintf "(- %s)" (str_of_term t)
  | Term.FunApp (T_irb.IntToReal, [ t ], _) ->
      sprintf "(to_real %s)" (str_of_term t)
  | Term.FunApp (T_irb.RealToInt, [ t ], _) ->
      sprintf "(to_int %s)" (str_of_term t)
  | Term.FunApp (T_array.ASelect _, [ array; index ], _) ->
      sprintf "(select %s %s)" (str_of_term array) (str_of_term index)
  | Term.FunApp (T_array.AStore _, [ array; index; value ], _) ->
      sprintf "(store %s %s %s)" (str_of_term array) (str_of_term index)
        (str_of_term value)
  | Term.FunApp (T_array.AConst (index, value), [ default ], _) ->
      sprintf "((as const %s) %s)" (str_of_sort (T_array.SArray (index, value)))
        (str_of_term default)
  | Term.FunApp (T_int.Case _, _, _) ->
      (* a template's choice between branches by a selector the solver
         instantiates to a constant; [str_of_definition] resolves it first,
         so one reaching this point has a selector that is not a constant in
         range, where the template leaves the value unspecified and no SMT-LIB
         term means the same *)
      failwith "[SyGuS printing] a case selection with an unresolved selector"
  | Term.FunApp (op, [ t1; t2 ], _) ->
      sprintf "(%s %s %s)" (str_of_funsym op) (str_of_term t1) (str_of_term t2)
  | Term.FunApp (T_int.Neg, [ t ], _) -> (
      match mode with
      | SyGuS_IF1 -> sprintf "(- 0 %s)" (str_of_term t)
      | SyGuS_IF2 -> sprintf "(- %s)" (str_of_term t))
  | Term.FunApp (T_int.Abs, [ t ], _) -> sprintf "(abs %s)" (str_of_term t)
  | t ->
      failwith
        ("[SyGuS printing] unknown function application: " ^ Term.str_of t)

and str_of_funsym = function
  | T_int.Neg -> "-"
  | T_int.Add -> "+"
  | T_int.Sub -> "-"
  | T_int.Mul -> "*"
  | T_int.Div Value.Euclidean -> "div"
  | T_int.Rem Value.Euclidean -> "mod"
  | T_int.Div _ | T_int.Rem _ ->
      failwith
        "[SyGuS printing] non-Euclidean integer division/remainder requires an \
         explicit encoding"
  (*| T_int.Power _ -> "pow"*)
  | T_bool.IfThenElse -> "ite"
  | T_real.RAdd -> "+"
  | T_real.RSub -> "-"
  | T_real.RMul -> "*"
  | T_real.RDiv -> "/"
  | sym ->
      failwith
        ("[SyGuS printing] unknown function symbol: " ^ Term.str_of_funsym sym)

and str_of_psym = function
  | T_bool.Eq -> "="
  | T_int.Leq -> "<="
  | T_int.Geq -> ">="
  | T_int.Lt -> "<"
  | T_int.Gt -> ">"
  | T_real.RLeq -> "<="
  | T_real.RGeq -> ">="
  | T_real.RLt -> "<"
  | T_real.RGt -> ">"
  (* [@@] and not a bare [^]: [failwith "..." ^ s] applies [failwith] to the
     literal alone and never evaluates the concatenation, so the symbol the
     message is about was dropped *)
  | psym -> failwith @@ "unknown pred symbol " ^ Predicate.str_of_psym psym

(* A definition's body as the printer takes it: a predicate's is a formula,
   any other function's a term of the given return sort. *)
type body = Pred of Formula.t | Fun of Sort.t * Term.t

(* [str_of_definition (f, params, body)] is the [define-fun] of [f].
   Assumes that [body] mentions no variable outside [params] and applies no
   predicate or function variable; the caller checks it.  Both kinds of body
   are simplified before printing, and disequalities expanded (the format has
   none).  A function's body is simplified by [Evaluator.simplify_term], and
   that is what resolves a template's case selection exactly: a [Case] whose
   selector is an integer constant in range becomes the branch it selects,
   and one whose branches are all equal becomes that branch, each equal to
   the original wherever the original is defined; any other [Case] makes
   [str_of_term] raise, so nothing is printed for it.  A predicate's body is
   also simplified by Z3 with each query bounded: an unbounded query on a
   body over recursive datatypes ran past a two-minute budget after the
   solver had answered sat, and the answer was lost; an undecided query
   keeps its atom, so the bound changes only how much is simplified. *)
let str_of_definition (Ident.Tvar ident, params, body) =
  match body with
  | Pred formula ->
      sprintf "(define-fun %s (%s) Bool %s)" (str_of_ident ident)
        (str_of_params params)
      @@ str_of_formula @@ Formula.elim_neq
      (* T_bool.Neq is not supported by SyGuS-IF *)
      @@ Z3Smt.Z3interface.simplify ~timeout:(Some 1000) ~id:None
           Map.Poly.empty
      (* TODO *) @@ Evaluator.simplify formula
  | Fun (sort, term) ->
      sprintf "(define-fun %s (%s) %s %s)" (str_of_ident ident)
        (str_of_params params) (str_of_sort sort)
      @@ str_of_term @@ Term.elim_neq @@ Evaluator.simplify_term term

let str_of_definitions defs =
  String.concat_map_list ~sep:"\n" defs ~f:str_of_definition

let str_of_solution (params, sol) =
  if Fn.non Map.Poly.is_empty params && Set.is_empty sol then assert false
  else
    String.concat_map_set ~sep:"\n" sol
      ~f:(fun (Ident.Pvar ident, (params, formula)) ->
        str_of_definition (Ident.Tvar ident, params, Pred formula))

let str_of_unsat () =
  match mode with SyGuS_IF1 -> "(fail)" | SyGuS_IF2 -> "infeasible"

let str_of_unknown () =
  match mode with SyGuS_IF1 -> "(fail)" | SyGuS_IF2 -> "fail"

(*
open Core
open Common.Ext
open Ast
open Ast.Logic

module type TermType = sig
  val str_of_sym: sym -> string
  val arity_of_sym: sym -> int
  val str_of: term -> string
end

module ExtTerm : TermType = struct
  open ExtTerm

  let str_of_sym = function
    (* bool theory *)
    | True -> "true"
    | False -> "false"
    | And -> "and"
    | Or -> "or"
    | Not -> "not"
    | Imply -> "imply"
    | Iff -> "iff"
    | Xor -> "xor"
    | IfThenElse -> "ite"
    | Eq -> "="

    (* int theory *)
    | Int n -> Z.(if Compare.(<) n zero then "(- " ^ to_string (-n) ^ ")" else to_string n)
    | Add -> "+"
    | Sub | Neg -> "-"
    | Abs -> "abs"
    | Mul -> "*"
    | Div -> "div"
    | Rem -> "mod" (*ToDo*)

    (* lia theory *)
    | Leq -> "<="
    | Geq -> ">="
    | Lt -> "<"
    | Gt -> ">"

    | _ -> failwith "unknown symbol"

  let arity_of_sym = ExtTerm.arity_of_sym

  let str_of = ExtTerm.str_of
end

module Make (Term : TermType) : sig
  val str_of_term: sort_env_map -> term -> string
end = struct
  let rec str_of_term map term : string = let open Ast.Logic.Term in
    if is_var term then let_var term |> fst |> Ident.name_of_tvar
    else if is_con term then let_con term |> fst |> Term.str_of_sym
    else if is_app term then let t1, t2, _ = let_app term in str_of_app map t1 t2
    else if is_tyapp term then let t, _, _ = let_tyapp term in str_of_term map t
    else failwith @@ sprintf "[str_of_term] not supported: %s" @@ Term.str_of term
  and str_of_app map t1 t2 = let open Ast.Logic.Term in
    let rec inner t1 t2 n =
      if is_var t1 then
        let v, _ = let_var t1 in
        match Map.Poly.find map v with
        | Some sort ->
          if n <> Sort.arity_of sort then
            failwith "the number of arguments is fewer/more than expected"
          else Ident.name_of_tvar v
        | None -> failwith @@ sprintf "unknown variable: %s" @@ Term.str_of t1
      else if is_con t1 then
        let sym, _ = let_con t1 in
        if n <> Term.arity_of_sym sym then
          failwith "the number of arguments is fewer/more than expected"
        else Term.str_of_sym sym
      else if is_tyapp t1 then
        let t, _, _ = let_tyapp t1 in inner t t2 n
      else if is_app t1 then
        let t11, t12, _ = let_app t1 in
        sprintf "%s %s" (inner t11 t12 (n + 1)) (str_of_term map t2)
      else failwith @@ sprintf "[str_of_app] not supported: %s" @@ Term.str_of t1
    in
    String.paren @@ inner t1 t2 0
end
*)
