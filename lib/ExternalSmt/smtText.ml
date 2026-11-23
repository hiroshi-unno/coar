(* Printing CoAR formulas as SMT-LIB text for an external solver, and reading
   its answers back; shared by the Yices and cvc5 back ends.

   Encoding.  Variables are renamed to [v0], [v1], ... before printing, so no
   identifier needs SMT-LIB quoting, and renamed back in every answer.  A
   formula is printed through CoAR's Z3 encoding ([Z3.Expr.to_string]), after
   naming shared subterms so that no [let] becomes a quantifier.  Only the
   sorts Bool, Int and Real are declared; any other raises [Unsupported], and
   a function symbol of the problem is not declared, so the solver reports it
   and the caller sees an error answer.

   Reading.  An answer formula is read with the repository's SMT-LIB reader
   over a given set of renamed variables only, so an answer naming anything
   else does not read. *)
open Core
open Ast
open Ast.LogicOld

exception Unsupported of string

let sort_text = function
  | T_bool.SBool -> Some "Bool"
  | T_int.SInt -> Some "Int"
  | T_real.SReal -> Some "Real"
  | _ -> None

(* The SMT-LIB constant of a model value of the given sort: an integer, a
   quotient of integers for a real, [true]/[false]; raises [Unsupported] for
   anything else (an algebraic number, a non-constant term). *)
let value_text sort t =
  let int z =
    if Z.(lt z zero) then sprintf "(- %s)" (Z.to_string (Z.neg z))
    else Z.to_string z
  in
  match sort with
  | T_int.SInt when T_int.is_int t -> int (T_int.let_int t)
  | T_real.SReal when T_real.is_real t ->
      let q = T_real.let_real t in
      let r =
        sprintf "(/ %s %s)"
          (Z.to_string (Z.abs (Q.num q)))
          (Z.to_string (Q.den q))
      in
      if Q.(lt q zero) then sprintf "(- %s)" r else r
  | T_bool.SBool when Formula.is_true (Formula.of_bool_term t) -> "true"
  | T_bool.SBool when Formula.is_false (Formula.of_bool_term t) -> "false"
  | _ -> raise (Unsupported ("value " ^ Term.str_of t))

(* A renaming of [senv] to [v0], [v1], ...: the substitution forth, the map
   back, and the renamed environment. *)
let renaming senv =
  let pairs =
    List.mapi senv ~f:(fun i (x, s) -> (x, Ident.Tvar (sprintf "v%d" i), s))
  in
  let forth =
    Map.Poly.of_alist_exn
      (List.map pairs ~f:(fun (x, y, s) -> (x, Term.mk_var y s)))
  in
  let back =
    Map.Poly.of_alist_exn
      (List.map pairs ~f:(fun (x, y, s) -> (y, Term.mk_var x s)))
  in
  (forth, back, List.map pairs ~f:(fun (_, y, s) -> (y, s)))

let name_shared_subterms phi =
  snd @@ Formula.elim_let_equisat @@ Normalizer.normalize_let ~rename:true phi

type encoded = {
  decls : string list;  (** the declarations of the renamed variables *)
  assertions : string list;  (** the formulas, renamed and printed *)
  back : (Ident.tvar, Term.t) Map.Poly.t;  (** renamed variable to original *)
  rename : Ident.tvar -> Ident.tvar;  (** original variable to renamed *)
  sorts : Sort.t list;  (** the sorts of every declared variable *)
}

(* [encode ~extra phis]: the formulas [phis] with shared subterms named, their
   variables and those of [extra] renamed together and declared once.
   Raises [Unsupported] on a sort other than Bool, Int and Real. *)
let encode ~extra phis =
  let phis = List.map phis ~f:name_shared_subterms in
  let senv =
    Set.to_list
    @@ Set.Poly.union_list
         (Set.Poly.of_list extra :: List.map phis ~f:Formula.term_sort_env_of)
  in
  let senv =
    List.dedup_and_sort senv ~compare:(fun (x, _) (y, _) ->
        Ident.tvar_compare x y)
  in
  let forth, back, renamed = renaming senv in
  let decls =
    List.map renamed ~f:(fun (y, s) ->
        match sort_text s with
        | Some st -> sprintf "(declare-fun %s () %s)" (Ident.name_of_tvar y) st
        | None -> raise (Unsupported ("sort " ^ Term.str_of_sort s)))
  in
  let ctx = Z3.mk_context [ ("model", "true") ] in
  let dtenv = Z3Smt.Z3interface.z3_dtenv_of_dtenv ctx (get_dtenv ()) in
  let fenv =
    Z3Smt.Z3interface.z3_fenv_of ~id:None ctx [] [] (get_fenv ()) dtenv
  in
  let assertions =
    List.map phis ~f:(fun phi ->
        Z3.Expr.to_string
        @@ Z3Smt.Z3interface.of_formula_with_z3fenv ~id:None ctx [] [] fenv
             dtenv (Formula.subst forth phi))
  in
  let rename x =
    match Map.Poly.find forth x with
    | Some (Term.Var (y, _, _)) -> y
    | _ -> raise (Unsupported ("variable " ^ Ident.name_of_tvar x))
  in
  { decls; assertions; back; rename; sorts = List.map senv ~f:snd }

let sexps_of text =
  try Ok (Sexp.scan_sexps (Lexing.from_string text))
  with exn_ when not (Common.Timer.is_async exn_) ->
    Error ("unreadable output: " ^ String.prefix text 200)

(* [read_formula ~args ~rename ~back sexp]: the SMT-LIB formula [sexp], whose
   variables must be among the renamed [args], as a formula over the original
   variables; [Error] when it does not read or mentions anything else. *)
let read_formula ~args ~rename ~back sexp =
  let uni_senv =
    Map.Poly.of_alist_exn (List.map args ~f:(fun (x, s) -> (rename x, s)))
  in
  match
    (* the reader leaves comparisons and numerals sort-polymorphic; the
       arguments' sorts fix them *)
    Typeinf.typeinf_formula ~print:(fun _ -> ()) ~default:(Some T_real.SReal)
    @@ Formula.and_of @@ fst
    @@ SMT.Smtlib2.from_string ~print:(fun _ -> ()) ~inline:false ~uni_senv
    @@ sprintf "(assert %s)" (Sexp.to_string sexp)
  with
  | exception exn_ when not (Common.Timer.is_async exn_) ->
      Error ("unreadable formula: " ^ Sexp.to_string sexp)
  | phi ->
      let allowed = Map.Poly.key_set uni_senv in
      if Set.is_subset (Formula.tvs_of phi) ~of_:allowed then
        Ok (Formula.subst back phi)
      else Error "formula outside the arguments"
