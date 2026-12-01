open Core
open Common.Ext
open Common.Combinator
open Ast
open Ast.LogicOld

type t = {
  kind : Predicate.fixpoint;
  name : Ident.pvar;
  args : sort_env_list;
  arg_original_names :
    Ident.tvar list (* List of variable names before renaming *);
  body : Formula.t;
  candidates : Formula.t list;
      (* atoms over the names of [args] that the input declared as candidates
         for the predicate's solution: hints for a solver's hypothesis space,
         never constraints, so a predicate with them has the same solutions as
         without.  An atom may mention only names of [args] (a universally
         quantified function threaded through every predicate is one of them);
         a step that renames or removes a parameter leaves the atoms alone, and
         a reader keeps only the atoms over the parameters it finds
         ([MuVal.DeclaredCandidates]).  [[]] for every predicate whose input
         declared none. *)
}

let make kind name args ?(arg_original_names = []) ?(candidates = []) body =
  { kind; name; args; arg_original_names; body; candidates }

let map f pred = { pred with body = f pred.body }
let map_list f = List.map ~f:(map f)
let pvars_of_list = List.map ~f:(fun pred -> pred.name)
let tvars_of_list = List.map ~f:fst

let pred_sort_env_of_list preds =
  Set.Poly.of_list
  @@ List.map preds ~f:(fun pred -> (pred.name, List.map ~f:snd pred.args))

let pred_sort_env_map_of_list map preds =
  let rec inner map = function
    | [] -> map
    | pred :: preds ->
        let sorts = List.map pred.args ~f:snd in
        let map' = Map.Poly.add_exn map ~key:pred.name ~data:sorts in
        inner map' preds
  in
  inner map preds

let to_formula pred =
  let atm = Formula.mk_atom @@ Atom.pvar_app_of_senv pred.name pred.args in
  match pred.kind with
  | Predicate.Mu -> Formula.mk_imply pred.body atm
  | Predicate.Nu -> Formula.mk_imply atm pred.body
  | Predicate.MuOrNu -> failwith "to_formula"

let sort_env_of_list preds =
  Set.Poly.of_list @@ Logic.of_old_sort_env_list
  @@ List.map preds ~f:(fun pred ->
      Term.pred_to_sort_bind (pred.name, List.map pred.args ~f:snd))

let subst tsub pred =
  (* The formals bind the body: filtering substitution domains alone does not
     prevent a replacement's free variable from being captured by a formal. *)
  match Formula.subst tsub (Formula.mk_forall pred.args pred.body) with
  | Formula.Bind (Forall, args, body, _) -> { pred with args; body }
  | _ -> assert false

let lookup preds pvar =
  match List.find preds ~f:(fun pred -> Stdlib.( = ) pvar pred.name) with
  | Some pred -> Some (pred.kind, pred.args, pred.body)
  | None -> None

let kind_of_exn preds pvar =
  match lookup preds pvar with
  | Some (kind, _, _) -> kind
  | None -> failwith ("[Pred.kind_of_exn] not found: " ^ Ident.name_of_pvar pvar)

let kind_of preds pvar =
  match lookup preds pvar with Some (kind, _, _) -> Some kind | None -> None

let print_orig_name = false

let str_of pred =
  sprintf "%s%s: bool =%s %s;"
    (Ident.name_of_pvar pred.name)
    (if List.length pred.args > 0 then
       " "
       ^ str_of_sort_env_list Term.str_of_sort pred.args
       ^
       if print_orig_name then
         "\n(original arg names in Pred: "
         ^ Ident.str_of_tvar_list ~sep:" " pred.arg_original_names
         ^ ")\n"
       else ""
     else "")
    (Predicate.str_of_fop pred.kind)
    (Formula.str_of pred.body)

let str_of_ pred =
  sprintf "%s(%s) =%s %s"
    (Ident.name_of_pvar pred.name)
    (String.concat_map_list ~sep:"," ~f:(fst >> Ident.name_of_tvar) pred.args)
    (Predicate.str_of_fop pred.kind)
    (Formula.str_of pred.body)

let str_of_list = String.concat_map_list ~sep:"\n" ~f:str_of
let pr_list ppf preds = Format.fprintf ppf "%s" (str_of_list preds)

let replace_app_add formula arg sort =
  Formula.map_atom formula ~f:(function
    | Atom.App (Predicate.Var (pvar, arg_sorts), args, info) ->
        Formula.mk_atom
        @@ Atom.mk_pvar_app ~info pvar (sort :: arg_sorts) (arg :: args)
    | atm -> Formula.mk_atom atm)

let elim_mu_with_rec preds tvar_rec =
  List.map preds ~f:(fun pred ->
      let term = Term.mk_var tvar_rec T_int.SInt in
      let body =
        if Stdlib.( = ) pred.kind Predicate.Nu then
          replace_app_add pred.body term T_int.SInt
        else
          (* replace all F X Y with F (rec_ - 1) X Y *)
          let term = Term.mk_fsym_app T_int.Sub [ term; T_int.one () ] in
          let body = replace_app_add pred.body term T_int.SInt in
          (* body --> rec_ > 0 /\ body *)
          Formula.mk_and (Formula.gt term (T_int.zero ())) body
      in
      {
        pred with
        kind = Predicate.Nu;
        args = (tvar_rec, T_int.SInt) :: pred.args;
        body;
      })
