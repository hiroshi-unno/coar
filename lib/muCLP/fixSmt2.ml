(* A reader for first-order fixpoint-logic problems written in SMT-LIB2 syntax
   with two marker constants, the input format of the MuFolder fold/unfold tool
   (Kobayashi, Fedyukovich and Gupta, "Fold/Unfold Transformations for Fixpoint
   Logic", TACAS 2020, https://doi.org/10.1007/978-3-030-45237-7_12):

     (declare-fun G (Int) Bool)
     (declare-fun Even (Int) Bool)
     (declare-fun Odd (Int) Bool)
     (declare-fun mu () Bool)
     (declare-fun nu () Bool)
     (assert (forall ((x Int)) (G x)))                                  ; query
     (assert (forall ((x Int)) (= (G x) (or (< x 0) (Even x) (Odd x)))))  ; definition, unmarked
     (assert (and mu (forall ((x Int))                                  ; least fixpoint
       (= (Even x) (or (= x 0) (Odd (- x 1)))))))
     (assert (and mu (forall ((x Int)) (= (Odd x) (Even (- x 1))))))
     (check-sat)

   The file is syntactically ordinary SMT-LIB2 (the markers are declared
   Boolean constants), but it does not mean what an SMT solver would read: the
   problem is the validity of the query in the least/greatest solution of the
   equations.

   What is read, command by command:
   - [(declare-fun mu () Bool)], [(declare-fun nu () Bool)] (or the
     [declare-const] spelling) declare the markers.  A marker may occur only as
     the marker conjunct of a definition.
   - [(declare-fun P (S1 ... Sn) Bool)] with n >= 1 declares a predicate.  A
     declaration of another result sort, or a nullary predicate other than a
     marker, is refused.
   - [(assert (and M (forall ((x1 S1) ... (xn Sn)) (= (P y1 ... yn) body))))]
     with M a marker (either conjunct) defines P by a least ([mu]) or greatest
     ([nu]) fixpoint equation.  The arguments [y1 ... yn] must be distinct
     variables, exactly the ones the [forall] binds; they become P's
     parameters, in the order of the application.
   - The same shape without a marker defines P as well when no marked
     assertion defines P and no earlier assertion did; P must then not be
     reachable from its own body through the definitions, so that the
     equation has one solution and its fixpoint kind is immaterial (it is
     recorded as [nu]).  A recursive unmarked definition is refused, since the
     format gives it no meaning.
   - Every other [assert] is part of the query; the query is the conjunction
     of them, and the problem asks whether it is valid.
   - [define-fun] and [define-sort] are read as in SMT-LIB and expanded;
     [set-logic], [set-info], [set-option], [check-sat], [get-model] and
     [exit] are skipped.  Anything else ([declare-datatypes],
     [define-fun-rec], ...) is refused by name.

   The equations keep the order of the file: the first is the outermost, the
   last the innermost, as in the [.hes] format and in the hierarchical equation
   systems of the fixpoint-logic literature.  The format itself states no
   order, so this reading is an assumption; it matters only where equations
   of different kinds are mutually recursive.

   Guarantees: the returned problem has one equation per defined predicate,
   in file order; every predicate applied in the query or a body is defined
   (otherwise a refusal names it); the query is closed (free variables are
   universally closed, as the [.hes] reader does) and every body's free
   variables are its parameters.  The problem then goes through the same
   normalisation as one read from a [.hes] file. *)
open Core
open Common.Ext
open Ast
open Ast.LogicOld
module Sexp = Ppx_sexp_conv_lib.Sexp

let refuse = Common.Refusal.refuse

(* the fixpoint a marker name stands for *)
let fix_of_marker = function
  | "mu" -> Some Predicate.Mu
  | "nu" -> Some Predicate.Nu
  | _ -> None

let rec mentions_atom name = function
  | Sexp.Atom a -> String.equal a name
  | Sexp.List es -> List.exists es ~f:(mentions_atom name)

type assertion =
  | Def of
      Predicate.fixpoint option * string * Sexp.t list * string list * Sexp.t
      (** marker, head, binders, argument names, body *)
  | Query of Sexp.t

(* [classify ~markers ~preds phi]: whether [(assert phi)] is a definition of
   one of [preds] (with the marker in front of it, if any) or a query
   conjunct.  A marked assertion that is not of the definition shape is
   refused rather than read as a query, since its marker would be lost. *)
let classify ~markers ~preds phi =
  let marker = function
    | Sexp.Atom m when List.mem markers m ~equal:String.equal -> fix_of_marker m
    | _ -> None
  in
  let def_shape = function
    | Sexp.List
        [
          Sexp.Atom "forall";
          Sexp.List binders;
          Sexp.List [ Sexp.Atom "="; Sexp.List (Sexp.Atom p :: args); body ];
        ]
      when Map.Poly.mem preds p ->
        let bound =
          List.map binders ~f:(function
            | Sexp.List [ Sexp.Atom x; _ ] -> Some x
            | _ -> None)
        in
        let args =
          List.map args ~f:(function Sexp.Atom a -> Some a | _ -> None)
        in
        if
          List.exists bound ~f:Option.is_none
          || List.exists args ~f:Option.is_none
        then None
        else
          let bound = List.filter_opt bound and args = List.filter_opt args in
          if
            List.length args = List.length bound
            && (not (List.contains_dup args ~compare:String.compare))
            && List.for_all args ~f:(List.mem bound ~equal:String.equal)
          then Some (p, binders, args, body)
          else None
    | _ -> None
  in
  match phi with
  | Sexp.List [ Sexp.Atom "and"; a; b ] -> (
      match (marker a, marker b) with
      | Some k, None | None, Some k -> (
          let def = if Option.is_some (marker a) then b else a in
          match def_shape def with
          | Some (p, binders, args, body) -> Def (Some k, p, binders, args, body)
          | None ->
              refuse
                "a marked assertion must be (and %s (forall ((x S) ...) (= (P \
                 x ...) body))) with P a declared predicate applied to \
                 distinct variables, exactly those the forall binds; got %s"
                (Predicate.str_of_fop k) (Sexp.to_string def))
      | _ -> (
          match def_shape phi with
          | Some (p, binders, args, body) -> Def (None, p, binders, args, body)
          | None -> Query phi))
  | _ -> (
      match def_shape phi with
      | Some (p, binders, args, body) -> Def (None, p, binders, args, body)
      | None -> Query phi)

(* an SMT-LIB [let] is substituted away, as the SMT-LIB reader does at the
   end of a file: the muCLP engines do not look inside a let binding *)
let elim_let phi =
  Formula.elim_let_with_unknowns Set.Poly.empty
  @@ Normalizer.normalize_let ~rename:true phi

let skipped_commands =
  [ "set-logic"; "set-info"; "set-option"; "check-sat"; "get-model"; "exit" ]

let passed_commands = [ "define-fun"; "define-sort" ]

let of_sexps ~print sexps =
  (* markers, predicate declarations, commands for the SMT-LIB reader, and
     the assertions, each in file order *)
  let markers, preds, decls, asserts =
    List.fold sexps ~init:([], Map.Poly.empty, [], [])
      ~f:(fun (markers, preds, decls, asserts) sexp ->
        match sexp with
        | Sexp.List
            ( [
                Sexp.Atom "declare-fun";
                Sexp.Atom m;
                Sexp.List [];
                Sexp.Atom "Bool";
              ]
            | [ Sexp.Atom "declare-const"; Sexp.Atom m; Sexp.Atom "Bool" ] )
          when Option.is_some (fix_of_marker m) ->
            (m :: markers, preds, decls, asserts)
        | Sexp.List
            [
              Sexp.Atom "declare-fun";
              Sexp.Atom p;
              Sexp.List (_ :: _ as args);
              Sexp.Atom "Bool";
            ] ->
            ( markers,
              Map.Poly.set preds ~key:p ~data:(List.length args),
              sexp :: decls,
              asserts )
        | Sexp.List
            (Sexp.Atom ("declare-fun" | "declare-const") :: Sexp.Atom name :: _)
          ->
            refuse
              "%s: this format declares predicates of at least one argument \
               (declare-fun P (S ...) Bool) and the markers mu and nu; other \
               declarations are not supported"
              name
        | Sexp.List [ Sexp.Atom "assert"; phi ] ->
            (markers, preds, decls, phi :: asserts)
        | Sexp.List (Sexp.Atom cmd :: _)
          when List.mem skipped_commands cmd ~equal:String.equal ->
            (markers, preds, decls, asserts)
        | Sexp.List (Sexp.Atom cmd :: _)
          when List.mem passed_commands cmd ~equal:String.equal ->
            (markers, preds, sexp :: decls, asserts)
        | Sexp.List (Sexp.Atom cmd :: _) ->
            refuse
              "the command %s is not supported in a fixpoint-logic SMT-LIB2 \
               file"
              cmd
        | _ -> refuse "not a command: %s" (Sexp.to_string sexp))
  in
  let decls = List.rev decls and asserts = List.rev asserts in
  let classified = List.map asserts ~f:(classify ~markers ~preds) in
  (* a marker anywhere but in front of a definition would be read as a
     predicate application *)
  List.iter classified ~f:(fun a ->
      let parts =
        match a with Def (_, _, _, _, body) -> [ body ] | Query phi -> [ phi ]
      in
      List.iter markers ~f:(fun m ->
          if List.exists parts ~f:(mentions_atom m) then
            refuse
              "the marker %s may only stand as the conjunct in front of a \
               definition, (assert (and %s (forall ...)))"
              m m));
  (* an unmarked definition-shaped assertion defines its head only when no
     marked assertion does and no earlier assertion did; otherwise it is a
     query conjunct stating a property of a defined predicate *)
  let marked_heads =
    List.filter_map classified ~f:(function
      | Def (Some _, p, _, _, _) -> Some p
      | _ -> None)
  in
  let _, classified =
    List.fold_map classified ~init:[] ~f:(fun defined a ->
        match a with
        | Def (None, p, binders, args, body)
          when List.mem marked_heads p ~equal:String.equal
               || List.mem defined p ~equal:String.equal ->
            ( defined,
              Query
                (Sexp.List
                   [
                     Sexp.Atom "forall";
                     Sexp.List binders;
                     Sexp.List
                       [
                         Sexp.Atom "=";
                         Sexp.List
                           (Sexp.Atom p
                           :: List.map args ~f:(fun a -> Sexp.Atom a));
                         body;
                       ];
                   ]) )
        | Def (Some _, p, _, _, _) when List.mem defined p ~equal:String.equal
          ->
            refuse "%s is defined twice" p
        | Def (_, p, _, _, _) -> (p :: defined, a)
        | Query _ -> (defined, a))
  in
  let _, (envs : SMT.Problem.envs) =
    SMT.Smtlib2.toplevel ~print ~inline:true []
      {
        decl_reading = SMT.Problem.Uninterpreted;
        candidates = Map.Poly.empty;
        lifted_universals = Map.Poly.empty;
        uni_sort = Set.Poly.empty;
        uni_senv = Map.Poly.empty;
        exi_senv = Map.Poly.empty;
        dep_map = Map.Poly.empty;
        kind_map = Map.Poly.empty;
        fenv = Map.Poly.empty;
        dtenv = Map.Poly.empty;
      }
      decls
  in
  let preds_read =
    List.filter_map classified ~f:(function
      | Query _ -> None
      | Def (kind, p, binders, args, body) ->
          let uni_senv, params, _ =
            SMT.Smtlib2.of_params ~print Map.Poly.empty binders envs.uni_sort
              envs.dtenv
          in
          let params =
            List.map args ~f:(fun a ->
                let v = Ident.Tvar a in
                (v, Map.Poly.find_exn params v))
          in
          let body =
            elim_let
            @@ SMT.Smtlib2.of_formula ~print ~inline:true { envs with uni_senv }
                 body
          in
          Some (kind, Pred.make Predicate.Nu (Ident.Pvar p) params body))
  in
  let query =
    Formula.and_of
    @@ List.filter_map classified ~f:(function
      | Query phi ->
          Some (elim_let @@ SMT.Smtlib2.of_formula ~print ~inline:true envs phi)
      | Def _ -> None)
  in
  if
    not
      (List.exists classified ~f:(function Query _ -> true | Def _ -> false))
  then refuse "no query: every assertion is a definition";
  let defined = List.map preds_read ~f:(fun (_, pred) -> pred.Pred.name) in
  let body_of p =
    List.find_map preds_read ~f:(fun (_, pred) ->
        if Ident.pvar_equal pred.Pred.name p then Some pred.body else None)
  in
  (* every applied predicate is defined *)
  List.iter
    (query :: List.map preds_read ~f:(fun (_, pred) -> pred.Pred.body))
    ~f:(fun phi ->
      Set.iter (Formula.pvs_of phi) ~f:(fun p ->
          if not (List.mem defined p ~equal:Ident.pvar_equal) then
            refuse "%s is applied but never defined" (Ident.name_of_pvar p)));
  (* an unmarked definition must not reach its own head *)
  let reaches_itself p =
    let rec go seen = function
      | [] -> false
      | q :: rest ->
          if Ident.pvar_equal q p then true
          else if List.mem seen q ~equal:Ident.pvar_equal then go seen rest
          else
            let next =
              match body_of q with
              | Some body -> Set.to_list (Formula.pvs_of body)
              | None -> []
            in
            go (q :: seen) (next @ rest)
    in
    match body_of p with
    | Some body -> go [] (Set.to_list (Formula.pvs_of body))
    | None -> false
  in
  let preds =
    List.map preds_read ~f:(fun (kind, pred) ->
        match kind with
        | Some kind -> { pred with Pred.kind }
        | None ->
            if reaches_itself pred.Pred.name then
              refuse
                "%s is defined recursively without a marker: write (assert \
                 (and mu ...)) or (assert (and nu ...)) to say which fixpoint \
                 is meant"
                (Ident.name_of_pvar pred.name)
            else pred)
  in
  Problem.elim_neg @@ Problem.bind_fvs_with_forall
  @@ Problem.refuse_free_body_vars @@ Util.typeinf ~print
  @@ Problem.make preds query

let from_file ~print filename =
  match SMT.Smtlib2.read_smt2_sexps filename with
  | sexps -> Ok (of_sexps ~print sexps)
  | exception SMT.Parser.Error ->
      Result.fail @@ Error.of_string (sprintf "%s: syntax error" filename)
