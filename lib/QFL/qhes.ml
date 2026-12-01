(* The printer of a QFL problem in the concrete syntax of the [.qhes] reader
   ([lexer.mll], [parser.mly]): [str_of p] is a text that [Util.from_string]
   reads back as [p], up to the renaming of identifiers the reader cannot take,
   of the binders' variables (which the reader renames apart) and the spelling
   of constants (a negative literal is printed as a negation, which the reader
   keeps as one).  Printing what is read back gives the same text:
   [str_of (read (str_of p)) = str_of p].

   Contract.  Every compound term and formula is printed in parentheses, so the
   result never depends on the grammar's precedences; an atom is printed bare,
   because the reader takes a parenthesis that opens a formula and one that
   opens a term apart only by what follows.  An [int] constant is printed as
   an integer literal and a [real] one with a decimal point, because the
   reader types a literal by its spelling and has no implicit conversion: a
   real [1] printed as [1] reads back as an [int] and the body is refused as
   ill-sorted.  A rational that is not a finite decimal is printed as a
   quotient of two real literals, which the reader types as real division.
   Integer division and remainder are printed only in their truncated mode,
   the only one the format has.

   What the format cannot say is refused by name ([Common.Refusal]) rather
   than approximated: a conversion from [real] to [int] ([int] to [real] is
   [real(t)]), a Boolean
   variable or predicate, a [let], a tuple, any other theory's symbol, an
   equation whose fixpoint is undecided ([MuOrNu]).  The argument constraints
   of an equation (the domain on which it is defined, which the bound checker
   reads as an antecedent of each obligation on that equation) are printed
   after [requires], the annotations after [|].

   [str_of_list ps] prints several problems as one text that the reader reads
   back as them, in order: one query with vectors when the problems differ
   only in equation bodies and the bound, several queries of one system of
   equations otherwise -- the two forms in which the format holds more than
   one problem. *)
open Core
open Common.Ext
open Ast
open Ast.LogicOld

let refuse = Common.Refusal.refuse

(* the reader's keywords: an identifier spelled like one is renamed *)
let keywords =
  Set.Poly.of_list
    [ "dist"; "ensures"; "if"; "then"; "else"; "true"; "false";
      "int"; "bool"; "real"; "not"; "and"; "or"; "div"; "tdiv"; "rem"; "mod";
      "max"; "min"; "unif"; "forall"; "exists"; "where"; "requires";
      (* the binders' and the equations' words *)
      "draw"; "sup"; "inf"; "rnd"; "in"; "certificate";
      (* infinity on a side of the query's comparison ([F x < oo]) *)
      "oo" ]

(* an identifier of the lexer: [[a-zA-Z#_][a-zA-Z0-9'_#]*] or [@n] *)
let is_ident s =
  let first c = Char.is_alpha c || Char.equal c '#' || Char.equal c '_' in
  let rest c = first c || Char.is_digit c || Char.equal c '\'' in
  (not (String.is_empty s))
  && (not (Set.mem keywords s))
  && ((first s.[0] && String.for_all (String.drop_prefix s 1) ~f:rest)
     || (Char.equal s.[0] '@'
        && String.length s > 1
        && Char.( <> ) s.[1] '0'
        && String.for_all (String.drop_prefix s 1) ~f:Char.is_digit))

(* Identifier naming.  An identifier the lexer takes is printed as it is; any
   other is given [qhes_<n>], the same one at every occurrence, avoiding every
   name the problem prints as it is.  Names are global to the problem, so a
   renamed variable is renamed alike in every equation that binds it, which
   preserves every binding.  [alias] renames the identifiers of the component
   being printed apart from the other components' ([str_of_list]); it is
   consulted first and is empty when one problem is printed.  The variable of
   a binder ([unif], [draw], [sup], [inf], [rnd]) is named apart by [binder]
   and is in [bound], never in [taken]. *)
type names = {
  taken : (string, unit) Hashtbl.t;  (** the names printed as they are *)
  renamed : (string, string) Hashtbl.t;
  mutable next : int;
  mutable alias : (string, string) Hashtbl.t;
  bound : (string, string) Hashtbl.t;  (** a binder's variable -> its name *)
  bound_used : (string, unit) Hashtbl.t;  (** the names in [bound]'s range *)
}

let no_alias () = Hashtbl.create (module String)

let ident names (Ident.Tvar s) =
  match Hashtbl.find names.alias s with
  | Some s' -> s'
  | None ->
  match Hashtbl.find names.bound s with
  | Some s' -> s'
  | None ->
  if is_ident s then (
    Hashtbl.set names.taken ~key:s ~data:();
    s)
  else
    match Hashtbl.find names.renamed s with
    | Some s' -> s'
    | None ->
        let rec fresh () =
          let s' = sprintf "qhes_%d" names.next in
          names.next <- names.next + 1;
          if Hashtbl.mem names.taken s' || Hashtbl.mem names.bound_used s'
          then fresh ()
          else s'
        in
        let s' = fresh () in
        Hashtbl.set names.renamed ~key:s ~data:s';
        s'

(* The prefixes the reader gives a binder's variable when it renames it apart
   ([Unif.mk], [Moments.mk], [StochBinders.mk_sup], [mk_inf], [mk_rnd]: the
   variable [x] of [unif x. F] is read as [unif_x_<n>], [<n>] a process-wide
   counter). *)
let binder_prefixes = [ "unif_"; "draw_"; "sup_"; "inf_"; "rnd_" ]

(* [binder_base s]: [s] without the renamings the reader makes, i.e. with
   every [<prefix><b>_<digits>] reduced to [b] ([unif_unif_r_3_7] to [r]);
   [s] itself when it has no such shape.  [binder_base (binder_base s)] is
   [binder_base s]. *)
let rec binder_base s =
  match List.find binder_prefixes ~f:(fun prefix -> String.is_prefix s ~prefix) with
  | None -> s
  | Some prefix -> (
      let rest = String.drop_prefix s (String.length prefix) in
      match String.rsplit2 rest ~on:'_' with
      | Some (b, n)
        when (not (String.is_empty b))
             && (not (String.is_empty n))
             && String.for_all n ~f:Char.is_digit ->
          binder_base b
      | _ -> s)

(* [binder names x]: the name a binder's variable [x] is printed under, the
   same one at every occurrence (the binder is named before its body is
   printed, so every occurrence in the body finds it in [bound]).

   Why: the reader renames a binder's variable apart, [x] to [unif_x_<n>], so
   a printer that wrote the variable as it is grew a prefix at every print ->
   read -> print round ([unif_r2_3], then [unif_unif_r2_3_7], ...), and no
   problem with a binder printed as the same text twice.

   Contract.  Assumes [taken] already holds every name the problem prints as
   it is (the second pass of [str_of], [str_of_list]).  Guarantees: the result
   is an identifier of the lexer; it is [binder_base x] (or ["r"] when that is
   no identifier) followed by as few primes as make it a name that no name
   printed as it is ([taken]), no renamed identifier ([renamed]) and no other
   binder's variable ([bound_used]) has, so no variable is captured; and
   [binder_base] of the result is the result.  Hence printing what the reader
   reads back gives every binder the name it was printed under -- the
   variable read back is [<prefix><result>_<n>], whose base is that name, and
   that name is still free (the names printed as they are and the renamed
   ones of the first text are the names printed as they are of the second)
   -- so print (read (print p)) = print p for the binders' names: a name
   already given by this function is kept.  The name depends on the
   variable's spelling and the problem's other names only, never on the
   reader's counter. *)
let binder names (Ident.Tvar s) =
  match Hashtbl.find names.bound s with
  | Some s' -> s'
  | None ->
      let base = binder_base s in
      let base = if is_ident base then base else "r" in
      let used c =
        Hashtbl.mem names.taken c
        || Hashtbl.mem names.bound_used c
        || Hashtbl.exists names.renamed ~f:(String.equal c)
      in
      let rec pick c = if used c then pick (c ^ "'") else c in
      let s' = pick base in
      Hashtbl.set names.bound ~key:s ~data:s';
      Hashtbl.set names.bound_used ~key:s' ~data:();
      s'

let str_of_int n =
  if Z.(lt n zero) then sprintf "(- %s)" (Z.to_string (Z.neg n))
  else Z.to_string n

(* a non-negative rational with a decimal point: exact as a decimal when the
   denominator divides a power of ten, a quotient of two literals otherwise *)
let str_of_nonneg_real q =
  let num = Q.num q and den = Q.den q in
  let rec strip k d =
    if Z.(equal (d mod of_int 2) zero) then strip k Z.(d / of_int 2)
    else if Z.(equal (d mod of_int 5) zero) then strip k Z.(d / of_int 5)
    else (k, d)
  in
  if Z.equal den Z.one then Z.to_string num ^ ".0"
  else
    match strip 0 den with
    | _, d when Z.equal d Z.one ->
        (* the least [k] with [den | 10^k] *)
        let rec digits k p = if Z.(equal (p mod den) zero) then k else digits (k + 1) Z.(p * of_int 10) in
        let k = digits 1 (Z.of_int 10) in
        let scaled = Z.(num * pow (of_int 10) k / den) |> Z.to_string in
        let scaled = String.make (max 0 (k + 1 - String.length scaled)) '0' ^ scaled in
        let i = String.length scaled - k in
        String.prefix scaled i ^ "." ^ String.drop_prefix scaled i
    | _ -> sprintf "(%s.0 / %s.0)" (Z.to_string num) (Z.to_string den)

let str_of_real q =
  if Q.(lt q zero) then sprintf "(- %s)" (str_of_nonneg_real (Q.neg q))
  else str_of_nonneg_real q

let str_of_sort = function
  | T_int.SInt -> "int"
  | T_real.SReal -> "real"
  | T_bool.SBool -> "bool"
  | s -> refuse "the sort %s has no syntax in .qhes" (Term.str_of_sort s)

let str_of_bounds names params =
  String.concat_map_list ~sep:" " params ~f:(fun (x, s) ->
      sprintf "(%s : %s)" (ident names x) (str_of_sort s))

let rec str_of_term names t =
  let term = str_of_term names in
  let bin op a b = sprintf "(%s %s %s)" (term a) op (term b) in
  match t with
  | Term.Var (x, _, _) -> ident names x
  | FunApp (T_int.Int n, [], _) -> str_of_int n
  | FunApp (T_real.Real q, [], _) -> str_of_real q
  | FunApp ((T_int.Add | T_real.RAdd | T_num.NAdd _), [ a; b ], _) -> bin "+" a b
  | FunApp ((T_int.Sub | T_real.RSub | T_num.NSub _), [ a; b ], _) -> bin "-" a b
  | FunApp ((T_int.Mul | T_real.RMul | T_num.NMul _), [ a; b ], _) -> bin "*" a b
  | FunApp ((T_real.RDiv | T_int.Div Value.Truncated), [ a; b ], _) -> bin "/" a b
  | FunApp (T_num.NDiv (_, Value.Truncated), [ a; b ], _) -> bin "/" a b
  | FunApp ((T_int.Rem Value.Truncated | T_num.NRem (_, Value.Truncated)), [ a; b ], _) ->
      bin "%" a b
  | FunApp ((T_int.Neg | T_real.RNeg | T_num.NNeg _), [ a ], _) ->
      sprintf "(- %s)" (term a)
  | FunApp (T_bool.IfThenElse, [ c; a; b ], _) ->
      sprintf "(if %s then %s else %s)"
        (str_of_formula names (Formula.of_bool_term c))
        (term a) (term b)
  | FunApp (FVar (Ident.Tvar ("max" | "min" as op), _, _), args, _) when not (List.is_empty args) ->
      sprintf "(%s %s)" op (String.concat_map_list ~sep:" " args ~f:term)
  | FunApp (FVar (Ident.Tvar "unif", _, _), _, _) -> (
      match Unif.let_unif t with
      | Some (r, body) ->
          let r = binder names r in
          sprintf "(unif %s. %s)" r (term body)
      | None -> refuse "the integral %s has no syntax in .qhes" (Term.str_of t))
  | FunApp (FVar (Ident.Tvar f, _, _), _, _)
    when String.is_prefix f ~prefix:"draw_" && Moments.is_draw t -> (
      match Moments.let_draw t with
      | Some (d, params, z, body) ->
          (* the bound variable's sort is written when it is not the
             reader's default, real: a sample a pGCL program assigns to an
             integer variable is an integer, and read back as a real it made
             the body ill-sorted *)
          let sort =
            match t with
            | FunApp (_, FunApp (T_array.ALambda ((_, s), _), _, _) :: _, _)
              when not (Term.is_real_sort s) ->
                " : " ^ str_of_sort s
            | _ -> ""
          in
          let z = binder names z in
          sprintf "(draw %s%s ~ %s(%s). %s)" z sort d
            (String.concat_map_list ~sep:", " params ~f:term) (term body)
      | None -> refuse "the draw %s has no syntax in .qhes" (Term.str_of t))
  | FunApp (FVar (Ident.Tvar "sup", _, _), _, _) -> (
      match StochBinders.let_sup t with
      | Some (z, body) ->
          let z = binder names z in
          sprintf "(sup %s. %s)" z (term body)
      | None -> refuse "the supremum %s has no syntax in .qhes" (Term.str_of t))
  | FunApp (FVar (Ident.Tvar "inf", _, _), _, _) -> (
      match StochBinders.let_inf t with
      | Some (z, lo, hi, body) ->
          let z = binder names z in
          sprintf "(inf %s in [%s, %s]. %s)" z (term lo)
            (term hi) (term body)
      | None -> refuse "the infimum %s has no syntax in .qhes" (Term.str_of t))
  | FunApp (FVar (Ident.Tvar "rnd", _, _), _, _) -> (
      match StochBinders.let_rnd t with
      | Some (z, lo, hi, density, body) ->
          let z = binder names z in
          sprintf "(rnd %s in [%s, %s] ~ (%s). %s)" z (term lo)
            (term hi) (term density) (term body)
      | None -> refuse "the expectation %s has no syntax in .qhes" (Term.str_of t))
  | FunApp (FVar (f, _, _), [], _) -> ident names f
  | FunApp (FVar (f, _, _), args, _) ->
      sprintf "(%s %s)" (ident names f) (String.concat_map_list ~sep:" " args ~f:term)
  | FunApp (T_irb.IntToReal, [ a ], _) -> sprintf "real(%s)" (term a)
  | FunApp (T_irb.RealToInt, _, _) ->
      refuse "the conversion %s has no syntax in .qhes, which converts int to real only"
        (Term.str_of t)
  | _ -> refuse "the term %s has no syntax in .qhes" (Term.str_of t)

and str_of_formula names phi =
  let formula = str_of_formula names in
  match phi with
  | Formula.Atom (Atom.True _, _) -> "true"
  | Atom (False _, _) -> "false"
  | Atom (App (Predicate.Psym sym, [ a; b ], _), _) ->
      let op =
        match sym with
        | T_int.Leq | T_real.RLeq | T_num.NLeq _ -> "<="
        | T_int.Geq | T_real.RGeq | T_num.NGeq _ -> ">="
        | T_int.Lt | T_real.RLt | T_num.NLt _ -> "<"
        | T_int.Gt | T_real.RGt | T_num.NGt _ -> ">"
        | T_bool.Eq -> "="
        | T_bool.Neq -> "!="
        | _ -> refuse "the atom %s has no syntax in .qhes" (Formula.str_of phi)
      in
      sprintf "%s %s %s" (str_of_term names a) op (str_of_term names b)
  | UnaryOp (Not, phi, _) -> sprintf "!(%s)" (formula phi)
  | BinaryOp (And, a, b, _) -> sprintf "(%s /\\ %s)" (formula a) (formula b)
  | BinaryOp (Or, a, b, _) -> sprintf "(%s \\/ %s)" (formula a) (formula b)
  | BinaryOp (Imply, a, b, _) -> sprintf "(%s => %s)" (formula a) (formula b)
  | BinaryOp (Iff, a, b, _) -> sprintf "(%s <=> %s)" (formula a) (formula b)
  | Bind (((Forall | Exists) as binder), params, body, _) ->
      sprintf "(%s %s. %s)"
        (match binder with Forall -> "forall" | _ -> "exists")
        (str_of_bounds names params) (formula body)
  | _ -> refuse "the formula %s has no syntax in .qhes" (Formula.str_of phi)

let str_of_formulas names = String.concat_map_list ~sep:", " ~f:(str_of_formula names)

(* [?body] is the body's text when it is not [pred.body]'s (a vector of
   bodies, [str_of_list]) *)
let str_of_pred ?body names (pred : Pred.t) =
  let fix =
    match pred.kind with
    | Predicate.Mu -> "=mu"
    | Nu -> "=nu"
    | MuOrNu ->
        refuse "the equation of %s is neither a least nor a greatest fixpoint"
          (Ident.name_of_tvar pred.name)
  in
  sprintf "%s %s : real%s%s%s %s\n  %s;"
    (ident names pred.name)
    (str_of_bounds names pred.args)
    (if List.is_empty pred.annots then ""
     else " | " ^ str_of_formulas names pred.annots)
    (match pred.cert with
     | None -> ""
     | Some t -> " certificate " ^ str_of_term names t)
    (if List.is_empty pred.arg_constrs then ""
     else " requires " ^ str_of_formulas names pred.arg_constrs)
    fix
    (match body with Some b -> b | None -> str_of_term names pred.body)

let str_of_app names name args =
  if List.is_empty args then ident names name
  else
    sprintf "%s %s" (ident names name)
      (String.concat_map_list ~sep:" " args ~f:(str_of_term names))

(* [?bound] is the bound's text when it is not [check.bound]'s (a vector of
   bounds, [str_of_list]) *)
let str_of_query ?bound names = function
  | Problem.Check check ->
      let op =
        match (check.kind, check.strict) with
        | UB, false -> "<="
        | UB, true -> "<"
        | LB, false -> ">="
        | LB, true -> ">"
      in
      let atom =
        sprintf "%s %s %s"
          (str_of_app names check.name check.args)
          op
          (match bound with
          | Some b -> b
          | None -> str_of_term names check.bound)
      in
      (* [forall xs. left => atom], [forall xs. atom] without an antecedent,
         then [exists ps [s.t. phi] .] before it for existential parameters.
         The closing [.] of [s.t. phi] follows a space: the reader lexes an
         integer literal followed by [.] ([p <= 1.]) as one real literal. *)
      let univ =
        if List.is_empty check.params && Option.is_none check.left then atom
        else
          sprintf "forall %s. %s"
            (str_of_bounds names check.params)
            (match check.left with
            | None -> atom
            | Some left -> sprintf "%s => %s" (str_of_formula names left) atom)
      in
      if not (Problem.has_eparams check) then univ
      else
        sprintf "%s .\n%s"
          (String.concat ~sep:" "
          @@ List.filter ~f:(Fn.non String.is_empty)
               [
                 "exists";
                 str_of_bounds names check.eparams;
                 (if Formula.is_true check.econstr then ""
                  else "s.t. " ^ str_of_formula names check.econstr);
               ])
          univ
  | Finite f ->
      let atom = sprintf "%s < oo" (str_of_app names f.name f.args) in
      if List.is_empty f.params && Option.is_none f.left then atom
      else
        sprintf "forall %s. %s => %s"
          (str_of_bounds names f.params)
          (match f.left with
          | None -> "true"
          | Some left -> str_of_formula names left)
          atom
  | DistCheck dist ->
      sprintf "dist (%s) ensures %s -> (%s)"
        (str_of_app names dist.name dist.args)
        (str_of_bounds names dist.params)
        (str_of_formula names dist.bound)

let render names (qfl : Problem.t) =
  if List.is_empty qfl.preds then
    refuse "a problem without equations has no syntax in .qhes";
  sprintf "%s\nwhere\n%s\n"
    (str_of_query names qfl.query)
    (String.concat_map_list ~sep:"\n" qfl.preds ~f:(str_of_pred names))

(* Printed twice: the first pass records every name printed as it is, so that
   the second gives a renamed identifier and a binder's variable a name no
   other one has.  [fresh_names ()] is an empty naming; the second pass takes
   the first's [taken] and nothing else, so that its renamings and binder
   names are chosen against the complete set of names printed as they are. *)
let fresh_names () =
  {
    taken = Hashtbl.create (module String);
    renamed = Hashtbl.create (module String);
    next = 0;
    alias = no_alias ();
    bound = Hashtbl.create (module String);
    bound_used = Hashtbl.create (module String);
  }

let str_of (qfl : Problem.t) =
  let first = fresh_names () in
  ignore (render first qfl : string);
  render { (fresh_names ()) with taken = first.taken } qfl

(* [rename_functions ren qfl]: [qfl] with every function name [f] in the
   domain of [ren] replaced by [ren f], at its equation and at every
   application (in bodies, annotations, argument constraints, certificates and
   the query).  Requires [ren] injective and its range disjoint from the names
   [qfl] keeps, so that no two functions are merged; [qfl] when [ren] is
   empty. *)
let rename_functions ren (qfl : Problem.t) : Problem.t =
  if Map.Poly.is_empty ren then qfl
  else
    let term = Term.rename ren and formula = Formula.rename ren in
    let name x = Option.value (Map.Poly.find ren x) ~default:x in
    {
      preds =
        List.map qfl.preds ~f:(fun (p : Pred.t) ->
            {
              p with
              name = name p.name;
              body = term p.body;
              annots = List.map p.annots ~f:formula;
              arg_constrs = List.map p.arg_constrs ~f:formula;
              cert = Option.map p.cert ~f:term;
            });
      query =
        (match qfl.query with
        | Check c ->
            Check
              {
                c with
                name = name c.name;
                args = List.map c.args ~f:term;
                left = Option.map c.left ~f:formula;
                bound = term c.bound;
                econstr = formula c.econstr;
              }
        | Finite f ->
            Finite
              {
                f with
                name = name f.name;
                args = List.map f.args ~f:term;
                left = Option.map f.left ~f:formula;
              }
        | DistCheck d ->
            DistCheck
              {
                d with
                name = name d.name;
                args = List.map d.args ~f:term;
                bound = formula d.bound;
              });
    }

(* The vector form of several problems: one problem whose query bound and
   equation bodies may be vectors [[e1; ...; en]], which the reader splits into
   the [n] problems ([Problem.components]: the [i]-th takes the [i]-th element
   of every vector).  [base] is the first problem with its functions' names;
   [bodies] has one entry per equation of [base], [None] where every problem
   has that equation's body and the [n] bodies otherwise; [bounds] likewise
   for the query's bound (always [None] for a query without one). *)
type vector = {
  base : Problem.t;
  bodies : Term.t list option list;
  bounds : Term.t list option;
}

(* [vector_of qfls]: the vector form of [qfls] when there is one, [None]
   otherwise.

   Contract.  [Some v] exactly when [qfls] has [n >= 2] problems with as many
   equations each, the equation names of each problem pairwise distinct and
   none of the first problem's names a parameter or a quantified variable of
   a problem whose function it renames (no capture), and,
   after the [i]-th problem's [j]-th function is renamed to the first
   problem's [j]-th ([rename_functions]), every problem prints (under one
   naming) as the first does except in equation bodies and the query's bound,
   and at least one body or the bound differs between two problems.  This is
   the shape of the components of a pGCL query with a vector of
   post-expectations and bounds: one system of equations, the
   post-expectation's body and the bound differing per component.  A position
   whose [n] texts are equal is a scalar ([None]), one where two differ is a
   vector of the [n] renamed terms.  Why it reads back as [qfls]: the reader
   gives one problem per index of the vectors, all of length [n], replacing
   every vector by its [i]-th element and keeping every scalar, so its [i]-th
   problem has the first problem's text everywhere except at the vector
   positions, where it has the [i]-th problem's renamed body or bound, and
   that is the [i]-th problem's text, up to the renaming of its functions.
   Read back, the problems name their functions alike and differ exactly at
   the vector positions, so the same form is chosen again and the same text
   printed. *)
let vector_of (qfls : Problem.t list) : vector option =
  match qfls with
  | [] | [ _ ] -> None
  | first :: _ ->
      let m = List.length first.preds in
      let distinct (qfl : Problem.t) =
        not
          (List.contains_dup
             (List.map qfl.preds ~f:(fun (p : Pred.t) -> Ident.name_of_tvar p.name))
             ~compare:String.compare)
      in
      if
        not
          (List.for_all qfls ~f:(fun (qfl : Problem.t) ->
               List.length qfl.preds = m && distinct qfl))
      then None
      else
        (* the [i]-th problem with its functions renamed to the first's,
           [None] when a target name is a parameter or a quantified variable
           of the [i]-th problem (the renaming would capture it) *)
        let renamed =
          List.map qfls ~f:(fun (qfl : Problem.t) ->
              let ren =
                List.fold2_exn qfl.preds first.preds ~init:Map.Poly.empty
                  ~f:(fun acc (p : Pred.t) (p1 : Pred.t) ->
                    if Ident.tvar_equal p.name p1.name then acc
                    else Map.Poly.set acc ~key:p.name ~data:p1.name)
              in
              let variables =
                List.concat_map qfl.preds ~f:(fun (p : Pred.t) -> List.map p.args ~f:fst)
                @ List.map ~f:fst
                    (match qfl.query with
                    | Check c -> c.params @ c.eparams
                    | Finite f -> f.params
                    | DistCheck d -> d.params)
              in
              if
                List.exists variables ~f:(fun x ->
                    Map.Poly.exists ren ~f:(Ident.tvar_equal x))
              then None
              else Some (rename_functions ren qfl))
        in
        match Option.all renamed with
        | None -> None
        | Some renamed ->
            let bound_of (qfl : Problem.t) =
              match qfl.query with Check c -> Some c.bound | Finite _ | DistCheck _ -> None
            in
            let first_bound = bound_of first in
            (* per problem: the text of everything but bodies and bound, the
               bodies' texts and the bound's text *)
            let texts names =
              List.map renamed ~f:(fun (qfl : Problem.t) ->
                  let shape =
                    List.map2_exn qfl.preds first.preds ~f:(fun p (p1 : Pred.t) ->
                        str_of_pred names { p with body = p1.body })
                    @ [
                        str_of_query names
                          (match (qfl.query, first_bound) with
                          | Check c, Some b -> Check { c with bound = b }
                          | q, _ -> q);
                      ]
                  in
                  ( shape,
                    List.map qfl.preds ~f:(fun (p : Pred.t) -> str_of_term names p.body),
                    Option.map (bound_of qfl) ~f:(str_of_term names) ))
            in
            let pass = fresh_names () in
            ignore (texts pass : _ list);
            let texts = texts { (fresh_names ()) with taken = pass.taken } in
            let shape1, _, _ = List.hd_exn texts in
            if
              not
                (List.for_all texts ~f:(fun (shape, _, _) ->
                     List.equal String.equal shape shape1))
            then None
            else
              let column texts terms =
                match texts with
                | t :: rest when List.for_all rest ~f:(String.equal t) -> None
                | _ -> Some terms
              in
              let bodies =
                List.mapi first.preds ~f:(fun j _ ->
                    column
                      (List.map texts ~f:(fun (_, bodies, _) -> List.nth_exn bodies j))
                      (List.map renamed ~f:(fun (qfl : Problem.t) ->
                           (List.nth_exn qfl.preds j).body)))
              in
              let bounds =
                match first_bound with
                | None -> None
                | Some _ ->
                    column
                      (List.filter_map texts ~f:(fun (_, _, b) -> b))
                      (List.filter_map renamed ~f:bound_of)
              in
              if Option.is_none bounds && List.for_all bodies ~f:Option.is_none then None
              else Some { base = first; bodies; bounds }

(* the vector form's text: the base problem with each vector printed
   [[e1; ...; en]], after a comment saying how it splits *)
let render_vector names (v : vector) =
  let n =
    match (v.bounds, List.find_map v.bodies ~f:Fn.id) with
    | Some ts, _ | None, Some ts -> List.length ts
    | None, None -> assert false (* [vector_of] returns no vector-free form *)
  in
  let vec ts = sprintf "[%s]" (String.concat_map_list ~sep:"; " ts ~f:(str_of_term names)) in
  sprintf "// %d problems: the i-th takes the i-th element of every vector\n%s\nwhere\n%s\n" n
    (str_of_query ?bound:(Option.map v.bounds ~f:vec) names v.base.query)
    (String.concat_map_list ~sep:"\n" (List.zip_exn v.base.preds v.bodies)
       ~f:(fun (p, body) -> str_of_pred ?body:(Option.map body ~f:vec) names p))

(* Several problems in one text.  When they have a vector form ([vector_of]:
   one system of equations, differing only in equation bodies and the query's
   bound, as the components of a pGCL query with a vector of
   post-expectations do), it is printed: one query and one system, with
   [[e1; ...; en]] at the positions that differ, the form hand-written files
   use for such problems.  Otherwise the reader's other form for several
   problems, [Q1; ...; Qn where E], gives each query the whole system [E], so
   the problems are printed as several queries of one system.  Each query is
   preceded by a [// component i of n] comment.  [E] is the problems' common
   system when every problem has the same one (as printed); otherwise it is
   the concatenation of their systems, in order, each problem's own functions
   renamed apart from the others' ([alias]) when two problems name a function
   alike (the components of a problem with vectors, [Problem.components], name
   theirs alike with different bodies).  So the [i]-th problem read back is
   the [i]-th problem given, up to the renaming of identifiers [str_of]
   makes, plus the other problems' equations, none of which its own query or
   equations apply: a function's least or greatest solution depends only on
   the equations it reaches, in their relative order, which the
   concatenation keeps, so its query has the same answer.  Reading the text
   and printing it again gives the same text: the problems read back share
   one system.  Problems without equations are refused (the format has no
   syntax for them).  One problem is printed as [str_of] prints it. *)
let str_of_list (qfls : Problem.t list) =
  match qfls with
  | [] -> refuse "an empty list of problems has no syntax in .qhes"
  | [ qfl ] -> str_of qfl
  | _ -> (
      List.iter qfls ~f:(fun (qfl : Problem.t) ->
          if List.is_empty qfl.preds then
            refuse "a problem without equations has no syntax in .qhes");
      match vector_of qfls with
      | Some v ->
          let first = fresh_names () in
          ignore (render_vector first v : string);
          render_vector { (fresh_names ()) with taken = first.taken } v
      | None ->
          let n = List.length qfls in
          let shared =
            let scratch = fresh_names () in
            let system (qfl : Problem.t) =
              String.concat_map_list ~sep:"\n" qfl.preds ~f:(str_of_pred scratch)
            in
            let first = system (List.hd_exn qfls) in
            List.for_all (List.tl_exn qfls) ~f:(fun qfl -> String.equal first (system qfl))
          in
          let render_list names aliases =
            let in_component i f =
              names.alias <- List.nth_exn aliases i;
              let s = f () in
              names.alias <- no_alias ();
              s
            in
            let queries =
              List.mapi qfls ~f:(fun i (qfl : Problem.t) ->
                  sprintf "// component %d of %d\n%s" (i + 1) n
                    (in_component i (fun () -> str_of_query names qfl.query)))
            in
            let equations =
              if shared then List.map (List.hd_exn qfls).preds ~f:(str_of_pred names)
              else
                List.concat_mapi qfls ~f:(fun i (qfl : Problem.t) ->
                    in_component i (fun () -> List.map qfl.preds ~f:(str_of_pred names)))
            in
            sprintf "%s\nwhere\n%s\n"
              (String.concat ~sep:";\n" queries)
              (String.concat ~sep:"\n" equations)
          in
          let unaliased = List.init n ~f:(fun _ -> no_alias ()) in
          let first = fresh_names () in
          ignore (render_list first unaliased : string);
          let clash =
            (not shared)
            &&
            let names =
              List.concat_map qfls ~f:(fun (qfl : Problem.t) ->
                  List.map qfl.preds ~f:(fun (p : Pred.t) -> Ident.name_of_tvar p.name)
                  |> List.dedup_and_sort ~compare:String.compare)
            in
            List.contains_dup names ~compare:String.compare
          in
          let aliases =
            if not clash then unaliased
            else
              (* the [i]-th problem's function [f] is printed [f_i] (or [f_i_],
                 ...), a name no identifier of any problem has and no other
                 alias takes *)
              List.mapi qfls ~f:(fun i (qfl : Problem.t) ->
                  let alias = no_alias () in
                  List.iter qfl.preds ~f:(fun (p : Pred.t) ->
                      let s = Ident.name_of_tvar p.name in
                      let base = if is_ident s then s else "f" in
                      let rec pick c =
                        if Hashtbl.mem first.taken c then pick (c ^ "_") else c
                      in
                      let c = pick (sprintf "%s_%d" base (i + 1)) in
                      Hashtbl.set first.taken ~key:c ~data:();
                      Hashtbl.set alias ~key:s ~data:c);
                  alias)
          in
          render_list { (fresh_names ()) with taken = first.taken } aliases)
