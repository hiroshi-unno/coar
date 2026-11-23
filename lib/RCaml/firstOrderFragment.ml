(* Whether a program lies in the first-order fragment in which a program with
   no refinement typing is unsafe.

   Why a refutation is evidence there.  The constraint solver's refutation
   says that no interpretation of the predicate variables satisfies the
   constraints (an [unsat] of any backend means this, whatever language the
   refinements are drawn from).  Read contrapositively, it is evidence of a
   failing run wherever the constraints are *complete* for the program: a
   program that cannot fail has a solution.  For the programs admitted here
   one is given by the reachable configurations: each refinement predicate
   of a value is read as the set of values (with the variables in scope) the
   value takes in some run, the predicate of a function's argument as the
   arguments it is called with, the predicate of its result as its
   input-output relation over them.  That reading satisfies every constraint
   when (i) every predicate takes as arguments every variable the rest of the
   evaluation can depend on -- RCaml's templates take every variable in scope
   that is not a function (a unit has one value and is dropped), so this
   asks that no variable be a function, a reference or a value holding one;
   (ii) a function's behaviour is a function of its arguments and of the
   variables in scope at its definition, so that one input-output relation
   serves every call -- true of a first-order function, false of a
   function-typed parameter, whose refinement is shared by every closure
   passed there and cannot see their environments (Unno, Terauchi and
   Kobayashi, POPL 2013, Fig. 3, are safe programs with no typing for this
   reason); (iii) each construct is encoded without abstraction: integer
   arithmetic as mathematical integers with OCaml's truncating [/] and [mod],
   whose zero divisor is an obligation (an escaping [Division_by_zero] is a
   failure, and no handler is admitted that could catch it), a tuple as an
   SMT tuple, a variant value as a term of an SMT algebraic datatype whose
   constructors are the declaration's, a [match] as the equation between the
   scrutinee and the case's constructor term together with the negations of
   the earlier cases.  The refinement predicates RCaml adds for a datatype's
   type parameters (one per instance, shared by all the elements) can be read
   as [true]: a value's own predicate already carries the whole term.  Floats
   are excluded since RCaml reads them as reals, under which a program that
   is safe in IEEE arithmetic can be refuted; references because one
   refinement covers every value a cell ever holds.  Integers are
   mathematical, as for every answer RCaml gives.

   What is admitted, program-wide:
   - structure items: value definitions (a [let rec] only of functions),
     top-level expressions, declarations of variant types (see below), the
     [[@@@assert]] / [[@@@check]] annotations, and the relational
     [[@@@property]] / [[@@@chc]] annotations; no exception, external,
     module or open item and no other annotation (an [[@@@rtype]] assumes a
     type, [[@@@constraints]] and [[@@@smtlib2]] add constraints, a
     [[@@@mode]] changes what a property means, a [[@@@lemma]] is used once
     proved), no annotation payload mentioning [/] or [mod] (in a formula
     those are SMT-LIB's total operations, whose value at a zero divisor is
     unspecified), and no attribute on an expression, pattern or binding
     except the compiler's own (an [[@annot]] is a type the program is checked
     against and assumed at, so a too strong one makes a safe program
     untypable; a [[@copy]] label restricts a graph);
   - types: [int], [bool], [unit], tuples (unlabelled) of admitted types,
     and instances at admitted types of [list], [option] and the variant
     types the program declares, a declaration being admitted when it has no
     manifest, no GADT result and no inline record, and its constructors'
     arguments are admitted with the type parameters standing for admitted
     types; no type variable, so no polymorphic definition;
   - every expression, pattern and parameter has an admitted type, except a
     function definition (the right-hand side of a [let], possibly curried),
     whose type is [t1 -> ... -> tn -> t] over admitted types: so no
     parameter has a function type, and since a function is never passed,
     returned from a conditional, stored in data, partially applied (an
     application's type must be admitted) or bound to a variable except by
     its own definition, every application calls a known definition;
   - expressions: variables, integer, boolean and unit constants, [let],
     constructor applications, tuples, applications of a defined function or
     of [+ - * / mod ~- = <> < > <= >= && || not] from [Stdlib], [if],
     sequencing, [assert], and [match] with no effect or exception case;
   - patterns: [_], variables, constants, constructors, tuples, aliases and
     or-patterns.
   Everything else -- records, references, arrays, exceptions, effects,
   loops, floats, strings, polymorphism -- is outside.

   The check is syntactic and decides only the program's shape; the
   completeness argument above is argued, not proved over the constraint
   generator's rules (an open proof obligation), and the caller checks the
   constraint side itself (no temporal effect, every predicate of ordinary
   kind over admitted sorts). *)

open Core
open Typedtree

exception Outside of string

let where (loc : Location.t) =
  sprintf "%s:%d" loc.loc_start.pos_fname loc.loc_start.pos_lnum

let outside loc fmt =
  ksprintf (fun s -> raise (Outside (sprintf "%s at %s" s (where loc)))) fmt

(* the compiler's attributes, which do not change what a program means *)
let compiler_attribute name =
  String.is_prefix name ~prefix:"ocaml."
  || List.mem
       [
         "warning";
         "warnerror";
         "alert";
         "deprecated";
         "inline";
         "inlined";
         "tail_mod_cons";
         "unrolled";
         "specialise";
         "specialised";
         "local";
         "poll";
       ]
       name ~equal:String.equal

let attributes loc (attrs : Parsetree.attributes) =
  List.iter attrs ~f:(fun (a : Parsetree.attribute) ->
      if not (compiler_attribute a.attr_name.txt) then
        outside loc "the attribute [@%s]" a.attr_name.txt)

let str_of_type ty = Format.asprintf "%a" Printtyp.type_expr ty

let is_predef_base p =
  Path.same p Predef.path_int
  || Path.same p Predef.path_bool
  || Path.same p Predef.path_unit

(* [p] names a variant type the program declares: a top-level declaration
   of this file has a path [Pident] (a library's type is a [Pdot]), and every
   declaration item was checked by [declarations] below, which refuses the
   whole program when one is not admitted; a later declaration of the same
   name hides an earlier one in OCaml and is a different path.  The built-in
   variants reached here ([list], [option]) are admitted anyway. *)
let declared_variant env p =
  match p with
  | Path.Pident _ -> (
      try
        match (Env.find_type p env).type_kind with
        | Types.Type_variant _ -> true
        | _ -> false
      with exn_ when not (Common.Timer.is_async exn_) -> false)
  | _ -> false

(* [ty] is admitted (see the header); [params] are the type variables that
   stand for admitted types (a declaration's parameters), empty elsewhere,
   so that a type variable in an expression's type is refused; [group] are
   the types of the declaration group being checked, admitted inside it *)
let rec admitted ?(params = []) ?(group = []) env ty =
  match Types.get_desc (Ctype.expand_head env ty) with
  | Tvar _ ->
      List.exists params ~f:(fun p -> Types.eq_type p ty)
      || List.exists params ~f:(fun p ->
          Types.eq_type (Ctype.expand_head env p) (Ctype.expand_head env ty))
  | Ttuple tys ->
      List.for_all tys ~f:(fun (label, ty) ->
          Option.is_none label && admitted ~params ~group env ty)
  | Tconstr (p, [], _) when is_predef_base p -> true
  | Tconstr (p, args, _) ->
      (Path.same p Predef.path_list
      || Path.same p Predef.path_option
      || List.exists group ~f:(Path.same p)
      || declared_variant env p)
      && List.for_all args ~f:(admitted ~params ~group env)
  | _ -> false

(* [t1 -> ... -> tn -> t] over the admitted types, n >= 1 *)
let is_first_order_function env ty =
  let rec result ty =
    admitted env ty
    ||
    match Types.get_desc (Ctype.expand_head env ty) with
    | Tarrow (Asttypes.Nolabel, a, r, _) -> admitted env a && result r
    | _ -> false
  in
  match Types.get_desc (Ctype.expand_head env ty) with
  | Tarrow (Asttypes.Nolabel, a, r, _) -> admitted env a && result r
  | _ -> false

let check_type loc env ty =
  if not (admitted env ty) then
    outside loc
      "a value of type %s (only int, bool, unit, tuples and variant types over \
       them are admitted)"
      (str_of_type ty)

(* the [Stdlib] operators admitted applied *)
let admitted_operator name =
  List.mem
    [
      "+";
      "-";
      "*";
      "/";
      "mod";
      "\\#mod";
      "~-";
      "=";
      "<>";
      "<";
      ">";
      "<=";
      ">=";
      "&&";
      "||";
      "not";
    ]
    name ~equal:String.equal

(* a constructor of an admitted variant type, applied or matched *)
let constructor loc (cd : Data_types.constructor_description) =
  if cd.cstr_generalized || not (List.is_empty cd.cstr_existentials) then
    outside loc "the GADT constructor %s" cd.cstr_name;
  if Option.is_some cd.cstr_inlined then
    outside loc "the constructor %s with an inline record" cd.cstr_name

let rec value_pat (p : pattern) =
  attributes p.pat_loc p.pat_attributes;
  check_type p.pat_loc p.pat_env p.pat_type;
  match p.pat_desc with
  | Tpat_any | Tpat_var _ | Tpat_constant _ -> ()
  | Tpat_construct (_, cd, ps, None) ->
      constructor p.pat_loc cd;
      List.iter ps ~f:value_pat
  | Tpat_construct (_, _, _, Some _) ->
      outside p.pat_loc "a constructor pattern with a type annotation"
  | Tpat_tuple ps -> List.iter ps ~f:(fun (_, q) -> value_pat q)
  | Tpat_alias (q, _, _, _, _) -> value_pat q
  | Tpat_or (a, b, _) ->
      value_pat a;
      value_pat b
  | _ -> outside p.pat_loc "a pattern over records, arrays or lazy values"

let rec computation_pat (p : computation general_pattern) =
  match p.pat_desc with
  | Tpat_value v -> value_pat (v :> pattern)
  | Tpat_or (a, b, _) ->
      computation_pat a;
      computation_pat b
  | Tpat_exception _ -> outside p.pat_loc "an exception case"

(* [e] where a value is expected: it has an admitted type and is not a
   function *)
let rec expr (e : expression) =
  attributes e.exp_loc e.exp_attributes;
  check_type e.exp_loc e.exp_env e.exp_type;
  match e.exp_desc with
  | Texp_ident (Path.Pident _, _, _) | Texp_constant (Const_int _) -> ()
  | Texp_constant _ -> outside e.exp_loc "a constant other than an integer"
  | Texp_ident (p, _, _) -> outside e.exp_loc "the value %s" (Path.name p)
  | Texp_construct (_, cd, args) ->
      constructor e.exp_loc cd;
      List.iter args ~f:expr
  | Texp_tuple es -> List.iter es ~f:(fun (_, a) -> expr a)
  | Texp_let (rec_flag, vbs, body) ->
      List.iter vbs ~f:(binding rec_flag);
      expr body
  | Texp_apply (f, args) -> (
      let args =
        List.map args ~f:(function
          | Asttypes.Nolabel, Arg a -> a
          | _, Arg _ -> outside e.exp_loc "a labelled argument"
          | _, Omitted () -> outside e.exp_loc "an omitted argument")
      in
      List.iter args ~f:expr;
      attributes f.exp_loc f.exp_attributes;
      match f.exp_desc with
      | Texp_ident ((Path.Pident _ as p), _, _) ->
          (* a parameter or a let-bound value has an admitted type, so a
             variable of function type is a definition *)
          if not (is_first_order_function f.exp_env f.exp_type) then
            outside f.exp_loc "an application of %s at type %s" (Path.name p)
              (str_of_type f.exp_type)
      | Texp_ident (p, _, _) -> (
          match String.chop_prefix (Path.name p) ~prefix:"Stdlib." with
          | Some op when admitted_operator op -> ()
          | _ -> outside f.exp_loc "an application of %s" (Path.name p))
      | _ -> outside f.exp_loc "an application of a computed function")
  | Texp_ifthenelse (c, t, eo) ->
      expr c;
      expr t;
      Option.iter eo ~f:expr
  | Texp_sequence (a, b) ->
      expr a;
      expr b
  | Texp_assert (a, _) -> expr a
  | Texp_match (s, cases, [], _) ->
      expr s;
      List.iter cases ~f:(fun c ->
          computation_pat c.c_lhs;
          Option.iter c.c_guard ~f:expr;
          expr c.c_rhs)
  | Texp_match _ -> outside e.exp_loc "a match with an effect case"
  | Texp_function _ -> outside e.exp_loc "a function used as a value"
  | _ -> outside e.exp_loc "a construct outside the first-order fragment"

(* a function definition: parameters of admitted types, a body of an
   admitted type (or a further [fun], read as more parameters) *)
and definition (e : expression) =
  attributes e.exp_loc e.exp_attributes;
  if not (is_first_order_function e.exp_env e.exp_type) then
    outside e.exp_loc "a function of type %s" (str_of_type e.exp_type);
  match e.exp_desc with
  | Texp_function (params, body) -> (
      List.iter params ~f:(fun fp ->
          match fp.fp_kind with
          | Tparam_pat p -> (
              match fp.fp_arg_label with
              | Asttypes.Nolabel -> value_pat p
              | _ -> outside fp.fp_loc "a labelled parameter")
          | Tparam_optional_default _ ->
              outside fp.fp_loc "an optional parameter");
      match body with
      | Tfunction_body ({ exp_desc = Texp_function _; _ } as b) -> definition b
      | Tfunction_body b -> expr b
      | Tfunction_cases { cases; attributes = attrs; loc; _ } ->
          attributes loc attrs;
          List.iter cases ~f:(fun c ->
              value_pat c.c_lhs;
              Option.iter c.c_guard ~f:expr;
              expr c.c_rhs))
  | _ -> outside e.exp_loc "a value of function type that is not a [fun]"

and binding rec_flag (vb : value_binding) =
  attributes vb.vb_loc vb.vb_attributes;
  match vb.vb_expr.exp_desc with
  | Texp_function _ ->
      (* the bound name has the function's type; a pattern other than a
         variable would be over a function value *)
      (match vb.vb_pat.pat_desc with
      | Tpat_var _ -> attributes vb.vb_pat.pat_loc vb.vb_pat.pat_attributes
      | _ -> outside vb.vb_pat.pat_loc "a function bound by a pattern");
      definition vb.vb_expr
  | _ -> (
      match rec_flag with
      | Asttypes.Recursive ->
          (* [let rec l = 1 :: l] is a cyclic value, which no term of an
             algebraic datatype denotes *)
          outside vb.vb_loc "a recursive definition of a value"
      | Asttypes.Nonrecursive ->
          value_pat vb.vb_pat;
          expr vb.vb_expr)

(* a group of type declarations: each a variant type with no manifest whose
   constructors take admitted types, the group's parameters standing for
   admitted types and the group's own types admitted (they are entered into
   [group], so a recursive or mutually recursive reference is
   admitted) *)
let declarations env (decls : type_declaration list) =
  let paths = List.map decls ~f:(fun d -> Path.Pident d.typ_id) in
  List.iter decls ~f:(fun d ->
      attributes d.typ_loc d.typ_attributes;
      let td = d.typ_type in
      if Option.is_some td.type_manifest then
        outside d.typ_loc "the type abbreviation %s" d.typ_name.txt;
      match td.type_kind with
      | Types.Type_variant (cds, _) ->
          List.iter cds ~f:(fun (cd : Types.constructor_declaration) ->
              if Option.is_some cd.cd_res then
                outside cd.cd_loc "the GADT constructor %s"
                  (Ident.name cd.cd_id);
              match cd.cd_args with
              | Types.Cstr_tuple tys ->
                  List.iter tys ~f:(fun ty ->
                      if
                        not
                          (admitted ~params:td.type_params ~group:paths env ty)
                      then
                        outside cd.cd_loc
                          "the constructor %s taking a value of type %s"
                          (Ident.name cd.cd_id) (str_of_type ty))
              | Types.Cstr_record _ ->
                  outside cd.cd_loc "the constructor %s with an inline record"
                    (Ident.name cd.cd_id))
      | _ ->
          outside d.typ_loc "the type %s, which is not a variant type"
            d.typ_name.txt)

(* an annotation whose payload is a formula: [/] and [mod] there are
   SMT-LIB's total operations, unspecified at a zero divisor *)
let formula_annotation loc (a : Parsetree.attribute) =
  let text =
    match a.attr_payload with
    | Parsetree.PStr
        [
          {
            pstr_desc =
              Pstr_eval ({ pexp_desc = Pexp_constant { pconst_desc; _ }; _ }, _);
            _;
          };
        ] -> (
        match pconst_desc with
        | Pconst_string (s, _, _) -> s
        | _ ->
            outside loc "the annotation [@@@%s] with no string" a.attr_name.txt)
    | _ -> outside loc "the annotation [@@@%s] with no string" a.attr_name.txt
  in
  let words =
    String.split_on_chars text ~on:[ ' '; '\t'; '\n'; '\r'; '('; ')' ]
  in
  (* the connectives [\/] and [/\] are not divisions *)
  let slashes =
    String.substr_replace_all ~pattern:"\\/" ~with_:""
      (String.substr_replace_all ~pattern:"/\\" ~with_:"" text)
  in
  if String.mem slashes '/' || List.mem words "mod" ~equal:String.equal then
    outside loc "the annotation [@@@%s] mentioning [/] or [mod]" a.attr_name.txt

let item (it : structure_item) =
  match it.str_desc with
  | Tstr_value (rec_flag, vbs) -> List.iter vbs ~f:(binding rec_flag)
  | Tstr_eval (e, attrs) ->
      attributes it.str_loc attrs;
      expr e
  | Tstr_type (_, decls) -> declarations it.str_env decls
  | Tstr_attribute a -> (
      match a.attr_name.txt with
      | "assert" | "check" | "property" | "chc" ->
          formula_annotation it.str_loc a
      | name when compiler_attribute name -> ()
      | name -> outside it.str_loc "the annotation [@@@%s]" name)
  | _ ->
      outside it.str_loc
        "a structure item other than a value definition or a variant type \
         declaration"

(* [Ok ()] when the program [ts] is in the fragment above, else the first
   construct found outside it, with its location.  Total: an exception the
   compiler's type functions raise is a refusal, not a crash. *)
let check (ts : structure) : (unit, string) Result.t =
  try
    List.iter ts.str_items ~f:item;
    Ok ()
  with
  | Outside why -> Error why
  | exn_ when not (Common.Timer.is_async exn_) ->
      Error ("the fragment check failed: " ^ Exn.to_string exn_)

(* whether a sort of the constraints is one the completeness argument covers:
   integers, booleans, tuples of covered sorts, and algebraic (not
   coinductive) datatypes whose constructors take covered sorts.  Reals,
   functions, references, sort variables and uninterpreted sorts are not. *)
let rec admitted_sort ?(seen = []) (s : Ast.LogicOld.Sort.t) =
  let open Ast.LogicOld in
  if Term.is_int_sort s || Term.is_bool_sort s then true
  else
    match s with
    | T_tuple.STuple ss -> List.for_all ss ~f:(admitted_sort ~seen)
    | T_dt.SDT dt ->
        let name = Datatype.name_of dt in
        List.mem seen name ~equal:String.equal
        || Datatype.is_dt dt
           && List.for_all (Datatype.conses_of dt) ~f:(fun cons ->
               List.for_all
                 (Datatype.sorts_of_cons dt cons)
                 ~f:(admitted_sort ~seen:(name :: seen)))
    | _ -> false
