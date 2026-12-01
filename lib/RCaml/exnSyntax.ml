(* OCaml's own exceptions, read as the exception form the RCaml translation
   understands.

   The translation ([MBcgen.fold_expr], [Cgen]) reads an exception as an
   operation whose handler clause takes no continuation (Kawamata et al.,
   POPL 2024, which treats exceptions so): a program declares a closed
   variant [type exn = C1 of ... | ...], an external [raise : exn -> 'a],
   and handles with [match_with] whose [exnc] field has one clause per
   constructor.  [desugar] rewrites a parse tree that uses OCaml's own
   exceptions -- [exception] items, [raise], [raise_notrace], [failwith],
   [invalid_arg], [try ... with] and [match ... with exception ...] -- into
   that form, before the OCaml type checker runs:

   - the closed signature: the program's exception constructors, in the
     order of their [exception] items (an alias [exception C = D] is read as
     [D]), followed by the built-in ones the program names ([Exit],
     [Not_found], [End_of_file], [Division_by_zero], [Failure],
     [Invalid_argument]).  A constructor without a parameter is given one
     [unit] parameter, and every use of it [()] (expression) or [_]
     (pattern): a handler clause is typed under the refinement of its
     parameters, and with none it cannot be seen to be unreachable, so the
     clause of a parameterless exception that a handler can never receive
     would still be checked as if it were taken;
   - one [type exn] declaration, the external [raise], and whatever of the
     handler interface ([eff], [continuation], [handler], [match_with]) the
     program does not declare, are emitted before the first item that needs
     them; the [exception] items are removed.  A program that declares no
     operation gets [type 'a eff = Exn_no_operation of unit], an operation
     nothing performs;
   - [raise (C e)] is kept; [raise e] for any other [e] becomes
     [let v = e in match v with C1 y -> raise (C1 y) | ...], one case per
     constructor, because the translation reads only a constructor
     application as the argument of [raise]; [raise_notrace] is [raise],
     [failwith e] is [raise (Failure e)], [invalid_arg e] is
     [raise (Invalid_argument e)] (each only where the program does not
     define the name itself);
   - [try e with cases] becomes [match_with (fun () -> e) () { retc = (fun r
     -> r); exnc; effc }] where [exnc] has one clause [C y -> M] for every
     constructor [C] of the signature and [M] is the original cases
     restricted to the patterns that can match [C], in their order, followed
     by an explicit re-raise [| _ -> raise (C y)]; when no case can match
     [C], [M] is [raise (C y)], and when the first case that can match is
     unguarded and is [_], a variable, or [C] applied to variables and [_],
     [M] is that case's body alone.  Unwinding through a [try] that does not
     handle an exception is thus a clause that raises it again, outside the
     handler, which is OCaml's further unwinding.  [effc] forwards every
     operation the program declares to the enclosing handler
     ([continue k (perform op)]), or has the one clause of the operation
     nothing performs ([assert false], unreachable);
   - [match e with value cases | exception cases] is the same handler with
     the value cases as [retc]: an exception raised by a value case is not
     caught by the exception cases, as in OCaml;
   - an existing handler's [exnc = raise] (or [Stdlib.raise], or
     [fun e -> raise e]) becomes the explicit re-raise of every constructor.

   Contract.  Assumes: no name of the form [__exn_*] or [Exn_no_operation]
   occurs in the program.  Guarantees: a structure that declares a type
   named [exn] itself (the declared form) or contains none of the constructs
   above is returned physically unchanged (an external with [[@@raises]]
   counts as such a construct, and is refused in the declared form, only
   under [~declared_exceptions:true]); otherwise the result declares
   [exn] exactly once, contains no [exception] item, no [try], no exception
   pattern and no use of [raise_notrace], [failwith] or [invalid_arg] that
   the program did not define, and type-checks in OCaml whenever the input
   does and every exception the input's runs can raise is in the signature.
   Preserves: the items other than [exception] items, in their order, and
   every expression outside a rewritten construct.

   Refused (with [Common.Refusal.Refused], naming the construct and where):
   a local exception ([let exception], or an [exception] item inside a
   module), whose instances a closed type would identify; an exception with
   a record or existential payload; a handler that names [Stack_overflow],
   [Out_of_memory], [Sys.Break] (resources are taken to be unbounded); a let
   binding or a function parameter whose pattern may fail to match, in a
   program that can catch [Match_failure]; a program that also uses OCaml's
   native effect interface; and the
   constructs this rewrite cannot place ([raise] used as a value, an
   [exn] extension, a constructor of the signature that is also a
   constructor of another type).

   Library raises are read as OCaml raises them wherever a handler can catch
   them: in a program with a handler that can catch [Division_by_zero] (a
   case naming it, or a catch-all), every [e1 / e2] and [e1 mod e2] becomes
   [let d = e2 in let n = e1 in if d = 0 then raise (Division_by_zero ())
   else n / d]; in one with a handler that can catch [Invalid_argument],
   every [Random.int e] becomes [let k = e in if k <= 0 || k > 2^30 - 1 then
   raise (Invalid_argument "Random.int") else Random.int k].  Elsewhere the reading
   without handlers stays: the divisor's precondition, whose failure means
   what an escaping [Division_by_zero] means, and [Random.int]'s model.

   The failures of [assert] and of a match are read the same way: in a
   program with a handler that can catch [Assert_failure], every [assert e]
   becomes [if e then () else raise (Assert_failure (file, line, column))]
   ([assert false] the raise alone), and in one with a handler that can
   catch [Match_failure], every [match] and [function] whose last case is
   not an unguarded variable or [_] gets the case [_ -> raise
   (Match_failure (file, line, column))]; the property checked of such a
   program is that no exception escapes.  Elsewhere a failed [assert] and a
   match that falls through stay failures, which is what the escaping
   exception means.

   An exception escaping a top-level item is a failure, as before, by the
   handler the top-level reading puts around such an item.

   Externals that raise ([desugar ~declared_exceptions:true]): a top-level
   external carrying [[@@raises E1, ..., En]] (constructors the program
   declares or built-in ones) has every call [f a1 ... an], [n] its written
   unlabelled arity, read as [let r = f a1 ... an in if c () then raise (E1
   p) else ... else r], where each [c ()] is a fresh oracle choice and [p] a
   payload chosen by an oracle of the payload's type; any other use of [f]
   is its eta-expansion, so a partial application raises when it is
   completed, as OCaml's would.  A program whose only use of exceptions is
   such an external is rewritten too, and the listed built-in exceptions
   enter the signature.  Refused: [[@@raises]] on an external whose written
   type is not an arrow or has a labelled argument, whose name the program
   binds again, or in a program that declares its own [exn]; a listed name
   that is not an exception of the program or a built-in one.  Without
   [~declared_exceptions:true] the attribute is not read, and it never
   counts as a use of the constructors it names. *)

open Parsetree

let refuse loc fmt =
  Format.kasprintf
    (fun msg ->
      Common.Refusal.refuse "[exceptions] %s: %s"
        (Format.asprintf "%a" Location.print_loc loc)
        msg)
    fmt

(* fresh names need only be distinct within one rewritten program, and the
   rewrite runs in the front end before any solver domain exists *)
let counter = Atomic.make 0 (* global-ok: process-wide fresh-name supply *)

let fresh prefix =
  let n = Atomic.fetch_and_add counter 1 + 1 in
  Printf.sprintf "__exn_%s%d" prefix n

(* the path of a long identifier with a leading [Stdlib] removed *)
let path_of lid =
  match Longident.flatten lid with "Stdlib" :: rest -> rest | p -> p

let lid ?(loc = Location.none) s = Location.mkloc (Longident.Lident s) loc

(* the built-in exceptions read as constructors of the signature, with the
   text of their payload types ([Assert_failure] and [Match_failure] carry one
   tuple, the file, line and column of the failing construct, as in OCaml) *)
let builtins =
  [
    ("Exit", []);
    ("Not_found", []);
    ("End_of_file", []);
    ("Division_by_zero", []);
    ("Failure", [ "string" ]);
    ("Invalid_argument", [ "string" ]);
    ("Assert_failure", [ "string * int * int" ]);
    ("Match_failure", [ "string * int * int" ]);
  ]

(* built-in exceptions a handler may not name, and why *)
let refused_builtins =
  [
    ([ "Stack_overflow" ], "resources are taken to be unbounded");
    ([ "Out_of_memory" ], "resources are taken to be unbounded");
    ([ "Sys"; "Break" ], "resources are taken to be unbounded");
    ([ "Sys_error" ], "it is not supported");
    ([ "Undefined_recursive_module" ], "it is not supported");
    ([ "Sys_blocked_io" ], "it is not supported");
  ]

let raise_family = [ "raise"; "raise_notrace"; "failwith"; "invalid_arg" ]

(* An external's [[@@raises E1, ..., En]] names constructors without using
   them: the scans below read the program without it, and the rewrite
   leaves it as written. *)
let is_raises_attribute a = a.attr_name.txt = "raises"

let without_raises_attribute si =
  match si.pstr_desc with
  | Pstr_primitive vd when List.exists is_raises_attribute vd.pval_attributes ->
      {
        si with
        pstr_desc =
          Pstr_primitive
            {
              vd with
              pval_attributes =
                List.filter (fun a -> not (is_raises_attribute a)) vd.pval_attributes;
            };
      }
  | _ -> si

(* --- what the program declares -------------------------------------- *)

type info = {
  ctors : string list;  (** constructors of the program's own types *)
  values : string list;  (** values the program defines at top level *)
  declares_exn : bool;
}

let info_of (str : structure) =
  let ctors = ref [] and declares_exn = ref false in
  let open Ast_iterator in
  let it =
    {
      default_iterator with
      type_declaration =
        (fun it d ->
          if d.ptype_name.txt = "exn" then declares_exn := true;
          (match d.ptype_kind with
          | Ptype_variant cds ->
              List.iter (fun cd -> ctors := cd.pcd_name.txt :: !ctors) cds
          | _ -> ());
          default_iterator.type_declaration it d);
    }
  in
  it.structure it str;
  let values =
    List.concat_map
      (fun si ->
        match si.pstr_desc with
        | Pstr_primitive vd -> [ vd.pval_name.txt ]
        | Pstr_value (_, vbs) ->
            List.filter_map
              (fun vb ->
                match vb.pvb_pat.ppat_desc with
                | Ppat_var { txt; _ } -> Some txt
                | _ -> None)
              vbs
        | _ -> [])
      str
  in
  { ctors = !ctors; values; declares_exn = !declares_exn }

(* a raise-family name that the program does not define itself *)
let raise_name info lid =
  match path_of lid with
  | [ x ] when List.mem x raise_family ->
      if List.mem x info.values && Longident.flatten lid = [ x ] then None
      else Some x
  | _ -> None

(* [raise], [Stdlib.raise] or [fun e -> raise e]: the "no exception clause"
   of the declared form *)
let is_reraise_dummy info e =
  match e.pexp_desc with
  | Pexp_ident { txt; _ } -> raise_name info txt = Some "raise"
  | Pexp_function
      ( [ { pparam_desc = Pparam_val (Nolabel, None, { ppat_desc = Ppat_var x; _ }); _ } ],
        None,
        Pfunction_body
          {
            pexp_desc =
              Pexp_apply
                ( { pexp_desc = Pexp_ident { txt = f; _ }; _ },
                  [ (Nolabel, { pexp_desc = Pexp_ident { txt = Longident.Lident y; _ }; _ }) ] );
            _;
          } ) ->
      raise_name info f = Some "raise" && x.txt = y
  | _ -> false

(* the name of a built-in exception constructor named by [lid] in a program
   with [info], if it is one *)
let builtin_name info lid =
  match path_of lid with
  | [ x ] when List.mem_assoc x builtins && not (List.mem x info.ctors) ->
      Some x
  | _ -> None

let refused_builtin info lid =
  let p = path_of lid in
  match List.assoc_opt p refused_builtins with
  | Some why when not (List.mem (String.concat "." p) info.ctors) -> Some why
  | _ -> None

(* --- does the structure use OCaml's exceptions? ---------------------- *)

let uses_native_exn (str : structure) =
  let str = List.map without_raises_attribute str in
  let info = info_of str in
  if info.declares_exn then false
  else
    let found = ref false in
    let open Ast_iterator in
    let it =
      {
        default_iterator with
        structure_item =
          (fun it si ->
            (match si.pstr_desc with
            | Pstr_exception _ -> found := true
            | Pstr_typext { ptyext_path = { txt; _ }; _ }
              when path_of txt = [ "exn" ] ->
                found := true
            | _ -> ());
            default_iterator.structure_item it si);
        expr =
          (fun it e ->
            match e.pexp_desc with
            | Pexp_record (fields, base) ->
                (* [exnc = raise] is the declared form's "no exception
                   clause", not a use *)
                List.iter
                  (fun ({ Location.txt; _ }, v) ->
                    match path_of txt with
                    | [ "exnc" ] when is_reraise_dummy info v -> ()
                    | _ -> it.expr it v)
                  fields;
                Option.iter (it.expr it) base
            | _ ->
                (match e.pexp_desc with
                | Pexp_try _ | Pexp_letexception _ -> found := true
                | Pexp_ident { txt; _ } when raise_name info txt <> None ->
                    found := true
                | Pexp_construct ({ txt; _ }, _)
                  when builtin_name info txt <> None
                       || refused_builtin info txt <> None ->
                    found := true
                | _ -> ());
                default_iterator.expr it e);
        pat =
          (fun it p ->
            (match p.ppat_desc with
            | Ppat_exception _ -> found := true
            | Ppat_construct ({ txt; _ }, _)
              when builtin_name info txt <> None
                   || refused_builtin info txt <> None ->
                found := true
            | _ -> ());
            default_iterator.pat it p);
      }
    in
    it.structure it str;
    !found

(* --- the signature ----------------------------------------------------- *)

(* a constructor of the signature: its name, its (lifted) payload types,
   and where it was declared *)
type ctor = { name : string; args : core_type list; loc : Location.t }

let unit_ty = Ast_helper.Typ.constr (lid "unit") []

(* the payload of a parameterless constructor, given one [unit] parameter;
   compared physically, so that a constructor declared [of unit] by the
   program is not mistaken for a lifted one *)
let lifted_args = [ unit_ty ]

(* the program's top-level exception items, aliases resolved; refuses local
   exceptions, record and existential payloads, and exn extensions *)
let program_exceptions (str : structure) =
  let ctors = ref [] and aliases = ref [] in
  List.iter
    (fun si ->
      match si.pstr_desc with
      | Pstr_exception { ptyexn_constructor = ec; _ } -> (
          let name = ec.pext_name.txt in
          if List.exists (fun c -> c.name = name) !ctors
             || List.mem_assoc name !aliases
          then
            refuse ec.pext_loc
              "the exception %s is declared more than once; a closed exn \
               type cannot tell the declarations apart"
              name;
          match ec.pext_kind with
          | Pext_decl ([], Pcstr_tuple tys, None) ->
              let args = if tys = [] then lifted_args else tys in
              ctors := !ctors @ [ { name; args; loc = ec.pext_loc } ]
          | Pext_decl (_, Pcstr_record _, _) ->
              refuse ec.pext_loc
                "the exception %s has a record payload, which is not supported"
                name
          | Pext_decl _ ->
              refuse ec.pext_loc
                "the exception %s has an existential (GADT-style) payload, \
                 which is not supported"
                name
          | Pext_rebind { txt; _ } -> (
              let target =
                match path_of txt with
                | [ x ] -> (
                    match List.assoc_opt x !aliases with Some y -> y | None -> x)
                | p -> String.concat "." p
              in
              if
                List.exists (fun c -> c.name = target) !ctors
                || List.mem_assoc target builtins
              then aliases := !aliases @ [ (name, target) ]
              else
                refuse ec.pext_loc
                  "the exception %s is an alias of %s, which is not an \
                   exception this rewrite knows"
                  name target))
      | Pstr_typext { ptyext_path = { txt; _ }; ptyext_loc; _ }
        when path_of txt = [ "exn" ] ->
          refuse ptyext_loc
            "an extension of exn is not supported (declare the exception \
             with an exception item)"
      | _ -> ())
    str;
  (!ctors, !aliases)

(* local exceptions: [let exception] and exception items below the top level *)
let refuse_local_exceptions (str : structure) =
  let open Ast_iterator in
  let depth = ref 0 in
  let it =
    {
      default_iterator with
      structure_item =
        (fun it si ->
          (match si.pstr_desc with
          | Pstr_exception { ptyexn_loc; _ } when !depth > 0 ->
              refuse ptyexn_loc
                "an exception declared inside a module is not supported (it \
                 is generative, and a closed exn type would identify the \
                 instances of different applications)"
          | _ -> ());
          default_iterator.structure_item it si);
      module_expr =
        (fun it m ->
          (* [depth] belongs to this one scan, which a refusal ends, so no
             clean-up is needed on the way out *)
          incr depth;
          default_iterator.module_expr it m;
          decr depth);
      expr =
        (fun it e ->
          (match e.pexp_desc with
          | Pexp_letexception _ ->
              refuse e.pexp_loc
                "let exception is not supported (a local exception is \
                 generative, and a closed exn type would identify the \
                 instances of different activations)"
          | _ -> ());
          default_iterator.expr it e);
    }
  in
  it.structure it str

(* --- building expressions and patterns as text ----------------------- *)

let parse_expression s = Parse.expression (Lexing.from_string s)
let parse_pattern s = Parse.pattern (Lexing.from_string s)
let parse_structure s = Parse.implementation (Lexing.from_string s)

(* [C (y1, ..., yn)] as text, with fresh variables *)
let ctor_with_vars c =
  let ys = List.mapi (fun i _ -> Printf.sprintf "__exn_y%d" (i + 1)) c.args in
  match ys with
  | [ y ] -> Printf.sprintf "%s %s" c.name y
  | _ -> Printf.sprintf "%s (%s)" c.name (String.concat ", " ys)

let raise_of c = parse_expression ("raise (" ^ ctor_with_vars c ^ ")")

(* the explicit re-raise of every constructor of [sigma] *)
let reraise_cases sigma =
  List.map
    (fun c -> Ast_helper.Exp.case (parse_pattern (ctor_with_vars c)) (raise_of c))
    sigma

let function_of_cases ~loc cases =
  Ast_helper.Exp.function_ ~loc [] None
    (Pfunction_cases (cases, loc, []))

(* OCaml's warnings 4, 8, 11 about the generated matches *)
let quiet =
  Ast_helper.Attr.mk (Location.mknoloc "warning")
    (PStr
       [
         Ast_helper.Str.eval
           (Ast_helper.Exp.constant (Ast_helper.Const.string "-4-8-11"));
       ])

(* --- restricting handler cases to one constructor --------------------- *)

(* the part of pattern [p] that can match a value built by [c], if any;
   patterns are already renamed to the signature's constructors *)
let rec restrict c p =
  match p.ppat_desc with
  | Ppat_any | Ppat_var _ -> Some p
  | Ppat_construct ({ txt = Longident.Lident c'; _ }, _) ->
      if c' = c then Some p else None
  | Ppat_construct _ -> None
  | Ppat_or (p1, p2) -> (
      match (restrict c p1, restrict c p2) with
      | Some q1, Some q2 -> Some { p with ppat_desc = Ppat_or (q1, q2) }
      | Some q, None | None, Some q -> Some q
      | None, None -> None)
  | Ppat_alias (q, x) ->
      Option.map (fun q -> { p with ppat_desc = Ppat_alias (q, x) }) (restrict c q)
  | Ppat_constraint (q, t) ->
      Option.map
        (fun q -> { p with ppat_desc = Ppat_constraint (q, t) })
        (restrict c q)
  | _ -> Some p

let is_binder q =
  match q.ppat_desc with Ppat_any | Ppat_var _ -> true | _ -> false

(* [C x], [C _] or [C (x, _, ...)]: a pattern the clause can use directly *)
let is_simple_ctor_pat c p =
  match p.ppat_desc with
  | Ppat_construct ({ txt = Longident.Lident c'; _ }, Some ([], q)) when c' = c.name
    -> (
      is_binder q
      ||
      match q.ppat_desc with
      | Ppat_tuple (items, _) ->
          List.length items = List.length c.args
          && List.for_all (fun (l, q) -> l = None && is_binder q) items
      | _ -> false)
  | _ -> false

(* the [exnc] clause for constructor [c] of handler cases [cases] *)
let exnc_clause ~loc c cases =
  let restricted =
    List.filter_map
      (fun case ->
        Option.map (fun p -> { case with pc_lhs = p }) (restrict c.name case.pc_lhs))
      cases
  in
  let pat = parse_pattern (ctor_with_vars c) in
  match restricted with
  | [] -> Ast_helper.Exp.case pat (raise_of c)
  | first :: _ when first.pc_guard = None && is_simple_ctor_pat c first.pc_lhs ->
      Ast_helper.Exp.case first.pc_lhs first.pc_rhs
  | { pc_lhs = { ppat_desc = Ppat_any; _ }; pc_guard = None; pc_rhs } :: _ ->
      Ast_helper.Exp.case pat pc_rhs
  | { pc_lhs = { ppat_desc = Ppat_var _; _ } as px; pc_guard = None; pc_rhs }
    :: _ ->
      Ast_helper.Exp.case pat
        (Ast_helper.Exp.let_ ~loc Asttypes.Nonrecursive
           [ Ast_helper.Vb.mk px (parse_expression (ctor_with_vars c)) ]
           pc_rhs)
  | _ ->
      Ast_helper.Exp.case pat
        (Ast_helper.Exp.match_ ~loc ~attrs:[ quiet ]
           (parse_expression (ctor_with_vars c))
           (restricted
           @ [ Ast_helper.Exp.case (Ast_helper.Pat.any ~loc ()) (raise_of c) ]))

(* --- the handler ---------------------------------------------------- *)

(* the operations of the program's [eff] type: (name, arity) *)
let operations (str : structure) =
  List.fold_left
    (fun acc si ->
      match si.pstr_desc with
      | Pstr_type (_, decls) -> (
          match List.find_opt (fun d -> d.ptype_name.txt = "eff") decls with
          | Some { ptype_kind = Ptype_variant cds; _ } ->
              Some
                (List.map
                   (fun cd ->
                     match cd.pcd_args with
                     | Pcstr_tuple tys -> (cd.pcd_name.txt, List.length tys)
                     | Pcstr_record _ -> (cd.pcd_name.txt, 1))
                   cds)
          | Some _ -> Some []
          | None -> acc)
      | _ -> acc)
    None str

let effc_text ops =
  let clauses =
    match ops with
    | None ->
        [
          "Exn_no_operation _ -> Some (fun (__exn_k : (__exn_a, _) \
           continuation) -> assert false)";
        ]
    | Some ops ->
        List.map
          (fun (op, n) ->
            let xs = List.init n (fun i -> Printf.sprintf "__exn_x%d" (i + 1)) in
            let app =
              match xs with
              | [] -> op
              | [ x ] -> op ^ " " ^ x
              | _ -> Printf.sprintf "%s (%s)" op (String.concat ", " xs)
            in
            Printf.sprintf
              "%s -> Some (fun (__exn_k : (__exn_a, _) continuation) -> \
               continue __exn_k (perform (%s)))"
              app app)
          ops
  in
  "fun (type __exn_a) (__exn_op : __exn_a eff) -> match __exn_op with "
  ^ String.concat " | " clauses

(* --- externals that declare the exceptions they raise ---------------- *)

(* An external of unknown meaning may carry [[@@raises E1, ..., En]]: under
   the reading [Declared_exceptions] each of its calls, after the external's
   own step, may raise any listed exception with any payload of its type,
   independently at each call.  The rewrite makes that choice visible to
   the translation with two kinds of internal externals, which the
   translation reads as oracles that always return and never as externals of
   unknown meaning (no assumption, no determinism reading, no refusal):
   [__exn_choice_raise : unit -> bool], whether this call raises this
   exception, and [__exn_choice_payload_<C>_<i> : unit -> t], the [i]-th
   payload of constructor [C], of its declared type [t]. *)

let choice_prefix = "__exn_choice_"

(* whether [name] is one of the internal choice externals above *)
let is_choice_external name = String.starts_with ~prefix:choice_prefix name

let raise_choice_name = choice_prefix ^ "raise"
let payload_choice_name c i = Printf.sprintf "%spayload_%s_%d" choice_prefix c i

(* an external whose calls may raise: its name, the number of arguments of a
   call (its unlabelled arrows), and the signature constructors it lists *)
type raising = { ext : string; arity : int; raised : string list }

(* the constructors named by an attribute [[@@raises E1, ..., En]] among
   [attrs], each with where it is named, or [None] without the attribute;
   refuses any other payload *)
let raises_of_attributes attrs =
  match List.filter (fun a -> a.attr_name.txt = "raises") attrs with
  | [] -> None
  | _ :: a :: _ -> refuse a.attr_loc "an external carries [@@raises] twice"
  | [ a ] -> (
      let name (l, e) =
        match (l, e.pexp_desc) with
        | None, Pexp_construct ({ txt; loc }, None) ->
            (String.concat "." (path_of txt), loc)
        | _ ->
            refuse e.pexp_loc
              "[@@raises] lists exception constructors, without payloads, \
               separated by commas"
      in
      match a.attr_payload with
      | PStr [ { pstr_desc = Pstr_eval ({ pexp_desc = Pexp_tuple items; _ }, _); _ } ]
        ->
          Some (List.map name items)
      | PStr [ { pstr_desc = Pstr_eval (e, _); _ } ] -> Some [ name (None, e) ]
      | _ ->
          refuse a.attr_loc
            "[@@raises] lists exception constructors, separated by commas")

(* the number of arguments of the arrow type [t], all unlabelled; [None]
   when an arrow is labelled *)
let rec unlabelled_arity t =
  match t.ptyp_desc with
  | Ptyp_arrow (Asttypes.Nolabel, _, r) ->
      Option.map (fun n -> n + 1) (unlabelled_arity r)
  | Ptyp_arrow _ -> None
  | Ptyp_poly (_, t) -> unlabelled_arity t
  | _ -> Some 0

(* the top-level externals of [str] that carry [[@@raises ...]], each with
   the constructors it names, after the checks that make every call of it
   a syntactic application of its name: refuses an external whose written
   type is not an arrow or has a labelled argument, and one whose name the
   program binds elsewhere (another top-level definition or any variable
   pattern), which the rewrite could not tell apart from it *)
let raising_externals (str : structure) =
  let raisers =
    List.filter_map
      (fun si ->
        match si.pstr_desc with
        | Pstr_primitive vd -> (
            match raises_of_attributes vd.pval_attributes with
            | None -> None
            | Some names -> Some (vd, names))
        | _ -> None)
      str
  in
  if raisers = [] then []
  else (
    let bound = Hashtbl.create 16 in
    let open Ast_iterator in
    let it =
      {
        default_iterator with
        pat =
          (fun it p ->
            (match p.ppat_desc with
            | Ppat_var { txt; _ } | Ppat_alias (_, { txt; _ }) ->
                Hashtbl.replace bound txt ()
            | _ -> ());
            default_iterator.pat it p);
      }
    in
    it.structure it str;
    List.map
      (fun (vd, names) ->
        let name = vd.pval_name.txt in
        (match unlabelled_arity vd.pval_type with
        | Some n when n > 0 -> ()
        | Some _ ->
            refuse vd.pval_loc
              "the external %s carries [@@raises] but its written type is not \
               a function type"
              name
        | None ->
            refuse vd.pval_loc
              "the external %s carries [@@raises] and has a labelled argument, \
               which is not supported"
              name);
        let top_level_bindings =
          List.length
            (List.filter
               (fun si ->
                 match si.pstr_desc with
                 | Pstr_primitive vd' -> vd'.pval_name.txt = name
                 | Pstr_value (_, vbs) ->
                     List.exists
                       (fun vb ->
                         match vb.pvb_pat.ppat_desc with
                         | Ppat_var { txt; _ } -> txt = name
                         | _ -> false)
                       vbs
                 | _ -> false)
               str)
        in
        if Hashtbl.mem bound name || top_level_bindings > 1 then
          refuse vd.pval_loc
            "the external %s carries [@@raises] and its name is bound again \
             in the program, which this rewrite cannot tell apart"
            name;
        (vd, names))
      raisers)

(* [let r = call in if raise_choice () then raise (E1 ...) else if ... else
   r]: a call of [r]'s external that may then raise each listed exception *)
let raising_call ~loc ~find r call =
  let v = fresh "r" in
  let raise_one name =
    let c = find name in
    let payload =
      if c.args == lifted_args then "()"
      else
        match
          List.mapi
            (fun i _ -> payload_choice_name c.name (i + 1) ^ " ()")
            c.args
        with
        | [ x ] -> x
        | xs -> "(" ^ String.concat ", " xs ^ ")"
    in
    parse_expression (Printf.sprintf "raise (%s (%s))" c.name payload)
  in
  let body =
    List.fold_right
      (fun name acc ->
        Ast_helper.Exp.ifthenelse ~loc
          (parse_expression (raise_choice_name ^ " ()"))
          (raise_one name) (Some acc))
      r.raised
      (Ast_helper.Exp.ident ~loc (lid ~loc v))
  in
  Ast_helper.Exp.let_ ~loc Asttypes.Nonrecursive
    [ Ast_helper.Vb.mk (Ast_helper.Pat.var (Location.mkloc v loc)) call ]
    body

(* the declarations of the choice externals for [raising] over [sigma] *)
let choice_declarations_text ~find raising =
  if raising = [] then ""
  else
    let ctors =
      List.sort_uniq compare (List.concat_map (fun r -> r.raised) raising)
    in
    Printf.sprintf "external %s : unit -> bool = \"unknown\"\n" raise_choice_name
    ^ String.concat ""
        (List.concat_map
           (fun name ->
             let c = find name in
             if c.args == lifted_args then []
             else
               List.mapi
                 (fun i t ->
                   Format.asprintf "external %s : unit -> (%a) = \"unknown\"\n"
                     (payload_choice_name c.name (i + 1))
                     Pprintast.core_type t)
                 c.args)
           ctors)

(* --- the rewrite ------------------------------------------------------ *)

type env = {
  info : info;
  sigma : ctor list;
  aliases : (string * string) list;
  effc : string;  (** the text of every generated handler's [effc] *)
  div_raises : bool;  (** [/] and [mod] raise [Division_by_zero] *)
  random_raises : bool;  (** [Random.int] raises [Invalid_argument] *)
  assert_raises : bool;  (** a failed [assert] raises [Assert_failure] *)
  uncaught_bodies : expression list;
      (** the bodies of top-level definitions whose name the program never
          mentions, compared physically *)
  match_raises : bool;
      (** a match that falls through raises [Match_failure] *)
  raising : raising list;
      (** the externals whose calls may raise the exceptions they list *)
}

(* the largest bound OCaml's [Random.int] accepts, [0x3FFFFFFF]: it raises
   [Invalid_argument] on a bound outside [1, 2^30 - 1] *)
let random_int_max_bound = 1073741823

(* [raise (C (file, line, column))], the payload OCaml gives [Assert_failure]
   and [Match_failure]: where the failing construct starts *)
let located_raise ~loc name =
  let p = loc.Location.loc_start in
  {
    (parse_expression
       (Printf.sprintf "raise (%s (%S, %d, %d))" name p.Lexing.pos_fname
          p.Lexing.pos_lnum
          (p.Lexing.pos_cnum - p.Lexing.pos_bol)))
    with
    pexp_loc = loc;
  }

(* does [p] match every value of its type?  Answered syntactically, so
   [false] means "may fail to match": a constructor (other than [()]), a
   constant, an interval, an array, a polymorphic variant or an or-pattern
   anywhere in it *)
let rec may_be_refutable p =
  match p.ppat_desc with
  | Ppat_any | Ppat_var _ | Ppat_type _ | Ppat_unpack _ -> false
  | Ppat_construct ({ txt = Longident.Lident "()"; _ }, None) -> false
  | Ppat_alias (q, _) | Ppat_constraint (q, _) | Ppat_lazy q | Ppat_open (_, q)
    ->
      may_be_refutable q
  | Ppat_tuple (items, _) -> List.exists (fun (_, q) -> may_be_refutable q) items
  | Ppat_record (fields, _) ->
      List.exists (fun (_, q) -> may_be_refutable q) fields
  | _ -> true

(* the cases of a match, with the fall-through OCaml makes raise
   [Match_failure] written out when that exception can be caught: a final
   [_ -> raise (Match_failure ...)] unless the last case is an unguarded
   variable or [_] (OCaml's warning about an unused case is silenced where
   the match is rebuilt) *)
let with_fallthrough env ~loc cases =
  if not env.match_raises then cases
  else
    let rec catches_all p =
      match p.ppat_desc with
      | Ppat_any | Ppat_var _ -> true
      | Ppat_alias (q, _) | Ppat_constraint (q, _) -> catches_all q
      | _ -> false
    in
    match List.rev cases with
    | { pc_lhs; pc_guard = None; _ } :: _ when catches_all pc_lhs -> cases
    | _ ->
        cases
        @ [
            Ast_helper.Exp.case (Ast_helper.Pat.any ~loc ())
              (located_raise ~loc "Match_failure");
          ]

(* the signature constructor named by [lid], if any *)
let sigma_name env lid =
  match path_of lid with
  | [ x ] ->
      let x = match List.assoc_opt x env.aliases with Some y -> y | None -> x in
      if List.exists (fun c -> c.name = x) env.sigma
         && (not (List.mem x env.info.ctors))
      then Some x
      else None
  | _ -> None

let find_ctor env name = List.find (fun c -> c.name = name) env.sigma

let handler ~loc ~attrs env body exn_cases retc =
  let exnc =
    function_of_cases ~loc
      (List.map (fun c -> exnc_clause ~loc c exn_cases) env.sigma)
  in
  EffectSyntax.mk_handling loc attrs body
    [ ("retc", retc); ("exnc", exnc); ("effc", parse_expression env.effc) ]

let identity_retc ~loc =
  { (parse_expression "fun __exn_r -> __exn_r") with pexp_loc = loc }

let mapper env =
  let open Ast_mapper in
  let is_handler_case_pat p =
    (* a pattern over [exn] in a handler: refuse the built-in exceptions a
       handler may not name *)
    let rec go p =
      match p.ppat_desc with
      | Ppat_construct ({ txt; loc }, _) -> (
          match List.assoc_opt (path_of txt) refused_builtins with
          | Some why when not (List.mem (String.concat "." (path_of txt)) env.info.ctors) ->
              refuse loc "a handler names %s: %s"
                (String.concat "." (path_of txt))
                why
          | _ -> ())
      | Ppat_or (p1, p2) ->
          go p1;
          go p2
      | Ppat_alias (q, _) | Ppat_constraint (q, _) -> go q
      | _ -> ()
    in
    go p
  in
  (* [!uncaught] holds while the mapper is inside a body of
     [env.uncaught_bodies] and outside every function, [lazy], [try] body and
     handled computation within it: code that runs only when its top-level
     definition runs, which no handler can surround *)
  let uncaught = ref false in
  let in_region m e f =
    let saved = !uncaught in
    (if List.memq e env.uncaught_bodies then uncaught := true
     else
       match e.pexp_desc with
       | Pexp_function _ | Pexp_lazy _ -> uncaught := false
       | _ -> ());
    let r = f () in
    uncaught := saved;
    ignore m;
    r
  in
  let handled m e =
    let saved = !uncaught in
    uncaught := false;
    let r = m.expr m e in
    uncaught := saved;
    r
  in
  {
    default_mapper with
    attribute =
      (fun m a -> if is_raises_attribute a then a else default_mapper.attribute m a);
    expr =
      (fun m e ->
        in_region m e @@ fun () ->
        let loc = e.pexp_loc in
        let raising_of = function
          | Longident.Lident f -> List.find_opt (fun r -> r.ext = f) env.raising
          | _ -> None
        in
        match e.pexp_desc with
        | Pexp_apply (({ pexp_desc = Pexp_ident { txt; _ }; _ } as head), args)
          when (match raising_of txt with
                | Some r -> List.length args >= r.arity
                | None -> false) ->
            (* a call of an external that may raise: the call with its own
               arguments, then the choice to raise; arguments beyond them
               apply the result *)
            let r = Option.get (raising_of txt) in
            let args = List.map (fun (l, a) -> (l, m.expr m a)) args in
            let now = List.filteri (fun i _ -> i < r.arity) args
            and later = List.filteri (fun i _ -> i >= r.arity) args in
            let call =
              raising_call ~loc ~find:(find_ctor env) r
                { e with pexp_desc = Pexp_apply (head, now) }
            in
            if later = [] then call else Ast_helper.Exp.apply ~loc call later
        | Pexp_ident { txt; _ } when raising_of txt <> None ->
            (* a use of the external other than a full call: its
               eta-expansion, whose body is such a call *)
            let r = Option.get (raising_of txt) in
            let xs = List.init r.arity (fun _ -> fresh "x") in
            let call =
              Ast_helper.Exp.apply ~loc e
                (List.map
                   (fun x -> (Asttypes.Nolabel, Ast_helper.Exp.ident ~loc (lid ~loc x)))
                   xs)
            in
            Ast_helper.Exp.function_ ~loc
              (List.map
                 (fun x ->
                   {
                     pparam_loc = loc;
                     pparam_desc =
                       Pparam_val
                         (Asttypes.Nolabel, None, Ast_helper.Pat.var ~loc (Location.mkloc x loc));
                   })
                 xs)
              None
              (Pfunction_body (raising_call ~loc ~find:(find_ctor env) r call))
        | Pexp_record (fields, base) ->
            let fields =
              List.map
                (fun (l, v) ->
                  match path_of l.Location.txt with
                  | [ "exnc" ] when is_reraise_dummy env.info v ->
                      (l, function_of_cases ~loc:v.pexp_loc (reraise_cases env.sigma))
                  | [ "exnc" ] -> (
                      (* a handler the program wrote: its exception clauses,
                         completed to one per constructor with explicit
                         re-raises, as for a [try] *)
                      let complete cases =
                        List.iter (fun c -> is_handler_case_pat c.pc_lhs) cases;
                        function_of_cases ~loc:v.pexp_loc
                          (List.map
                             (fun c -> exnc_clause ~loc:v.pexp_loc c cases)
                             env.sigma)
                      in
                      match v.pexp_desc with
                      | Pexp_function ([], None, Pfunction_cases (cases, _, _)) ->
                          (l, complete (List.map (m.case m) cases))
                      | Pexp_function
                          ( [ { pparam_desc = Pparam_val (Nolabel, None, p); _ } ],
                            None,
                            Pfunction_body b ) ->
                          (l, complete [ m.case m (Ast_helper.Exp.case p b) ])
                      | _ -> (l, m.expr m v))
                  | _ -> (l, m.expr m v))
                fields
            in
            { e with pexp_desc = Pexp_record (fields, Option.map (m.expr m) base) }
        | Pexp_assert a when env.assert_raises && not !uncaught ->
            (* OCaml's [assert e]: [e] evaluated, [Assert_failure] raised
               when it is false; [assert false] raises unconditionally and
               has every type *)
            let raised = located_raise ~loc "Assert_failure" in
            let r =
              match a.pexp_desc with
              | Pexp_construct ({ txt = Longident.Lident "false"; _ }, None) ->
                  raised
              | _ ->
                  Ast_helper.Exp.ifthenelse ~loc (m.expr m a)
                    (Ast_helper.Exp.construct ~loc (lid ~loc "()") None)
                    (Some raised)
            in
            { r with pexp_attributes = e.pexp_attributes }
        | Pexp_match (scrut, cases)
          when env.match_raises && (not !uncaught)
               && not
                    (List.exists
                       (fun c -> EffectSyntax.has_exception_pattern c.pc_lhs)
                       cases) ->
            let scrut = m.expr m scrut in
            let cases = with_fallthrough env ~loc (List.map (m.case m) cases) in
            {
              e with
              pexp_desc = Pexp_match (scrut, cases);
              pexp_attributes = quiet :: e.pexp_attributes;
            }
        | Pexp_function (params, _, _) when env.match_raises -> (
            List.iter
              (fun prm ->
                match prm.pparam_desc with
                | Pparam_val (_, _, p) when may_be_refutable p ->
                    refuse p.ppat_loc
                      "a function parameter whose pattern may fail to match, \
                       in a program with a handler that can catch \
                       Match_failure, is not supported"
                | _ -> ())
              params;
            let e' = default_mapper.expr m e in
            match e'.pexp_desc with
            | Pexp_function (params, c, Pfunction_cases (cases, floc, fattrs)) ->
                {
                  e' with
                  pexp_desc =
                    Pexp_function
                      ( params,
                        c,
                        Pfunction_cases (with_fallthrough env ~loc cases, floc, fattrs) );
                  pexp_attributes = quiet :: e'.pexp_attributes;
                }
            | _ -> e')
        | Pexp_apply
            ( ({ pexp_desc = Pexp_ident { txt; _ }; _ } as op),
              [ (Nolabel, a); (Nolabel, b) ] )
          when env.div_raises && (path_of txt = [ "/" ] || path_of txt = [ "mod" ]) ->
            (* OCaml evaluates the divisor first, then the dividend, and
               raises at the division *)
            let b = m.expr m b and a = m.expr m a in
            let d = fresh "d" and n = fresh "n" in
            let var x = Ast_helper.Exp.ident ~loc (lid ~loc x) in
            let bind x v body =
              Ast_helper.Exp.let_ ~loc Asttypes.Nonrecursive
                [ Ast_helper.Vb.mk (Ast_helper.Pat.var (Location.mkloc x loc)) v ]
                body
            in
            bind d b
              (bind n a
                 (Ast_helper.Exp.ifthenelse ~loc
                    (Ast_helper.Exp.apply ~loc
                       (Ast_helper.Exp.ident ~loc (lid ~loc "="))
                       [ (Nolabel, var d); (Nolabel, Ast_helper.Exp.constant (Ast_helper.Const.int 0)) ])
                    (parse_expression "raise (Division_by_zero ())")
                    (Some
                       { e with pexp_desc = Pexp_apply (op, [ (Nolabel, var n); (Nolabel, var d) ]) })))
        | Pexp_apply
            (({ pexp_desc = Pexp_ident { txt; _ }; _ } as op), [ (Nolabel, a) ])
          when env.random_raises && path_of txt = [ "Random"; "int" ] ->
            let a = m.expr m a in
            let k = fresh "bound" in
            let var x = Ast_helper.Exp.ident ~loc (lid ~loc x) in
            Ast_helper.Exp.let_ ~loc Asttypes.Nonrecursive
              [ Ast_helper.Vb.mk (Ast_helper.Pat.var (Location.mkloc k loc)) a ]
              (Ast_helper.Exp.ifthenelse ~loc
                 (* OCaml's bound check: [0 < k <= 0x3FFFFFFF] *)
                 { (parse_expression
                      (Printf.sprintf "%s <= 0 || %s > %d" k k random_int_max_bound))
                   with pexp_loc = loc }
                 (parse_expression "raise (Invalid_argument \"Random.int\")")
                 (Some { e with pexp_desc = Pexp_apply (op, [ (Nolabel, var k) ]) }))
        | Pexp_apply ({ pexp_desc = Pexp_ident { txt; _ }; _ }, (Nolabel, arg) :: rest)
          when raise_name env.info txt <> None ->
            let arg = m.expr m arg in
            let rest = List.map (fun (l, a) -> (l, m.expr m a)) rest in
            let raised =
              match raise_name env.info txt with
              | Some ("raise" | "raise_notrace") -> (
                  match arg.pexp_desc with
                  | Pexp_construct ({ txt = Longident.Lident c; _ }, _)
                    when List.exists (fun c' -> c'.name = c) env.sigma ->
                      Ast_helper.Exp.apply ~loc
                        (Ast_helper.Exp.ident ~loc (lid ~loc "raise"))
                        [ (Nolabel, arg) ]
                  | _ ->
                      let v = fresh "v" in
                      Ast_helper.Exp.let_ ~loc Asttypes.Nonrecursive
                        [
                          Ast_helper.Vb.mk
                            (Ast_helper.Pat.var (Location.mkloc v loc))
                            arg;
                        ]
                        (Ast_helper.Exp.match_ ~loc ~attrs:[ quiet ]
                           (Ast_helper.Exp.ident ~loc (lid ~loc v))
                           (reraise_cases env.sigma)))
              | Some "failwith" ->
                  Ast_helper.Exp.apply ~loc
                    (Ast_helper.Exp.ident ~loc (lid ~loc "raise"))
                    [ (Nolabel, Ast_helper.Exp.construct ~loc (lid ~loc "Failure") (Some arg)) ]
              | Some "invalid_arg" ->
                  Ast_helper.Exp.apply ~loc
                    (Ast_helper.Exp.ident ~loc (lid ~loc "raise"))
                    [
                      ( Nolabel,
                        Ast_helper.Exp.construct ~loc (lid ~loc "Invalid_argument")
                          (Some arg) );
                    ]
              | _ -> assert false
            in
            let raised = { raised with pexp_attributes = e.pexp_attributes } in
            if rest = [] then raised else Ast_helper.Exp.apply ~loc raised rest
        | Pexp_ident { txt; _ } when raise_name env.info txt <> None ->
            refuse loc "%s used as a value (not applied to an exception) is not supported"
              (String.concat "." (Longident.flatten txt))
        | Pexp_construct ({ txt; loc = cloc }, arg) when sigma_name env txt <> None ->
            let name = Option.get (sigma_name env txt) in
            let c = find_ctor env name in
            let arg =
              match arg with
              | Some a -> Some (m.expr m a)
              | None when c.args == lifted_args ->
                  Some (Ast_helper.Exp.construct ~loc (lid ~loc "()") None)
              | None -> None
            in
            { e with pexp_desc = Pexp_construct (lid ~loc:cloc name, arg) }
        | Pexp_construct ({ txt; loc = cloc }, _) when refused_builtin env.info txt <> None ->
            refuse cloc "the exception %s is not supported: %s"
              (String.concat "." (path_of txt))
              (Option.get (refused_builtin env.info txt))
        | Pexp_try (body, cases) ->
            List.iter (fun c -> is_handler_case_pat c.pc_lhs) cases;
            let body = handled m body in
            let cases = List.map (m.case m) cases in
            handler ~loc ~attrs:e.pexp_attributes env body cases (identity_retc ~loc)
        | Pexp_match (scrut, cases)
          when List.exists (fun c -> EffectSyntax.has_exception_pattern c.pc_lhs) cases ->
            let scrut = handled m scrut in
            let value_cases, exn_cases =
              List.partition_map
                (fun c ->
                  match c.pc_lhs.ppat_desc with
                  | Ppat_exception p ->
                      is_handler_case_pat p;
                      Either.Right (m.case m { c with pc_lhs = p })
                  | _ when EffectSyntax.has_exception_pattern c.pc_lhs ->
                      refuse c.pc_lhs.ppat_loc
                        "an exception pattern inside an or-pattern, an alias \
                         or a constraint is not supported"
                  | _ -> Either.Left (m.case m c))
                cases
            in
            handler ~loc ~attrs:e.pexp_attributes env scrut exn_cases
              (EffectSyntax.mk_retc loc (with_fallthrough env ~loc value_cases))
        | _ -> default_mapper.expr m e);
    value_binding =
      (fun m vb ->
        if env.match_raises && may_be_refutable vb.pvb_pat then
          refuse vb.pvb_pat.ppat_loc
            "a let binding whose pattern may fail to match, in a program \
             with a handler that can catch Match_failure, is not supported";
        default_mapper.value_binding m vb);
    pat =
      (fun m p ->
        match p.ppat_desc with
        | Ppat_construct ({ txt; loc }, arg) when sigma_name env txt <> None ->
            let name = Option.get (sigma_name env txt) in
            let c = find_ctor env name in
            let arg =
              match arg with
              | Some (vs, q) -> Some (vs, m.pat m q)
              | None when c.args == lifted_args ->
                  Some ([], Ast_helper.Pat.any ~loc:p.ppat_loc ())
              | None -> None
            in
            { p with ppat_desc = Ppat_construct (lid ~loc name, arg) }
        | Ppat_construct ({ txt; loc }, _) when refused_builtin env.info txt <> None ->
            refuse loc "the exception %s is not supported: %s"
              (String.concat "." (path_of txt))
              (Option.get (refused_builtin env.info txt))
        | _ -> default_mapper.pat m p);
    typ =
      (fun m t ->
        let t = default_mapper.typ m t in
        match t.ptyp_desc with
        | Ptyp_constr ({ txt; loc }, []) when path_of txt = [ "exn" ] ->
            { t with ptyp_desc = Ptyp_constr (lid ~loc "exn", []) }
        | _ -> t);
  }

(* --- where the declarations go ---------------------------------------- *)

(* does item [si] mention a type constructor named [name] (unqualified)? *)
let item_mentions_type name si =
  let found = ref false in
  let open Ast_iterator in
  let it =
    {
      default_iterator with
      typ =
        (fun it t ->
          (match t.ptyp_desc with
          | Ptyp_constr ({ txt; _ }, _) when path_of txt = [ name ] -> found := true
          | _ -> ());
          default_iterator.typ it t);
    }
  in
  it.structure_item it si;
  !found

let declared_types si =
  match si.pstr_desc with
  | Pstr_type (_, decls) -> List.map (fun d -> d.ptype_name.txt) decls
  | _ -> []

let declares_value name si =
  match si.pstr_desc with
  | Pstr_primitive vd -> vd.pval_name.txt = name
  | Pstr_value (_, vbs) ->
      List.exists
        (fun vb ->
          match vb.pvb_pat.ppat_desc with
          | Ppat_var { txt; _ } -> txt = name
          | _ -> false)
        vbs
  | _ -> false

(* The bodies of the top-level definitions [let f p1 ... pn = body] (and
   [let x = body]) whose name occurs nowhere in the program as an
   identifier.  Such a definition runs only from the top level (an
   assertion about it, or its own item), never inside a handler, so code of
   [body] outside every function, [lazy] and handled computation runs with
   no handler around it, and an exception it raises escapes: a failed
   [assert] or a match falling through there keeps its reading as a
   failure, which is what the escape means.  A shadowing local name counts
   as an occurrence, which only makes the set smaller. *)
let uncaught_bodies (str : structure) =
  let occurs = Hashtbl.create 16 in
  let open Ast_iterator in
  let it =
    {
      default_iterator with
      expr =
        (fun it e ->
          (match e.pexp_desc with
          | Pexp_ident { txt = Longident.Lident x; _ } -> Hashtbl.replace occurs x ()
          | _ -> ());
          default_iterator.expr it e);
    }
  in
  it.structure it str;
  List.concat_map
    (fun si ->
      match si.pstr_desc with
      | Pstr_value (_, vbs) ->
          List.filter_map
            (fun vb ->
              let rec name p =
                match p.ppat_desc with
                | Ppat_var { txt; _ } -> Some txt
                | Ppat_constraint (q, _) -> name q
                | _ -> None
              in
              match name vb.pvb_pat with
              | Some x when not (Hashtbl.mem occurs x) -> (
                  match vb.pvb_expr.pexp_desc with
                  | Pexp_function (_, _, Pfunction_body b) -> Some b
                  | Pexp_function (_, _, Pfunction_cases _) -> None
                  | _ -> Some vb.pvb_expr)
              | _ -> None)
            vbs
      | _ -> [])
    str

let desugar ?(print = fun (_ : string Lazy.t) -> ()) ?(native_effects = false)
    ?(declared_exceptions = false) (str : structure) =
  let raisers = if declared_exceptions then raising_externals str else [] in
  if raisers = [] && not (uses_native_exn str) then str
  else (
    if native_effects then
      refuse
        (match str with si :: _ -> si.pstr_loc | [] -> Location.none)
        "the program uses OCaml's exceptions beside OCaml's native effect \
         interface, which is not supported";
    refuse_local_exceptions str;
    let info = info_of str in
    (match raisers with
    | (vd, _) :: _ when info.declares_exn ->
        refuse vd.pval_loc
          "the external %s carries [@@raises] in a program that declares its \
           own exn type, which is not supported"
          vd.pval_name.txt
    | _ -> ());
    let prog, aliases = program_exceptions str in
    (* the built-in constructors the program names *)
    let named = ref [] in
    let note x = if not (List.mem x !named) then named := x :: !named in
    let open Ast_iterator in
    let it =
      {
        default_iterator with
        expr =
          (fun it e ->
            (match e.pexp_desc with
            | Pexp_construct ({ txt; _ }, _) -> (
                match builtin_name info txt with Some x -> note x | None -> ())
            | Pexp_ident { txt; _ } -> (
                match raise_name info txt with
                | Some "failwith" -> note "Failure"
                | Some "invalid_arg" -> note "Invalid_argument"
                | _ -> ())
            | _ -> ());
            default_iterator.expr it e);
        pat =
          (fun it p ->
            (match p.ppat_desc with
            | Ppat_construct ({ txt; _ }, _) -> (
                match builtin_name info txt with Some x -> note x | None -> ())
            | _ -> ());
            default_iterator.pat it p);
      }
    in
    it.structure it (List.map without_raises_attribute str);
    List.iter (fun (_, target) -> if List.mem_assoc target builtins then note target) aliases;
    (* the exceptions each raising external lists, aliases resolved: the
       program's own or built-in ones, which then enter the signature *)
    let raisers =
      List.map
        (fun (vd, names) ->
          let raised =
            List.fold_left
              (fun acc (n, loc) ->
                let n = match List.assoc_opt n aliases with Some y -> y | None -> n in
                if List.exists (fun c -> c.name = n) prog then ()
                else if List.mem_assoc n builtins && not (List.mem n info.ctors) then
                  note n
                else
                  refuse loc
                    "the external %s lists %s in [@@raises], which is neither an \
                     exception the program declares nor a built-in one this \
                     rewrite knows"
                    vd.pval_name.txt n;
                if List.mem n acc then acc else acc @ [ n ])
              [] names
          in
          {
            ext = vd.pval_name.txt;
            arity = Option.value ~default:0 (unlabelled_arity vd.pval_type);
            raised;
          })
        raisers
    in
    (* The library raises read as OCaml raises them, where a handler can
       catch them: integer [/] and [mod] raise [Division_by_zero] on a zero
       divisor, and [Random.int] raises [Invalid_argument] on a non-positive
       bound.  A program none of whose handlers can catch the exception keeps
       the reading without handlers -- the divisor's precondition (a
       failure, as an escaping exception is) and [Random.int]'s model -- and
       a program that can catch it gets every such application rewritten, so
       that the raise reaches whichever handler is innermost at run time. *)
    let handler_pats = ref [] and divides = ref false and randoms = ref false in
    let asserts = ref false and matches = ref false in
    let it =
      {
        default_iterator with
        expr =
          (fun it e ->
            (match e.pexp_desc with
            | Pexp_ident { txt; _ }
              when (path_of txt = [ "/" ] || path_of txt = [ "mod" ])
                   && not (List.mem (String.concat "." (Longident.flatten txt)) info.values) ->
                divides := true
            | Pexp_ident { txt; _ } when path_of txt = [ "Random"; "int" ] ->
                randoms := true
            | Pexp_assert _ -> asserts := true
            | Pexp_function _ -> matches := true
            | Pexp_match (_, cases)
              when not
                     (List.for_all
                        (fun c -> EffectSyntax.has_exception_pattern c.pc_lhs)
                        cases) ->
                matches := true;
                List.iter
                  (fun c ->
                    match c.pc_lhs.ppat_desc with
                    | Ppat_exception p -> handler_pats := p :: !handler_pats
                    | _ -> ())
                  cases
            | Pexp_try (_, cases) ->
                handler_pats := List.map (fun c -> c.pc_lhs) cases @ !handler_pats
            | Pexp_match (_, cases) ->
                List.iter
                  (fun c ->
                    match c.pc_lhs.ppat_desc with
                    | Ppat_exception p -> handler_pats := p :: !handler_pats
                    | _ -> ())
                  cases
            | Pexp_record (fields, _) ->
                List.iter
                  (fun ({ Location.txt; _ }, v) ->
                    match (path_of txt, v.pexp_desc) with
                    | [ "exnc" ], Pexp_function ([], None, Pfunction_cases (cases, _, _)) ->
                        handler_pats := List.map (fun c -> c.pc_lhs) cases @ !handler_pats
                    | ( [ "exnc" ],
                        Pexp_function
                          ([ { pparam_desc = Pparam_val (Nolabel, None, p); _ } ], None, _) ) ->
                        handler_pats := p :: !handler_pats
                    | _ -> ())
                  fields
            | _ -> ());
            default_iterator.expr it e);
      }
    in
    it.structure it str;
    let rec may_catch name p =
      match p.ppat_desc with
      | Ppat_any | Ppat_var _ -> true
      | Ppat_construct ({ txt; _ }, _) -> (
          match path_of txt with
          | [ x ] ->
              let x = match List.assoc_opt x aliases with Some y -> y | None -> x in
              x = name
          | _ -> false)
      | Ppat_or (p1, p2) -> may_catch name p1 || may_catch name p2
      | Ppat_alias (q, _) | Ppat_constraint (q, _) -> may_catch name q
      | _ -> false
    in
    let catchable name = List.exists (may_catch name) !handler_pats in
    let div_raises = !divides && catchable "Division_by_zero" in
    let random_raises = !randoms && catchable "Invalid_argument" in
    let assert_raises = !asserts && catchable "Assert_failure" in
    let match_raises = !matches && catchable "Match_failure" in
    if div_raises then note "Division_by_zero";
    if random_raises then note "Invalid_argument";
    if assert_raises then note "Assert_failure";
    if match_raises then note "Match_failure";
    let sigma =
      prog
      @ List.filter_map
          (fun (x, tys) ->
            if List.mem x !named && not (List.exists (fun c -> c.name = x) prog) then
              Some
                {
                  name = x;
                  args =
                    (if tys = [] then lifted_args
                     else List.map (fun t -> Parse.core_type (Lexing.from_string t)) tys);
                  loc = Location.none;
                }
            else None)
          builtins
    in
    (* a program that names no exception (a [try] around code that raises
       nothing the text shows) still gets a constructor, so that [exn] and
       every [exnc] have one; nothing builds it *)
    let sigma =
      if sigma = [] then
        [ { name = "Exn_never_raised"; args = lifted_args; loc = Location.none } ]
      else sigma
    in
    if List.mem "raise" info.values then
      refuse
        (match str with si :: _ -> si.pstr_loc | [] -> Location.none)
        "the program defines its own raise beside OCaml's exceptions, which \
         this rewrite cannot tell apart";
    (match List.find_opt (fun c -> List.mem c.name info.ctors) sigma with
    | Some c ->
        refuse c.loc
          "the exception %s has a namesake constructor in another type, which \
           this rewrite cannot tell apart"
          c.name
    | None -> ());
    let ops = operations str in
    (match ops with
    | Some (_ :: _) ->
        List.iter
          (fun v ->
            if not (List.exists (declares_value v) str) then
              refuse
                (match str with si :: _ -> si.pstr_loc | [] -> Location.none)
                "the program declares operations but no %s, which a handler \
                 for its exceptions needs to forward them"
                v)
          [ "perform"; "continue" ]
    | _ -> ());
    let env =
      {
        info;
        sigma;
        aliases;
        effc = effc_text ops;
        div_raises;
        random_raises;
        assert_raises;
        match_raises;
        uncaught_bodies = uncaught_bodies str;
        raising = raisers;
      }
    in
    (* the items without the exception items, rewritten *)
    let items =
      List.filter
        (fun si -> match si.pstr_desc with Pstr_exception _ -> false | _ -> true)
        str
    in
    let m = mapper env in
    let items = List.map (m.Ast_mapper.structure_item m) items in
    (* the declarations, placed before the first item that needs them and
       after the types they mention *)
    let emitted_types =
      (if ops = None then [ "eff" ] else [])
      @ List.filter
          (fun t -> not (List.exists (fun si -> List.mem t (declared_types si)) items))
          [ "continuation"; "handler" ]
    in
    let needs_match_with = not (List.exists (declares_value "match_with") items) in
    let mentioned_types =
      List.concat_map
        (fun c ->
          List.concat_map
            (fun t ->
              let r = ref [] in
              let it =
                {
                  default_iterator with
                  typ =
                    (fun it t ->
                      (match t.ptyp_desc with
                      | Ptyp_constr ({ txt = Longident.Lident n; _ }, _) -> r := n :: !r
                      | _ -> ());
                      default_iterator.typ it t);
                }
              in
              it.typ it t;
              !r)
            c.args)
        sigma
      @ (if List.mem "handler" emitted_types then [ "eff"; "continuation" ] else [])
    in
    let indexed = List.mapi (fun i si -> (i, si)) items in
    let lower =
      List.fold_left
        (fun acc (i, si) ->
          if List.exists (fun t -> List.mem t mentioned_types) (declared_types si)
             && not (List.mem "exn" (declared_types si))
          then i + 1
          else acc)
        0 indexed
    in
    let uses_exn si =
      item_mentions_type "exn" si
      || item_mentions_type "handler" si && List.mem "handler" emitted_types
      || item_mentions_type "eff" si && ops = None
      ||
      let found = ref false in
      let it =
        {
          default_iterator with
          expr =
            (fun it e ->
              (match e.pexp_desc with
              | Pexp_ident { txt = Longident.Lident ("raise" | "match_with"); _ } ->
                  found := true
              | Pexp_construct ({ txt = Longident.Lident c; _ }, _)
                when List.exists (fun c' -> c'.name = c) sigma ->
                  found := true
              | _ -> ());
              default_iterator.expr it e);
          pat =
            (fun it p ->
              (match p.ppat_desc with
              | Ppat_construct ({ txt = Longident.Lident c; _ }, _)
                when List.exists (fun c' -> c'.name = c) sigma ->
                  found := true
              | _ -> ());
              default_iterator.pat it p);
        }
      in
      it.structure_item it (without_raises_attribute si);
      !found
    in
    let upper =
      match List.find_opt (fun (_, si) -> uses_exn si) indexed with
      | Some (i, _) -> i
      | None -> List.length items
    in
    if lower > upper then
      refuse
        (match List.nth_opt items upper with Some si -> si.pstr_loc | None -> Location.none)
        "the closed exn type cannot be placed: a type its constructors or the \
         handler interface mention is declared after the first use of an \
         exception";
    let exn_decl =
      Ast_helper.Str.type_ Asttypes.Recursive
        [
          (* boxed: a one-constructor [exn] would otherwise be unboxable,
             and OCaml warns about the external [raise] over it *)
          Ast_helper.Type.mk
            ~attrs:[ Ast_helper.Attr.mk (Location.mknoloc "boxed") (PStr []) ]
            ~kind:
              (Ptype_variant
                 (List.map
                    (fun c ->
                      Ast_helper.Type.constructor ~loc:c.loc
                        ~args:(Pcstr_tuple c.args) (Location.mkloc c.name c.loc))
                    sigma))
            (Location.mknoloc "exn");
        ]
    in
    let text t =
      match t with
      | "eff" -> "type 'a eff = Exn_no_operation of unit [@@boxed]\n"
      | "continuation" -> "type ('a, 'b) continuation = K\n"
      | "handler" ->
          "type ('a,'b) handler = {\n\
          \  retc: 'a -> 'b;\n\
          \  exnc: exn -> 'b;\n\
          \  effc: 'c.'c eff -> (('c,'b) continuation -> 'b) option\n\
           }\n"
      | _ -> assert false
    in
    let before_exn = if List.mem "eff" emitted_types then parse_structure (text "eff") else [] in
    let after_exn =
      parse_structure
        (String.concat ""
           (List.map text (List.filter (fun t -> t <> "eff") emitted_types))
        ^ (if needs_match_with then
             "external match_with : ('a -> 'b) -> 'a -> ('b, 'c) handler -> 'c \
              = \"unknown\"\n"
           else "")
        ^ "external raise : exn -> 'a = \"unknown\"\n"
        ^ choice_declarations_text ~find:(find_ctor env) raisers)
    in
    let rec place i = function
      | rest when i = lower -> before_exn @ (exn_decl :: after_exn) @ rest
      | si :: rest -> si :: place (i + 1) rest
      | [] -> before_exn @ (exn_decl :: after_exn)
    in
    let str' = place 0 items in
    print
    @@ lazy
         ("[exceptions] the program as translated:\n"
         ^ Pprintast.string_of_structure str');
    str')
