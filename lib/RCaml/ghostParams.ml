(* Ghost integer parameters for relative completeness: the extra parameters
   of Unno, Terauchi and Kobayashi, "Automating Relatively Complete
   Verification of Higher-Order Functional Programs", POPL 2013, Section 3.

   A refinement type system in which a predicate may mention only the
   variables in its scope is incomplete for higher-order programs: the
   refinement of a function-typed parameter is shared by every closure
   passed there and cannot see the environment those closures were built
   in, so a safe program can have no typing (the paper's Figures 2 and 3).
   The paper's remedy is an extra integer parameter [a] placed just before
   each function-typed parameter (the shape it calls [ushape]): the
   parameter's refinements may mention [a], and every application passes
   for [a] a side-effect-free integer expression over the integer
   variables in scope at the application.  With these parameters the type
   system is complete relative to an oracle for the implications of the
   subtyping rule (the paper's Theorem 3.7).

   [insert] is that transformation on the source, before the refinement
   type constraints are generated:
   - every function parameter (a [fun] parameter, curried ones included)
     whose simple type is a function type gets a fresh parameter
     [(__coar_ghost_param_N : int)] just before it;
   - every argument passed at such a position gets the argument
     [(__coar_ghost ())] just before it, where [__coar_ghost] is declared
     [external __coar_ghost : unit -> int = "unknown"] at the head of the
     file; the constraint generator gives each occurrence of
     [__coar_ghost ()] the type [unit -> {r:int | o(xs, r)}] with a fresh
     functional unknown [o] over the integer variables [xs] in scope there,
     so that the constraint solver chooses the instantiation, which may read
     exactly the variables in scope (the paper's condition
     [fv(o) <= bvs(l)], Section 4.1).

   Contract.  The result, with every inserted parameter and argument erased,
   is the input; an inserted parameter is never read except as an argument
   at an inserted position, so the transformed program and the input have
   the same runs whatever integers are passed, and a refinement typing of
   the transformed program shows the input safe.  That holds when the
   translation is type-directed consistently: every value of a function
   type with a function-typed parameter is built by a [fun] that received
   its ghost parameter and is applied by an application that passes its
   ghost argument.  Three things break it, and each is refused (the input is
   then returned unchanged, with the reason):
   - a polymorphic value instantiated with a function type at a type
     variable that is a parameter's type (inside the definition that
     position has no ghost, at the use it would have one);
   - a value of the library or of an [external] whose type the translation
     would change (its code passes no ghost), or an application of one at a
     parameter whose type the translation would change;
   - a labelled or optional function-typed parameter, a [function] whose
     matched value is a function, a module or functor item, or an inserted
     position that the typed tree and the parsed tree do not locate
     uniquely.
   Whatever else is inconsistent (a type annotation or a declared
   constructor or field of a type the translation changes) makes the
   transformed program ill-typed, which is checked by typing it; and a
   refinement annotation that names a function whose type changes is
   refused, since it describes the type without the ghosts.  A program with
   no function-typed parameter is returned physically unchanged.

   With [~effects] (programs with algebraic effects and handlers, in the
   calculus of Kawamata, Unno, Sekiyama and Terauchi, "Answer Refinement
   Modification", POPL 2024), two more things are done, and nothing else
   changes:
   - an [annot]-prefixed type annotation on an expression, a pattern or a
     binding whose type the translation changes gets [int -> ] in its text
     before each function-typed parameter ([ghost_annot_text]); the number
     put must equal the number the OCaml type receives ([ghost_count]), or
     the program is refused, and an annotation on a type that changes under
     a tuple or a type constructor is refused;
   - each operation (a constructor of the type that [external perform : 'a t
     -> 'a] takes) gets an integer first argument: every construction passes
     a site [__coar_ghost ()], every handler pattern binds it to a fresh
     variable no code reads (a wildcard pattern [Op _] is kept), so the
     handler's clause may be refined over what the performing context chose
     (the ghost argument POPL 2024's experiments added by hand to the state
     handler's operations).  With [~from_context], a construction inside a
     function with an integer parameter passes, instead of a site, that
     parameter (of the innermost such function, its last one, and only when
     its name is not shadowed at the construction): the choice of the
     hand-written ghost, a copy of an integer of the performing function,
     which needs no unknown; a construction with no such parameter in scope
     keeps its site.  With [~skip_handlers] as well, when the program has
     operations, a function that runs a handler ([match_with], [try_with]) and
     whose type changes only at its own function-typed parameters gets no
     ghost before them, and its applications pass none: the operation ghost
     carries the performing context to the handler's refinements, and these
     parameters' ghosts only added sites to fill.  Any integer expression that terminates is as good
     for soundness as a site the solver fills, since nothing reads it.  The
     erasure contract is unchanged: a ghost argument is read by no code, so
     the runs of the two programs, operations and the clauses that handle
     them included, are the same.
   Continuation and handler ghosts (integers bound with each computation
   type) are not inserted.

   Integer ghosts keep the constraints first-order: the instantiation at a
   site is a functional unknown whose arguments are the variables in scope
   there, not a Henkin dependency on a second-order universal. *)

open Typedtree

let inst_name = "__coar_ghost"
let param_prefix = "__coar_ghost_param_"

exception Refused of string

let refuse fmt = Printf.ksprintf (fun s -> raise (Refused s)) fmt

(* a location as a key: file, offsets, and whether it is a ghost location *)
let key_of (l : Location.t) =
  (l.loc_start.pos_fname, l.loc_start.pos_cnum, l.loc_end.pos_cnum, l.loc_ghost)

let str_of_loc (l : Location.t) =
  Printf.sprintf "%s:%d:%d" l.loc_start.pos_fname l.loc_start.pos_lnum
    (l.loc_start.pos_cnum - l.loc_start.pos_bol)

let max_depth = 64
let desc env ty = Types.get_desc (Ctype.expand_head env ty)

let is_arrow env ty =
  match desc env ty with Types.Tarrow _ -> true | _ -> false

(* whether the translation changes a type: some arrow in it has a function
   type as its parameter type.  Bounded in depth, which only matters on a
   cyclic type, where the answer is then "changes" (refusal is safe). *)
let rec changes env depth ty =
  depth > max_depth
  ||
  match desc env ty with
  | Types.Tarrow (_, t1, t2, _) ->
      is_arrow env t1
      || changes env (depth + 1) t1
      || changes env (depth + 1) t2
  | Ttuple ts -> List.exists (fun (_, t) -> changes env (depth + 1) t) ts
  | Tconstr (_, ts, _) -> List.exists (changes env (depth + 1)) ts
  | Tpoly (t, _) -> changes env (depth + 1) t
  | _ -> false

let changes env ty = changes env 0 ty

(* the number of ghost parameters the translation puts into a type whose
   changes all lie on its arrow spine: one before each function-typed
   parameter, counting inside that parameter's own type; [None] when a change
   lies under a tuple or a type constructor, which an annotation's text
   cannot be rewritten for here *)
let rec ghost_count env depth ty =
  if depth > max_depth then None
  else
    match desc env ty with
    | Types.Tarrow (_, t1, t2, _) -> (
        match
          (ghost_count env (depth + 1) t1, ghost_count env (depth + 1) t2)
        with
        | Some n1, Some n2 -> Some ((if is_arrow env t1 then 1 else 0) + n1 + n2)
        | _ -> None)
    | _ -> if changes env ty then None else Some 0

let ghost_count env ty = ghost_count env 0 ty

let is_annot_name n =
  String.length n >= 5 && String.equal (String.sub n 0 5) "annot"

(* refuse when a type variable that is a parameter's type in the generic
   type [gen] is instantiated by a function type in [inst] *)
let rec check_instance env ~what depth ~dom gen inst =
  if depth <= max_depth then
    match (desc env gen, desc env inst) with
    | (Types.Tvar _ | Tunivar _), _ ->
        if dom && is_arrow env inst then
          refuse
            "%s: a type variable that is a parameter's type is instantiated \
             with a function type"
            what
    | Tarrow (_, g1, g2, _), Tarrow (_, i1, i2, _) ->
        check_instance env ~what (depth + 1) ~dom:true g1 i1;
        check_instance env ~what (depth + 1) ~dom:false g2 i2
    | Ttuple gs, Ttuple is when List.length gs = List.length is ->
        List.iter2
          (fun (_, g) (_, i) ->
            check_instance env ~what (depth + 1) ~dom:false g i)
          gs is
    | Tconstr (_, gs, _), Tconstr (_, is, _)
      when List.length gs = List.length is ->
        List.iter2 (check_instance env ~what (depth + 1) ~dom:false) gs is
    | _ -> ()

type marks = {
  defs : (string * int * int * bool, unit) Hashtbl.t;
      (** parameters that get a ghost parameter before them *)
  uses : (string * int * int * bool, unit) Hashtbl.t;
      (** arguments that get a ghost argument before them *)
  param_locs : (string * int * int * bool, int) Hashtbl.t;
  arg_locs : (string * int * int * bool, int) Hashtbl.t;
  changed_toplevel : string list ref;
      (** top-level functions whose type the translation changes *)
  toplevel_counts : (string, int option) Hashtbl.t;
      (** for each of [changed_toplevel], [ghost_count] of its type *)
  annots : (string * int * int * bool, int option) Hashtbl.t;
      (** with [~effects], each [annot]-prefixed attribute on an expression, a
          pattern or a value binding, by its location: [Some n] when the
          annotated type changes, [n] being the number of ghost parameters the
          translation puts into it (one before each function-typed parameter, at
          every depth of the arrow spine); [None] when it does not change *)
  op_ctx : (string * int * int * bool, string) Hashtbl.t;
      (** for each constructor application, by its location, the name of the
          integer parameter of the nearest enclosing function that has one (its
          last integer parameter), when that name still denotes the parameter
          there (not shadowed); [rewrite ~from_context] passes it as an
          operation's ghost argument *)
}

let incr tbl k =
  Hashtbl.replace tbl k (1 + Option.value ~default:0 (Hashtbl.find_opt tbl k))

let is_library externals (p : Path.t) =
  match p with Pident id -> Hashtbl.mem externals (Ident.name id) | _ -> true

(* the parameter types of [ty] for [n] arguments, and the result type *)
let rec params_of env n ty =
  if n = 0 then ([], ty)
  else
    match desc env ty with
    | Types.Tarrow (lbl, t1, t2, _) ->
        let ps, r = params_of env (n - 1) t2 in
        ((lbl, t1) :: ps, r)
    | _ -> refuse "an application with more arguments than arrows"

(* the handler-running functions whose function-typed parameters get no
   ghost ([collect ~skip_handlers:true]): each [let f = fun ...] whose body
   applies [match_with] or [try_with] and whose type the translation changes
   only at its own function-typed parameters (no parameter type and not the
   result type changes), so that without those ghosts its type is the
   input's.  Returns the identifiers of such [f] and the locations of their
   [fun]s. *)
let handler_runners (ts : structure) =
  let ids =
    ref []
    (* global-ok: local to one call *)
  in
  let locs =
    Hashtbl.create 4
    (* global-ok: local to one call *)
  in
  let runs_handler (e : expression) =
    let found =
      ref false
      (* global-ok: local to one call *)
    in
    let it =
      {
        Tast_iterator.default_iterator with
        expr =
          (fun self e ->
            (match e.exp_desc with
            | Texp_apply ({ exp_desc = Texp_ident (p, _, _); _ }, _) -> (
                match Path.last p with
                | "match_with" | "try_with" -> found := true
                | _ -> ())
            | _ -> ());
            Tast_iterator.default_iterator.expr self e);
      }
    in
    it.expr it e;
    !found
  in
  let it =
    {
      Tast_iterator.default_iterator with
      value_binding =
        (fun self vb ->
          (match (vb.vb_pat.pat_desc, vb.vb_expr.exp_desc) with
          | Tpat_var (id, _, _), Texp_function (params, _)
            when runs_handler vb.vb_expr -> (
              let env = vb.vb_expr.exp_env in
              match params_of env (List.length params) vb.vb_expr.exp_type with
              | ps, res
                when (not (changes env res))
                     && List.for_all (fun (_, t) -> not (changes env t)) ps
                     && List.exists (fun (_, t) -> is_arrow env t) ps ->
                  ids := id :: !ids;
                  Hashtbl.replace locs (key_of vb.vb_expr.exp_loc) ()
              | _ -> ()
              | exception Refused _ -> ())
          | _ -> ());
          Tast_iterator.default_iterator.value_binding self vb);
    }
  in
  it.structure it ts;
  (!ids, locs)

let collect ?(skip_handlers = false) (ts : structure) =
  let skip_ids, skip_locs =
    if skip_handlers then handler_runners ts else ([], Hashtbl.create 1)
  in
  let skipped_id = function
    | Path.Pident id -> List.exists (Ident.same id) skip_ids
    | _ -> false
  in
  let m =
    {
      defs = Hashtbl.create 16;
      uses = Hashtbl.create 16;
      param_locs = Hashtbl.create 64;
      arg_locs = Hashtbl.create 64;
      changed_toplevel = ref [];
      toplevel_counts = Hashtbl.create 8;
      annots = Hashtbl.create 8;
      op_ctx = Hashtbl.create 8;
    }
  in
  (* the integer variable parameters of the enclosing functions, innermost
     function first and, within one function, its last parameter first *)
  let int_params =
    ref []
    (* global-ok: local to one call of [collect] *)
  in
  let is_int env ty =
    match desc env ty with
    | Types.Tconstr (p, [], _) -> Path.same p Predef.path_int
    | _ -> false
  in
  let externals =
    Hashtbl.create 8 (* global-ok: local to one call of [collect] *)
  in
  List.iter
    (fun it ->
      match it.str_desc with
      | Tstr_primitive vd -> Hashtbl.replace externals vd.val_name.txt ()
      | Tstr_value (_, vbs) ->
          List.iter
            (fun vb ->
              match vb.vb_pat.pat_desc with
              | Tpat_var (id, name, _)
                when changes vb.vb_pat.pat_env vb.vb_pat.pat_type
                     && not (skipped_id (Path.Pident id)) ->
                  m.changed_toplevel := name.txt :: !(m.changed_toplevel);
                  Hashtbl.replace m.toplevel_counts name.txt
                    (ghost_count vb.vb_pat.pat_env vb.vb_pat.pat_type)
              | _ -> ())
            vbs
      | _ -> ())
    ts.str_items;
  let ident_value (e : expression) p (vd : Types.value_description) =
    let what = Printf.sprintf "%s at %s" (Path.name p) (str_of_loc e.exp_loc) in
    check_instance e.exp_env ~what 0 ~dom:false vd.val_type e.exp_type;
    if is_library externals p && changes e.exp_env e.exp_type then
      refuse "%s: a library value whose type the translation changes" what
  in
  let record_annots ?(unchanged = false) env ty (attrs : Parsetree.attributes) =
    List.iter
      (fun (a : Parsetree.attribute) ->
        if is_annot_name a.attr_name.txt then
          Hashtbl.replace m.annots (key_of a.attr_loc)
            (if (not unchanged) && changes env ty then
               match ghost_count env ty with
               | Some n -> Some n
               | None ->
                   refuse
                     "%s: an annotation on a type that changes under a tuple \
                      or a type constructor"
                     (str_of_loc a.attr_loc)
             else None))
      attrs
  in
  let pat : type k. Tast_iterator.iterator -> k general_pattern -> unit =
   fun self p ->
    record_annots
      ~unchanged:
        (match p.pat_desc with
        | Tpat_var (id, _, _) -> skipped_id (Path.Pident id)
        | _ -> false)
      p.pat_env p.pat_type p.pat_attributes;
    Tast_iterator.default_iterator.pat self p
  in
  let iter =
    {
      Tast_iterator.default_iterator with
      pat;
      value_binding =
        (fun self vb ->
          record_annots
            ~unchanged:(Hashtbl.mem skip_locs (key_of vb.vb_expr.exp_loc))
            vb.vb_pat.pat_env vb.vb_pat.pat_type vb.vb_attributes;
          Tast_iterator.default_iterator.value_binding self vb);
      expr =
        (fun self e ->
          record_annots
            ~unchanged:(Hashtbl.mem skip_locs (key_of e.exp_loc))
            e.exp_env e.exp_type e.exp_attributes;
          match e.exp_desc with
          | Texp_ident (p, _, vd) ->
              ident_value e p vd;
              Tast_iterator.default_iterator.expr self e
          | Texp_apply (funct, args) ->
              let library =
                match funct.exp_desc with
                | Texp_ident (p, _, vd) ->
                    let what =
                      Printf.sprintf "%s at %s" (Path.name p)
                        (str_of_loc funct.exp_loc)
                    in
                    check_instance funct.exp_env ~what 0 ~dom:false vd.val_type
                      funct.exp_type;
                    is_library externals p
                | _ -> false
              in
              let skipped =
                match funct.exp_desc with
                | Texp_ident (p, _, _) -> skipped_id p
                | _ -> false
              in
              let ps, res =
                params_of funct.exp_env (List.length args) funct.exp_type
              in
              List.iter2
                (fun (lbl, pty) (_, arg) ->
                  match arg with
                  | Omitted () ->
                      if is_arrow funct.exp_env pty then
                        refuse "%s: an omitted function-typed argument"
                          (str_of_loc e.exp_loc)
                  | Arg a ->
                      incr m.arg_locs (key_of a.exp_loc);
                      if library then (
                        if changes funct.exp_env pty then
                          refuse
                            "%s: a library function applied at a parameter \
                             whose type the translation changes"
                            (str_of_loc a.exp_loc))
                      else if is_arrow funct.exp_env pty && not skipped then
                        if lbl <> Asttypes.Nolabel then
                          refuse "%s: a labelled function-typed argument"
                            (str_of_loc a.exp_loc)
                        else Hashtbl.replace m.uses (key_of a.exp_loc) ())
                ps args;
              if library && changes funct.exp_env res then
                refuse
                  "%s: a library application whose result type the translation \
                   changes"
                  (str_of_loc e.exp_loc);
              (* the head itself was checked above; visit the rest *)
              (match funct.exp_desc with
              | Texp_ident _ -> ()
              | _ -> self.expr self funct);
              List.iter
                (fun (_, arg) ->
                  match arg with Arg a -> self.expr self a | Omitted () -> ())
                args
          | Texp_function (params, body) ->
              let skipped = Hashtbl.mem skip_locs (key_of e.exp_loc) in
              let res =
                List.fold_left
                  (fun ty fp ->
                    (match fp.fp_kind with
                    | Tparam_pat pat ->
                        incr m.param_locs (key_of fp.fp_loc);
                        if is_arrow pat.pat_env pat.pat_type && not skipped then
                          if fp.fp_arg_label <> Asttypes.Nolabel then
                            refuse "%s: a labelled function-typed parameter"
                              (str_of_loc fp.fp_loc)
                          else Hashtbl.replace m.defs (key_of fp.fp_loc) ()
                    | Tparam_optional_default (pat, _) ->
                        if is_arrow pat.pat_env pat.pat_type then
                          refuse "%s: an optional function-typed parameter"
                            (str_of_loc fp.fp_loc));
                    match desc e.exp_env ty with
                    | Types.Tarrow (_, _, t2, _) -> t2
                    | _ -> ty)
                  e.exp_type params
              in
              (match body with
              | Tfunction_cases _ -> (
                  match desc e.exp_env res with
                  | Types.Tarrow (_, t1, _, _) when is_arrow e.exp_env t1 ->
                      refuse "%s: a [function] matching a function value"
                        (str_of_loc e.exp_loc)
                  | _ -> ())
              | Tfunction_body _ -> ());
              let saved = !int_params in
              List.iter
                (fun fp ->
                  match fp.fp_kind with
                  | Tparam_pat
                      {
                        pat_desc = Tpat_var (id, name, _);
                        pat_env;
                        pat_type;
                        _;
                      }
                    when is_int pat_env pat_type ->
                      int_params := (id, name.txt) :: !int_params
                  | _ -> ())
                params;
              Common.Timer.protect
                ~finally:(fun () -> int_params := saved)
                (fun () -> Tast_iterator.default_iterator.expr self e)
          | Texp_construct _ ->
              (* the performing context's candidate: the innermost integer
                 parameter whose name still denotes it here *)
              (match
                 List.find_opt
                   (fun (id, name) ->
                     match
                       Env.find_value_by_name (Longident.Lident name) e.exp_env
                     with
                     | Path.Pident id', _ -> Ident.same id id'
                     | _ -> false
                     | exception Not_found -> false)
                   !int_params
               with
              | Some (_, name) ->
                  Hashtbl.replace m.op_ctx (key_of e.exp_loc) name
              | None -> ());
              Tast_iterator.default_iterator.expr self e
          | _ -> Tast_iterator.default_iterator.expr self e);
    }
  in
  iter.structure iter ts;
  m

(* attribute payload strings of the parsed structure, for the annotation
   check *)
let payload_strings (ps : Parsetree.structure) =
  let acc =
    ref []
    (* global-ok: local to one call *)
  in
  let it =
    {
      Ast_iterator.default_iterator with
      expr =
        (fun self e ->
          (match e.pexp_desc with
          | Pexp_constant { pconst_desc = Pconst_string (s, _, _); _ } ->
              acc := s :: !acc
          | _ -> ());
          Ast_iterator.default_iterator.expr self e);
    }
  in
  List.iter
    (fun (si : Parsetree.structure_item) ->
      match si.pstr_desc with Pstr_attribute a -> it.attribute it a | _ -> ())
    ps;
  !acc

let has_annot_attribute (ps : Parsetree.structure) =
  let found =
    ref false
    (* global-ok: local to one call *)
  in
  let check (a : Parsetree.attribute) =
    let n = a.attr_name.txt in
    if String.length n >= 5 && String.equal (String.sub n 0 5) "annot" then
      found := true
  in
  let it =
    { Ast_iterator.default_iterator with attribute = (fun _ a -> check a) }
  in
  List.iter
    (fun (si : Parsetree.structure_item) ->
      match si.pstr_desc with
      | Pstr_attribute _ -> ()
      | _ -> it.structure_item it si)
    ps;
  !found

let mentions_word s w =
  let is_id c =
    match c with
    | 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' | '\'' -> true
    | _ -> false
  in
  let n = String.length s and k = String.length w in
  let rec go i =
    if i + k > n then false
    else if
      String.equal (String.sub s i k) w
      && (i = 0 || not (is_id s.[i - 1]))
      && (i + k = n || not (is_id s.[i + k]))
    then true
    else go (i + 1)
  in
  k > 0 && go 0

(* [ghost_annot_text s]: the text of a type annotation ([annot],
   [annot_MB]) with [int -> ] put before each function-typed parameter, and
   the number put.  The text is split at the arrows [->] that are outside
   every bracket; a parameter (an optional binder [x :] followed by its type)
   is function-typed when its type is one parenthesised group whose own
   text has such an arrow, and it is then rewritten inside too.  A
   parenthesised group in result position is rewritten inside as well, so a
   computation type [( ... |> T / S => S')] is left as it is (no arrow at its
   top).  The caller compares the number with the count of the OCaml type
   ([ghost_count]) and refuses the program when they differ, so a text this
   reading misplaces never reaches the constraint generator. *)
let ghost_annot_text (s : string) : string * int =
  let n_ghosts =
    ref 0
    (* global-ok: local to one call *)
  in
  let split_arrows t =
    let len = String.length t in
    let segs = ref [] and start = ref 0 and depth = ref 0 in
    let i = ref 0 in
    while !i < len do
      (match t.[!i] with
      | '(' | '[' | '{' -> Stdlib.incr depth
      | ')' | ']' | '}' -> Stdlib.decr depth
      | '-' when !depth = 0 && !i + 1 < len && t.[!i + 1] = '>' ->
          segs := String.sub t !start (!i - !start) :: !segs;
          start := !i + 2;
          Stdlib.incr i
      | _ -> ());
      Stdlib.incr i
    done;
    List.rev (String.sub t !start (len - !start) :: !segs)
  in
  (* [Some inner] when [t] (trimmed) is one parenthesised group *)
  let paren_group t =
    let t = String.trim t in
    let len = String.length t in
    if len >= 2 && t.[0] = '(' && t.[len - 1] = ')' then (
      let depth = ref 0 and closes_early = ref false in
      String.iteri
        (fun i c ->
          match c with
          | '(' | '[' | '{' -> Stdlib.incr depth
          | ')' | ']' | '}' ->
              Stdlib.decr depth;
              if !depth = 0 && i < len - 1 then closes_early := true
          | _ -> ())
        t;
      if !closes_early then None else Some (String.sub t 1 (len - 2)))
    else None
  in
  (* a leading binder [x :], not the [{v: ...}] of a refinement *)
  let split_binder seg =
    let len = String.length seg in
    let i = ref 0 in
    while !i < len && (seg.[!i] = ' ' || seg.[!i] = '\n' || seg.[!i] = '\t') do
      Stdlib.incr i
    done;
    let j = ref !i in
    while
      !j < len
      &&
      match seg.[!j] with
      | 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' | '\'' -> true
      | _ -> false
    do
      Stdlib.incr j
    done;
    let k = ref !j in
    while !k < len && (seg.[!k] = ' ' || seg.[!k] = '\n' || seg.[!k] = '\t') do
      Stdlib.incr k
    done;
    if
      !j > !i
      && (match seg.[!i] with 'a' .. 'z' | '_' -> true | _ -> false)
      && !k < len
      && seg.[!k] = ':'
      && not (!k + 1 < len && seg.[!k + 1] = ':')
    then (String.sub seg 0 (!k + 1), String.sub seg (!k + 1) (len - !k - 1))
    else ("", seg)
  in
  let rec ty t =
    match split_arrows t with
    | [ single ] -> (
        match paren_group single with
        | Some inner when List.length (split_arrows inner) > 1 ->
            " (" ^ ty inner ^ ")"
        | _ -> single)
    | segs ->
        let rec go = function
          | [] -> []
          | [ last ] -> [ ty last ]
          | seg :: rest ->
              let binder, body = split_binder seg in
              let fun_typed =
                match paren_group body with
                | Some inner -> List.length (split_arrows inner) > 1
                | None -> false
              in
              let seg' = binder ^ ty body in
              if fun_typed then (
                Stdlib.incr n_ghosts;
                " int " :: seg' :: go rest)
              else seg' :: go rest
        in
        String.concat "->" (go segs)
  in
  let s' = ty s in
  (s', !n_ghosts)

let ghost_arg () =
  let open Ast_helper in
  let loc = !default_loc in
  Exp.apply
    (Exp.ident { txt = Longident.Lident inst_name; loc })
    [
      (Asttypes.Nolabel, Exp.construct { txt = Longident.Lident "()"; loc } None);
    ]

let ghost_param n : Parsetree.function_param =
  let open Ast_helper in
  let loc = !default_loc in
  {
    pparam_loc = loc;
    pparam_desc =
      Pparam_val
        ( Asttypes.Nolabel,
          None,
          Pat.constraint_
            (Pat.var { txt = param_prefix ^ string_of_int n; loc })
            (Typ.constr { txt = Longident.Lident "int"; loc } []) );
  }

let ghost_external () =
  let open Ast_helper in
  let loc = !default_loc in
  Str.primitive
    (Val.mk ~prim:[ "unknown" ] { txt = inst_name; loc }
       (Typ.arrow Asttypes.Nolabel
          (Typ.constr { txt = Longident.Lident "unit"; loc } [])
          (Typ.constr { txt = Longident.Lident "int"; loc } [])))

(* the operation constructors of the effect type: the constructors of the
   type that the program's [external perform : 'a t -> 'a] takes, each with
   its number of arguments; empty when there is no such declaration *)
let operations (ps : Parsetree.structure) =
  let ops =
    Hashtbl.create 8
    (* global-ok: local to one call *)
  in
  let eff_type =
    List.find_map
      (fun (si : Parsetree.structure_item) ->
        match si.pstr_desc with
        | Pstr_primitive
            {
              pval_name = { txt = "perform"; _ };
              pval_type =
                {
                  ptyp_desc =
                    Ptyp_arrow
                      ( _,
                        {
                          ptyp_desc = Ptyp_constr ({ txt = Lident t; _ }, _);
                          _;
                        },
                        _ );
                  _;
                };
              _;
            } ->
            Some t
        | _ -> None)
      ps
  in
  Option.iter
    (fun t ->
      List.iter
        (fun (si : Parsetree.structure_item) ->
          match si.pstr_desc with
          | Pstr_type (_, tds) ->
              List.iter
                (fun (td : Parsetree.type_declaration) ->
                  if String.equal td.ptype_name.txt t then
                    match td.ptype_kind with
                    | Ptype_variant cds ->
                        List.iter
                          (fun (cd : Parsetree.constructor_declaration) ->
                            match cd.pcd_args with
                            | Pcstr_tuple tys ->
                                Hashtbl.replace ops cd.pcd_name.txt
                                  (List.length tys)
                            | Pcstr_record _ ->
                                refuse
                                  "the operation %s has an inline record \
                                   argument"
                                  cd.pcd_name.txt)
                          cds
                    | _ -> ())
                tds
          | _ -> ())
        ps)
    eff_type;
  ops

let ghost_op_prefix = "__coar_ghost_op_"

(* how many operation constructions the last [insert] gave the performing
   context's integer instead of a site (for the trace only); RCaml translates one program at a time in one domain *)
let context_sites = ref 0 (* global-ok: reset by each [insert] *)

(* the payload text of an [annot]-prefixed attribute, when it is one string *)
let annot_payload (a : Parsetree.attribute) =
  match a.attr_payload with
  | PStr
      [
        ({
           pstr_desc =
             Pstr_eval
               ( ({
                    pexp_desc =
                      Pexp_constant { pconst_desc = Pconst_string (s, l, d); _ };
                    _;
                  } as e),
                 at );
           _;
         } as si);
      ] ->
      Some
        ( s,
          fun s' ->
            {
              a with
              attr_payload =
                PStr
                  [
                    {
                      si with
                      pstr_desc =
                        Pstr_eval
                          ( {
                              e with
                              pexp_desc =
                                Pexp_constant
                                  {
                                    pconst_desc = Pconst_string (s', l, d);
                                    pconst_loc = l;
                                  };
                            },
                            at );
                    };
                  ];
            } )
  | _ -> None

let rewrite ?(effects = false) ?(from_context = false) (m : marks)
    (ps : Parsetree.structure) =
  let counter =
    ref 0
    (* global-ok: local to one call of [rewrite] *)
  in
  let ops = if effects then operations ps else Hashtbl.create 1 in
  let op_sites =
    ref 0
    (* global-ok: local to one call of [rewrite] *)
  in
  let op_arity c =
    match c with
    | { Location.txt = Longident.Lident n; _ } -> Hashtbl.find_opt ops n
    | _ -> None
  in
  let defs_done =
    Hashtbl.create 16 (* global-ok: local to one call of [rewrite] *)
  in
  let uses_done =
    Hashtbl.create 16 (* global-ok: local to one call of [rewrite] *)
  in
  let mapper =
    {
      Ast_mapper.default_mapper with
      expr =
        (fun self (e : Parsetree.expression) ->
          let e =
            match e.pexp_desc with
            | Pexp_function (params, c, body) ->
                let params =
                  List.concat_map
                    (fun (p : Parsetree.function_param) ->
                      match p.pparam_desc with
                      | Pparam_val _
                        when Hashtbl.mem m.defs (key_of p.pparam_loc) ->
                          incr defs_done (key_of p.pparam_loc);
                          Stdlib.incr counter;
                          [ ghost_param !counter; p ]
                      | _ -> [ p ])
                    params
                in
                { e with pexp_desc = Pexp_function (params, c, body) }
            | Pexp_apply (f, args) ->
                let args =
                  List.concat_map
                    (fun ((lbl, (a : Parsetree.expression)) as arg) ->
                      if
                        lbl = Asttypes.Nolabel
                        && Hashtbl.mem m.uses (key_of a.pexp_loc)
                      then (
                        incr uses_done (key_of a.pexp_loc);
                        [ (Asttypes.Nolabel, ghost_arg ()); arg ])
                      else [ arg ])
                    args
                in
                { e with pexp_desc = Pexp_apply (f, args) }
            | Pexp_construct (c, arg) when Option.is_some (op_arity c) -> (
                (* (G3) an operation's ghost argument, first: with
                   [from_context], the performing context's integer parameter
                   ([marks.op_ctx]) when there is one, as POPL 2024's
                   hand-written ghost of the state handler is, and a site
                   otherwise *)
                Stdlib.incr op_sites;
                let ghost =
                  match
                    if from_context then
                      Hashtbl.find_opt m.op_ctx (key_of e.pexp_loc)
                    else None
                  with
                  | Some x ->
                      Stdlib.incr context_sites;
                      Ast_helper.Exp.ident
                        {
                          txt = Longident.Lident x;
                          loc = !Ast_helper.default_loc;
                        }
                  | None -> ghost_arg ()
                in
                let g = (None, ghost) in
                let mk items =
                  {
                    e with
                    pexp_desc =
                      Pexp_construct (c, Some (Ast_helper.Exp.tuple items));
                  }
                in
                match (op_arity c, arg) with
                | _, None ->
                    { e with pexp_desc = Pexp_construct (c, Some ghost) }
                | Some n, Some { pexp_desc = Pexp_tuple items; _ }
                  when n >= 2 && List.length items = n ->
                    mk (g :: items)
                | Some 1, Some a -> mk [ g; (None, a) ]
                | _ ->
                    refuse
                      "%s: an operation built from a value of its arguments"
                      (str_of_loc e.pexp_loc))
            | _ -> e
          in
          Ast_mapper.default_mapper.expr self e);
      pat =
        (fun self (p : Parsetree.pattern) ->
          let p =
            match p.ppat_desc with
            | Ppat_construct (c, Some (_, q))
              when Option.is_some (op_arity c)
                   && List.exists
                        (fun (a : Parsetree.attribute) ->
                          is_annot_name a.attr_name.txt)
                        (q.ppat_attributes
                        @
                        match q.ppat_desc with
                        | Ppat_tuple (items, _) ->
                            List.concat_map
                              (fun (_, (i : Parsetree.pattern)) ->
                                i.ppat_attributes)
                              items
                        | _ -> []) ->
                (* the effect inference reads an annotated argument of an
                   operation pattern against the operation's declared
                   arguments, and with the ghost first it found no typing
                   (a unification of [int] with the annotated function
                   type) *)
                refuse "%s: an annotated argument of an operation pattern"
                  (str_of_loc p.ppat_loc)
            | Ppat_construct (c, arg) when Option.is_some (op_arity c) -> (
                (* the handler's binder of the ghost argument, never read *)
                Stdlib.incr op_sites;
                let g =
                  ( None,
                    Ast_helper.Pat.var
                      {
                        txt = ghost_op_prefix ^ string_of_int !op_sites;
                        loc = !Ast_helper.default_loc;
                      } )
                in
                let mk vs items =
                  {
                    p with
                    ppat_desc =
                      Ppat_construct
                        ( c,
                          Some (vs, Ast_helper.Pat.tuple items Asttypes.Closed)
                        );
                  }
                in
                match (op_arity c, arg) with
                | _, None ->
                    { p with ppat_desc = Ppat_construct (c, Some ([], snd g)) }
                | _, Some (_, { ppat_desc = Ppat_any; _ }) -> p
                | ( Some n,
                    Some
                      ( vs,
                        { ppat_desc = Ppat_tuple (items, Asttypes.Closed); _ }
                      ) )
                  when n >= 2 && List.length items = n ->
                    mk vs (g :: items)
                | Some 1, Some (vs, q) -> mk vs [ g; (None, q) ]
                | _ ->
                    refuse "%s: an operation pattern not of its arguments"
                      (str_of_loc p.ppat_loc))
            | _ -> p
          in
          Ast_mapper.default_mapper.pat self p);
      type_declaration =
        (fun self (td : Parsetree.type_declaration) ->
          let td =
            match td.ptype_kind with
            | Ptype_variant cds when Hashtbl.length ops > 0 ->
                {
                  td with
                  ptype_kind =
                    Ptype_variant
                      (List.map
                         (fun (cd : Parsetree.constructor_declaration) ->
                           match cd.pcd_args with
                           | Pcstr_tuple tys
                             when Hashtbl.mem ops cd.pcd_name.txt ->
                               {
                                 cd with
                                 pcd_args =
                                   Pcstr_tuple
                                     (Ast_helper.Typ.constr
                                        {
                                          txt = Longident.Lident "int";
                                          loc = !Ast_helper.default_loc;
                                        }
                                        []
                                     :: tys);
                               }
                           | _ -> cd)
                         cds);
                }
            | _ -> td
          in
          Ast_mapper.default_mapper.type_declaration self td);
      attribute =
        (fun self (a : Parsetree.attribute) ->
          let a =
            if effects && is_annot_name a.attr_name.txt then
              match Hashtbl.find_opt m.annots (key_of a.attr_loc) with
              | Some None -> a
              | Some (Some n) -> (
                  match annot_payload a with
                  | Some (text, with_text) ->
                      let text', n' = ghost_annot_text text in
                      if n <> n' then
                        refuse
                          "%s: the annotation's text has %d function-typed \
                           parameters where its type has %d"
                          (str_of_loc a.attr_loc) n' n;
                      with_text text'
                  | None ->
                      refuse "%s: an annotation that is not one string"
                        (str_of_loc a.attr_loc))
              | None -> a
            else a
          in
          Ast_mapper.default_mapper.attribute self a);
    }
  in
  let ps' = mapper.structure mapper ps in
  let exactly_once marks done_ what =
    Hashtbl.iter
      (fun k () ->
        match Hashtbl.find_opt done_ k with
        | Some 1 -> ()
        | n ->
            let f, a, b, _ = k in
            refuse "the %s at %s:%d-%d was rewritten %d times" what f a b
              (Option.value ~default:0 n))
      marks
  in
  exactly_once m.defs defs_done "function-typed parameter";
  exactly_once m.uses uses_done "function-typed argument";
  (ps', !counter + !op_sites)

(* [insert ps]: [Ok (ps', n)] with [n] ghost parameters inserted (and
   [ps' == ps] when [n = 0]), or [Error why] when the program is refused;
   see the header for the contract. *)
let insert ?(effects = false) ?(from_context = false) ?(skip_handlers = false)
    (ps : Parsetree.structure) : (Parsetree.structure * int, string) result =
  context_sites := 0;
  try
    let ts, _, _, _, _ = Typemod.type_structure (Compmisc.initial_env ()) ps in
    let has_ops = effects && Hashtbl.length (operations ps) > 0 in
    let m = collect ~skip_handlers:(has_ops && skip_handlers) ts in
    let uniq tbl counts what =
      Hashtbl.iter
        (fun k () ->
          match Hashtbl.find_opt counts k with
          | Some 1 -> ()
          | _ ->
              let f, a, b, _ = k in
              refuse "the %s at %s:%d-%d is not located uniquely" what f a b)
        tbl
    in
    uniq m.defs m.param_locs "function-typed parameter";
    uniq m.uses m.arg_locs "function-typed argument";
    if Hashtbl.length m.defs = 0 && Hashtbl.length m.uses = 0 && not has_ops
    then Ok (ps, 0)
    else (
      if
        List.exists
          (fun (si : Parsetree.structure_item) ->
            match si.pstr_desc with
            | Pstr_module _ | Pstr_recmodule _ | Pstr_include _ -> true
            | _ -> false)
          ps
      then
        (* the annotation check below reads the top-level names and the
           top-level annotations only, so a module's own [[@@@assert]] on a
           function the translation changes would go unseen; P13's language
           has no modules *)
        refuse "a module or functor (outside P13's language)";
      if effects then
        (* every annotation outside the top-level items is one [collect]
           located, so [rewrite] puts the ghosts into its text or knows the
           annotated type does not change *)
        let it =
          {
            Ast_iterator.default_iterator with
            attribute =
              (fun _ (a : Parsetree.attribute) ->
                if
                  is_annot_name a.attr_name.txt
                  && not (Hashtbl.mem m.annots (key_of a.attr_loc))
                then
                  refuse
                    "%s: an annotation on a node the typed tree does not carry \
                     it on"
                    (str_of_loc a.attr_loc));
          }
        in
        List.iter
          (fun (si : Parsetree.structure_item) ->
            match si.pstr_desc with
            | Pstr_attribute _ -> ()
            | _ -> it.structure_item it si)
          ps
      else if has_annot_attribute ps then
        refuse "an [@annot] attribute describes a type without the ghosts";
      (* with [~effects], a top-level [[@@@assert "typeof(f) <: T"]] on a
         function [f] whose type changes gets the ghost parameters in [T]
         (the specification read with an unrefined, unread integer before
         each function-typed parameter, which the ghosted [f] meets exactly
         when [f] meets [T]); the other annotations naming [f] still refuse *)
      let ps =
        if not effects then ps
        else
          List.map
            (fun (si : Parsetree.structure_item) ->
              match si.pstr_desc with
              | Pstr_attribute ({ attr_name = { txt = "assert"; _ }; _ } as a)
                -> (
                  match annot_payload a with
                  | Some (text, with_text) -> (
                      let t = String.trim text in
                      let name_of pre =
                        let lp = String.length pre in
                        if
                          String.length t > lp
                          && String.equal (String.sub t 0 lp) pre
                        then
                          match String.index_opt t ')' with
                          | Some i ->
                              let name =
                                String.trim (String.sub t lp (i - lp))
                              in
                              let rest =
                                String.trim
                                  (String.sub t (i + 1)
                                     (String.length t - i - 1))
                              in
                              if
                                String.length rest >= 2
                                && String.equal (String.sub rest 0 2) "<:"
                              then
                                Some
                                  ( name,
                                    String.sub t 0 (i + 1),
                                    String.sub rest 2 (String.length rest - 2)
                                  )
                              else None
                          | None -> None
                        else None
                      in
                      match
                        match name_of "typeof(" with
                        | Some x -> Some x
                        | None -> name_of "type_of("
                      with
                      | Some (name, head, ty)
                        when Hashtbl.mem m.toplevel_counts name -> (
                          match Hashtbl.find m.toplevel_counts name with
                          | Some n ->
                              let ty', n' = ghost_annot_text ty in
                              if n <> n' then
                                refuse
                                  "the assertion on %s has %d function-typed \
                                   parameters where its type has %d"
                                  name n' n;
                              {
                                si with
                                pstr_desc =
                                  Pstr_attribute
                                    (with_text (head ^ " <: " ^ ty'));
                              }
                          | None ->
                              refuse
                                "the assertion on %s: its type changes under a \
                                 tuple or a type constructor"
                                name)
                      | _ -> si)
                  | None -> si)
              | _ -> si)
            ps
      in
      let asserted =
        if not effects then []
        else
          List.filter_map
            (fun (si : Parsetree.structure_item) ->
              match si.pstr_desc with
              | Pstr_attribute ({ attr_name = { txt = "assert"; _ }; _ } as a)
                -> (
                  match annot_payload a with
                  | Some (text, _) -> Some (String.trim text)
                  | None -> None)
              | _ -> None)
            ps
          |> List.filter (fun t ->
              List.exists
                (fun name ->
                  let h1 = "typeof(" ^ name ^ ")"
                  and h2 = "type_of(" ^ name ^ ")" in
                  let pre h =
                    String.length t >= String.length h
                    && String.equal (String.sub t 0 (String.length h)) h
                  in
                  pre h1 || pre h2)
                !(m.changed_toplevel))
      in
      let strings =
        List.filter
          (fun s -> not (List.mem (String.trim s) asserted))
          (payload_strings ps)
      in
      List.iter
        (fun name ->
          if List.exists (fun s -> mentions_word s name) strings then
            refuse "an annotation names %s, whose type the ghosts change" name)
        !(m.changed_toplevel);
      let ps', n = rewrite ~effects ~from_context m ps in
      let ps' = ghost_external () :: ps' in
      (try ignore (Typemod.type_structure (Compmisc.initial_env ()) ps')
       with exn when not (Common.Timer.is_async exn) ->
         refuse "the transformed program is ill-typed (%s)"
           (Printexc.to_string exn));
      Ok (ps', n))
  with
  | Refused why -> Error why
  | exn when not (Common.Timer.is_async exn) ->
      (* the typing of the input failed (the constraint generator, which
         types it again, reports why) *)
      Error ("the program does not type-check: " ^ Printexc.to_string exn)
