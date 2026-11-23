(* C extensions the front end (Frama-C 33) cannot type, made into C it can,
   with the program's meaning under sequential consistency (SC) kept.  The
   text stage of the command line has already turned the C11 qualifier
   [_Atomic] into the attribute [__p2a_atomic__] (the front end keeps it on
   the type it qualifies).

   Before typing, on the parse tree ([syntactic], registered with the front
   end):

   - Atomic objects.  A load or a store of an atomic object is one step, as
     a plain one is to the consumer, so an atomic object is read as a plain
     one, except where one C step both reads and writes it: an increment, a
     decrement or a compound assignment ([x += e]) is one atomic
     read-modify-write (C11 6.5.2.4, 6.5.16.2), while [x = x + 1] is two
     atomic steps and stays two.  Each update written as a whole statement,
     or whose value a whole statement assigns or initialises a variable with
     ([m = t++], [int m = t++]), is bracketed by the markers
     [__p2a_rmw_begin] and [__p2a_rmw_end]; whether its object is atomic is
     known only once the program is typed ([resolve]).  The roots of the
     updates written inside a larger expression are remembered, so that
     [resolve] can refuse them on an atomic object; the increment of a loop
     counter its for clause declares (not atomic there) is not one.  Done
     only in a program that has atomic objects.
   - GCC's [__atomic] builtins with an explicit type ([__atomic_load_n],
     [__atomic_store_n], [__atomic_exchange_n],
     [__atomic_compare_exchange_n], [__atomic_fetch_OP], [__atomic_OP_fetch]
     for OP in add, sub, and, or, xor) become statement expressions whose
     read-modify-write is one atomic region ([__VERIFIER_atomic_begin] ..
     [__VERIFIER_atomic_end]); the memory-order arguments are dropped (SC is
     the strongest order).  The pointer and the value are evaluated before
     the region, as GCC evaluates them before the operation; a weak
     compare-exchange may fail although the values are equal (a
     nondeterministic choice), as the builtin may.  [__atomic_thread_fence]
     and [__atomic_signal_fence] are no steps under SC.  Clang's
     [__c11_atomic] builtins, which its stdatomic.h makes of the C11 generic
     functions, are read as the GCC builtin of the same meaning.  A
     fetch-and-op on a signed integer wraps around, as C11 7.17.7.5 and GCC
     define it ([wrap_signed_updates], after typing).
   - An inline assembly statement with an empty template, no operands and
     no clobber but ["memory"] is a compiler barrier: no step under SC, and
     dropped.  Any other inline assembly statement is then given to [AsmModels.rewrite],
     which reads the ones whose instructions have a C reading.
   - A struct S whose last member is a flexible array ([T m[]] or GCC's
     [T m[0]], the length with any suffix) used as a member that is not the last one of another struct,
     which the front end refuses: when that member's name is never named in
     the program, its type becomes a copy of S without the flexible array.
     The copy has S's layout when the flexible array does not raise S's
     alignment, which [resolve] checks once the program is typed (refused
     otherwise); no access goes through the member, so no execution
     changes.

   After typing ([resolve], before anything else reads the program): the
   markers are resolved, a write of an atomic object whose root has the name
   of a remembered root is refused (by name, so conservatively: the front
   end has split such an update into a read and a write by then), the
   copies' layouts are checked, and the attribute is removed from every
   type.

   Contract: [resolve ()] rewrites the current project in place and returns
   the refused forms and the number of updates made atomic regions; a
   program without atomic objects, typed __atomic builtins, empty barriers
   and flexible arrays in inner members is left as it is. *)

open Cil_types
module C = Cabs

let attribute = "__p2a_atomic__"
let rmw_begin = "__p2a_rmw_begin"
let rmw_end = "__p2a_rmw_end"
let copy_prefix = "__p2a_prefix_"

(* What the parse-tree stage leaves for [resolve]: the roots of compound
   updates written inside expressions ([None]: a root that is not a
   variable), and the pairs (struct, copy without its flexible array). *)
let nested_roots : string option list ref = ref []
let copies : (string * string) list ref = ref []

(* ---- the parse tree ---- *)

let mk loc node = { C.expr_loc = loc; expr_node = node }
let stmt node = { C.stmt_ghost = false; stmt_node = node }
let var loc name = mk loc (C.VARIABLE name)
let call loc f args = mk loc (C.CALL (var loc f, args, []))
let paren loc e = mk loc (C.PAREN e)
let deref loc e = mk loc (C.UNARY (C.MEMOF, paren loc e))
let assign loc l r = mk loc (C.BINARY (C.ASSIGN, l, r))
let computation loc e = stmt (C.COMPUTATION (e, loc))
let int_const loc n = mk loc (C.CONSTANT (C.CONST_INT n))

(* [spec name = init;] *)
let declare loc spec name init =
  stmt (C.DEFINITION (C.DECDEF (None, (spec, [ ((name, C.JUSTBASE, [], loc), init) ]), loc)))

let typeof e = [ C.SpecType (C.TtypeofE e) ]
let int_spec = [ C.SpecType C.Tint ]

(* [extern RET name(void);] at the top level *)
let prototype loc ret name =
  let void_param = ([ C.SpecType C.Tvoid ], ("", C.JUSTBASE, [], loc)) in
  C.DECDEF
    ( None,
      ( [ C.SpecStorage C.EXTERN; C.SpecType ret ],
        [ ((name, C.PROTO (C.JUSTBASE, [ void_param ], [], false), [], loc), C.NO_INIT) ] ),
      loc )

let compound_assign = function
  | C.ADD_ASSIGN | C.SUB_ASSIGN | C.MUL_ASSIGN | C.DIV_ASSIGN | C.MOD_ASSIGN | C.BAND_ASSIGN
  | C.BOR_ASSIGN | C.XOR_ASSIGN | C.SHL_ASSIGN | C.SHR_ASSIGN ->
      true
  | _ -> false

let is_update e =
  match e.C.expr_node with
  | C.UNARY ((C.PREINCR | C.PREDECR | C.POSINCR | C.POSDECR), _) -> true
  | C.BINARY (op, _, _) -> compound_assign op
  | _ -> false

let updated e =
  match e.C.expr_node with
  | C.UNARY (_, l) | C.BINARY (_, l, _) -> l
  | _ -> e

(* The variable a left value is a part of, or that the pointer it goes
   through is held in. *)
let rec root e =
  match e.C.expr_node with
  | C.VARIABLE v -> Some v
  | C.PAREN e | C.INDEX (e, _) | C.MEMBEROF (e, _) | C.MEMBEROFPTR (e, _) | C.UNARY (C.MEMOF, e) -> root e
  | C.CAST (_, C.SINGLE_INIT e) -> root e
  | _ -> None

let rec strip e =
  match e.C.expr_node with C.PAREN e | C.CAST (_, C.SINGLE_INIT e) -> strip e | _ -> e

(* [lhs = u] for an update [u]: one C step that reads and writes [u]'s
   object, then a store of the old or new value. *)
let assigned_update e =
  match e.C.expr_node with C.BINARY (C.ASSIGN, _, u) when is_update (strip u) -> Some (strip u) | _ -> None

let is_atomic_attr (name, args) =
  name = attribute
  || name = "__attribute__"
     && List.exists (fun e -> match e.C.expr_node with C.VARIABLE a -> a = attribute | _ -> false) args

let atomic_spec spec = List.exists (function C.SpecAttr a -> is_atomic_attr a | _ -> false) spec

let has_atomic_attribute (file : C.file) =
  let found = ref false in
  let v =
    object
      inherit Cabsvisit.nopCabsVisitor

      (* the parser keeps [__attribute__((a))] as the attribute
         [__attribute__] with the argument [a] *)
      method! vattr a =
        if is_atomic_attr a then found := true;
        Cil.SkipChildren
    end
  in
  ignore (Cabsvisit.visitCabsFile v file);
  !found

(* The statement-level updates bracketed by the markers, the others' roots
   remembered. *)
let mark_updates (file : C.file) =
  let top = ref [] in
  let v =
    object
      inherit Cabsvisit.nopCabsVisitor

      method! vstmt s =
        let marked loc ss = (computation loc (call loc rmw_begin []) :: ss) @ [ computation loc (call loc rmw_end []) ] in
        match s.C.stmt_node with
        | C.COMPUTATION (e, loc) when is_update e || (match assigned_update e with Some _ -> true | None -> false) ->
            top := (match assigned_update e with Some u -> u | None -> e) :: !top;
            Cil.ChangeDoChildrenPost
              ([ s ], fun ss -> [ stmt (C.BLOCK ({ C.blabels = []; battrs = []; bstmts = marked loc ss }, loc, loc)) ])
        | C.DEFINITION (C.DECDEF (_, (_, [ (_, C.SINGLE_INIT e) ]), loc)) when is_update (strip e) ->
            (* [T m = t++;]: the markers beside the declaration, which a
               block would scope *)
            top := strip e :: !top;
            Cil.ChangeDoChildrenPost ([ s ], marked loc)
        | C.FOR (_, C.FC_DECL (C.DECDEF (_, (spec, names), _)), _, incr, _, _)
          when is_update incr && not (atomic_spec spec) ->
            (* a loop counter the for clause declares is not atomic unless
               declared so there *)
            (match root (updated incr) with
             | Some r when List.exists (fun ((n, _, attrs, _), _) -> n = r && not (List.exists is_atomic_attr attrs)) names ->
                 top := incr :: !top
             | _ -> ());
            Cil.DoChildren
        | _ -> Cil.DoChildren

      method! vexpr e =
        if is_update e && not (List.memq e !top) then nested_roots := root (updated e) :: !nested_roots;
        Cil.DoChildren
    end
  in
  Cabsvisit.visitCabsFile v file

(* GCC's typed __atomic builtins, as statement expressions. *)
let fresh =
  let n = ref 0 in
  fun base ->
    incr n;
    Printf.sprintf "__p2a_%s%d" base !n

let fetch_ops =
  [ ("add", C.ADD); ("sub", C.SUB); ("and", C.BAND); ("or", C.BOR); ("xor", C.XOR) ]

let builtin_op name =
  let pre = "__atomic_fetch_" and post_pre = "__atomic_" and post = "_fetch" in
  let has_prefix p = String.length name > String.length p && String.sub name 0 (String.length p) = p in
  if has_prefix pre then
    Option.map (fun op -> (`Old, op)) (List.assoc_opt (String.sub name (String.length pre) (String.length name - String.length pre)) fetch_ops)
  else if has_prefix post_pre && Filename.check_suffix name post then
    let mid = String.sub name (String.length post_pre) (String.length name - String.length post_pre - String.length post) in
    Option.map (fun op -> (`New, op)) (List.assoc_opt mid fetch_ops)
  else None

let is_zero e = match e.C.expr_node with C.CONSTANT (C.CONST_INT "0") -> true | _ -> false

(* The base of the name of the variable a fetch-and-op builtin's new value
   is computed into ([__p2a_wrap<n>]); [wrap_signed_updates] finds the
   operation by it once the program is typed. *)
let wrap_base = "wrap"

(* Whether the program's builtins were expanded (the region markers are then
   declared). *)
let expanded = ref false

(* The object [p] is the address of, when [p] is [&lv] (or [(&lv)->m]
   paths of it) with [lv] a path of variables, members and constant indices:
   an object whose evaluation reads nothing. *)
let fixed_object p =
  let rec path e =
    match e.C.expr_node with
    | C.VARIABLE _ -> Some e
    | C.PAREN e -> path e
    | C.MEMBEROF (e', m) -> Option.map (fun e' -> { e with C.expr_node = C.MEMBEROF (e', m) }) (path e')
    | C.MEMBEROFPTR (q, m) -> (
        match (strip q).C.expr_node with
        | C.UNARY (C.ADDROF, e') -> Option.map (fun e' -> { e with C.expr_node = C.MEMBEROF (e', m) }) (path e')
        | _ -> None)
    | C.INDEX (e', i) -> (
        match (strip i).C.expr_node with
        | C.CONSTANT (C.CONST_INT _) -> Option.map (fun e' -> { e with C.expr_node = C.INDEX (e', i) }) (path e')
        | _ -> None)
    | _ -> None
  in
  match (strip p).C.expr_node with C.UNARY (C.ADDROF, e) -> path e | _ -> None

let expand_builtin loc name args =
  let body stmts = Some (mk loc (C.GNU_BODY { C.blabels = []; battrs = []; bstmts = stmts })) in
  let region inner = (computation loc (call loc "__VERIFIER_atomic_begin" [])) :: inner @ [ computation loc (call loc "__VERIFIER_atomic_end" []) ] in
  (* the pointer and the value evaluated once, before the region; the
     pointer is not held in a variable when it is the address of a path of
     variables, members and constant indices, whose evaluation reads
     nothing, so that an atomic variable the builtin is applied to does not
     become one whose address is taken *)
  let pointer p =
    match fixed_object p with
    | Some lv -> ([], paren loc lv)
    | None ->
        let x = fresh "p" in
        ([ declare loc (typeof p) x (C.SINGLE_INIT (paren loc p)) ], deref loc (var loc x))
  in
  let value obj e = let x = fresh "v" in (declare loc (typeof obj) x (C.SINGLE_INIT (paren loc e)), var loc x) in
  let result =
    match (name, args) with
    | "__atomic_load_n", [ p; _ ] ->
        let dp, vp = pointer p in
        body (dp @ [ computation loc vp ])
    | "__atomic_store_n", [ p; e; _ ] ->
        let dp, vp = pointer p in
        let dv, vv = value vp e in
        body (dp @ [ dv; computation loc (assign loc vp vv) ])
    | "__atomic_exchange_n", [ p; e; _ ] ->
        let dp, vp = pointer p in
        let dv, vv = value vp e in
        let r = fresh "r" in
        body
          (dp @ [ dv; declare loc (typeof vp) r C.NO_INIT ]
          @ region
              [ computation loc (assign loc (var loc r) vp);
                computation loc (assign loc vp vv) ]
          @ [ computation loc (var loc r) ])
    | "__atomic_compare_exchange_n", [ p; expected; desired; weak; _; _ ] ->
        (* GCC: if *p equals *expected, *p becomes desired and the result is
           true; otherwise *expected becomes *p (outside the atomic
           operation) and the result is false *)
        let dp, vp = pointer p in
        let dd, vd = value vp desired in
        let de, ve = let x = fresh "e" in (declare loc (typeof expected) x (C.SINGLE_INIT (paren loc expected)), var loc x) in
        let x = fresh "x" and c = fresh "c" and ok = fresh "ok" in
        let fail_spuriously, may_fail =
          if is_zero weak then ([], None)
          else
            let w = fresh "w" in
            ( [ declare loc int_spec w
                  (C.SINGLE_INIT (mk loc (C.BINARY (C.AND, paren loc weak, call loc "__VERIFIER_nondet_int" [])))) ],
              Some (var loc w) )
        in
        let equal = mk loc (C.BINARY (C.EQ, var loc c, var loc x)) in
        let cond = match may_fail with None -> equal | Some w -> mk loc (C.BINARY (C.AND, equal, mk loc (C.UNARY (C.NOT, w)))) in
        body
          (dp @ [ dd; de; declare loc (typeof vp) x (C.SINGLE_INIT (deref loc ve));
             declare loc (typeof vp) c C.NO_INIT; declare loc int_spec ok C.NO_INIT ]
          @ fail_spuriously
          @ region
              [ computation loc (assign loc (var loc c) vp);
                stmt
                  (C.IF
                     ( cond,
                       stmt (C.BLOCK ({ C.blabels = []; battrs = [];
                                        bstmts = [ computation loc (assign loc vp vd);
                                                   computation loc (assign loc (var loc ok) (int_const loc "1")) ] }, loc, loc)),
                       computation loc (assign loc (var loc ok) (int_const loc "0")),
                       loc )) ]
          @ [ stmt (C.IF (mk loc (C.UNARY (C.NOT, var loc ok)), computation loc (assign loc (deref loc ve) (var loc c)), stmt (C.NOP (None, loc)), loc));
              computation loc (var loc ok) ])
    | ("__atomic_thread_fence" | "__atomic_signal_fence"), [ _ ] ->
        Some (mk loc (C.CAST (([ C.SpecType C.Tvoid ], C.JUSTBASE), C.SINGLE_INIT (int_const loc "0"))))
    | _, [ p; e; _ ] -> (
        match builtin_op name with
        | Some (which, op) ->
            let dp, vp = pointer p in
        let dv, vv = value vp e in
            let r = fresh "r" and n = fresh wrap_base in
            body
              (dp @ [ dv; declare loc (typeof vp) r C.NO_INIT; declare loc (typeof vp) n C.NO_INIT ]
              @ region
                  [ computation loc (assign loc (var loc r) vp);
                    computation loc (assign loc (var loc n) (mk loc (C.BINARY (op, var loc r, vv))));
                    computation loc (assign loc vp (var loc n)) ]
              @ [ computation loc (var loc (match which with `Old -> r | `New -> n)) ])
        | None -> None)
    | _ -> None
  in
  if result <> None && not (String.ends_with ~suffix:"fence" name) then expanded := true;
  result

(* Clang's C11 builtins, which clang's stdatomic.h makes of [atomic_load],
   [atomic_store], [atomic_fetch_add] and the others, as the GCC builtin of
   the same meaning (clang's documentation of the __c11_atomic builtins: the
   C11 generic functions of 7.17.7-7.17.8 with their memory-order
   arguments): [__c11_atomic_compare_exchange_strong] and [_weak] are the
   GCC one with a constant weak argument, and [__c11_atomic_init] is a
   store (C11 7.17.2.2: an initialisation, not an atomic operation, which
   no other thread may race with).  A [__c11_atomic_fetch_add] on an atomic
   pointer adds in units of the pointee, as the C addition the GCC
   expansion writes does.  Returns the GCC name and arguments, or [None]
   for any other name and arity. *)
let c11_builtin loc name args =
  let pre = "__c11_atomic_" in
  let n = String.length pre in
  if String.length name <= n || String.sub name 0 n <> pre then None
  else
    let rest = String.sub name n (String.length name - n) in
    match (rest, args) with
    | "load", [ _; _ ] -> Some ("__atomic_load_n", args)
    | "store", [ _; _; _ ] -> Some ("__atomic_store_n", args)
    | "init", [ p; e ] -> Some ("__atomic_store_n", [ p; e; int_const loc "5" ])
    | "exchange", [ _; _; _ ] -> Some ("__atomic_exchange_n", args)
    | "compare_exchange_strong", [ p; e; d; s; f ] ->
        Some ("__atomic_compare_exchange_n", [ p; e; d; int_const loc "0"; s; f ])
    | "compare_exchange_weak", [ p; e; d; s; f ] ->
        Some ("__atomic_compare_exchange_n", [ p; e; d; int_const loc "1"; s; f ])
    | ("thread_fence" | "signal_fence"), [ _ ] -> Some ("__atomic_" ^ rest, args)
    | _, [ _; _; _ ]
      when String.length rest > 6
           && String.sub rest 0 6 = "fetch_"
           && List.mem_assoc (String.sub rest 6 (String.length rest - 6)) fetch_ops ->
        Some ("__atomic_" ^ rest, args)
    | _ -> None

let expand_builtins (file : C.file) =
  let v =
    object
      inherit Cabsvisit.nopCabsVisitor

      method! vexpr e =
        match e.C.expr_node with
        | C.CALL ({ C.expr_node = C.VARIABLE name; _ }, _, [])
          when String.length name > 9 && String.sub name 0 9 = "__atomic_" ->
            Cil.ChangeDoChildrenPost
              ( e,
                fun e ->
                  match e.C.expr_node with
                  | C.CALL (_, args, []) -> (
                      match expand_builtin e.C.expr_loc name args with Some e' -> e' | None -> e)
                  | _ -> e )
        | C.CALL ({ C.expr_node = C.VARIABLE name; _ }, args, [])
          when c11_builtin e.C.expr_loc name args <> None ->
            Cil.ChangeDoChildrenPost
              ( e,
                fun e ->
                  match e.C.expr_node with
                  | C.CALL (_, args, []) -> (
                      match c11_builtin e.C.expr_loc name args with
                      | Some (gcc, args) -> (
                          match expand_builtin e.C.expr_loc gcc args with Some e' -> e' | None -> e)
                      | None -> e)
                  | _ -> e )
        | _ -> Cil.DoChildren

      method! vstmt s =
        match s.C.stmt_node with
        | C.ASM (_, template, details, loc)
          when String.trim (String.concat "" template) = ""
               && (match details with
                   | None -> true
                   | Some d -> d.C.aoutputs = [] && d.ainputs = [] && d.alabels = []
                               && List.for_all (fun c -> c = "memory") d.aclobbers) ->
            Cil.ChangeTo [ stmt (C.NOP (None, loc)) ]
        | _ -> Cil.DoChildren
    end
  in
  Cabsvisit.visitCabsFile v file

(* Structs whose last member is a flexible array, used as a member that is
   not the last one of another struct. *)
let flexible_last fields =
  match List.rev fields with
  | C.FIELD (_, names) :: _ -> (
      match List.rev names with
      | ((_, C.ARRAY (C.JUSTBASE, _, { C.expr_node = C.NOTHING; _ }), _, _), None) :: _ -> true
      | ((_, C.ARRAY (C.JUSTBASE, _, { C.expr_node = C.CONSTANT (C.CONST_INT n); _ }), _, _), None) :: _ ->
          (* GCC's zero-length array, its length written with any suffix *)
          String.for_all (fun c -> c = '0' || c = 'u' || c = 'U' || c = 'l' || c = 'L') n
      | _ -> false)
  | _ -> false


let without_last fields =
  match List.rev fields with
  | C.FIELD (spec, names) :: rest -> (
      match List.rev (List.tl (List.rev names)) with
      | [] -> List.rev rest
      | names' -> List.rev (C.FIELD (spec, names') :: rest))
  | _ -> fields

let rec named_definition spec =
  List.exists
    (function
      | C.SpecType (C.Tstruct (n, Some fs, _) | C.Tunion (n, Some fs, _)) ->
          n <> "" || List.exists (function C.FIELD (s, _) -> named_definition s | _ -> false) fs
      | C.SpecType (C.Tenum (n, Some _, _)) -> n <> ""
      | _ -> false)
    spec

let definition_spec = function
  | C.ONLYTYPEDEF (spec, _) | C.TYPEDEF ((spec, _), _) | C.DECDEF (_, (spec, _), _) -> Some spec
  | _ -> None

let copy_flexible_structs ((path, defs) : C.file) =
  (* the structs defined at the top level, by name *)
  let structs = Hashtbl.create 16 in
  List.iter
    (fun (_, d) ->
      match definition_spec d with
      | Some spec ->
          List.iter
            (function
              | C.SpecType (C.Tstruct (n, Some fs, attrs)) when n <> "" -> Hashtbl.replace structs n (fs, attrs)
              | _ -> ())
            spec
      | None -> ())
    defs;
  let flexible n = match Hashtbl.find_opt structs n with Some (fs, _) -> flexible_last fs | None -> false in
  (* the member names the program names *)
  let named = Hashtbl.create 64 in
  let v =
    object
      inherit Cabsvisit.nopCabsVisitor

      method! vexpr e =
        (match e.C.expr_node with C.MEMBEROF (_, m) | C.MEMBEROFPTR (_, m) -> Hashtbl.replace named m () | _ -> ());
        Cil.DoChildren

      method! vinitexpr i =
        (match i with
         | C.COMPOUND_INIT l ->
             let rec what = function
               | C.INFIELD_INIT (m, w) -> Hashtbl.replace named m (); what w
               | C.ATINDEX_INIT (_, w) -> what w
               | _ -> ()
             in
             List.iter (fun (w, _) -> what w) l
         | _ -> ());
        Cil.DoChildren
    end
  in
  ignore (Cabsvisit.visitCabsFile v (path, defs));
  let made = Hashtbl.create 4 in
  (* a member group of one name, not the last member, of a flexible struct
     type, whose name the program never names: the copy's type *)
  let retype_fields fields =
    let n = List.length fields in
    List.mapi
      (fun i f ->
        match f with
        | C.FIELD (spec, [ (((m, C.JUSTBASE, _, _), None) as name) ]) when i < n - 1 && not (Hashtbl.mem named m) ->
            let spec' =
              List.map
                (function
                  | C.SpecType (C.Tstruct (s, None, a)) when flexible s && not (named_definition (List.concat_map (function C.FIELD (sp, _) -> sp | _ -> []) (fst (Hashtbl.find structs s)))) ->
                      Hashtbl.replace made s ();
                      C.SpecType (C.Tstruct (copy_prefix ^ s, None, a))
                  | x -> x)
                spec
            in
            C.FIELD (spec', [ name ])
        | f -> f)
      fields
  in
  let retype_spec =
    List.map (function
      | C.SpecType (C.Tstruct (n, Some fs, a)) -> C.SpecType (C.Tstruct (n, Some (retype_fields fs), a))
      | x -> x)
  in
  let defs =
    List.map
      (fun (g, d) ->
        ( g,
          match d with
          | C.ONLYTYPEDEF (spec, loc) -> C.ONLYTYPEDEF (retype_spec spec, loc)
          | C.TYPEDEF ((spec, names), loc) -> C.TYPEDEF ((retype_spec spec, names), loc)
          | C.DECDEF (a, (spec, names), loc) -> C.DECDEF (a, (retype_spec spec, names), loc)
          | d -> d ))
      defs
  in
  (* each copy defined right after its struct *)
  let defs =
    List.concat_map
      (fun ((_, d) as gd) ->
        match definition_spec d with
        | Some spec ->
            gd
            :: List.filter_map
                 (function
                   | C.SpecType (C.Tstruct (n, Some fs, attrs)) when Hashtbl.mem made n ->
                       Hashtbl.remove made n;
                       copies := (n, copy_prefix ^ n) :: !copies;
                       let loc = match d with C.ONLYTYPEDEF (_, l) | C.TYPEDEF (_, l) | C.DECDEF (_, _, l) -> l | _ -> assert false in
                       Some (false, C.ONLYTYPEDEF ([ C.SpecType (C.Tstruct (copy_prefix ^ n, Some (without_last fs), attrs)) ], loc))
                   | _ -> None)
                 spec
        | None -> [ gd ])
      defs
  in
  (path, defs)

let syntactic (file : C.file) =
  nested_roots := [];
  copies := [];
  expanded := false;
  let atomic = has_atomic_attribute file in
  let file = if atomic then mark_updates file else file in
  let file = expand_builtins file in
  (* the inline assembly with a C reading, after the barriers are gone *)
  let file = AsmModels.rewrite file in
  let path, defs = copy_flexible_structs file in
  let loc =
    match defs with
    | (_, d) :: _ -> (
        match d with
        | C.FUNDEF (_, _, _, l, _) | C.DECDEF (_, _, l) | C.TYPEDEF (_, l) | C.ONLYTYPEDEF (_, l) -> l
        | _ -> (Filepos.unknown, Filepos.unknown))
    | [] -> (Filepos.unknown, Filepos.unknown)
  in
  let protos =
    (if atomic then [ prototype loc C.Tvoid rmw_begin; prototype loc C.Tvoid rmw_end ] else [])
    @ (if atomic || !expanded then
         [ prototype loc C.Tvoid "__VERIFIER_atomic_begin"; prototype loc C.Tvoid "__VERIFIER_atomic_end";
           prototype loc C.Tint "__VERIFIER_nondet_int" ]
       else [])
  in
  (path, List.map (fun d -> (false, d)) protos @ defs)

let () = Frontc.add_syntactic_transformation syntactic

(* ---- the typed program ---- *)

let is_attribute a =
  let n = Ast_attributes.get_name a in
  n = attribute || n = "p2a_atomic"

let rec atomic_type t =
  List.exists is_attribute t.tattr
  || match t.tnode with TNamed ti -> atomic_type ti.ttype | _ -> false

let atomic_lval lv = atomic_type (Cil.typeOfLval lv)

let is_call name s =
  match s.skind with Instr (Call (None, Var f, [], _)) -> f.vname = name | _ -> false

let local v = (not v.vglob) && not v.vaddrof

(* Whether evaluating [e] reads nothing but locals whose address is not
   taken. *)
let reads_locals_only e =
  let ok = ref true in
  let v =
    object
      inherit Visitor.frama_c_inplace

      method! vlval (host, _) =
        (match host with Var x when local x -> () | _ -> ok := false);
        Cil.DoChildren
    end
  in
  ignore (Visitor.visitFramacExpr v e);
  !ok

let address_reads_locals_only (host, off) =
  let rec offset = function
    | NoOffset -> true
    | Field (_, o) -> offset o
    | Index (i, o) -> reads_locals_only i && offset o
  in
  (match host with Var _ -> true | Mem e -> reads_locals_only e) && offset off

(* [void name(void)], declared when the program does not declare it (the
   front end drops a prototype nothing calls). *)
let declared file name =
  match LibModels.find_function file name with
  | Some vi -> vi
  | None ->
      let ft = Cil_const.mk_tfun Cil_const.voidType (Some []) false in
      let vi = Cil.makeGlobalVar name ft in
      Cil.setFormalsDecl vi ft;
      let spec = Cil.empty_funspec () in
      file.globals <- Defunc.insert_before_functions [ GFunDecl (spec, vi, Fileloc.unknown) ] file.globals;
      Globals.Functions.replace_by_declaration spec vi Fileloc.unknown;
      vi

let issue loc kind detail = { Fragment.kind; loc; detail }

(* The markers of one function's statement-level updates resolved.  Between
   a pair, the front end's translation of the update: statements computing
   operands, the write of the object (the last assignment of an atomic
   object), possibly preceded by a read of it into a temporary (the old
   value of [t++] in [m = t++]), and statements storing a value the update
   gave.  An update of an atomic object becomes one atomic region holding
   the read and the write alone: the object's address, when computing it
   reads shared state, is computed before the region into a pointer, and
   the other reads of the written value's expression are made before it
   too, as C evaluates the address and the operands before the atomic
   operation.  The markers of any other update are dropped; an atomic
   object written after the write is refused. *)
let resolve_function begin_vi end_vi issues fd =
  let made = ref 0 in
  let call vi loc = Cil.mkStmtOneInstr ~valid_sid:true (Call (None, Var vi, [], loc)) in
  let set lv e loc = Cil.mkStmtOneInstr ~valid_sid:true (Set (lv, e, loc)) in
  let rec split_at_end acc = function
    | s :: rest when is_call rmw_end s -> Some (List.rev acc, rest)
    | s :: rest -> split_at_end (s :: acc) rest
    | [] -> None
  in
  let atomic_write s = match s.skind with Instr (Set (lv, _, _)) -> atomic_lval lv | _ -> false in
  (* [middle] with its update made a region: (statements, made) *)
  (* the front end's sequences of unspecified order (a C expression with
     side effects) read as the statements they hold, in their order *)
  let rec flatten ss =
    List.concat_map
      (fun s ->
        match s.skind with
        | UnspecifiedSequence l when s.labels = [] -> flatten (List.map (fun (s, _, _, _, _) -> s) l)
        | _ -> [ s ])
      ss
  in
  let rec resolve_middle marker middle =
    let middle = flatten middle in
    let rev = List.rev middle in
    let rec last_write post = function
      | s :: before when atomic_write s -> Some (List.rev before, s, post)
      | s :: before -> last_write (s :: post) before
      | [] -> None
    in
    match last_write [] rev with
    | None -> (
        (* the front end's statements in a block of their own (one that
           declares their temporaries) *)
        match middle with
        | [ ({ skind = Block b; _ } as blk) ] ->
            let stmts, made = resolve_middle marker b.bstmts in
            b.bstmts <- stmts;
            ([ blk ], made)
        | _ -> (middle, false))
    | Some (_, _, post) when List.exists atomic_write post ->
        issues := issue (Cil_datatype.Stmt.loc marker) "atomic-update" "an update that writes two atomic objects" :: !issues;
        (middle, false)
    | Some (before, write, post) -> (
        match write.skind with
        | Instr (Set (lv, rhs, loc)) ->
            (* the read of the old value into a temporary, just before *)
            let pre, read =
              match List.rev before with
              | { skind = Instr (Set ((Var t, NoOffset), { enode = Lval l; _ }, _)); _ } :: pre_rev
                when local t && Cil_datatype.LvalStructEq.equal l lv ->
                  (List.rev pre_rev, Some t)
              | _ -> (before, None)
            in
            let hoisted = ref [] in
            (* the object, through a pointer computed before the region when
               its address reads shared state *)
            let obj =
              if address_reads_locals_only lv then lv
              else
                let a = Cil.makeTempVar fd ~name:"__p2a_addr" (Cil_const.mk_tptr (Cil.typeOfLval lv)) in
                hoisted := set (Cil.var a) (Cil.mkAddrOf ~loc lv) loc :: !hoisted;
                (Mem (Cil.evar ~loc a), NoOffset)
            in
            let v =
              object
                inherit Visitor.frama_c_inplace

                method! vexpr e =
                  match e.enode with
                  | Lval l when Cil_datatype.LvalStructEq.equal l lv -> Cil.ChangeTo (Cil.new_exp ~loc (Lval obj))
                  | Lval (Var x, NoOffset) when local x -> Cil.SkipChildren
                  | Lval l ->
                      let t = Cil.makeTempVar fd ~name:"__p2a_read" (Cil.typeOfLval l) in
                      hoisted := set (Cil.var t) (Cil.new_exp ~loc (Lval l)) loc :: !hoisted;
                      Cil.ChangeTo (Cil.evar ~loc t)
                  | _ -> Cil.DoChildren
              end
            in
            let rhs' = Visitor.visitFramacExpr v (Cil.copy_exp rhs) in
            let region_read =
              match read with Some t -> [ set (Cil.var t) (Cil.new_exp ~loc (Lval obj)) loc ] | None -> []
            in
            let region = (call begin_vi loc :: region_read) @ [ set obj rhs' loc; call end_vi loc ] in
            incr made;
            (pre @ List.rev !hoisted @ region @ post, true)
        | _ -> (middle, false))
  in
  let rewrite_list stmts =
    let rec go acc = function
      | s :: rest when is_call rmw_begin s -> (
          match split_at_end [] rest with
          | None -> go acc rest
          | Some (middle, after) ->
              let stmts, _ = resolve_middle s middle in
              go (List.rev_append stmts acc) after)
      | s :: rest when is_call rmw_end s -> go acc rest
      | s :: rest -> go (s :: acc) rest
      | [] -> List.rev acc
    in
    go [] stmts
  in
  let v =
    object
      inherit Visitor.frama_c_inplace

      method! vblock b =
        Cil.ChangeDoChildrenPost (b, fun b -> b.bstmts <- rewrite_list b.bstmts; b)
    end
  in
  ignore (Visitor.visitFramacFunction v fd);
  !made

(* The compound updates written inside an expression on an atomic object:
   the front end splits such an update into a read into a temporary and a
   write from it, so after resolution any write of an atomic object outside
   the regions the markers made is refused when its root has the name of a
   remembered root (any, when a root was not a variable). *)
let nested_updates issues fd =
  let unknown = List.mem None !nested_roots in
  let names = List.filter_map Fun.id !nested_roots in
  let root_name (host, _) =
    match host with
    | Var v -> Some v.vorig_name
    | Mem { enode = Lval (Var p, _); _ } -> Some p.vorig_name
    | Mem _ -> None
  in
  let v =
    object
      inherit Visitor.frama_c_inplace

      method! vinst i =
        (match i with
         | Set (lv, _, loc) when atomic_lval lv ->
             let named = match root_name lv with Some n -> List.mem n names | None -> names <> [] in
             if unknown || named then
               issues :=
                 issue loc "atomic-update"
                   "a compound update of an atomic object inside an expression (one atomic step that \
                    cannot be made a region of its own)"
                 :: !issues
         | _ -> ());
        Cil.SkipChildren
    end
  in
  if !nested_roots <> [] then ignore (Visitor.visitFramacFunction v fd)

(* The _Atomic objects of the program as it was before the attribute is
   removed, for the data-race check, which counts every access to them as
   atomic: the globals by name, the structure members by (tag, member).
   [atomic_in_memory] says whether an atomic object may live in memory the
   transformation turns into a region (a variable whose address is taken, a
   pointer to an atomic type), where its cells would no longer be told apart
   from those of plain objects. *)
let atomic_globals : (string, unit) Hashtbl.t = Hashtbl.create 8
let atomic_fields : (string * string, unit) Hashtbl.t = Hashtbl.create 8
let atomic_in_memory = ref false

let rec atomic_object t =
  atomic_type t || match Ast_types.unroll_node t with TArray (t', _) -> atomic_object t' | _ -> false

let record_atomics file =
  Hashtbl.reset atomic_globals;
  Hashtbl.reset atomic_fields;
  atomic_in_memory := false;
  let var v =
    if atomic_object v.vtype then begin
      if v.vglob then Hashtbl.replace atomic_globals v.vname ();
      if v.vaddrof then atomic_in_memory := true
    end
  in
  let v =
    object
      inherit Visitor.frama_c_inplace

      method! vtype t =
        (match Ast_types.unroll_node t with
         | TPtr t' when atomic_object t' -> atomic_in_memory := true
         | _ -> ());
        Cil.DoChildren
    end
  in
  List.iter
    (function
      | GVar (vi, _, _) | GVarDecl (vi, _) -> var vi
      | GFun (fd, _) -> List.iter var (fd.sformals @ fd.slocals)
      | GCompTag (ci, _) ->
          Option.iter
            (List.iter (fun f ->
                 if atomic_object f.ftype then Hashtbl.replace atomic_fields (ci.cname, f.fname) ()))
            ci.cfields
      | _ -> ())
    file.globals;
  Visitor.visitFramacFileSameGlobals v file

(* The attribute removed from every type of the program. *)
let strip_attribute file =
  let strip t = { t with tattr = List.filter (fun a -> not (is_attribute a)) t.tattr } in
  let v =
    object
      inherit Visitor.frama_c_inplace

      method! vtype t = Cil.ChangeDoChildrenPost (t, strip)
    end
  in
  List.iter
    (function
      | GType (ti, _) -> ti.ttype <- Visitor.visitFramacType v ti.ttype
      | GCompTag (ci, _) ->
          Option.iter (List.iter (fun f -> f.ftype <- Visitor.visitFramacType v f.ftype)) ci.cfields
      | _ -> ())
    file.globals;
  Visitor.visitFramacFileSameGlobals v file

(* The copies' layouts compared with their structs'. *)
let check_copies issues file =
  let comps = Hashtbl.create 16 in
  List.iter (function GCompTag (ci, loc) -> Hashtbl.replace comps ci.cname (ci, loc) | _ -> ()) file.globals;
  List.iter
    (fun (s, c) ->
      match (Hashtbl.find_opt comps s, Hashtbl.find_opt comps c) with
      | Some (ci, loc), Some (ci', _) ->
          let t = Cil_const.mk_tcomp ci and t' = Cil_const.mk_tcomp ci' in
          if Cil.bytesSizeOf t <> Cil.bytesSizeOf t' || Cil.bytesAlignOf t <> Cil.bytesAlignOf t' then
            issues :=
              issue loc "flexible-member"
                (Printf.sprintf
                   "struct %s, whose flexible array raises its alignment, is a member that is not the last one" s)
              :: !issues
      | _ -> ())
    !copies

(* Returns the issues found (refused forms) and the number of updates made
   atomic regions. *)
(* C11 7.17.7.5p3 and GCC's __atomic builtins: a fetch-and-op on a signed
   integer wraps around in two's complement, with no undefined overflow.
   The expansion computes the new value with the operator of C, whose
   signed overflow is undefined, so once the program is typed each such
   addition or subtraction, [n = r op v] with [n] the expansion's variable
   and a signed integer result type T, becomes
   [n = (T)((unsigned T)r op (unsigned T)v)]: the same value modulo 2^w,
   the unsigned operation's wrap-around defined, and the conversion back
   to T implementation-defined (GCC and Clang: modulo 2^w), not an
   overflow.  The bitwise operators cannot overflow, and on an atomic
   pointer the addition is pointer arithmetic, left as it is. *)
let wrap_signed_updates file =
  let prefix = "__p2a_" ^ wrap_base in
  let ours v =
    String.length v.vname > String.length prefix && String.sub v.vname 0 (String.length prefix) = prefix
  in
  let changed = ref false in
  let v =
    object
      inherit Visitor.frama_c_inplace

      method! vinst i =
        match i with
        | Set (((Var n, NoOffset) as lv), { enode = BinOp (((PlusA | MinusA) as op), a, b, t); eloc; _ }, loc)
          when ours n -> (
            match Ast_types.unroll_node t with
            | TInt ik when Cil.isSigned ik ->
                let ut = Cil_const.mk_tint (Cil.unsignedVersionOf ik) in
                let u e = Cil.mkCast ~newt:ut e in
                let e = Cil.new_exp ~loc:eloc (BinOp (op, u a, u b, ut)) in
                changed := true;
                Cil.ChangeTo [ Set (lv, Cil.mkCast ~newt:t e, loc) ]
            | _ -> Cil.SkipChildren)
        | _ -> Cil.SkipChildren
    end
  in
  Visitor.visitFramacFileSameGlobals v file;
  !changed

let resolve () =
  let file = Ast.get () in
  let wrapped = !expanded && wrap_signed_updates file in
  let issues = ref [] in
  let regions = ref 0 in
  (match LibModels.find_function file rmw_begin with
   | Some _ ->
       let b = declared file "__VERIFIER_atomic_begin" and e = declared file "__VERIFIER_atomic_end" in
       List.iter
         (function
           | GFun (fd, _) -> regions := !regions + resolve_function b e issues fd
           | _ -> ())
         file.globals
   | None -> ());
  List.iter (function GFun (fd, _) -> nested_updates issues fd | _ -> ()) file.globals;
  check_copies issues file;
  record_atomics file;
  strip_attribute file;
  if !regions > 0 || !copies <> [] || wrapped then Fragment.mark_ast_changed ();
  (List.rev !issues, !regions)
