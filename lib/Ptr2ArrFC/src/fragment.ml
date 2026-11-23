(* Detection of the constructs outside the supported fragment.

   The transformation is defined only on a fragment of normalised C: integer,
   enumeration, structure and fixed-size array types, pointers to these,
   functions with bodies (recursion included), allocation by malloc / alloca /
   calloc / variable-length arrays, and a fixed table of external functions.
   Everything else is reported here, and a program with any report is refused
   as a whole: a partial transformation would give the consumer a program whose
   meaning differs from the input's with nothing saying so.

   Contract: [check ()] reads the current project's AST and returns every
   occurrence of an unsupported construct it finds (an empty list means the
   later phases must not fail on this input). It does not modify the AST.
   With [~uninit] other than "keep" (see -ptr2arr-uninit) one more construct
   is refused: a goto that jumps back over the declaration of a variable
   that starts uninitialised, from after it to a label of its block before
   it (C makes the value indeterminate again when the declaration is
   reached, the output where the block starts).

   Two checks of the fragment need the region partition and are made where the
   partition is built, not here: a long double in a byte region (a typed
   region holds floating-point values as cells of their own type, and a float
   or a double in a byte region is read through its encoding, which a long
   double's padding leaves undefined), and an ordered comparison of pointers
   into different regions. *)

open Cil_types

type issue = { kind : string; loc : Fileloc.t; detail : string }

let pretty_issue fmt i =
  Format.fprintf fmt "%a: %s: %s" Fileloc.pretty i.loc i.kind i.detail

(* External functions the transformation models (allocation and release). *)
let allocation_functions =
  [ "malloc"; "calloc"; "realloc"; "alloca"; "__builtin_alloca"; "__fc_vla_alloc" ]

(* External functions modelled as loops over the cells of a region: they
   read and write the memory their pointer arguments point to (and return
   their first argument, except strlen and strcmp).  __VERIFIER_nondet_memory
   reaches the fragment check only when the library models have left it for
   the transformation (LibModels.range_left); it returns nothing. *)
let memory_functions = [ "memset"; "memcpy"; "memmove"; "__VERIFIER_nondet_memory" ]

let string_functions = [ "strlen"; "strcmp"; "strcpy"; "strncpy"; "strcat" ]

(* atexit, whose argument is a function: modelled by a table of the
   registered functions, run at the ends of the execution that run them. *)
let atexit_function = "atexit"

let release_functions = [ "free"; "__fc_vla_free" ]

(* External functions that return a pointer to a fresh block of arbitrary
   contents: modelled as an allocation of arbitrary length. *)
let nondet_pointer_functions = [ "__VERIFIER_nondet_String" ]

(* Non-local control the transformation cannot follow. *)
let nonlocal_jump_functions =
  [ "setjmp"; "_setjmp"; "__sigsetjmp"; "sigsetjmp"; "longjmp"; "_longjmp";
    "siglongjmp"; "__longjmp_chk" ]

let is_modelled_external name =
  List.mem name allocation_functions
  || List.mem name release_functions
  || List.mem name nondet_pointer_functions
  || List.mem name memory_functions
  || List.mem name string_functions
  || name = atexit_function
  || name = AsmModels.user_ok_fun

(* Bit widths the C standard fixes for the exact-width integer typedefs; a
   typedef of one of these names with another width means the front end read
   the header differently from the compiler (it drops [__mode__] attributes,
   so a typedef of [int] with mode [QI] becomes 32 bits wide). *)
let std_integer_width name =
  let exact = [ 8; 16; 32; 64 ] in
  let rec find = function
    | [] -> None
    | w :: ws ->
        let n = string_of_int w in
        if name = "int" ^ n ^ "_t" || name = "uint" ^ n ^ "_t" then Some w
        else find ws
  in
  find exact

let is_defined vi =
  try Kernel_function.is_definition (Globals.Functions.get vi)
  with Not_found -> false

let rec strip_casts e =
  match e.enode with CastE (_, e') -> strip_casts e' | _ -> e

(* The function an argument of atexit names: a function designator (its
   address, possibly under casts). *)
let atexit_target e =
  match (strip_casts e).enode with
  | AddrOf (Var f, NoOffset) | StartOf (Var f, NoOffset) when Ast_types.is_fun f.vtype -> Some f
  | Lval (Var f, NoOffset) when Ast_types.is_fun f.vtype -> Some f
  | _ -> None

(* A string literal used as a pointer: [StartOf] of a literal's global array,
   possibly under casts. Since Frama-C 32 a literal is a global const array. *)
let is_string_literal_ptr e =
  match (strip_casts e).enode with
  | StartOf (Var vi, NoOffset) | AddrOf (Var vi, Index (_, NoOffset)) ->
      Ast_info.is_string_literal vi
  | _ -> false

let is_null_constant e =
  let e = Cil.constFold true (strip_casts e) in
  Cil.isZero e

(* The typedef of function numbers, once function pointers are replaced by
   them (set by Defunc): a cast between a function number and a data pointer
   is how a function pointer converted to void * and back reads after that,
   and the transformation gives it a value of its own (see Transform). *)
let fnid_typedef : string option ref = ref None

let is_fnid t =
  match (t.tnode, !fnid_typedef) with TNamed ti, Some n -> ti.tname = n | _ -> false

(* The typedef of the numbers of values that point to no object (set by
   NondetPointer): a nonzero integer drawn nondeterministically and
   converted to a pointer is such a value; the transformation gives a cast
   from it to a pointer the value it gives a function number's. *)
let nonobj_typedef : string option ref = ref None

let is_nonobj t =
  match (t.tnode, !nonobj_typedef) with TNamed ti, Some n -> ti.tname = n | _ -> false

(* Set by NumberPointers when it admitted every cast between an integer and
   a pointer of the program ([int_pointer_cast] below): each such pointer's
   class holds no object and is never dereferenced, so the pointer is a
   number, which the transformation keeps as the value of the index.  It is
   a property of the whole program and not a set of expressions, since the
   passes between the check and the transformation copy expressions. *)
let number_pointers = ref false

(* The casts between integers and pointers are admitted with the address
   model (NumberPointers' second form): a pointer into a region that some
   cast observes holds a numeric address, and a pointer is as wide as the
   machine's.  Implies [number_pointers]. *)
let address_model = ref false

let start_run () =
  fnid_typedef := None;
  nonobj_typedef := None;
  number_pointers := false;
  address_model := false

(* The casts between an integer and a pointer the fragment has no rule of its
   own for: [Some true] for an integer converted to a pointer (other than the
   null constant, a function number and the number of a value that points to
   no object), [Some false] for a pointer converted to an integer (other than
   _Bool and a function number). *)
let int_pointer_cast t e' =
  let src = Cil.typeOf e' in
  if Ast_types.is_ptr t && Ast_types.is_integral src
     && not (is_null_constant e') && not (is_fnid src) && not (is_nonobj src)
  then Some true
  else if
    Ast_types.is_integral t && Ast_types.is_ptr src
    && not (Ast_types.is_bool t) && not (is_fnid t)
  then Some false
  else None

(* What a type contains that the fragment excludes. [seen] guards against
   recursive structures. The library's types of a program using pthreads
   ([opaque], see Pthread) are not looked into: their unions are the
   library's, never read member by member (the pthread rules of [check]). *)
type type_issue = Fun_ptr | Union of compinfo | Va_list

(* The unions that stay unions up to the transformation, which keeps the
   objects that hold one in byte regions (set by UnionBytes, by composite
   key), and those refused, with the reason. *)
let byte_unions : (int, unit) Hashtbl.t = Hashtbl.create 8
let refused_unions : (int, string) Hashtbl.t = Hashtbl.create 8

let start_union_run () =
  Hashtbl.reset byte_unions;
  Hashtbl.reset refused_unions

(* Does a value of type [t] contain a union kept in bytes (in a structure or
   an array, not behind a pointer)? *)
let holds_byte_union t =
  let seen = Hashtbl.create 4 in
  let rec go t =
    match Ast_types.unroll_node t with
    | TArray (t', _) -> go t'
    | TComp ci ->
        ((not ci.cstruct) && Hashtbl.mem byte_unions ci.ckey)
        || (not (Hashtbl.mem seen ci.ckey))
           && begin
                Hashtbl.add seen ci.ckey ();
                List.exists (fun fi -> go fi.ftype) (Option.value ~default:[] ci.cfields)
              end
    | _ -> false
  in
  Hashtbl.length byte_unions > 0 && go t

let type_issues ?(opaque = Hashtbl.create 1) t =
  let seen = Hashtbl.create 8 in
  let acc = ref [] in
  let same a b =
    match (a, b) with
    | Union c, Union d -> c.ckey = d.ckey
    | Fun_ptr, Fun_ptr | Va_list, Va_list -> true
    | _ -> false
  in
  let add k = if not (List.exists (same k) !acc) then acc := k :: !acc in
  let rec go t =
    match Ast_types.unroll_node t with
    | TPtr t' -> if Ast_types.is_fun t' then add Fun_ptr else go t'
    | TArray (t', _) -> go t'
    | TFun (r, args, _) ->
        go r;
        Option.iter (List.iter (fun (_, t, _) -> go t)) args
    | TComp ci when Hashtbl.mem opaque ci.ckey -> ()
    | TComp ci ->
        if not (Hashtbl.mem seen ci.ckey) then begin
          Hashtbl.add seen ci.ckey ();
          if (not ci.cstruct) && not (Hashtbl.mem byte_unions ci.ckey) then add (Union ci);
          Option.iter (List.iter (fun fi -> go fi.ftype)) ci.cfields
        end
    | TBuiltin_va_list -> add Va_list
    | TVoid | TInt _ | TFloat _ | TEnum _ | TNamed _ -> ()
  in
  go t;
  List.rev !acc

let rec contains_float_seen seen t =
  match Ast_types.unroll_node t with
  | TFloat _ -> true
  | TArray (t', _) -> contains_float_seen seen t'
  | TComp ci ->
      if Hashtbl.mem seen ci.ckey then false
      else begin
        Hashtbl.add seen ci.ckey ();
        match ci.cfields with
        | None -> false
        | Some fs -> List.exists (fun fi -> contains_float_seen seen fi.ftype) fs
      end
  | _ -> false

let contains_float t = contains_float_seen (Hashtbl.create 4) t

(* The functions through which the output reinterprets a floating-point
   value as the bits of its IEEE 754 encoding and back: [__p2a_b2f_N] reads
   the unsigned N-bit integer as the binary32 (N = 32) or binary64 (N = 64)
   value it encodes, and [__p2a_f2b_N] gives the encoding of a value.  They
   are declared, not defined: a consumer reads them by name, as the encoding
   (its NaN bits are not unique, so a consumer that reasons about bits reads
   [__p2a_f2b_N] of a NaN as any NaN pattern), or, where floating-point values
   are arbitrary, as an arbitrary value.  [b2f (f2b x) = x] for every x that
   is not a NaN.  The differential runner's environment defines both with
   memcpy.  Returns the names (b2f, f2b). *)
let float_bits_functions = function
  | 32 -> ("__p2a_b2f_32", "__p2a_f2b_32")
  | 64 -> ("__p2a_b2f_64", "__p2a_f2b_64")
  | n -> invalid_arg (Printf.sprintf "float_bits_functions %d" n)

(* The functions a model calls where the value it should give is not
   computed exactly (a library function the transformation does not model
   bit for bit): any value of the type.  Declared, not defined; a consumer
   that computes floating-point values exactly must read a NO that depends
   on one as unknown, which a call of [__VERIFIER_nondet_*] would hide, since
   that is an input of the program.  Returns the name for a floating-point
   kind. *)
let inexact_function = function
  | FFloat | FFloat32 -> "__p2a_inexact_float"
  | FDouble | FFloat64 -> "__p2a_inexact_double"
  | FLongDouble -> "__p2a_inexact_long_double"

let rec has_long_double seen t =
  match Ast_types.unroll_node t with
  | TFloat FLongDouble -> true
  | TArray (t', _) -> has_long_double seen t'
  | TComp ci ->
      (not (Hashtbl.mem seen ci.ckey))
      && begin
           Hashtbl.add seen ci.ckey ();
           List.exists (fun fi -> has_long_double seen fi.ftype)
             (Option.value ~default:[] ci.cfields)
         end
  | _ -> false

(* The pthread rules of [check] (see Pthread): the address of a pthread
   object is taken only as the argument of a pthread function that takes a
   pthread object there, from a variable whose address is taken nowhere else
   (the object then stays a variable, outside every region); no pthread
   object is reached through a pointer of the program; a library type is
   never read or written member by member; pthread_create's start function
   is named directly; and pthread_join's result and pthread_exit's value are
   NULL (the result would be a start function's pointer, which no rule
   carries back).

   A program that creates threads is also refused where the output would
   have interleavings the input has not: where the transformation's own
   state would be updated by two threads at once or read by one while
   another changes it, and no atomic region makes it one step.  Those are
   the state of --uninit=check (a structure result's state passed in a
   global) and that of the setjmp rewriting ([setjmp_rewritten]), which
   would have to be per thread.  The transformation makes the generated
   functions that do one step of the input atomic (allocation, a byte
   region's scalar access, the loop models, atexit's registration), and
   refuses the byte-region accesses that are not one such call.  The end
   checks of valid-memtrack and valid-memcleanup are atomic too, and the
   transformation makes the other threads' frames visible to them (and
   refuses what it cannot make visible). *)
let pthread_kind = "pthread-object"

let check ?(uninit = "keep") ?(setjmp_rewritten = false) () =
  let issues = ref [] in
  let report loc kind fmt =
    Format.kasprintf
      (fun detail -> issues := { kind; loc; detail } :: !issues)
      fmt
  in
  let file = Ast.get () in
  let opaque = Pthread.opaque_comps file in
  let check_type ?(pthread = true) loc what t =
    List.iter
      (function
        | Fun_ptr -> report loc "function-pointer" "%s has a function pointer type" what
        | Union ci -> (
            match Hashtbl.find_opt refused_unions ci.ckey with
            | Some why -> report loc "union" "%s involves the union %s (%s)" what ci.cname why
            | None -> report loc "union" "%s involves a union type" what)
        | Va_list -> report loc "va_list" "%s involves va_list" what)
      (type_issues ~opaque t);
    if pthread && Hashtbl.length opaque > 0 && Pthread.points_to_opaque opaque t then
      report loc pthread_kind "%s points to a pthread object (which would live in a region)" what
  in
  (* the arguments that pass a pthread object's address to a pthread function
     (expression ids, casts included) and the variables they are parts of *)
  let object_args = Hashtbl.create 8 and object_vars = Hashtbl.create 8 in
  let calls = Pthread.calls file in
  let mark_all tbl e =
    let rec go e =
      Hashtbl.replace tbl e.eid ();
      match e.enode with CastE (_, e') -> go e' | _ -> ()
    in
    go e
  in
  List.iter
    (fun (_, f, args, _) ->
      if Pthread.is_pthread_function f then
        List.iteri
          (fun i a ->
            if Pthread.object_param f i then
              match Pthread.object_root a with
              | Some v ->
                  mark_all object_args a;
                  Hashtbl.replace object_vars v.vid ()
              | None -> ())
          args)
    calls;
  let threaded = List.exists (fun (_, f, _, _) -> Pthread.is_create f) calls in
  (* the atexit arguments and pthread_create's start functions: function
     designators, not function pointers *)
  let designators = Hashtbl.create 4 and registered = ref [] in
  let check_pthread_call loc f args =
    List.iteri
      (fun i a ->
        if Pthread.object_param f i then begin
          if (not (is_null_constant a)) && Pthread.object_root a = None then
            report loc pthread_kind
              "argument %d of %s is a pointer to a pthread object that is not the address of \
               a variable or of a part of one (the object would live in a region)"
              (i + 1) f.vname
        end
        else if Pthread.is_create f && i = 2 then begin
          match Pthread.start_function args with
          | Some _ -> mark_all designators a
          | None ->
              report loc "pthread-start-function"
                "the start function of %s is not a function the program defines, named directly"
                f.vname
        end
        else if Pthread.is_create f && i = 3 then
          (* a pointer of the program, which becomes an index (the start
             function's parameter an int) *)
          ()
        else if Ast_types.is_ptr (Cil.typeOf a) && not (is_null_constant a) then
          if f.vname = Pthread.join || f.vname = Pthread.exit_ then
            report loc "pthread-result"
              "%s with a thread result other than NULL (a start function's pointer result is \
               not carried back)"
              f.vname
          else if not (is_string_literal_ptr a) then
            report loc "external-pointer"
              "a pointer that is neither a string literal nor a pthread object is passed to \
               external function %s"
              f.vname)
      args;
    match Ast_types.unroll_node f.vtype with
    | TFun (r, _, _) when Ast_types.is_ptr r ->
        report loc "external-pointer" "external function %s returns a pointer" f.vname
    | _ -> ()
  in
  let check_call loc f args =
    if is_defined f then ()
    else if Pthread.is_pthread_function f then check_pthread_call loc f args
    else if List.mem f.vname nonlocal_jump_functions then
      report loc "setjmp-longjmp" "call to %s" f.vname
    else if f.vname = atexit_function then (
      match args with
      | [ a ] -> (
          match atexit_target a with
          | Some g when is_defined g -> (
              let rec ids e =
                Hashtbl.replace designators e.eid ();
                match e.enode with CastE (_, e') -> ids e' | _ -> ()
              in
              ids a;
              registered := g :: !registered;
              match Ast_types.unroll_node g.vtype with
              | TFun (r, (None | Some []), false) when Ast_types.is_void r -> ()
              | _ -> report loc "atexit" "atexit registers %s, which is not a void function of no argument" g.vname)
          | _ ->
              report loc "atexit" "the argument of atexit is not a function the program defines")
      | _ -> report loc "atexit" "atexit with %d arguments" (List.length args))
    else if is_modelled_external f.vname then ()
    else begin
      (match Ast_types.unroll_node f.vtype with
       | TFun (r, _, _) when Ast_types.is_ptr r ->
           report loc "external-pointer" "external function %s returns a pointer"
             f.vname
       | _ -> ());
      (* A null argument gives the function nothing of the program's memory
         to read or write (time (NULL) returns the time and stores nothing). *)
      List.iter
        (fun a ->
          if Ast_types.is_ptr (Cil.typeOf a)
             && (not (is_string_literal_ptr a))
             && not (is_null_constant a)
          then
            report loc "external-pointer"
              "a pointer that is not a string literal is passed to external \
               function %s"
              f.vname)
        args
    end
  in
  (if threaded then
     let loc =
       match List.find_opt (fun (_, f, _, _) -> Pthread.is_create f) calls with
       | Some (_, _, _, loc) -> loc
       | None -> Fileloc.unknown
     in
     if uninit = "check" then
       report loc "concurrency"
         "--uninit=check in a program that creates threads (a structure result's state is \
          passed in a global)";
     if setjmp_rewritten then
       report loc "concurrency"
         "setjmp and longjmp in a program that creates threads (their rewriting keeps its \
          state in globals)");
  let visitor =
    object (self)
      inherit Visitor.frama_c_inplace

      method! vglob_aux g =
        (match g with
         | GAsm (_, loc) -> report loc "asm" "top-level assembly"
         | GType (ti, loc) -> (
             match std_integer_width ti.tname with
             | Some w
               when Ast_types.is_integral ti.ttype
                    && Cil.bitsSizeOf ti.ttype <> w ->
                 report loc "typedef-width"
                   "%s is read as %d bits wide (an attribute such as __mode__ \
                    was dropped)"
                   ti.tname (Cil.bitsSizeOf ti.ttype)
             | _ -> ())
         | GFun (fd, loc) -> (
             (match Ast_types.unroll_node fd.svar.vtype with
              | TFun (_, _, true) ->
                  report loc "variadic" "function %s is variadic" fd.svar.vname
              | _ -> ());
             match Ast_types.unroll_node fd.svar.vtype with
             | TFun (r, _, _) ->
                 check_type loc ("the return type of " ^ fd.svar.vname) r
             | _ -> ())
         | GVar (vi, _, loc) ->
             if not (Ast_info.is_string_literal vi) then
               check_type loc ("global " ^ vi.vname) vi.vtype
         | _ -> ());
        Cil.DoChildren

      method! vfunc fd =
        let loc = fd.svar.vdecl in
        List.iter
          (fun vi -> check_type loc ("parameter " ^ vi.vname) vi.vtype)
          fd.sformals;
        List.iter
          (fun vi -> check_type vi.vdecl ("local " ^ vi.vname) vi.vtype)
          fd.slocals;
        Cil.DoChildren

      method! vinst i =
        (match i with
         | Asm (_, _, _, loc) ->
             (match AsmModels.reason loc with
              | Some r -> report loc "asm" "inline assembly (not read as C: %s)" r
              | None -> report loc "asm" "inline assembly")
         | Call (_, Mem _, _, loc) ->
             report loc "function-pointer" "call through a function pointer"
         | Call (_, Var f, args, loc) | Local_init (_, ConsInit (f, args, _), loc) ->
             check_call loc f args
         | Set _ | Local_init (_, AssignInit _, _) | Skip _ | Code_annot _ -> ());
        Cil.DoChildren

      (* a member of a library type read or written (initialisers, which
         spell out PTHREAD_MUTEX_INITIALIZER, are initialiser offsets) *)
      method! voffs o =
        (match o with
         | Field (fi, _) when Hashtbl.mem opaque fi.fcomp.ckey ->
             let loc = match self#current_stmt with Some s -> Cil_datatype.Stmt.loc s | None -> Fileloc.unknown in
             report loc pthread_kind "member %s of a pthread object is read or written" fi.fname
         | _ -> ());
        Cil.DoChildren

      method! vexpr e =
        let loc = e.eloc in
        (match e.enode with
         | _ when Hashtbl.mem designators e.eid -> ()
         | _ when Hashtbl.mem object_args e.eid -> ()
         | AddrOf (Var vi, _) | StartOf (Var vi, _) ->
             if Ast_types.is_fun vi.vtype then
               report loc "function-pointer" "address of function %s" vi.vname
             else if Hashtbl.mem object_vars vi.vid || Pthread.holds_opaque opaque vi.vtype then
               report loc pthread_kind
                 "the address of %s, which holds a pthread object, is taken other than as the \
                  argument of a pthread function (it would live in a region)"
                 vi.vname
         | CastE (t, e') ->
             (match int_pointer_cast t e' with
              | _ when !number_pointers -> ()
              | Some true -> report loc "int-pointer-cast" "integer cast to a pointer"
              | Some false -> report loc "int-pointer-cast" "pointer cast to an integer"
              | None -> ());
             (* a null pointer to a pthread object (pthread_create's
                attributes) reaches no object *)
             check_type ~pthread:(not (is_null_constant e')) loc "a cast" t
         | SizeOf t | AlignOf (t, _) -> check_type ~pthread:false loc "a sizeof operand" t
         | _ -> ());
        Cil.DoChildren
    end
  in
  Visitor.visitFramacFileSameGlobals visitor (Ast.get ());
  if uninit <> "keep" then
    List.iter
      (function
        | GFun (fd, _) ->
            List.iter
              (fun ((t : UninitTargets.target), g, _) ->
                report (Cil_datatype.Stmt.loc g) "uninit-backward-goto"
                  "this goto jumps back over the declaration of %s (%a), which C \
                   makes indeterminate again when it is reached"
                  t.var.vorig_name Fileloc.pretty t.var.vdecl)
              (UninitTargets.backward_gotos fd);
        | _ -> ())
      (Ast.get ()).globals;
  (* a function atexit registers that calls exit, directly or through the
     functions it calls: C leaves that undefined *)
  if !registered <> [] then begin
    let file = Ast.get () in
    let calls = Hashtbl.create 16 in
    List.iter
      (function
        | GFun (fd, _) ->
            let v =
              object
                inherit Visitor.frama_c_inplace

                method! vinst i =
                  (match i with
                   | Call (_, Var g, _, _) | Local_init (_, ConsInit (g, _, _), _) ->
                       Hashtbl.add calls fd.svar.vid g
                   | _ -> ());
                  Cil.SkipChildren
              end
            in
            ignore (Visitor.visitFramacFunction v fd)
        | _ -> ())
      file.globals;
    let seen = Hashtbl.create 16 in
    let rec reaches_exit g =
      if Hashtbl.mem seen g.vid then false
      else begin
        Hashtbl.add seen g.vid ();
        List.exists
          (fun h -> ((not (is_defined h)) && h.vname = "exit") || (is_defined h && reaches_exit h))
          (Hashtbl.find_all calls g.vid)
      end
    in
    List.iter
      (fun g ->
        Hashtbl.reset seen;
        if reaches_exit g then
          report g.vdecl "atexit" "%s, which atexit registers, calls exit" g.vname)
      (List.sort_uniq (fun a b -> compare a.vid b.vid) !registered)
  end;
  List.rev !issues

(* Tells Frama-C the input's AST was rewritten in place, keeping the
   untyped AST: Ast.mark_as_changed clears it with the states that depend
   on the AST, and the source map reads the input's statements and
   function extents from it (without it every entry loses its function and
   falls back to the position Frama-C gave the expression).  The kernel may
   already have cleared it by then (Ast.mark_as_grown, which adding a string
   literal calls), so the one remembered right after parsing stands in. *)
let mark_ast_changed () =
  let untyped = UntypedAst.get () in
  Ast.mark_as_changed ();
  Option.iter Ast.UntypedFiles.set untyped

(* The global variables of a function pointer type (a table of functions)
   that nothing refers to, removed from the input before it is checked and
   transformed: no function body and no other global's initialiser reads
   them, so the program means the same without them, and the function
   addresses their initialisers take are gone with them. Returns their
   names. *)
let drop_unused_function_tables () =
  let file = Ast.get () in
  let used = Hashtbl.create 64 in
  let v =
    object
      inherit Visitor.frama_c_inplace

      method! vvrbl vi =
        Hashtbl.replace used vi.vid ();
        Cil.SkipChildren
    end
  in
  Visitor.visitFramacFileSameGlobals v file;
  let unused vi =
    vi.vglob
    && (not (Hashtbl.mem used vi.vid))
    && List.mem Fun_ptr (type_issues vi.vtype)
  in
  let dropped =
    List.filter_map
      (function GVar (vi, _, _) | GVarDecl (vi, _) when unused vi -> Some vi.vname | _ -> None)
      file.globals
  in
  if dropped <> [] then begin
    file.globals <-
      List.filter
        (function GVar (vi, _, _) | GVarDecl (vi, _) -> not (unused vi) | _ -> true)
        file.globals;
    mark_ast_changed ()
  end;
  List.sort_uniq compare dropped
