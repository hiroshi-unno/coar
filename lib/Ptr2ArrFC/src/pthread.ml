(* The POSIX threads interface (<pthread.h>) as the transformation reads it.

   The transformation does not interpret concurrency: what a thread is, what
   one step of an interleaving is and what each pthread function does are the
   consumer's (the direct LLVM translation reads pthread_create, pthread_join,
   pthread_exit, the mutex functions and __VERIFIER_atomic_begin/end by name).
   It passes those calls through with their meaning, which asks three things:

   - A pthread object (a variable of a pthread type: pthread_t,
     pthread_mutex_t, ...) stays an ordinary variable of the output, in no
     region, and its address stays an address: the library, and the
     consumer's model of it, read and write the object through that address,
     and the consumer tells two mutexes apart by their addresses.  So the
     address of a pthread object may only be taken as the argument of a
     pthread function, from a variable whose address is taken nowhere else
     ([object_argument]); the forms that would place one in a region are
     refused by the fragment check.
   - The start function of pthread_create stays a function named directly
     ([start_function]), not a function number: the consumer starts the
     thread at that function.
   - The argument pthread_create hands the start function is a pointer of
     the program, so it becomes an index as every pointer does, and the
     start function's parameter an int: pthread_create's declaration takes an
     int there, and a pointer to a function of the translated start type.

   The types of pthread objects are the library's ([opaque_comps]): glibc's
   unions and the structures inside them are neither rewritten (their
   pointer fields stay pointers, so their layout is glibc's) nor folded into
   structures.  A union or structure the header declares anonymously behind
   a pthread typedef gets the typedef's name as its tag ([name_tags]), the
   name clang gives such a type in LLVM IR and the one the consumer
   recognises a mutex by.

   Contract: every function here reads the current project's AST and changes
   nothing, except [name_tags]. *)

open Cil_types

let has_prefix ~prefix s =
  String.length s >= String.length prefix && String.sub s 0 (String.length prefix) = prefix

let has_suffix ~suffix s =
  let n = String.length s and k = String.length suffix in
  n >= k && String.sub s (n - k) k = suffix

(* A typedef name of the interface: pthread_t, pthread_mutex_t, ... (POSIX
   reserves the prefix and the suffix to the implementation). *)
let is_pthread_name n = has_prefix ~prefix:"pthread_" n && has_suffix ~suffix:"_t" n

(* Whether [t] is a pthread type: a typedef chain through one of those names. *)
let rec is_pthread_type t =
  match t.tnode with
  | TNamed ti -> is_pthread_name ti.tname || is_pthread_type ti.ttype
  | _ -> false

let rec strip_casts e = match e.enode with CastE (_, e') -> strip_casts e' | _ -> e

let is_null_constant e = Cil.isZero (Cil.constFold true (strip_casts e))

let is_defined vi =
  try Kernel_function.is_definition (Globals.Functions.get vi) with Not_found -> false

let create = "pthread_create"
let join = "pthread_join"
let exit_ = "pthread_exit"

(* A function of the interface: one the program declares and does not define
   whose name starts with pthread_ (a program's own definition is its
   meaning, and an ordinary function). *)
let is_pthread_function f =
  Ast_types.is_fun f.vtype && has_prefix ~prefix:"pthread_" f.vname && not (is_defined f)

let is_create f = f.vname = create && is_pthread_function f

let params f =
  match Ast_types.unroll_node f.vtype with
  | TFun (_, Some ps, _) -> List.map (fun (_, t, _) -> t) ps
  | _ -> []

(* Whether parameter [i] of pthread function [f] takes a pthread object: a
   pointer to a pthread type (pthread_create's handle and attributes, a
   mutex, ...). *)
let object_param f i =
  match List.nth_opt (params f) i with
  | Some t -> (
      match Ast_types.unroll_node t with TPtr t' -> is_pthread_type t' | _ -> false)
  | None -> false

(* The variable whose part an object argument is the address of: [&v],
   [&v.f[i]], or [v] for an array [v] (its first element).  [None] for any
   other pointer. *)
let object_root e =
  match (strip_casts e).enode with
  | AddrOf (Var v, _) | StartOf (Var v, _) when not (Ast_types.is_fun v.vtype) -> Some v
  | _ -> None

(* The start function a pthread_create call names: its third argument, a
   function the program defines, named directly (its address, possibly under
   casts). *)
let start_function args =
  match args with
  | [ _; _; s; _ ] -> (
      match (strip_casts s).enode with
      | AddrOf (Var f, NoOffset) | StartOf (Var f, NoOffset) | Lval (Var f, NoOffset)
        when Ast_types.is_fun f.vtype && is_defined f ->
          Some f
      | _ -> None)
  | _ -> None

(* The calls of the program, as (caller, callee, arguments, location),
   instructions and declarations with a call alike. *)
let calls file =
  let out = ref [] in
  List.iter
    (function
      | GFun (fd, _) ->
          let v =
            object
              inherit Visitor.frama_c_inplace

              method! vinst i =
                (match i with
                 | Call (_, Var f, args, loc) | Local_init (_, ConsInit (f, args, _), loc) ->
                     out := (fd, f, args, loc) :: !out
                 | _ -> ());
                Cil.SkipChildren
            end
          in
          ignore (Visitor.visitFramacFunction v fd)
      | _ -> ())
    file.globals;
  List.rev !out

(* Whether the program calls a function of the interface. *)
let uses_pthreads file = List.exists (fun (_, f, _, _) -> is_pthread_function f) (calls file)

(* Whether the program creates threads: it calls pthread_create. *)
let creates_threads file = List.exists (fun (_, f, _, _) -> is_create f) (calls file)

(* The start functions the program's pthread_create calls name. *)
let start_functions file =
  List.sort_uniq
    (fun a b -> compare a.vid b.vid)
    (List.filter_map
       (fun (_, f, args, _) -> if is_create f then start_function args else None)
       (calls file))

(* The thread functions: the functions a created thread may run, those
   reachable from a start function through direct calls (calls through
   function pointers are direct calls of the candidates by the time this is
   asked, see Defunc).  main and the functions only it reaches run in main's
   thread alone. *)
let thread_functions file =
  let callees = Hashtbl.create 16 in
  List.iter (fun ((fd : fundec), f, _, _) -> Hashtbl.add callees fd.svar.vid f) (calls file);
  let seen = Hashtbl.create 16 in
  let rec visit f =
    if (not (Hashtbl.mem seen f.vid)) && is_defined f then begin
      Hashtbl.replace seen f.vid f;
      List.iter visit (Hashtbl.find_all callees f.vid)
    end
  in
  List.iter visit (start_functions file);
  seen

(* The library's types: every composite type the definition of a pthread
   typedef reaches (through fields, arrays, pointers and typedefs), by key.
   Empty for a program that does not use the interface, whose unions are then
   treated as before (folded or refused). *)
let opaque_comps file =
  let tbl = Hashtbl.create 8 in
  if uses_pthreads file then begin
    let rec go t =
      match t.tnode with
      | TNamed ti -> go ti.ttype
      | TArray (t', _) | TPtr t' -> go t'
      | TComp ci ->
          if not (Hashtbl.mem tbl ci.ckey) then begin
            Hashtbl.add tbl ci.ckey ci;
            Option.iter (List.iter (fun f -> go f.ftype)) ci.cfields
          end
      | _ -> ()
    in
    List.iter (function GType (ti, _) when is_pthread_name ti.tname -> go ti.ttype | _ -> ()) file.globals
  end;
  tbl

(* Whether [t] holds a value of a library type: one of [opaque] inside it,
   through arrays, fields and typedefs (not through pointers). *)
let holds_opaque opaque t =
  let seen = Hashtbl.create 4 in
  let rec go t =
    match Ast_types.unroll_node t with
    | TArray (t', _) -> go t'
    | TComp ci ->
        Hashtbl.mem opaque ci.ckey
        || (not (Hashtbl.mem seen ci.ckey))
           && begin
                Hashtbl.add seen ci.ckey ();
                List.exists (fun f -> go f.ftype) (Option.value ~default:[] ci.cfields)
              end
    | _ -> false
  in
  go t

(* Whether [t] is a pointer (or an array of pointers) to a value holding a
   library type: the pthread objects it reaches would live in a region. *)
let rec points_to_opaque opaque t =
  match Ast_types.unroll_node t with
  | TPtr t' -> holds_opaque opaque t' || points_to_opaque opaque t'
  | TArray (t', _) -> points_to_opaque opaque t'
  | _ -> false

(* The anonymous union or structure behind a pthread typedef gets the
   typedef's name as its tag: the front end names it
   __anonunion_<typedef>_<n>, clang names the same type union.<typedef> in
   LLVM IR, and the consumer knows a mutex by the type union.pthread_mutex_t.
   Tags and typedef names are distinct name spaces in C, so the program means
   the same.  Applied only to a program that uses the interface, so that the
   output of any other is unchanged.  Returns the number of tags renamed. *)
let name_tags () =
  let file = Ast.get () in
  if not (uses_pthreads file) then 0
  else begin
    let tags = Hashtbl.create 16 in
    List.iter
      (function GCompTag (ci, _) | GCompTagDecl (ci, _) -> Hashtbl.replace tags ci.cname () | _ -> ())
      file.globals;
    let renamed = ref 0 in
    List.iter
      (function
        | GType (ti, _) when is_pthread_name ti.tname -> (
            match ti.ttype.tnode with
            | TComp ci
              when has_prefix
                     ~prefix:
                       (Printf.sprintf "__anon%s_%s_" (if ci.cstruct then "struct" else "union") ti.tname)
                     ci.cname
                   && not (Hashtbl.mem tags ti.tname) ->
                Hashtbl.remove tags ci.cname;
                ci.cname <- ti.tname;
                Hashtbl.replace tags ti.tname ();
                incr renamed
            | _ -> ())
        | _ -> ())
      file.globals;
    !renamed
  end

(* What the record says of a program that calls pthread functions: whether it
   creates threads, the start functions, and the synchronisation roots (the
   variables whose parts are passed to pthread functions as pthread objects),
   each with its function when it is local.  [None] for any other program,
   whose record has no such entry. *)
type summary = {
  creates : bool;
  starts : string list;
  roots : (string * string option) list;  (** name, function of a local *)
}

let summary () =
  let file = Ast.get () in
  if not (uses_pthreads file) then None
  else begin
    let roots =
      List.concat_map
        (fun ((fd : fundec), f, args, _) ->
          if not (is_pthread_function f) then []
          else
            List.concat
              (List.mapi
                 (fun i a ->
                   match (object_param f i, object_root a) with
                   | true, Some v -> [ (v.vname, if v.vglob then None else Some fd.svar.vname) ]
                   | _ -> [])
                 args))
        (calls file)
    in
    Some
      { creates = creates_threads file;
        starts = List.map (fun f -> f.vname) (start_functions file);
        roots = List.sort_uniq compare roots }
  end
