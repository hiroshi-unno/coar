(* termCOMP's reading of the functions a program only declares: "Functions
   which are only declared, but not defined, are considered to be
   terminating, have no side effects, and return a non-deterministic value
   according to the function's return type" (the termCOMP reference, chapter
   "C", section "Semantics").  The rule names no exception for the C library,
   so a declared-only scanf writes nothing, abs returns any int, and memset
   changes no memory.

   Before every other phase (and so before the library models, which give
   such functions their C library meaning), each call of a function the
   program declares and does not define becomes:
   - when its result is assigned to an lvalue and the function returns an
     integer type: an assignment of __VERIFIER_nondet_T(), T the function's
     return type, converted to the lvalue's type as the call's result was;
   - when its result is not used: nothing (the arguments are expressions
     without side effects in the normalised program, so dropping them
     changes nothing an execution does);
   - otherwise (a pointer, floating or struct result that is used): left as
     it is, for the phases after this one; an arbitrary pointer is not
     modelled.
   The same rule section gives some functions their own meaning, kept here:
   malloc and alloca allocate and never fail, and exit ends the execution;
   calloc, realloc and free are kept with malloc (allocation), and the
   verifier's own __VERIFIER_* functions (their nondeterministic values are
   the rule's), the functions that never return (abort, _Exit,
   __assert_fail: a call the program writes as ending the execution), the
   compiler's builtins (the prefixes __builtin_, __atomic_, __sync_), setjmp and
   longjmp (control flow), and the threads (the pthread_ functions) are left as they
   are. *)

open Cil_types

let kept name =
  List.mem name
    [ "malloc"; "calloc"; "realloc"; "alloca"; "free"; "exit"; "_Exit"; "abort";
      "__assert_fail"; "setjmp"; "_setjmp"; "longjmp"; "_longjmp"; "siglongjmp";
      "sigsetjmp" ]
  || List.exists
       (fun prefix -> String.starts_with ~prefix name)
       [ "__VERIFIER_"; "__builtin_"; "__atomic_"; "__sync_"; "pthread_"; "__p2a_";
         "__coar_"; "__ptr2arr_"; "__fc_"; "Frama_C_" ]

let defined vi =
  try Kernel_function.is_definition (Globals.Functions.get vi) with Not_found -> false

let loc0 = Fileloc.unknown

(* The number of calls replaced or removed. *)
let run () =
  let file = Ast.get () in
  let nondets = Hashtbl.create 8 in
  let added = ref [] in
  let nondet k =
    let suffix, t = LibModels.nondet_of_ikind k in
    let name = "__VERIFIER_nondet_" ^ suffix in
    match Hashtbl.find_opt nondets name with
    | Some vi -> vi
    | None ->
        let vi =
          match LibModels.find_function file name with
          | Some vi ->
              (* declared again ahead of the first function, as the library
                 models do, so that the printed C never calls it undeclared *)
              added := GFunDecl (Cil.empty_funspec (), vi, loc0) :: !added;
              vi
          | None ->
              let ft = Cil_const.mk_tfun t (Some []) false in
              let vi = Cil.makeGlobalVar name ft in
              Cil.setFormalsDecl vi ft;
              let spec = Cil.empty_funspec () in
              added := GFunDecl (spec, vi, loc0) :: !added;
              Globals.Functions.replace_by_declaration spec vi loc0;
              vi
        in
        Hashtbl.replace nondets name vi;
        vi
  in
  let count = ref 0 in
  let rewrite =
    object
      inherit Visitor.frama_c_inplace

      method! vinst i =
        let replaced f = Ast_types.is_fun f.vtype && (not (defined f)) && not (kept f.vname) in
        let int_result f =
          match Ast_types.unroll_node f.vtype with
          | TFun (t, _, _) -> (
              match Ast_types.unroll_node t with
              | TInt k when k <> IInt128 && k <> IUInt128 -> Some k
              | _ -> None)
          | _ -> None
        in
        (* the lvalue a call assigns, or the local it initialises, has the
           function's return type in the normalised program: the type of the
           draw *)
        match i with
        | Call (None, Var f, _, _) when replaced f ->
            incr count;
            Cil.ChangeTo []
        | Call (Some lv, Var f, _, loc) when replaced f && int_result f <> None ->
            incr count;
            Cil.ChangeTo [ Call (Some lv, Var (nondet (Option.get (int_result f))), [], loc) ]
        | Local_init (v, ConsInit (f, _, k), loc) when replaced f && int_result f <> None ->
            incr count;
            Cil.ChangeTo [ Local_init (v, ConsInit (nondet (Option.get (int_result f)), [], k), loc) ]
        | _ -> Cil.SkipChildren
    end
  in
  Visitor.visitFramacFileSameGlobals rewrite file;
  if !count > 0 then begin
    file.globals <- Defunc.insert_before_functions (List.rev !added) file.globals;
    Fragment.mark_ast_changed ()
  end;
  !count
