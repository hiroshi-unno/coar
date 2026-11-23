(* The check that the code to be translated uses only what the translation
   supports.  It runs on the IR handed to the translation and looks at the
   functions [Scope.reachable] returns; anything outside the list makes the
   answer UNKNOWN, with the first offending construct as the reason.

   It checks kinds: which instructions, types, attributes, metadata,
   constants and intrinsics may occur.  The conditions on the shape of a
   construct that is admitted (a lifetime marker's operands, a memset's
   length, a GEP's indices, ...) belong to the rule that translates it, which
   makes the answer UNKNOWN in the same way when they fail. *)

let unknown = Scope.unknown

(* Attributes with no effect on the meaning the translation gives a function
   or call: optimisation and code-generation hints, and the promises that the
   translation itself checks or assumes ([noundef], the extension of a narrow
   integer at a call boundary).  [alwaysinline] is listed for the T2 route's
   inlining, which this frontend does not do. *)
let function_attrs_ok =
  Ir.attribute_kinds
    [ "noinline"; "optnone"; "nounwind"; "uwtable"; "alwaysinline"; "cold" ]

let value_attrs_ok = Ir.attribute_kinds [ "noundef"; "signext"; "zeroext" ]

(* A pointer that passes a struct by value or receives a struct result:
   its type attribute and the promises clang puts beside it, which hold of
   a copy or a result slot. *)
let struct_param_attrs_ok =
  Ir.attribute_kinds
    [
      "byval";
      "sret";
      "align";
      "noalias";
      "dead_on_unwind";
      "writable";
      "nonnull";
      "dereferenceable";
      "nocapture";
      "readonly";
      "writeonly";
      "noundef";
    ]

let param_attrs_ok fn i =
  if Ir.struct_param fn i <> None then struct_param_attrs_ok else value_attrs_ok

(* A modelled external may also be declared [noreturn]; its meaning is given
   by the translation, and [abort], [exit] and [__assert_fail] are.  It may
   be [nocallback] too, which clang derives from glibc's [__leaf__] on
   [abort] and [exit] in <stdlib.h>: the promise that the call does not
   re-enter the module, which a modelled external never does. *)
let modelled_attrs = [ "noreturn"; "nocallback" ]

let modelled_function_attrs_ok =
  Ir.attribute_kinds modelled_attrs @ function_attrs_ok

(* The promises glibc's [__attribute__((const))] and [pure] declarations
   make clang put on a function and its calls: that the call returns, frees
   and synchronises with nothing, and accesses no memory, or only what
   [memory(...)] allows.  The meaning the translation gives a model that
   returns and reads or writes none of the program's variables keeps every
   one of them, so accepting them there drops no undefined behaviour.  A
   model that does not return ([Program_end], [Reach_error]) or that changes
   the program's state is refused them. *)
let returning_model_attrs =
  Ir.attribute_kinds [ "willreturn"; "memory"; "nofree"; "nosync" ]

let returns_touching_no_memory (modelled : Scope.modelled) =
  match modelled with
  | Nondet | Output | Rand | Time | No_effect | External | Rounding_mode
  | Descriptor | Status | Byte_swap _ | Inet_addr | Imaxabs | Inexact_float
  | Float_bits _ | Libm _ | Spurious_wakeup ->
      true
  | Reach_error _ | Program_end | Assume | Cut | Uninit_marker
  | Region_arbitrary _ | Region_range _ | Wrap _ | Low_half _ | Free
  | Thread_create | Thread_join | Thread_exit | Thread_detach | Mutex_lock
  | Mutex_unlock | Mutex_trylock | Mutex_init | Mutex_destroy | Barrier_init
  | Barrier_arrive | Barrier_await | Barrier_destroy | Rwlock_init
  | Rwlock_rdlock | Rwlock_wrlock | Rwlock_unlock | Rwlock_destroy
  | Atomic_begin | Atomic_end ->
      false

let check_attrs ~what ~where ~allowed attrs =
  Array.iter
    (fun attr ->
      let kind = Ir.attr_kind_code attr in
      if kind >= 0 && not (List.mem kind allowed) then
        where
          (Printf.sprintf "%s has the attribute %s" what
             (Ir.attribute_name kind)))
    attrs

let check_function_attrs ~fn_attrs ~fail fn =
  let ty = Ir.global_value_type fn in
  check_attrs ~what:"the function" ~where:fail ~allowed:fn_attrs
    (Ir.function_attrs fn Function);
  check_attrs ~what:"its result" ~where:fail ~allowed:value_attrs_ok
    (Ir.function_attrs fn Return);
  Array.iteri
    (fun i _ ->
      check_attrs
        ~what:(Printf.sprintf "parameter %d" (i + 1))
        ~where:fail ~allowed:(param_attrs_ok fn i)
        (Ir.function_attrs fn (Param i)))
    (Ir.param_types ty)

let check_call_site_attrs ?callee ?(modelled = false) ?(extra = []) call =
  let fail reason = unknown call "%s" reason in
  check_attrs ~what:"the call" ~where:fail
    ~allowed:
      (Ir.attribute_kinds
         ((if modelled then modelled_attrs else [ "noreturn" ])
         @ [ "nounwind"; "cold" ])
      @ extra)
    (Ir.call_site_attrs call Function);
  check_attrs ~what:"the call's result" ~where:fail ~allowed:value_attrs_ok
    (Ir.call_site_attrs call Return);
  for i = 0 to Llvm.num_arg_operands call - 1 do
    check_attrs
      ~what:(Printf.sprintf "argument %d" (i + 1))
      ~where:fail
      ~allowed:
        (match callee with
        | Some fn -> param_attrs_ok fn i
        | None -> value_attrs_ok)
      (Ir.call_site_attrs call (Param i))
  done

(* Metadata that states something about a value or a loop the translation
   would otherwise not know, and that is UB when false.  Ignoring it would
   drop that UB, so it is rejected until its meaning is part of the
   translation.  Every other kind (debug locations, loop locations, hints)
   is accepted. *)
let assuming_metadata =
  [
    "range";
    "nonnull";
    "noundef";
    "align";
    "dereferenceable";
    "dereferenceable_or_null";
    "tbaa";
    "tbaa.struct";
    "alias.scope";
    "noalias";
    "invariant.load";
    "invariant.group";
    "llvm.access.group";
    "llvm.mem.parallel_loop_access";
  ]

let loop_must_progress loop =
  Array.exists
    (fun property ->
      match Ir.get_mdnode_operands property with
      | [||] -> false
      | ops -> Llvm.get_mdstring ops.(0) = Some "llvm.loop.mustprogress")
    (Ir.get_mdnode_operands loop)

(* Whether [instr] (a loop's back-edge branch) carries [llvm.loop] metadata
   with [llvm.loop.mustprogress]: clang's mark of an iteration statement
   C11 6.8.5p6 lets an implementation assume to terminate. *)
let marks_progress ctx instr =
  Llvm.has_metadata instr
  &&
  match Llvm.metadata instr (Llvm.mdkind_id ctx "llvm.loop") with
  | Some loop -> loop_must_progress loop
  | None -> false

(* [progress]: the translation reads [llvm.loop.mustprogress] (the
   configuration's [progress_rule]); otherwise a marked loop is refused,
   since the translation would read a loop the program may assume to end as
   one that may run for ever. *)
let check_metadata ~progress ctx instr =
  if Llvm.has_metadata instr then (
    List.iter
      (fun name ->
        if Llvm.metadata instr (Llvm.mdkind_id ctx name) <> None then
          unknown instr "!%s metadata" name)
      assuming_metadata;
    if (not progress) && marks_progress ctx instr then
      unknown instr
        "llvm.loop.mustprogress (the loop may be assumed to terminate)")

(* The intrinsics the translation gives a meaning, by the prefix of their
   overloaded names (llvm.memcpy.p0.p0.i64, llvm.abs.i32, ...). *)
let intrinsic_prefixes =
  [
    "llvm.dbg.";
    "llvm.lifetime.start.";
    "llvm.lifetime.end.";
    "llvm.memset.p";
    "llvm.memcpy.p";
    "llvm.memmove.p";
    "llvm.abs.i";
    "llvm.sadd.with.overflow.";
    "llvm.uadd.with.overflow.";
    "llvm.ssub.with.overflow.";
    "llvm.usub.with.overflow.";
    "llvm.smul.with.overflow.";
    "llvm.umul.with.overflow.";
    "llvm.ctpop.";
    "llvm.ctlz.";
    "llvm.cttz.";
    "llvm.bswap.";
    "llvm.stacksave";
    "llvm.stackrestore";
    "llvm.assume";
    "llvm.trap";
    "llvm.ubsantrap";
    "llvm.experimental.noalias.scope.decl";
  ]

let intrinsic_ok ~floats name =
  List.exists (fun prefix -> String.starts_with ~prefix name) intrinsic_prefixes
  || Ir.held_float_intrinsic ~floats name

let is_debug_intrinsic fn =
  String.starts_with ~prefix:"llvm.dbg." (Llvm.value_name fn)

let is_overflow_intrinsic fn =
  let name = Llvm.value_name fn in
  List.exists
    (fun op ->
      String.starts_with ~prefix:("llvm." ^ op ^ ".with.overflow.") name)
    [ "sadd"; "uadd"; "ssub"; "usub"; "smul"; "umul" ]

(* A global variable reached from translated code must hold a value of a
   memory type and, when it is defined here, be initialised by plain
   constants.  One that is only declared is some other unit's: it is read
   as an object of the declared type whose initial value is arbitrary, and
   which nothing but the code translated here changes (the calls this
   translation admits to functions it does not see are modelled ones, none
   of which writes a program's variable). *)
let rec initializer_ok ~floats c =
  match Llvm.classify_value c with
  (* padding (unions, packed layouts) is undef; read as arbitrary values *)
  | UndefValue -> true
  | ConstantInt | ConstantAggregateZero | ConstantDataArray | NullValue
  | PoisonValue ->
      true
  | ConstantFP -> Ir.is_held_float ~floats (Llvm.type_of c)
  | ConstantArray | ConstantStruct ->
      let ok = ref true in
      for i = 0 to Llvm.num_operands c - 1 do
        if not (initializer_ok ~floats (Llvm.operand c i)) then ok := false
      done;
      !ok
  | _ -> false

let check_global ~floats instr g =
  let name = Llvm.value_name g in
  if Llvm.is_thread_local g then
    unknown instr "the global variable %s is thread-local" name;
  if not (Ir.is_memory_type ~floats (Ir.global_value_type g)) then
    unknown instr "the global variable %s has the type %s" name
      (Llvm.string_of_lltype (Ir.global_value_type g));
  match Llvm.global_initializer g with
  | Some init when not (initializer_ok ~floats init) ->
      unknown instr "the initialiser of %s is not a plain constant" name
  | _ -> ()

(* An operand that is not an instruction: what constants may appear. *)
let rec check_operand ~floats instr v =
  match Llvm.classify_value v with
  | Instruction _ | BasicBlock | MDNode | MDString | ConstantInt | PoisonValue
  (* an undef operand is a fresh arbitrary value at each use *)
  | UndefValue ->
      ()
  | Argument ->
      if not (Ir.is_scalar ~floats (Llvm.type_of v)) then
        unknown instr "a parameter of type %s"
          (Llvm.string_of_lltype (Llvm.type_of v))
  | NullValue | ConstantPointerNull -> unknown instr "a null pointer"
  | GlobalVariable -> check_global ~floats instr v
  | Function ->
      unknown instr "the function %s used as a value" (Llvm.value_name v)
  | GlobalAlias -> unknown instr "a use of the alias %s" (Llvm.value_name v)
  | GlobalIFunc -> unknown instr "a use of the ifunc %s" (Llvm.value_name v)
  | InlineAsm -> unknown instr "inline assembly"
  | BlockAddress -> unknown instr "a block address"
  | ConstantFP when Ir.is_held_float ~floats (Llvm.type_of v) -> ()
  | ConstantFP -> unknown instr "a floating-point constant"
  | ConstantVector | ConstantDataVector -> unknown instr "a vector constant"
  | ConstantArray | ConstantStruct | ConstantDataArray | ConstantAggregateZero
    ->
      unknown instr "an aggregate value"
  | ConstantExpr -> (
      match Llvm.constexpr_opcode v with
      | GetElementPtr | Add | Sub | Mul | Xor | Trunc ->
          for i = 0 to Llvm.num_operands v - 1 do
            check_operand ~floats instr (Llvm.operand v i)
          done
      | op -> unknown instr "a constant %s expression" (Ir.opcode_name op))

(* The base of an address: an object the translation tracks (a local or
   global variable), possibly through getelementptr. *)
let rec check_address ~floats instr p =
  match Llvm.classify_value p with
  | Instruction Alloca -> ()
  | Argument when Ir.struct_param_of_arg p <> None -> ()
  | GlobalVariable -> check_global ~floats instr p
  | Instruction GetElementPtr -> check_address ~floats instr (Llvm.operand p 0)
  | ConstantExpr when Llvm.constexpr_opcode p = GetElementPtr ->
      check_address ~floats instr (Llvm.operand p 0)
  | _ -> unknown instr "an access through a pointer whose target is not tracked"

let check_memory_type ~floats instr what ty =
  if not (Ir.is_memory_type ~floats ty) then
    unknown instr "%s of type %s" what (Llvm.string_of_lltype ty)

let check_result_type ~floats instr =
  let ty = Llvm.type_of instr in
  match Llvm.classify_type ty with
  | Integer | Void -> ()
  | (Float | Double | X86fp80) when Ir.is_held_float ~floats ty -> ()
  | Pointer -> (
      match Llvm.instr_opcode instr with
      | Alloca | GetElementPtr -> ()
      | Call
        when String.starts_with ~prefix:"llvm.stacksave"
               (Llvm.value_name (Ir.callee instr)) ->
          ()
      | _ -> unknown instr "a pointer value")
  | Struct
    when Llvm.instr_opcode instr = Call
         && is_overflow_intrinsic (Ir.callee instr) ->
      ()
  (* a struct returned in registers, and the load and store clang copies it
     with (a struct value is the tuple of its elements) *)
  | Struct
    when Ir.is_memory_type ~floats ty
         && (Llvm.instr_opcode instr = Load
            || Llvm.instr_opcode instr = InsertValue
            || Llvm.instr_opcode instr = ExtractValue
            || Llvm.instr_opcode instr = Call
               &&
               match Scope.classify_callee ~floats instr with
               | Defined _ -> true
               | _ -> false) ->
      ()
  | _ -> unknown instr "a value of type %s" (Llvm.string_of_lltype ty)

(* The text of a constant string a pointer designates: a constant global
   holding an [i8] array, or a getelementptr to its start. *)
let constant_string v =
  let rec base v =
    match Llvm.classify_value v with
    | GlobalVariable -> Some v
    | ConstantExpr when Llvm.constexpr_opcode v = GetElementPtr ->
        let zero i = Llvm.int64_of_const (Llvm.operand v i) = Some 0L in
        if
          List.for_all zero
            (List.init (Llvm.num_operands v - 1) (fun i -> i + 1))
        then base (Llvm.operand v 0)
        else None
    | _ -> None
  in
  match base v with
  | Some g when Llvm.is_global_constant g ->
      Option.bind (Llvm.global_initializer g) Llvm.string_of_const
  | _ -> None

(* Whether a printf format has a %n conversion: after a [%], the flags,
   width, precision and length characters are skipped and the conversion
   character read; [%%] is a literal [%]. *)
let writes_memory text =
  let n = String.length text in
  let rec scan i =
    if i >= n then false
    else if text.[i] <> '%' then scan (i + 1)
    else
      let rec conv j =
        if j >= n then false
        else
          match text.[j] with
          | '-' | '+' | ' ' | '#'
          | '0' .. '9'
          | '.' | '*' | 'h' | 'l' | 'j' | 'z' | 't' | 'L' | '\'' ->
              conv (j + 1)
          | 'n' -> true
          | _ -> scan (j + 1)
      in
      conv (i + 1)
  in
  scan 0

(* [concurrent]: the program creates threads (Scope.uses_threads); the
   atomic accesses are then one step each in the product of the threads and
   are accepted. *)
let check_call ?(returns = false) ~floats ~concurrent instr =
  ignore concurrent;
  (match Ir.tail_call_kind instr with
  | Must_tail -> unknown instr "a musttail call"
  | No_marker | Tail | No_tail -> ());
  match Scope.classify_callee ~floats instr with
  | Intrinsic fn ->
      let name = Llvm.value_name fn in
      if not (intrinsic_ok ~floats name) then
        unknown instr "the intrinsic %s" name;
      (* A debug intrinsic's operands are metadata; the others' attributes
         (alignment of a memcpy's pointers, ...) promise nothing the
         translation could break, since it has no addresses. *)
      if not (is_debug_intrinsic fn) then
        for i = 0 to Llvm.num_arg_operands instr - 1 do
          let arg = Llvm.operand instr i in
          if not (Ir.is_pointer (Llvm.type_of arg)) then
            check_operand ~floats instr arg
        done
  | Modelled (modelled, fn) when Scope.is_thread_kind modelled -> (
      (* [nocallback] on the call, as on a modelled external's: glibc
         declares pthread_mutex_init and pthread_mutex_destroy [__leaf__]
         when the preprocessor presents itself as GCC, and clang derives it
         from that.  The promise holds of every synchronisation call but
         pthread_create, which calls back into the module (its start
         function), so there it is refused *)
      check_call_site_attrs ~modelled:(modelled <> Scope.Thread_create) instr;
      check_function_attrs ~fn_attrs:modelled_function_attrs_ok
        ~fail:(fun reason -> unknown instr "%s: %s" (Llvm.value_name fn) reason)
        fn;
      (* the pointer arguments the rules read as addresses (the handle, the
         mutex) or require null (attributes, a result slot, a thread's
         value); the start function is a function constant *)
      let name = Llvm.value_name fn in
      let arg i = Llvm.operand instr i in
      let is_null v =
        match Llvm.classify_value v with
        | NullValue | ConstantPointerNull -> true
        | _ -> false
      in
      let null i what =
        if not (is_null (arg i)) then unknown instr "%s: %s" name what
      in
      let address i = check_address ~floats instr (arg i) in
      let value i = check_operand ~floats instr (arg i) in
      match modelled with
      | Thread_create ->
          address 0;
          null 1 "thread attributes";
          (match Llvm.classify_value (arg 2) with
          | Function -> ()
          | _ ->
              unknown instr
                "%s: a start function that is not a function constant" name);
          if not (is_null (arg 3)) then value 3
      | Thread_join ->
          value 0;
          null 1 "a join that stores the thread's result"
      | Thread_exit -> null 0 "pthread_exit with a value"
      | Thread_detach -> value 0
      | Mutex_lock | Mutex_unlock | Mutex_trylock | Mutex_destroy
      | Barrier_arrive | Barrier_destroy | Rwlock_rdlock | Rwlock_wrlock
      | Rwlock_unlock | Rwlock_destroy ->
          address 0
      | Rwlock_init ->
          address 0;
          null 1 "read-write lock attributes"
      | Mutex_init ->
          address 0;
          null 1 "mutex attributes"
      | Barrier_init ->
          address 0;
          null 1 "barrier attributes";
          value 2
      | Barrier_await ->
          address 0;
          value 1
      | Atomic_begin | Atomic_end -> ()
      | Nondet | Reach_error _ | Program_end | Assume | Uninit_marker | Output
      | Cut | Rand | Time | No_effect | External | Descriptor | Status | Inet_addr
      | Imaxabs | Free | Region_arbitrary _ | Region_range _ | Wrap _
      | Low_half _ | Byte_swap _ | Inexact_float | Float_bits _ | Libm _
      | Spurious_wakeup | Rounding_mode ->
          ())
  | Modelled (modelled, fn) ->
      let extra =
        if returns_touching_no_memory modelled then returning_model_attrs
        else []
      in
      check_call_site_attrs ~modelled:true ~extra instr;
      check_function_attrs
        ~fn_attrs:(modelled_function_attrs_ok @ extra)
        ~fail:(fun reason -> unknown instr "%s: %s" (Llvm.value_name fn) reason)
        fn;
      for i = 0 to Llvm.num_arg_operands instr - 1 do
        let arg = Llvm.operand instr i in
        (* [__assert_fail] takes the assertion text, the file and the
           function name as pointers to strings, [free] the block to
           release, [time], [accept] and [fflush] the null pointer (checked by
           [Scope.check_modelled]), and [inet_addr] a constant string read
           at translation time; nothing reads them from the program's
           memory. *)
        if modelled = Scope.Output && Ir.is_pointer (Llvm.type_of arg) then
          match constant_string arg with
          | None ->
              unknown instr
                "%s: a pointer argument that is not a constant string"
                (Llvm.value_name fn)
          | Some text when i = 0 && writes_memory text ->
              unknown instr "%s: a format with %%n, which writes memory"
                (Llvm.value_name fn)
          | Some _ -> ()
        else if
          not
            (List.mem modelled
               [
                 Scope.Program_end;
                 Scope.Free;
                 Scope.Time;
                 Scope.Descriptor;
                 Scope.Status;
                 Scope.Inet_addr;
               ]
            && Ir.is_pointer (Llvm.type_of arg))
        then check_operand ~floats instr arg
      done
  | Defined fn ->
      (* With [returns], the promises clang puts on a call to a function the
         program defines are accepted: from [const] or [pure], that the call
         returns and frees, synchronises with and writes nothing (or only what
         [memory(...)] allows); from glibc's [__leaf__] on a declaration the
         program (or the C-level rewrite) then defines, [nocallback].  The
         body is translated as it is, so an execution breaking a promise,
         which is UB in the IR, is kept rather than stopped there.  For
         [willreturn] that changes nothing under the reachability question
         (a call that does not return reaches nothing after it); for the
         others it adds executions, so a TRUE stays sound and a FALSE could
         rest on one the IR leaves undefined.  Under termination a call that
         does not return would be read as an execution that does not end,
         which [willreturn] excludes, so there they are refused. *)
      check_call_site_attrs ~callee:fn
        ~extra:
          (if returns then
             returning_model_attrs @ Ir.attribute_kinds [ "nocallback" ]
           else [])
        instr;
      for i = 0 to Llvm.num_arg_operands instr - 1 do
        let arg = Llvm.operand instr i in
        if Ir.is_pointer (Llvm.type_of arg) && Ir.struct_param fn i = None then
          unknown instr "a pointer passed to %s" (Llvm.value_name fn);
        (* a struct passed by pointer is read through its address, which may
           be the caller's own struct parameter passed on *)
        if Ir.struct_param fn i <> None then check_address ~floats instr arg
        else check_operand ~floats instr arg
      done

let frees_only ~floats instr =
  let rec all_frees = function
    | None -> true
    | Some use ->
        let user = Llvm.user use in
        Llvm.classify_value user = Instruction Call
        && (match Scope.classify_callee ~floats user with
          | Modelled (Scope.Free, _) -> true
          | _ -> false)
        && all_frees (Llvm.use_succ use)
  in
  all_frees (Llvm.use_begin instr)

let check_instr ~progress ~returns ~floats ~concurrent ctx instr =
  let op = Llvm.instr_opcode instr in
  let operands () =
    for i = 0 to Llvm.num_operands instr - 1 do
      check_operand ~floats instr (Llvm.operand instr i)
    done
  in
  check_metadata ~progress ctx instr;
  match op with
  (* a thread's start function returns a pointer; the value is not read,
     and only a null one is accepted (check_function admits the type) *)
  | Ret
    when Llvm.num_operands instr = 1
         && Ir.is_pointer (Llvm.type_of (Llvm.operand instr 0)) -> (
      match Llvm.classify_value (Llvm.operand instr 0) with
      | NullValue | ConstantPointerNull -> ()
      | _ -> unknown instr "a thread returning a pointer value")
  | Fence when concurrent -> ()
  | AtomicRMW | AtomicCmpXchg ->
      unknown instr
        "the instruction %s (an atomic read-modify-write is not translated yet)"
        (Ir.opcode_name op)
  | Ret | Br | Switch | Unreachable | Add | Sub | Mul | UDiv | SDiv | URem
  | SRem | Shl | LShr | AShr | And | Or | Xor | Trunc | ZExt | SExt | Select
  | PHI | Freeze | InsertValue ->
      check_result_type ~floats instr;
      operands ();
      (* Returning, selecting or merging a pointer is rejected through the
         result type, except for [ret], whose result type is void. *)
      if op = Ret && Llvm.num_operands instr = 1 then
        if Ir.is_pointer (Llvm.type_of (Llvm.operand instr 0)) then
          unknown instr "a pointer returned"
  | ICmp ->
      if not (Ir.is_integer (Llvm.type_of (Llvm.operand instr 0))) then
        unknown instr "a comparison of pointers";
      operands ()
  (* under a held float reading; a vector operand or result is refused
     through the result type or the operand's *)
  | FAdd | FSub | FMul | FDiv | FRem | FNeg | FPExt | FPTrunc | SIToFP | UIToFP
  | FPToSI | FPToUI
    when floats.Ir.held ->
      check_result_type ~floats instr;
      operands ();
      if not (Ir.is_scalar ~floats (Llvm.type_of (Llvm.operand instr 0))) then
        unknown instr "the operand type %s"
          (Llvm.string_of_lltype (Llvm.type_of (Llvm.operand instr 0)))
  | FCmp when Ir.is_held_float ~floats (Llvm.type_of (Llvm.operand instr 0)) ->
      operands ()
  (* under the exact reading, a reinterpretation of a float's bit pattern
     as an integer of its width or back (a pointer cast needs no bitcast
     since LLVM 15's opaque pointers) *)
  | BitCast
    when floats.Ir.exact
         &&
         let a = Llvm.type_of (Llvm.operand instr 0)
         and b = Llvm.type_of instr in
         Ir.is_scalar ~floats a && Ir.is_scalar ~floats b
         && Ir.is_held_float ~floats a <> Ir.is_held_float ~floats b
         && Ir.bit_width ~floats a = Ir.bit_width ~floats b ->
      operands ()
  | Alloca ->
      check_memory_type ~floats instr "a local variable"
        (Ir.allocated_type instr);
      check_operand ~floats instr (Llvm.operand instr 0)
  (* A volatile access is read as an ordinary one: the program is
     single-threaded and nothing outside it writes its memory. *)
  | Load ->
      if Ir.is_atomic instr && not concurrent then
        unknown instr "an atomic load";
      check_result_type ~floats instr;
      check_address ~floats instr (Llvm.operand instr 0)
  | Store ->
      if Ir.is_atomic instr && not concurrent then
        unknown instr "an atomic store";
      let stored = Llvm.operand instr 0 in
      if
        not
          (Ir.is_scalar ~floats (Llvm.type_of stored)
          || Llvm.classify_type (Llvm.type_of stored) = Struct
             && Ir.is_memory_type ~floats (Llvm.type_of stored))
      then
        unknown instr "a store of a value of type %s"
          (Llvm.string_of_lltype (Llvm.type_of stored));
      check_operand ~floats instr stored;
      check_address ~floats instr (Llvm.operand instr 1)
  | GetElementPtr ->
      check_memory_type ~floats instr "an access into a value"
        (Ir.gep_source_element_type instr);
      check_address ~floats instr (Llvm.operand instr 0);
      for i = 1 to Llvm.num_operands instr - 1 do
        check_operand ~floats instr (Llvm.operand instr i)
      done
  | Call ->
      check_result_type ~floats instr;
      check_call ~returns ~floats ~concurrent instr
  (* Ptr2Arr passes a block to [free] as its index, which clang converts to
     a pointer; nothing else may use the pointer, and the call reads nothing
     through it. *)
  | IntToPtr when frees_only ~floats instr -> operands ()
  | ExtractValue -> (
      let aggregate = Llvm.operand instr 0 in
      match Llvm.classify_value aggregate with
      | Instruction Call when is_overflow_intrinsic (Ir.callee aggregate) -> (
          match Ir.indices instr with
          | [| 0 |] | [| 1 |] -> ()
          | _ -> unknown instr "an extractvalue with other indices")
      | Instruction (Call | Load | InsertValue | ExtractValue)
        when Ir.is_memory_type ~floats (Llvm.type_of aggregate) ->
          check_result_type ~floats instr
      | _ -> unknown instr "an extractvalue from an aggregate value")
  | op -> unknown instr "the instruction %s" (Ir.opcode_name op)

(* [starts]: the threads' start functions, whose [void *] parameter is
   accepted when nothing reads it and whose pointer result is not read. *)
let check_function ~progress ~returns ~floats ~concurrent ~starts ctx fn =
  let fail reason =
    Outcome.stop (Unknown (Printf.sprintf "%s: %s" (Llvm.value_name fn) reason))
  in
  let is_start = List.memq fn starts in
  let ty = Ir.global_value_type fn in
  if Llvm.is_var_arg ty then fail "a function with variable arguments";
  (match Llvm.classify_type (Llvm.return_type ty) with
  | Integer | Void -> ()
  | (Float | Double | X86fp80)
    when Ir.is_held_float ~floats (Llvm.return_type ty) ->
      ()
  | Struct when Ir.is_memory_type ~floats (Llvm.return_type ty) -> ()
  | Pointer when is_start -> ()
  | _ ->
      fail
        (Printf.sprintf "returns %s"
           (Llvm.string_of_lltype (Llvm.return_type ty))));
  (* [main]'s parameters are unused (Scope.main_function), whatever their
     types. *)
  if Llvm.value_name fn <> "main" then
    Array.iteri
      (fun i param ->
        if is_start && Ir.is_pointer param then (
          if Llvm.use_begin (Llvm.params fn).(i) <> None then
            fail
              "the thread's argument is read (the C-level rewrite must pass it \
               as an integer)")
        else if not (Ir.is_scalar ~floats param || Ir.struct_param fn i <> None)
        then
          fail
            (Printf.sprintf "parameter %d has the type %s" (i + 1)
               (Llvm.string_of_lltype param)))
      (Ir.param_types ty);
  (* a defined function may be noreturn (the new Ptr2Arr's __p2a_stop, which
     calls _Exit): a return from it is UB, which the translation writes *)
  (* the promises of [const] and [pure] on the function itself: as on its
     calls (see [check_call]) *)
  check_function_attrs
    ~fn_attrs:
      (Ir.attribute_kinds [ "noreturn" ]
      @ function_attrs_ok
      @
      if returns then
        returning_model_attrs @ Ir.attribute_kinds [ "nocallback" ]
      else [])
    ~fail fn;
  Llvm.iter_blocks
    (Llvm.iter_instrs (check_instr ~progress ~returns ~floats ~concurrent ctx))
    fn

(* [returns]: the question asked is reachability, under which an execution
   stops at UB, so a promise that a call returns may be taken as given. *)
let check ?(returns = false) ?(progress = false) ~floats ~concurrent llmodule =
  let ctx = Llvm.module_context llmodule in
  let starts =
    if concurrent then Scope.thread_starts ~floats llmodule else []
  in
  List.iter
    (check_function ~progress ~returns ~floats ~concurrent ~starts ctx)
    (Scope.reachable ~floats llmodule)
