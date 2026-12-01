(* The part of a module that is translated: the functions reachable from
   [main] through direct calls, and through [pthread_create] (the function
   operand of each call is a thread's start function).  Code that is not
   reached is ignored whether or not it is supported.

   A call is direct when its callee operand is a function.  Calls to the
   modelled externals (the SV-COMP task functions, [abort], [exit], ...) end
   the walk: their meaning is given by the translation, and a body the module
   may have for one of them (tasks define [reach_error]; the new Ptr2Arr
   defines [__p2a_arbitrary_<array>], [__p2a_nondet_range_<array>],
   [__p2a_wrap_kN] and [__ptr2arr_assume]) is not followed.  The exceptions are a
   [__VERIFIER_nondet_T], a [__VERIFIER_assume], a [free], a modelled
   library function ([rand], [htons], ...) and a renamed input error event
   the module defines: the program's own definition gives their meaning (tasks define a
   string generator under the nondet prefix and an assume that exits), so
   they are followed and translated as any defined function.  So are the
   pthread functions a module defines: such a body is the task's own model
   of one; [__VERIFIER_atomic_begin]/[end] keep their competition meaning
   even when the module defines them (some tasks define them empty). *)

type modelled =
  | Nondet  (** [__VERIFIER_nondet_T] for an integer [T]: a fresh value. *)
  | Reach_error of string option
      (** the error event of unreach-call: [reach_error], and
          [__VERIFIER_error], its name in older SV-COMP tasks ([None]); or a
          labelled error event, [__coar_error_event_<label>] ([Some label]),
          which is the same event and also says which of several errors was
          reached: a property made of several checks (memory safety: deref,
          free, memtrack) names each check's error by its label *)
  | Program_end
      (** [abort], [exit], [_Exit], [__assert_fail], and the input's error event
          the new Ptr2Arr renames, declared only *)
  | Assume  (** [__VERIFIER_assume] *)
  | Uninit_marker  (** the frontend's own marker for an uninitialised value *)
  | Output
      (** [printf], [puts], [putchar]: no effect on the program's state, an
          arbitrary [int] result *)
  | Region_arbitrary of string
      (** [__p2a_arbitrary_<global>] from the new Ptr2Arr: the global named
          after the prefix gets arbitrary contents where it is called *)
  | Region_range of string
      (** [__p2a_nondet_range_<global>(i, n)] from the new Ptr2Arr (its model of
          [__VERIFIER_nondet_memory]): elements [i .. i+n-1] of the global array
          named after the prefix get arbitrary values of the element type, the
          others keep theirs, nothing when [n <= 0]; [i] and [n] are [int]s. Its
          definition is a loop that draws the elements one by one, which a
          verifier would have to summarise; the name lets the whole range be
          written at once *)
  | Wrap of bool * int
      (** [__p2a_wrap_sN] (signed) or [__p2a_wrap_uN] from the new Ptr2Arr's
          --wrap-integers, and [__p2a_wrapnn_uN], its --integers=auto name for
          an unsigned one whose argument it has shown non-negative: the identity
          at the N-bit type in C, which the new Ptr2Arr puts around an
          expression whose C value wraps around. Its definition is the identity,
          so it is read by its name: the reduction into the type's range where
          integers are unbounded *)
  | Low_half of int
      (** [__p2a_lowhalf_uN] from the new Ptr2Arr's --integers=auto: the
          identity at the unsigned N-bit type, around a value whose omitted
          reduction it has shown unneeded and whose holder it has shown to lie
          between 0 and 2^(N-1) - 1 (Frama-C's value analysis over the program's
          executions); the holder is then read as both the signed and the
          unsigned one, with no conversion between them *)
  | Cut
      (** [__ptr2arr_assume] from the new Ptr2Arr's --assume-safety: an
          execution whose argument is 0 ends there (its definition calls
          [exit(0)]) *)
  | Rand
      (** [rand]: a fresh value in [0, RAND_MAX], glibc's 2^31 - 1 (the values a
          sequence of calls returns are not related: the seed, set by [srand]
          from the time, is unknown to the verifier) *)
  | Time
      (** [time] with a null argument: a fresh value of its type (the time is
          unknown); with any other argument it would write through it, and is
          refused *)
  | No_effect
      (** [srand], and Juliet's [printLongLongLine] declared only: no effect on
          the program's state. The Juliet test suite's support file defines
          [printLongLongLine(x)] as [printf("%lld\n", x)], which prints and has
          no other effect (as [printf] is read here); some of its programs call
          it without including that file *)
  | External
      (** a function the module declares and does not define, under the
          configuration's [External_no_effect]: the call returns, changes
          nothing the program reads, and its result (an integer, or none) is a
          fresh value of its type. An assumption about the library the program
          is linked with, not C's meaning: each function read so is recorded in
          [assumed_externals] and reported with the answer *)
  | Rounding_mode
      (** [__coar_rounding(m)]: the operation right after it rounds in the
          mode [m], an x86 [FE_*] value, the one the program last set with
          [fesetround] *)
  | Descriptor
      (** [socket], and [accept] with null address arguments: a fresh value >=
          -1 read as signed. POSIX returns -1 on failure and otherwise the
          lowest descriptor not open, which depends on the environment, so every
          non-negative value is allowed (an over-approximation); [accept] is
          read as returning, although it may wait for a connection forever *)
  | Status
      (** [listen], [close]: a fresh value that is 0 or -1, the only results
          POSIX gives them *)
  | Byte_swap of int
      (** [htons]/[ntohs] (16) and [htonl]/[ntohl] (32): the argument's bytes
          reversed, read as unsigned, which is the conversion between host order
          on x86 (little-endian) and network order (big-endian) *)
  | Inet_addr
      (** [inet_addr] applied to a constant string holding a decimal dotted quad
          a.b.c.d: the constant a + b 2^8 + c 2^16 + d 2^24, the network-order
          address read as a little-endian word *)
  | Imaxabs
      (** [imaxabs]: as [llvm.abs.i64] with poison at the minimum, whose
          absolute value C leaves undefined *)
  | Free
      (** [free], declared only, of a pointer or an index: no effect on the
          state the translation keeps (Ptr2Arr has turned the heap into arrays,
          and freeing does not change their contents). The UB of freeing a block
          twice, or one not allocated, is not seen: such an execution goes on as
          if the call did nothing *)
  | Thread_create  (** [pthread_create(handle, attr, f, arg)] *)
  | Thread_join  (** [pthread_join(handle, result)] *)
  | Thread_exit  (** [pthread_exit(value)] *)
  | Thread_detach
      (** [pthread_detach(handle)]: no effect on the state kept; the thread
          runs on and its resources are not observed.  Joining a detached
          thread is UB, which this reading does not detect *)
  | Mutex_lock
  | Mutex_unlock
  | Mutex_trylock
  | Mutex_init
  | Mutex_destroy
  | Barrier_init
      (** [pthread_barrier_init(b, attr, count)]: the barrier's first three
          words become [count], the arrivals of the current round (0) and
          the round's number (0) *)
  | Barrier_arrive
      (** [__coar_barrier_arrive(b)], the first half of
          [pthread_barrier_wait(b)]: an arrival; the last of a round opens
          the barrier (arrivals back to 0, the next round) and returns -1,
          the others the round they wait for the end of *)
  | Barrier_await
      (** [__coar_barrier_await(b, t)], the second half: waits until the
          round [t] has ended; returns [PTHREAD_BARRIER_SERIAL_THREAD] (-1)
          to the last arrival, 0 to the others *)
  | Barrier_destroy
  | Rwlock_init
  | Rwlock_rdlock
  | Rwlock_wrlock
  | Rwlock_unlock
  | Rwlock_destroy
  | Spurious_wakeup
      (** [__coar_spurious_wakeup()], put before the release and the
          reacquisition a [pthread_cond_wait] is read as: a wait may return
          without a signal (POSIX allows spurious wakeups), which this reading
          lets every wait do, so a violation found is not kept *)
  | Atomic_begin  (** [__VERIFIER_atomic_begin()] *)
  | Atomic_end  (** [__VERIFIER_atomic_end()] *)
  | Inexact_float
      (** [__p2a_inexact_float]/[_double] from the new Ptr2Arr: a value its
          model does not compute exactly, any value of the type.  Unlike a
          [__VERIFIER_nondet_T], it is not an input: a reading that computes
          floating-point values must take only YES from a problem that
          depends on one.  Under the havoc reading every floating-point
          value is arbitrary already, so it reads as a nondet *)
  | Libm of libm
      (** a function of C's math library on [float] or [double] values,
          declared and not defined by the module (see [libm]) *)
  | Float_bits of bool * int
      (** [__p2a_f2b_N] (true) and [__p2a_b2f_N] (false), N = 32 or 64,
          from the new Ptr2Arr: a float or a double reinterpreted as the
          unsigned N-bit integer of its IEEE 754 encoding, and back.  Under
          the havoc reading a floating-point value is held as an integer
          term that equals its bits where they were written as bits and is
          universally quantified otherwise, so [b2f] is the identity, and
          [f2b] the term in the unsigned N-bit range; [f2b] makes the problem
          inexact, since a computed value's bits are arbitrary there *)

(* How a function of C's math library is read.  Each reads only its
   floating-point arguments and returns a value of their type, or an int
   for a classification; beyond that it may set [errno] and raise
   floating-point exceptions, which a program can observe only through
   [__errno_location] and [fetestexcept], calls the translation refuses. *)
and libm =
  | Libm_exact of string
      (** the meaning of the LLVM intrinsic of this name prefix, which IEEE
          754 fixes and C's Annex F requires of the function: [sqrt] is
          correctly rounded, [fabs], [floor], [ceil], [trunc], [round],
          [rint], [nearbyint], [fmin], [fmax] are exact ([sqrt], [rint] and
          [nearbyint] round in the direction [fesetround] last set,
          Passes.read_rounding_mode) *)
  | Libm_fmod  (** [fmod], exact: as LLVM's [frem] *)
  | Libm_remainder  (** [remainder], exact: IEEE 754's remainder *)
  | Libm_fdim
      (** [fdim(x, y)]: [x - y] rounded when [x > y], [+0] otherwise, NaN
          when either is NaN *)
  | Libm_approximate of { arity : int; lo : int option; hi : int option; finite_only : bool }
      (** a function no IEEE operation gives, whose result a libm computes
          to within some units in the last place: any value of the type, in
          [[lo, hi]] when its argument is not NaN (nor infinite, under
          [finite_only]), which holds of glibc's results since the bounds
          are representable and the exact values lie within them (rounding
          is monotone) *)
  | Libm_classify of libm_class
      (** a classification glibc's <math.h> macros call, returning an int *)

and libm_class =
  | Is_nan  (** [__isnan]: 1 at NaN, else 0 *)
  | Is_inf  (** [__isinf]: 1 at +infinity, -1 at -infinity, else 0 *)
  | Is_finite  (** [__finite]: 0 at NaN and the infinities, else 1 *)
  | Fp_classify
      (** [__fpclassify]: glibc's FP_NAN 0, FP_INFINITE 1, FP_ZERO 2,
          FP_SUBNORMAL 3, FP_NORMAL 4 *)
  | Sign_bit  (** [__signbit]: nonzero when the sign bit is set, else 0 *)

type callee =
  | Defined of Llvm.llvalue
  | Modelled of modelled * Llvm.llvalue
  | Intrinsic of Llvm.llvalue

let uninit_marker_prefix = "__llvmfront_uninit_"
let atomic_function_prefix = "__VERIFIER_atomic_"
let nondet_prefix = "__VERIFIER_nondet_"
let region_arbitrary_prefix = "__p2a_arbitrary_"
let region_range_prefix = "__p2a_nondet_range_"
let wrap_prefix = "__p2a_wrap_"
let wrap_nonneg_prefix = "__p2a_wrapnn_u"
let low_half_prefix = "__p2a_lowhalf_u"
let error_event_prefix = "__coar_error_event_"

let suffix ~prefix name =
  let k = String.length prefix in
  String.sub name k (String.length name - k)

(* [__p2a_wrap_] followed by [u] or [s] and a positive width in decimal, or
   [__p2a_wrapnn_u] and a width: the name --integers=auto gives a reduction
   whose argument it has shown non-negative, read as [__p2a_wrap_uN]. *)
let wrap_of_name name =
  let rest =
    if String.starts_with ~prefix:wrap_nonneg_prefix name then
      "u" ^ suffix ~prefix:wrap_nonneg_prefix name
    else suffix ~prefix:wrap_prefix name
  in
  let n = String.length rest in
  if n < 2 then None
  else
    let digits = String.sub rest 1 (n - 1) in
    match (rest.[0], int_of_string_opt digits) with
    | ('u' | 's'), Some w
      when w > 0 && String.for_all (fun c -> c >= '0' && c <= '9') digits ->
        Some (Wrap (rest.[0] = 's', w))
    | _ -> None

(* [__p2a_lowhalf_u] followed by a positive width in decimal. *)
let low_half_of_name name =
  let digits = suffix ~prefix:low_half_prefix name in
  match int_of_string_opt digits with
  | Some w
    when w > 1 && digits <> ""
         && String.for_all (fun c -> c >= '0' && c <= '9') digits ->
      Some (Low_half w)
  | _ -> None

(* The new Ptr2Arr's name for the input's own error event, which it renames
   where reach_error() is its violation marker: __p2a_input_reach_error or
   __p2a_input___VERIFIER_error, possibly followed by _N to avoid a name the
   input uses.  Declared only, a call of it ends the execution: it is the
   input's error event, which the property at hand does not report. *)
let is_input_error_event name =
  List.exists
    (fun base ->
      name = base
      || String.starts_with ~prefix:(base ^ "_") name
         &&
         let rest = suffix ~prefix:(base ^ "_") name in
         rest <> "" && String.for_all (fun c -> c >= '0' && c <= '9') rest)
    [ "__p2a_input_reach_error"; "__p2a_input___VERIFIER_error" ]

(* Whether the C type a [__VERIFIER_nondet_T] is named after is signed; [None]
   when [T] names no integer type ([String], [float], a pointer type). *)
let nondet_signedness name =
  match suffix ~prefix:nondet_prefix name with
  | "char" | "schar" | "short" | "int" | "long" | "longlong" | "s8" | "s16"
  | "s32" | "s64" | "int128" ->
      Some true
  | "uchar" | "ushort" | "uint" | "unsigned" | "ulong" | "ulonglong" | "u8"
  | "u16" | "u32" | "u64" | "size_t" | "bool" | "_Bool" | "uint128" ->
      Some false
  | _ -> None

(* The width of the C type a [__VERIFIER_nondet_T] is named after, [long],
   [ulong] and [size_t] being as wide as a pointer; [None] when [T] names no
   integer type. *)
let nondet_bits ~pointer_bits name =
  match suffix ~prefix:nondet_prefix name with
  | "bool" | "_Bool" -> Some 1
  | "char" | "schar" | "uchar" | "s8" | "u8" -> Some 8
  | "short" | "ushort" | "s16" | "u16" -> Some 16
  | "int" | "uint" | "unsigned" | "s32" | "u32" -> Some 32
  | "longlong" | "ulonglong" | "s64" | "u64" -> Some 64
  | "long" | "ulong" | "size_t" -> Some pointer_bits
  | "int128" | "uint128" -> Some 128
  | _ -> None

(* The global a modelled function names by its own name, if any. *)
let named_global name =
  if String.starts_with ~prefix:region_arbitrary_prefix name then
    Some (suffix ~prefix:region_arbitrary_prefix name)
  else if String.starts_with ~prefix:region_range_prefix name then
    Some (suffix ~prefix:region_range_prefix name)
  else None

let is_thread_kind = function
  | Thread_create | Thread_join | Thread_exit | Thread_detach | Mutex_lock
  | Mutex_unlock | Mutex_trylock | Mutex_init | Mutex_destroy | Barrier_init | Barrier_arrive
  | Barrier_await | Barrier_destroy | Rwlock_init | Rwlock_rdlock
  | Rwlock_wrlock | Rwlock_unlock | Rwlock_destroy | Atomic_begin | Atomic_end
    ->
      true
  | _ -> false

(* The functions of C's math library read, by the [double] name; the
   [float] one has the suffix [f] (also after [erf]: [erff]).  The [long
   double] ones ([sqrtl]) are not, since a [long double] value is not
   held. *)
let libm_functions =
  let approx ?lo ?hi ?(finite_only = false) ?(arity = 1) () =
    Libm_approximate { arity; lo; hi; finite_only }
  in
  [
    ("sqrt", Libm_exact "llvm.sqrt.");
    ("fabs", Libm_exact "llvm.fabs.");
    ("floor", Libm_exact "llvm.floor.");
    ("ceil", Libm_exact "llvm.ceil.");
    ("trunc", Libm_exact "llvm.trunc.");
    ("round", Libm_exact "llvm.round.");
    ("rint", Libm_exact "llvm.rint.");
    ("nearbyint", Libm_exact "llvm.nearbyint.");
    ("fmin", Libm_exact "llvm.minnum.");
    ("fmax", Libm_exact "llvm.maxnum.");
    ("fmod", Libm_fmod);
    ("remainder", Libm_remainder);
    ("fdim", Libm_fdim);
    ("tanh", approx ~lo:(-1) ~hi:1 ());
    ("erf", approx ~lo:(-1) ~hi:1 ());
    ("erfc", approx ~lo:0 ~hi:2 ());
    ("sin", approx ~lo:(-1) ~hi:1 ~finite_only:true ());
    ("cos", approx ~lo:(-1) ~hi:1 ~finite_only:true ());
    ("exp", approx ~lo:0 ());
    ("exp2", approx ~lo:0 ());
    ("expm1", approx ~lo:(-1) ());
    ("cosh", approx ~lo:1 ());
    ("atan", approx ~lo:(-2) ~hi:2 ());
    ("tan", approx ());
    ("sinh", approx ());
    ("asin", approx ());
    ("acos", approx ());
    ("log", approx ());
    ("log2", approx ());
    ("log10", approx ());
    ("log1p", approx ());
    ("cbrt", approx ());
    ("atan2", approx ~arity:2 ());
    ("pow", approx ~arity:2 ());
    ("hypot", approx ~arity:2 ());
    ("__isnan", Libm_classify Is_nan);
    ("__isinf", Libm_classify Is_inf);
    ("__finite", Libm_classify Is_finite);
    ("__fpclassify", Libm_classify Fp_classify);
    ("__signbit", Libm_classify Sign_bit);
  ]

let libm_of_name name =
  List.find_map
    (fun (base, reading) ->
      if String.equal name base || String.equal name (base ^ "f") then Some reading
      else None)
    libm_functions

(* [defined]: the module has a body for the name; a pthread function with a
   body is the task's own model and is not modelled here. *)
let modelled_of_name ~defined name =
  if String.starts_with ~prefix:nondet_prefix name then Some Nondet
  else if String.starts_with ~prefix:uninit_marker_prefix name then
    Some Uninit_marker
  else if String.starts_with ~prefix:region_arbitrary_prefix name then
    Some (Region_arbitrary (suffix ~prefix:region_arbitrary_prefix name))
  else if String.starts_with ~prefix:region_range_prefix name then
    Some (Region_range (suffix ~prefix:region_range_prefix name))
  else if
    String.starts_with ~prefix:wrap_prefix name
    || String.starts_with ~prefix:wrap_nonneg_prefix name
  then wrap_of_name name
  else if String.starts_with ~prefix:low_half_prefix name then
    low_half_of_name name
  else
    match name with
    | "reach_error" | "__VERIFIER_error" -> Some (Reach_error None)
    | _
      when String.starts_with ~prefix:error_event_prefix name
           && String.length name > String.length error_event_prefix ->
        Some (Reach_error (Some (suffix ~prefix:error_event_prefix name)))
    | "abort" | "exit" | "_Exit" | "__assert_fail" -> Some Program_end
    (* Linux's size errors (arch/x86/include/asm/cmpxchg.h, percpu.h,
       uaccess.h): declared and never defined, so that a call the compiler
       does not fold away fails to link; the kernel's macros call them in the
       branch of a switch on sizeof that no operand reaches.  No execution
       of a program that links reaches one, so a call ends the execution *)
    | "__xchg_wrong_size" | "__cmpxchg_wrong_size" | "__xadd_wrong_size" | "__add_wrong_size"
    | "__bad_percpu_size" | "__get_user_bad" | "__put_user_bad"
      when not defined ->
        Some Program_end
    | _ when is_input_error_event name -> Some Program_end
    | "free" -> Some Free
    | "__VERIFIER_assume" -> Some Assume
    | "__ptr2arr_assume" -> Some Cut
    | "printf" | "puts" | "putchar" -> Some Output
    (* [sleep] and [usleep]: time is not observed, and every interleaving is
       kept anyway, so waiting changes nothing; their result is refused when
       used (see [check_modelled]) *)
    | "sleep" | "usleep" -> Some Output
    | "rand" -> Some Rand
    | "time" -> Some Time
    | "srand" | "printLongLongLine" -> Some No_effect
    | "__coar_rounding" -> Some Rounding_mode
    | "socket" | "accept" -> Some Descriptor
    | "listen" | "close" | "fflush" -> Some Status
    | "htons" | "ntohs" -> Some (Byte_swap 16)
    | "htonl" | "ntohl" -> Some (Byte_swap 32)
    | "inet_addr" -> Some Inet_addr
    | "imaxabs" -> Some Imaxabs
    | "__p2a_inexact_float" | "__p2a_inexact_double" | "__p2a_inexact_long_double" -> Some Inexact_float
    | "__p2a_nondet_long_double" -> Some Nondet
    | "__p2a_f2b_32" -> Some (Float_bits (true, 32))
    | "__p2a_f2b_64" -> Some (Float_bits (true, 64))
    | "__p2a_b2f_32" -> Some (Float_bits (false, 32))
    | "__p2a_b2f_64" -> Some (Float_bits (false, 64))
    | "__VERIFIER_atomic_begin" -> Some Atomic_begin
    | "__VERIFIER_atomic_end" -> Some Atomic_end
    | "pthread_create" when not defined -> Some Thread_create
    | "pthread_join" when not defined -> Some Thread_join
    | "pthread_exit" when not defined -> Some Thread_exit
    | "pthread_detach" when not defined -> Some Thread_detach
    | "pthread_mutex_lock" when not defined -> Some Mutex_lock
    | "pthread_mutex_unlock" when not defined -> Some Mutex_unlock
    | "pthread_mutex_trylock" when not defined -> Some Mutex_trylock
    | "pthread_mutex_init" when not defined -> Some Mutex_init
    | "pthread_mutex_destroy" when not defined -> Some Mutex_destroy
    | "pthread_barrier_init" when not defined -> Some Barrier_init
    | "pthread_barrier_destroy" when not defined -> Some Barrier_destroy
    | "pthread_rwlock_init" when not defined -> Some Rwlock_init
    | "pthread_rwlock_rdlock" when not defined -> Some Rwlock_rdlock
    | "pthread_rwlock_wrlock" when not defined -> Some Rwlock_wrlock
    | "pthread_rwlock_unlock" when not defined -> Some Rwlock_unlock
    | "pthread_rwlock_destroy" when not defined -> Some Rwlock_destroy
    | "__coar_spurious_wakeup" -> Some Spurious_wakeup
    | "__coar_barrier_arrive" -> Some Barrier_arrive
    | "__coar_barrier_await" -> Some Barrier_await
    | _ when not defined -> Option.map (fun l -> Libm l) (libm_of_name name)
    | _ -> None

(* Where an instruction is, for a message: its function and, when it has a
   debug location, its C line. *)
let location instr =
  let fn = Llvm.value_name (Llvm.block_parent (Llvm.instr_parent instr)) in
  match Ir.debug_line instr with
  | 0 -> fn
  | line -> Printf.sprintf "%s, line %d" fn line

let unknown instr fmt =
  Printf.ksprintf
    (fun reason ->
      Outcome.stop (Unknown (Printf.sprintf "%s: %s" (location instr) reason)))
    fmt

(* A call may be written with a type that differs from its callee's only in
   the varargs flag: clang 19 on x86-64 calls a function defined without a
   prototype, such as `void reach_error() {...}`, through a varargs type.
   Such a call passes the same arguments as a direct call would (C17
   6.5.2.2p6, and the x86-64 calling convention passes them alike). *)
let compatible_call_type call fn =
  let call_ty = Ir.called_function_type call in
  let fn_ty = Ir.global_value_type fn in
  call_ty = fn_ty
  || Llvm.return_type call_ty = Llvm.return_type fn_ty
     && Ir.param_types call_ty = Ir.param_types fn_ty
  ||
  (* [putchar] declared without a prototype ([int putchar()], as a call
     before its declaration makes it, which clang writes [i32 (...)]) and
     called with one int: the argument's default promotion is the int of
     its prototype, so the call is the one C's [int putchar(int)] makes *)
  Llvm.value_name fn = "putchar"
  && Llvm.is_var_arg fn_ty
  && Ir.param_types fn_ty = [||]
  &&
  let i32 ty =
    Llvm.classify_type ty = Llvm.TypeKind.Integer
    && Llvm.integer_bitwidth ty = 32
  in
  i32 (Llvm.return_type call_ty)
  && i32 (Llvm.return_type fn_ty)
  && match Ir.param_types call_ty with [| p |] -> i32 p | _ -> false

(* The null pointer as a modelled external receives it: the constant null
   pointer, or the index 0 a Ptr2Arr makes of it. *)
let is_null_argument arg =
  Llvm.is_null arg
  ||
  match Llvm.classify_value arg with
  | ConstantInt -> Llvm.int64_of_const arg = Some 0L
  | _ -> false

(* The global variable a pointer operand points to the start of: the global
   itself, or a getelementptr of it whose indices are all 0. *)
let rec pointed_global v =
  match Llvm.classify_value v with
  | GlobalVariable -> Some v
  | ConstantExpr when Llvm.constexpr_opcode v = GetElementPtr ->
      let zero i =
        let o = Llvm.operand v i in
        Llvm.classify_value o = ConstantInt && Llvm.int64_of_const o = Some 0L
      in
      let rec all_zero i =
        i >= Llvm.num_operands v || (zero i && all_zero (i + 1))
      in
      if all_zero 1 then pointed_global (Llvm.operand v 0) else None
  | _ -> None

(* The value of [inet_addr] on a decimal dotted quad "a.b.c.d", each part
   in [0, 255] written with decimal digits only, as a little-endian word:
   a + b 2^8 + c 2^16 + d 2^24.  [inet_addr] also reads hexadecimal, octal
   and shortened forms ("a.b"); those give None, as does anything else. *)
let dotted_quad text =
  let part p =
    let n = String.length p in
    if
      n = 0 || n > 3
      || (not (String.for_all (fun c -> c >= '0' && c <= '9') p))
      || (n > 1 && p.[0] = '0')
    then None
    else
      let x = int_of_string p in
      if x <= 255 then Some x else None
  in
  match String.split_on_char '.' text with
  | [ a; b; c; d ] -> (
      match (part a, part b, part c, part d) with
      | Some a, Some b, Some c, Some d ->
          Some (Int64.of_int (a + (b lsl 8) + (c lsl 16) + (d lsl 24)))
      | _ -> None)
  | _ -> None

(* The string a constant global of characters holds, without its
   terminating NUL: None for anything else (a writable global, whose
   contents a program may change, included). *)
let constant_string g =
  if Llvm.is_declaration g || not (Llvm.is_global_constant g) then None
  else
    match Llvm.global_initializer g with
    | Some init when Llvm.classify_value init = ConstantDataArray -> (
        match Llvm.string_of_const init with
        | Some s -> (
            match String.index_opt s '\000' with
            | Some k -> Some (String.sub s 0 k)
            | None -> None)
        | None -> None)
    | _ -> None

let inet_addr_value call =
  match pointed_global (Llvm.operand call 0) with
  | Some g -> Option.bind (constant_string g) dotted_quad
  | None -> None

let check_modelled ~floats call fn modelled =
  let name = Llvm.value_name fn in
  let fn_ty = Ir.global_value_type fn in
  let returns_int = Ir.is_integer (Llvm.return_type fn_ty) in
  let params = Ir.param_types fn_ty in
  let arity n =
    if Array.length params <> n then
      unknown call "%s does not take %d arguments" name n
  in
  match modelled with
  | Nondet ->
      if
        not
          ((returns_int || Ir.is_held_float ~floats (Llvm.return_type fn_ty))
          && params = [||])
      then unknown call "%s does not return an integer from no arguments" name
  | Inexact_float ->
      if not (Ir.is_held_float ~floats (Llvm.return_type fn_ty) && params = [||]) then
        unknown call "%s does not return a float or a double from no arguments (or floats are refused)" name
  | Libm reading ->
      (* every argument of one held floating-point type, and a result of it
         or an int for a classification *)
      let ret = Llvm.return_type fn_ty in
      let arity =
        match reading with
        | Libm_exact ("llvm.minnum." | "llvm.maxnum.") | Libm_fmod | Libm_remainder | Libm_fdim -> 2
        | Libm_approximate { arity; _ } -> arity
        | Libm_exact _ | Libm_classify _ -> 1
      in
      let ok =
        Array.length params = arity
        && Array.for_all (fun ty -> ty = params.(0) && Ir.is_held_float ~floats ty) params
        &&
        match reading with
        | Libm_classify _ -> returns_int && Llvm.integer_bitwidth ret = 32
        | _ -> ret = params.(0)
      in
      if not ok then
        unknown call
          "call to the external function %s (not %d float or double \
           arguments and a result of their type, or floats are refused)"
          name arity
  | Float_bits (to_bits, n) ->
      let is_float ty = Ir.is_held_float ~floats ty && Ir.bit_width ~floats ty = n in
      let is_int ty = Ir.is_integer ty && Llvm.integer_bitwidth ty = n in
      let ret = Llvm.return_type fn_ty in
      let ok =
        Array.length params = 1
        && if to_bits then is_int ret && is_float params.(0) else is_float ret && is_int params.(0)
      in
      if not ok then unknown call "%s does not map between an i%d and a floating-point value of %d bits (or floats are refused)" name n n
  | Assume | Cut ->
      if not (Array.length params = 1 && Ir.is_integer params.(0)) then
        unknown call "%s does not take one integer" name
  | Wrap (_, n) | Low_half n ->
      (* the call converts its argument to the N-bit type, so the parameter
         and the result must be that type *)
      let is_n ty = Ir.is_integer ty && Llvm.integer_bitwidth ty = n in
      if
        not
          (is_n (Llvm.return_type fn_ty)
          && Array.length params = 1
          && is_n params.(0))
      then unknown call "%s does not map an i%d to an i%d" name n n
  | Output ->
      if not (Llvm.is_declaration fn) then
        unknown call "%s is defined in the module" name;
      (* [sleep] returns the seconds left after a signal, at most its
         argument: the arbitrary int [Output] reads would add executions *)
      if (name = "sleep" || name = "usleep") && Llvm.use_begin call <> None
      then unknown call "the result of %s is used" name;
      if not (returns_int && Llvm.integer_bitwidth (Llvm.return_type fn_ty) = 32)
      then unknown call "%s does not return int" name
  | Region_arbitrary global -> (
      if
        not (Llvm.classify_type (Llvm.return_type fn_ty) = Void && params = [||])
      then unknown call "%s does not take and return nothing" name;
      match Llvm.lookup_global global (Llvm.global_parent fn) with
      | Some g when not (Llvm.is_declaration g) -> ()
      | _ ->
          unknown call "%s names no global variable defined in the module" name)
  | Region_range global -> (
      let is_int ty = Ir.is_integer ty && Llvm.integer_bitwidth ty = 32 in
      if
        not
          (Llvm.classify_type (Llvm.return_type fn_ty) = Void
          && Array.length params = 2
          && Array.for_all is_int params)
      then unknown call "%s does not take two ints and return nothing" name;
      match Llvm.lookup_global global (Llvm.global_parent fn) with
      | Some g
        when (not (Llvm.is_declaration g))
             && Llvm.classify_type (Ir.global_value_type g)
                = Llvm.TypeKind.Array ->
          ()
      | _ -> unknown call "%s names no global array defined in the module" name)
  | Rand ->
      if not (returns_int && params = [||]) then
        unknown call "%s does not return an integer from no arguments" name
  | Time ->
      if not (returns_int && Array.length params = 1) then
        unknown call "%s does not return an integer from one argument" name;
      if not (is_null_argument (Llvm.operand call 0)) then
        unknown call "%s with an argument other than NULL" name
  | Rounding_mode ->
      if
        not
          (Llvm.classify_type (Llvm.return_type fn_ty) = Void
          && Array.length params = 1
          && Ir.is_integer params.(0))
      then unknown call "%s does not take an integer and return nothing" name
  | No_effect ->
      if
        not
          (Llvm.classify_type (Llvm.return_type fn_ty) = Void
          && Array.for_all Ir.is_integer params)
      then unknown call "%s does not take integers and return nothing" name
  | Descriptor | Status | Byte_swap _ | Inet_addr | Imaxabs ->
      (* glibc's declarations on x86-64 and i386 *)
      let is_bits n ty = Ir.is_integer ty && Llvm.integer_bitwidth ty = n in
      let ints n k =
        Array.length params = k && Array.for_all (is_bits n) params
      in
      let result n = is_bits n (Llvm.return_type fn_ty) in
      let fits, shape =
        match (name, modelled) with
        | "socket", _ -> (result 32 && ints 32 3, "int (int, int, int)")
        | "listen", _ -> (result 32 && ints 32 2, "int (int, int)")
        | "close", _ -> (result 32 && ints 32 1, "int (int)")
        | "fflush", _ ->
            (* only fflush(NULL), checked below: it flushes every stream,
               which changes nothing the program reads, and returns 0 or
               EOF (-1) *)
            ( result 32
              && Array.length params = 1
              && (Ir.is_pointer params.(0) || Ir.is_integer params.(0)),
              "int (FILE *)" )
        | "accept", _ ->
            (* the two address arguments are pointers, or the indices a
               Ptr2Arr makes of pointers *)
            ( result 32
              && Array.length params = 3
              && is_bits 32 params.(0)
              && Array.for_all
                   (fun ty -> Ir.is_pointer ty || Ir.is_integer ty)
                   [| params.(1); params.(2) |],
              "int (int, struct sockaddr *, socklen_t *)" )
        | _, Byte_swap n ->
            (result n && ints n 1, Printf.sprintf "uint%d_t (uint%d_t)" n n)
        | _, Inet_addr ->
            ( result 32 && Array.length params = 1 && Ir.is_pointer params.(0),
              "in_addr_t (const char *)" )
        | _, Imaxabs -> (result 64 && ints 64 1, "intmax_t (intmax_t)")
        | _ -> (false, "")
      in
      if not fits then unknown call "%s is not declared as %s" name shape;
      if name = "fflush" && not (is_null_argument (Llvm.operand call 0)) then
        unknown call "fflush of a stream other than NULL";
      if
        name = "accept"
        && not
             (is_null_argument (Llvm.operand call 1)
             && is_null_argument (Llvm.operand call 2))
      then unknown call "%s with an address argument other than NULL" name;
      if modelled = Inet_addr && inet_addr_value call = None then
        unknown call "%s of anything but a constant decimal dotted quad" name
  | Free ->
      (* one pointer, as <stdlib.h> declares it, or one integer: the old
         Ptr2Arr's SemanticAugmentor declares free(long long), since the
         pointer it frees has become an index *)
      if
        not
          (Llvm.classify_type (Llvm.return_type fn_ty) = Void
          && Array.length params = 1
          && (Ir.is_pointer params.(0) || Ir.is_integer params.(0)))
      then
        unknown call
          "%s does not take one pointer or integer and return nothing" name
  | Thread_create -> arity 4
  | Barrier_init -> arity 3
  | Thread_join | Mutex_init | Barrier_await | Rwlock_init -> arity 2
  | Thread_exit | Thread_detach | Mutex_lock | Mutex_unlock | Mutex_trylock
  | Mutex_destroy | Barrier_arrive | Barrier_destroy | Rwlock_rdlock | Rwlock_wrlock
  | Rwlock_unlock | Rwlock_destroy ->
      arity 1
  | Atomic_begin | Atomic_end | Spurious_wakeup -> arity 0
  | Reach_error _ | Program_end | Uninit_marker | External -> ()

(* Whether a call of a declared-only function is read as [External], and the
   names so read in first-seen order.  Classification is asked from passes
   that do not carry the frontend configuration, so keep the complete state
   with the domain running that frontend operation.  [declared_results] is
   the C integer type of declared-only functions' results, (kind, bits) with
   kind 0 signed, 1 unsigned, 2 _Bool, as the debug information of a
   companion compile of the same C program gives it (the IR's integers carry
   no signedness, and the compile the frontend reads, at -O0, describes no
   declaration); empty when there is none. *)
type external_state = {
  no_effect : bool;
  mutable assumed_rev : string list;
  declared_results : (string * (int * int)) list;
}

let external_state_key =
  Domain.DLS.new_key
    ~split_from_parent:(fun state -> { state with assumed_rev = state.assumed_rev })
    (fun () -> { no_effect = false; assumed_rev = []; declared_results = [] })

let reset_externals ?(declared_results = []) ~no_effect () =
  Domain.DLS.set external_state_key { no_effect; assumed_rev = []; declared_results }

(* The C integer type of a declared-only function's result, (signed, bits),
   when a companion compile described it as a signed or unsigned integer;
   [None] for any other function or type. *)
let declared_result name =
  match List.assoc_opt name (Domain.DLS.get external_state_key).declared_results with
  | Some (0, bits) -> Some (true, bits)
  | Some (1, bits) -> Some (false, bits)
  | _ -> None

let assumed_externals () =
  List.rev (Domain.DLS.get external_state_key).assumed_rev

let classify_callee ~floats call =
  let target = Ir.callee call in
  match Llvm.classify_value target with
  | Function -> (
      let name = Llvm.value_name target in
      let checked_type callee =
        if not (compatible_call_type call target) then
          unknown call "call to %s with a type other than its own" name;
        callee
      in
      if Llvm.is_intrinsic target then checked_type (Intrinsic target)
      else
        match
          modelled_of_name ~defined:(not (Llvm.is_declaration target)) name
        with
        | Some
            ( Nondet | Assume | Free | Rand | Time | No_effect | Rounding_mode
            | Descriptor | Status | Byte_swap _ | Inet_addr | Imaxabs )
          when not (Llvm.is_declaration target) ->
            (* the program's own definition is its meaning *)
            checked_type (Defined target)
        | Some Program_end
          when is_input_error_event name && not (Llvm.is_declaration target) ->
            (* the input's own definition of its error event *)
            checked_type (Defined target)
        | Some modelled ->
            check_modelled ~floats call target modelled;
            checked_type (Modelled (modelled, target))
        | None when Llvm.is_declaration target -> (
            (* Reported before the type: a call to an undeclared function
               gets a guessed type, which is rarely the right one. *)
            match name with
            | "malloc" | "calloc" | "realloc" ->
                unknown call
                  "call to %s (Ptr2Arr is expected to have turned the heap \
                   into arrays)"
                  name
            | _
              when String.starts_with ~prefix:"pthread_" name
                   || String.starts_with ~prefix:"sem_" name
                   || String.starts_with ~prefix:"__atomic_" name
                   || String.starts_with ~prefix:"__sync_" name ->
                unknown call
                  "call to %s (the concurrency support covers thread creation \
                   and join, mutexes, barriers, read-write locks, condition \
                   variables and atomic regions)"
                  name
            | _ when (Domain.DLS.get external_state_key).no_effect ->
                let fn_ty = Ir.global_value_type target in
                let ret = Llvm.return_type fn_ty in
                if not (Llvm.classify_type ret = Void || Ir.is_integer ret) then
                  unknown call
                    "call to the external function %s, which returns neither \
                     an integer nor nothing"
                    name;
                let state = Domain.DLS.get external_state_key in
                if not (List.mem name state.assumed_rev) then
                  state.assumed_rev <- name :: state.assumed_rev;
                checked_type (Modelled (External, target))
            | _ -> unknown call "call to the external function %s" name)
        | None ->
            if
              String.starts_with ~prefix:"__VERIFIER_" name
              && name <> "__VERIFIER_assert"
              && not (String.starts_with ~prefix:atomic_function_prefix name)
            then unknown call "%s is defined in the module" name;
            checked_type (Defined target))
  | GlobalAlias -> unknown call "call through an alias"
  | GlobalIFunc -> unknown call "call through an ifunc"
  | InlineAsm -> unknown call "inline assembly"
  | _ -> unknown call "indirect call (through a function pointer)"

(* The start function of a [pthread_create] call: its third argument, which
   must be a function (a pointer chosen at run time has no static thread). *)
let thread_start call =
  let f = Llvm.operand call 2 in
  match Llvm.classify_value f with
  | Function when not (Llvm.is_declaration f) -> f
  | Function ->
      unknown call
        "pthread_create with a start function the module does not define"
  | _ ->
      unknown call
        "pthread_create with a start function that is not a function constant"

let main_function llmodule =
  match Llvm.lookup_function "main" llmodule with
  | None -> Outcome.stop (Input_error "the module has no main function")
  | Some main when Llvm.is_declaration main ->
      Outcome.stop (Input_error "main is declared but not defined")
  | Some main ->
      let ty = Ir.global_value_type main in
      let return = Llvm.return_type ty in
      (* `void main(void)`, which some tasks declare: its return ends the
         program as `int main` does, and the exit status is read by no
         property *)
      if
        not
          ((Ir.is_integer return && Llvm.integer_bitwidth return = 32)
          || Llvm.classify_type return = Void)
      then Outcome.stop (Unknown "main: it returns neither int nor void");
      (* `int main(int argc, char *argv[])`: argc may be read, and is then an
         arbitrary nonnegative value; reading argv needs a C-level contract
         for its strings, so it is refused.  After
         mem2reg the slots clang copies them into are gone, so an unused
         parameter has no use left. *)
      Array.iteri
        (fun i param ->
          if
            Llvm.use_begin param <> None
            && not (i = 0 && Ir.is_integer (Llvm.type_of param))
          then
            Outcome.stop
              (Unknown
                 (if i = 1 then "main: argv is used"
                  else Printf.sprintf "main: its parameter %d is used" (i + 1))))
        (Ir.params main);
      main

let fold_calls f acc fn =
  Llvm.fold_left_blocks
    (fun acc block ->
      Llvm.fold_left_instrs
        (fun acc instr ->
          match Llvm.instr_opcode instr with Call -> f acc instr | _ -> acc)
        acc block)
    acc fn

(* The defined functions reachable from [main], [main] first, each once:
   through direct calls and through the start functions of
   [pthread_create]. *)
let reachable_from ~floats main =
  let seen = Hashtbl.create 16 in
  let rec visit order fn =
    if Hashtbl.mem seen fn then order
    else (
      Hashtbl.add seen fn ();
      fold_calls
        (fun order call ->
          match classify_callee ~floats call with
          | Defined callee -> visit order callee
          | Modelled (Thread_create, _) -> visit order (thread_start call)
          | Modelled _ | Intrinsic _ -> order)
        (fn :: order) fn)
  in
  List.rev (visit [] main)

let reachable ~floats llmodule = reachable_from ~floats (main_function llmodule)

(* The start functions of the [pthread_create] calls in [fns], each once. *)
let thread_starts_in ~floats fns =
  let starts = (* global-ok: local to one call *) ref [] in
  List.iter
    (fun fn ->
      ignore
        (fold_calls
           (fun () call ->
             match classify_callee ~floats call with
             | Modelled (Thread_create, _) ->
                 let f = thread_start call in
                 if not (List.memq f !starts) then starts := f :: !starts
             | _ -> ())
           () fn))
    fns;
  List.rev !starts

(* The start functions of the [pthread_create] calls in the reachable code,
   each once. *)
let thread_starts ~floats llmodule =
  thread_starts_in ~floats (reachable ~floats llmodule)

(* Whether the program creates threads: the translation is then the product
   of the threads' control (the concurrent mode).  Asked before the passes,
   which it chooses, so it does not run [main_function]'s checks: those
   assume the passes have run (an unused [argv] keeps a use until mem2reg
   removes the slot clang copies it into), and a missing [main] is reported
   after them. *)
let uses_threads ~floats llmodule =
  match Llvm.lookup_function "main" llmodule with
  | Some main when not (Llvm.is_declaration main) ->
      thread_starts_in ~floats (reachable_from ~floats main) <> []
  | _ -> false
