(* Access to LLVM IR beyond what the OCaml bindings provide, and the type
   predicates the rest of the frontend shares. *)

include LLVMBind.Externals

(* the attribute index the LLVM C API reads, as the bindings compute it *)
let attr_index : Llvm.AttrIndex.t -> int = function
  | Function -> -1
  | Return -> 0
  | Param n -> n + 1

let function_attrs fn index = function_attrs_at fn (attr_index index)
let call_site_attrs call index = call_site_attrs_at call (attr_index index)

type tail_call_kind = No_marker | Tail | Must_tail | No_tail

let tail_call_kind call =
  match tail_call_kind_code call with
  | 0 -> No_marker
  | 1 -> Tail
  | 2 -> Must_tail
  | _ -> No_tail

(* The enum and type attribute names of LLVM 19.1.7 (llvm/IR/Attributes.td),
   used to name an attribute in a message; the C API maps a name to its kind
   but not back. *)
let attribute_names =
  [
    "allocalign";
    "allocptr";
    "alwaysinline";
    "builtin";
    "cold";
    "convergent";
    "coro_only_destroy_when_complete";
    "dead_on_unwind";
    "disable_sanitizer_instrumentation";
    "fn_ret_thunk_extern";
    "hot";
    "hybrid_patchable";
    "immarg";
    "inreg";
    "inlinehint";
    "jumptable";
    "minsize";
    "mustprogress";
    "naked";
    "nest";
    "noalias";
    "nobuiltin";
    "nocallback";
    "nocapture";
    "nocf_check";
    "noduplicate";
    "nofree";
    "noimplicitfloat";
    "noinline";
    "nomerge";
    "noprofile";
    "norecurse";
    "noredzone";
    "noreturn";
    "nosanitize_bounds";
    "nosanitize_coverage";
    "nosync";
    "noundef";
    "nounwind";
    "nonlazybind";
    "nonnull";
    "null_pointer_is_valid";
    "optforfuzzing";
    "optdebug";
    "optnone";
    "optsize";
    "presplitcoroutine";
    "readnone";
    "readonly";
    "returned";
    "returns_twice";
    "signext";
    "safestack";
    "sanitize_address";
    "sanitize_hwaddress";
    "sanitize_memtag";
    "sanitize_memory";
    "sanitize_numerical_stability";
    "sanitize_thread";
    "shadowcallstack";
    "skipprofile";
    "speculatable";
    "speculative_load_hardening";
    "ssp";
    "sspreq";
    "sspstrong";
    "strictfp";
    "swiftasync";
    "swifterror";
    "swiftself";
    "willreturn";
    "writable";
    "writeonly";
    "zeroext";
    "align";
    "alignstack";
    "allockind";
    "allocsize";
    "dereferenceable";
    "dereferenceable_or_null";
    "memory";
    "nofpclass";
    "uwtable";
    "vscale_range";
    "range";
    "byref";
    "byval";
    "elementtype";
    "inalloca";
    "preallocated";
    "sret";
  ]

let attribute_name =
  let table = Hashtbl.create 128 in
  List.iter
    (fun name ->
      let kind = attr_kind_for_name name in
      if kind <> 0 then Hashtbl.replace table kind name)
    attribute_names;
  fun kind ->
    match Hashtbl.find_opt table kind with
    | Some name -> name
    | None -> Printf.sprintf "attribute kind %d" kind

(* The kinds of the named attributes, to test an attribute against. *)
let attribute_kinds names = List.map attr_kind_for_name names

(* Whether a function is declared [noreturn]: a return from it is UB. *)
let is_noreturn fn =
  let kind = attr_kind_for_name "noreturn" in
  Array.exists
    (fun attr -> attr_kind_code attr = kind)
    (function_attrs fn Llvm.AttrIndex.Function)

let is_integer ty =
  match Llvm.classify_type ty with Integer -> true | _ -> false

(* How one translation reads [float] and [double] values: [held] when they
   are translated (the configuration's [Havoc] or [Exact] float reading)
   rather than refused, and [exact] when they are read exactly ([Exact];
   [exact] implies [held]).  It is fixed by the configuration of the input
   being translated and passed to the allow-list, the layout and the
   translation, so that two translations in one process under different
   readings do not see each other's. *)
type floats = { held : bool; exact : bool }

let is_float ty =
  match Llvm.classify_type ty with
  | Float | Double | X86fp80 -> true
  | _ -> false

(* A floating-point type the translation holds as a value: [float] and
   [double] under both readings, x86's extended [x86_fp80] (C's long double
   on x86) under the exact one only. *)
let is_held_float ~floats ty =
  match Llvm.classify_type ty with
  | Float | Double -> floats.held
  | X86fp80 -> floats.exact
  | _ -> false

(* A value the translation holds as one term: an integer, or a held
   floating-point value. *)
let is_scalar ~floats ty = is_integer ty || is_held_float ~floats ty

(* The width in bits of a scalar type: a held [float] or [double] has the
   width of its IEEE 754 binary32 or binary64 pattern, which is also the
   size it takes in memory.  Under the havoc reading its term is of the
   integer sort of that width; no operation reads that term, so it names the
   value (a copy is the same term) without being its IEEE bit pattern,
   except where it was written as bits.  Under the exact reading its term is
   of the floating-point sort of its format. *)
let bit_width ~floats ty =
  match Llvm.classify_type ty with
  | Integer -> Llvm.integer_bitwidth ty
  | Float when floats.held -> 32
  | Double when floats.held -> 64
  | X86fp80 when floats.exact -> 80
  | _ -> invalid_arg ("Ir.bit_width: " ^ Llvm.string_of_lltype ty)

(* The floating-point intrinsics a held float reading accepts, by prefix:
   each only reads its arguments.  The havoc reading gives each an
   arbitrary result of its type ([llvm.is.fpclass] an arbitrary Boolean);
   the exact reading translates each as IEEE 754 defines it. *)
let held_float_intrinsic ~floats name =
  floats.held
  && List.exists
       (fun prefix -> String.starts_with ~prefix name)
       [
         "llvm.fabs.f";
         "llvm.copysign.f";
         "llvm.sqrt.f";
         "llvm.fma.f";
         "llvm.fmuladd.f";
         "llvm.floor.f";
         "llvm.ceil.f";
         "llvm.trunc.f";
         "llvm.round.f";
         "llvm.roundeven.f";
         "llvm.rint.f";
         "llvm.nearbyint.f";
         "llvm.minnum.f";
         "llvm.maxnum.f";
         "llvm.minimum.f";
         "llvm.maximum.f";
         "llvm.is.fpclass.f";
       ]

let is_pointer ty =
  match Llvm.classify_type ty with Pointer -> true | _ -> false

let is_union ty =
  match Llvm.struct_name ty with
  | Some name -> String.starts_with ~prefix:"union." name
  | None -> false

(* The pthread unions the synchronisation rules read: glibc's
   [pthread_mutex_t] is a union whose first member's first field, the [i32]
   at offset 0, is the lock word; of [pthread_barrier_t] the rules read three
   [i32] words (the count, the arrivals of the current round and the round's
   number) and of [pthread_rwlock_t] two (the writer and the number of
   readers).  The translation reads such an object as those words only (the
   rest of the union has no leaf), so unlike other unions it is a memory
   type.  [sync_words] is their number, 0 for any other type. *)
let sync_words ty =
  if Llvm.classify_type ty <> Llvm.TypeKind.Struct then 0
  else
    match Llvm.struct_name ty with
    | Some name when String.starts_with ~prefix:"union.pthread_mutex_t" name ->
        1
    | Some name when String.starts_with ~prefix:"union.pthread_barrier_t" name
      ->
        3
    | Some name when String.starts_with ~prefix:"union.pthread_rwlock_t" name ->
        2
    | _ -> 0

let is_sync_union ty = sync_words ty > 0

(* A type an object in memory may have: an integer (or a held [float] or
   [double]), or an array or a struct (not a union) built from such types.  Each leaf field of a struct is read
   as a variable of its own, so a struct whose type is opaque, or one that is
   a union, is not one. *)
let rec is_memory_type ~floats ty =
  match Llvm.classify_type ty with
  | Integer -> true
  | Float | Double -> floats.held
  | X86fp80 -> floats.exact
  | Array -> is_memory_type ~floats (Llvm.element_type ty)
  | Struct ->
      is_sync_union ty
      || (not (is_union ty))
         && (not (Llvm.is_opaque ty))
         && Array.for_all (is_memory_type ~floats) (struct_element_types ty)
  | _ -> false

let callee call = Llvm.operand call (Llvm.num_operands call - 1)

(* The slot an [llvm.dbg.declare] describes: its first operand is the
   metadata wrapping the slot, which the C API reads as a one-operand node. *)
let declared_slot declare =
  match get_mdnode_operands (Llvm.operand declare 0) with
  | [| slot |] -> Some slot
  | _ -> None

(* The name of an instruction's opcode as the IR writes it, for messages. *)
let opcode_name (op : Llvm.Opcode.t) =
  match op with
  | Ret -> "ret"
  | Br -> "br"
  | Switch -> "switch"
  | IndirectBr -> "indirectbr"
  | Invoke -> "invoke"
  | Unreachable -> "unreachable"
  | Add -> "add"
  | FAdd -> "fadd"
  | Sub -> "sub"
  | FSub -> "fsub"
  | Mul -> "mul"
  | FMul -> "fmul"
  | UDiv -> "udiv"
  | SDiv -> "sdiv"
  | FDiv -> "fdiv"
  | URem -> "urem"
  | SRem -> "srem"
  | FRem -> "frem"
  | Shl -> "shl"
  | LShr -> "lshr"
  | AShr -> "ashr"
  | And -> "and"
  | Or -> "or"
  | Xor -> "xor"
  | Alloca -> "alloca"
  | Load -> "load"
  | Store -> "store"
  | GetElementPtr -> "getelementptr"
  | Trunc -> "trunc"
  | ZExt -> "zext"
  | SExt -> "sext"
  | FPToUI -> "fptoui"
  | FPToSI -> "fptosi"
  | UIToFP -> "uitofp"
  | SIToFP -> "sitofp"
  | FPTrunc -> "fptrunc"
  | FPExt -> "fpext"
  | PtrToInt -> "ptrtoint"
  | IntToPtr -> "inttoptr"
  | BitCast -> "bitcast"
  | ICmp -> "icmp"
  | FCmp -> "fcmp"
  | PHI -> "phi"
  | Call -> "call"
  | Select -> "select"
  | VAArg -> "va_arg"
  | ExtractElement -> "extractelement"
  | InsertElement -> "insertelement"
  | ShuffleVector -> "shufflevector"
  | ExtractValue -> "extractvalue"
  | InsertValue -> "insertvalue"
  | Fence -> "fence"
  | AtomicCmpXchg -> "cmpxchg"
  | AtomicRMW -> "atomicrmw"
  | Resume -> "resume"
  | LandingPad -> "landingpad"
  | AddrSpaceCast -> "addrspacecast"
  | CleanupRet -> "cleanupret"
  | CatchRet -> "catchret"
  | CatchPad -> "catchpad"
  | CleanupPad -> "cleanuppad"
  | CatchSwitch -> "catchswitch"
  | FNeg -> "fneg"
  | CallBr -> "callbr"
  | Freeze -> "freeze"
  | Invalid | Invalid2 | UserOp1 | UserOp2 -> "?"

(* The type a [byval] or [sret] attribute carries, among [attrs]. *)
let type_attr name attrs =
  let kind = attr_kind_for_name name in
  Array.fold_left
    (fun acc a ->
      match acc with
      | Some _ -> acc
      | None ->
          if attr_kind_code a = kind then Some (type_attr_value a) else None)
    None attrs

(* How a pointer parameter passes a struct: a copy
   the callee owns ([byval]), or the place the result goes ([sret]). *)
type struct_param = Byval of Llvm.lltype | Sret of Llvm.lltype

let struct_param fn i =
  let attrs = function_attrs fn (Llvm.AttrIndex.Param i) in
  match (type_attr "byval" attrs, type_attr "sret" attrs) with
  | Some ty, _ -> Some (Byval ty)
  | None, Some ty -> Some (Sret ty)
  | None, None -> None

(* The parameter an argument is, with its index, when it passes a struct. *)
let struct_param_of_arg arg =
  match Llvm.classify_value arg with
  | Argument ->
      let fn = Llvm.param_parent arg in
      let params = params fn in
      let rec find i =
        if i >= Array.length params then None
        else if params.(i) == arg then Some i
        else find (i + 1)
      in
      Option.bind (find 0) (fun i -> struct_param fn i)
  | _ -> None

(* What the debug information says of a C variable, for witnesses: its name,
   how its type reads as an integer after typedefs and qualifiers, and
   whether the location is the operand itself (an empty expression). *)
type int_kind = Signed | Unsigned | Bool | Not_integer

type dbg_variable = {
  dv_name : string;
  dv_kind : int_kind;
  dv_bits : int;
  dv_plain : bool;
}

let dbg_variable_of (name, kind, bits, plain) =
  let dv_kind =
    match kind with 0 -> Signed | 1 -> Unsigned | 2 -> Bool | _ -> Not_integer
  in
  { dv_name = name; dv_kind; dv_bits = bits; dv_plain = plain }

(* For a debug intrinsic describing a variable, the variable; [None] for any
   other call. *)
let dbg_variable call = Option.map dbg_variable_of (dbg_variable_raw call)

(* The C variable a global's debug information describes, when exactly one. *)
let global_dbg_variable global =
  Option.map dbg_variable_of (global_dbg_variable_raw global)

(* For a graph on the nodes [0 .. n-1] given by the successor lists [succs],
   its strongly connected components: [(comp, count)] with [comp.(v)] the
   component of [v], numbered [0 .. count-1] so that every edge goes to a
   component of the same or a lower number (a component comes after every
   component it reaches).  Tarjan's algorithm (Tarjan, "Depth-first search
   and linear graph algorithms", SIAM J. Comput. 1(2), 1972), written with
   an explicit stack so that a graph of tens of thousands of blocks needs no
   deep recursion; time and space are linear in nodes plus edges, where
   searching again from each node took their product. *)
let components (succs : int list array) : int array * int =
  let n = Array.length succs in
  let index = Array.make n (-1) and low = Array.make n 0 in
  let on_stack = Array.make n false and comp = Array.make n (-1) in
  let stack = ref [] and next = ref 0 and count = ref 0 in
  let start v =
    index.(v) <- !next;
    low.(v) <- !next;
    incr next;
    stack := v :: !stack;
    on_stack.(v) <- true
  in
  for root = 0 to n - 1 do
    if index.(root) < 0 then begin
      start root;
      (* the search path: each node with the successors it has yet to try *)
      let path = ref [ (root, ref succs.(root)) ] in
      while !path <> [] do
        match !path with
        | [] -> ()
        | (v, rest) :: up -> (
            match !rest with
            | w :: ws ->
                rest := ws;
                if index.(w) < 0 then begin
                  start w;
                  path := (w, ref succs.(w)) :: !path
                end
                else if on_stack.(w) then low.(v) <- min low.(v) index.(w)
            | [] ->
                path := up;
                (match up with
                | (u, _) :: _ -> low.(u) <- min low.(u) low.(v)
                | [] -> ());
                if low.(v) = index.(v) then begin
                  let rec pop () =
                    match !stack with
                    | w :: tl ->
                        stack := tl;
                        on_stack.(w) <- false;
                        comp.(w) <- !count;
                        if w <> v then pop ()
                    | [] -> ()
                  in
                  pop ();
                  incr count
                end)
      done
    end
  done;
  (comp, !count)

(* Whether each node of the graph [succs] lies on a cycle: it reaches itself
   by one or more edges, that is, its strongly connected component has two
   or more nodes or it has an edge to itself. *)
let on_cycle (succs : int list array) : bool array =
  let comp, count = components succs in
  let size = Array.make count 0 in
  Array.iter (fun c -> size.(c) <- size.(c) + 1) comp;
  Array.mapi (fun v ss -> size.(comp.(v)) > 1 || List.mem v ss) succs

(* The 80 bits of an [x86_fp80] constant, which LLVM prints as [0xK]
   followed by 20 hexadecimal digits (sign and 15-bit exponent, then the
   64-bit significand with its explicit integer bit); [None] for any other
   value.  Read from the text because the OCaml bindings give a constant's
   value as a binary64 float, which loses the extended format's precision. *)
let x86_fp80_bits c =
  let s = Llvm.string_of_llvalue c in
  match String.index_opt s 'K' with
  | Some i
    when i >= 2 && String.sub s (i - 2) 2 = "0x" && String.length s >= i + 21
    -> (
      match Z.of_string_base 16 (String.sub s (i + 1) 20) with
      | bits -> Some bits
      | exception Invalid_argument _ -> None)
  | _ -> None
