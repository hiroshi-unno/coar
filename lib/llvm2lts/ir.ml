(* Access to LLVM IR beyond what the OCaml bindings provide, and the type
   predicates the rest of llvm2lts shares. *)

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
  [ "allocalign"; "allocptr"; "alwaysinline"; "builtin"; "cold"; "convergent";
    "coro_only_destroy_when_complete"; "dead_on_unwind";
    "disable_sanitizer_instrumentation"; "fn_ret_thunk_extern"; "hot";
    "hybrid_patchable"; "immarg"; "inreg"; "inlinehint"; "jumptable";
    "minsize"; "mustprogress"; "naked"; "nest"; "noalias"; "nobuiltin";
    "nocallback"; "nocapture"; "nocf_check"; "noduplicate"; "nofree";
    "noimplicitfloat"; "noinline"; "nomerge"; "noprofile"; "norecurse";
    "noredzone"; "noreturn"; "nosanitize_bounds"; "nosanitize_coverage";
    "nosync"; "noundef"; "nounwind"; "nonlazybind"; "nonnull";
    "null_pointer_is_valid"; "optforfuzzing"; "optdebug"; "optnone";
    "optsize"; "presplitcoroutine"; "readnone"; "readonly"; "returned";
    "returns_twice"; "signext"; "safestack"; "sanitize_address";
    "sanitize_hwaddress"; "sanitize_memtag"; "sanitize_memory";
    "sanitize_numerical_stability"; "sanitize_thread"; "shadowcallstack";
    "skipprofile"; "speculatable"; "speculative_load_hardening"; "ssp";
    "sspreq"; "sspstrong"; "strictfp"; "swiftasync"; "swifterror";
    "swiftself"; "willreturn"; "writable"; "writeonly"; "zeroext"; "align";
    "alignstack"; "allockind"; "allocsize"; "dereferenceable";
    "dereferenceable_or_null"; "memory"; "nofpclass"; "uwtable";
    "vscale_range"; "range"; "byref"; "byval"; "elementtype"; "inalloca";
    "preallocated"; "sret" ]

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

(* [Llvm.classify_value] with poison told apart from undef.  The binding
   tests UndefValue before PoisonValue (llvm_ocaml.c:780-781), so it reports
   poison as UndefValue; [Llvm.is_poison] is [isa<PoisonValue>].  mem2reg
   puts poison in a phi for an edge from an unreachable block. *)
let classify_value v =
  if Llvm.is_poison v then Llvm.ValueKind.PoisonValue else Llvm.classify_value v

let is_integer ty =
  match Llvm.classify_type ty with Integer -> true | _ -> false

let is_pointer ty =
  match Llvm.classify_type ty with Pointer -> true | _ -> false

(* --floats=havoc: a [float] or [double] SSA value is held, as a variable
   of its width whose value is arbitrary (Translate); otherwise it is
   refused.  Set by [Pipeline.run] for one translation. *)
type run_state = {
  floats_held : bool;
  floats_seen : bool;
  externals_widened : bool;
}

let empty_state =
  { floats_held = false; floats_seen = false; externals_widened = false }

let state_key = Domain.DLS.new_key ~split_from_parent:Fun.id (fun () -> empty_state)
let state () = Domain.DLS.get state_key

let start_run ~floats_held =
  Domain.DLS.set state_key { empty_state with floats_held }

let finish_run () =
  Domain.DLS.set state_key { (state ()) with floats_held = false }

let floats_held () = (state ()).floats_held

(* The width of a [float] or [double]; None for any other type. *)
let float_bits ty =
  match Llvm.classify_type ty with Float -> Some 32 | Double -> Some 64 | _ -> None

let is_held_float ty = floats_held () && float_bits ty <> None

(* Whether the allow-list admitted a held float in the translation under
   way: the output then over-approximates the program *)
let floats_seen () = (state ()).floats_seen
let note_float_seen () =
  Domain.DLS.set state_key { (state ()) with floats_seen = true }

(* Whether the translation under way bounded an external function's result
   by the union of the signed and the unsigned range of its width, the C
   type's signedness not being known: the output then over-approximates the
   program, as with a held float *)
let externals_widened () = (state ()).externals_widened
let note_external_widened () =
  Domain.DLS.set state_key { (state ()) with externals_widened = true }

let is_union ty =
  match Llvm.struct_name ty with
  | Some name -> String.starts_with ~prefix:"union." name
  | None -> false

(* A type an object in memory may have: an integer, or an array or a struct
   (not a union) built from such types.  Each leaf field of a struct is read
   as a variable of its own, so a struct whose type is opaque, or one that is
   a union, is not one. *)
let rec is_memory_type ty =
  match Llvm.classify_type ty with
  | Integer -> true
  | Array -> is_memory_type (Llvm.element_type ty)
  | Struct ->
      (not (is_union ty))
      && (not (Llvm.is_opaque ty))
      && Array.for_all is_memory_type (struct_element_types ty)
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
  | Ret -> "ret" | Br -> "br" | Switch -> "switch" | IndirectBr -> "indirectbr"
  | Invoke -> "invoke" | Unreachable -> "unreachable" | Add -> "add"
  | FAdd -> "fadd" | Sub -> "sub" | FSub -> "fsub" | Mul -> "mul"
  | FMul -> "fmul" | UDiv -> "udiv" | SDiv -> "sdiv" | FDiv -> "fdiv"
  | URem -> "urem" | SRem -> "srem" | FRem -> "frem" | Shl -> "shl"
  | LShr -> "lshr" | AShr -> "ashr" | And -> "and" | Or -> "or" | Xor -> "xor"
  | Alloca -> "alloca" | Load -> "load" | Store -> "store"
  | GetElementPtr -> "getelementptr" | Trunc -> "trunc" | ZExt -> "zext"
  | SExt -> "sext" | FPToUI -> "fptoui" | FPToSI -> "fptosi"
  | UIToFP -> "uitofp" | SIToFP -> "sitofp" | FPTrunc -> "fptrunc"
  | FPExt -> "fpext" | PtrToInt -> "ptrtoint" | IntToPtr -> "inttoptr"
  | BitCast -> "bitcast" | ICmp -> "icmp" | FCmp -> "fcmp" | PHI -> "phi"
  | Call -> "call" | Select -> "select" | VAArg -> "va_arg"
  | ExtractElement -> "extractelement" | InsertElement -> "insertelement"
  | ShuffleVector -> "shufflevector" | ExtractValue -> "extractvalue"
  | InsertValue -> "insertvalue" | Fence -> "fence"
  | AtomicCmpXchg -> "cmpxchg" | AtomicRMW -> "atomicrmw" | Resume -> "resume"
  | LandingPad -> "landingpad" | AddrSpaceCast -> "addrspacecast"
  | CleanupRet -> "cleanupret" | CatchRet -> "catchret"
  | CatchPad -> "catchpad" | CleanupPad -> "cleanuppad"
  | CatchSwitch -> "catchswitch" | FNeg -> "fneg" | CallBr -> "callbr"
  | Freeze -> "freeze" | Invalid | Invalid2 | UserOp1 | UserOp2 -> "?"

(* Whether [v], of [bits] bits, is held in a C object of unsigned type of
   that width.  The IR's integers carry no signedness, so this is how a
   constant stored or merged into such an object is known to be its unsigned
   value (0xffffffff) rather than the signed one (-1), and how an equality
   with such an object is known to need both readings (a conversion from a
   signed type leaves the signed one in the object). *)
let held_unsigned ~bits v =
  match held_int_kind v with Some (1, b) -> b = bits | _ -> false
