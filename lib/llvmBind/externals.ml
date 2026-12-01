(* The getters of LLVM IR the LLVM 19 OCaml bindings do not provide, bound to
   llvmbind_stubs.c and llvmbind_cxx_stubs.cpp.  Both LLVM frontends' [Ir]
   modules include this one, so each getter has one definition. *)

external called_function_type : Llvm.llvalue -> Llvm.lltype
  = "llvmbind_called_function_type"

external allocated_type : Llvm.llvalue -> Llvm.lltype
  = "llvmbind_allocated_type"

(* The type of a global variable's value, or a function's type; the global
   itself is a pointer. *)
external global_value_type : Llvm.llvalue -> Llvm.lltype
  = "llvmbind_global_value_type"

external gep_source_element_type : Llvm.llvalue -> Llvm.lltype
  = "llvmbind_gep_source_element_type"

external tail_call_kind_code : Llvm.llvalue -> int = "llvmbind_tail_call_kind"

external attr_kind_code : Llvm.llattribute -> int = "llvmbind_attr_kind"

external debug_line : Llvm.llvalue -> int = "llvmbind_debug_line"

external debug_column : Llvm.llvalue -> int = "llvmbind_debug_column"

external is_atomic : Llvm.llvalue -> bool = "llvmbind_is_atomic"

external attr_kind_for_name : string -> int = "llvmbind_attr_kind_for_name"

external set_notail : Llvm.llvalue -> unit = "llvmbind_set_notail"

external has_nsw : Llvm.llvalue -> bool = "llvmbind_has_nsw"

external has_nuw : Llvm.llvalue -> bool = "llvmbind_has_nuw"

external is_exact : Llvm.llvalue -> bool = "llvmbind_is_exact"

(* The bindings' getters of these names allocate an array of 0 elements as a
   block of size 0 in the minor heap, which a minor collection corrupts the
   next block through (it writes a forwarding pointer into field 0); these
   build every array with caml_alloc, the empty one being the atom outside
   the heap.  Use them, never Llvm's, for every array that may be empty. *)
external params : Llvm.llvalue -> Llvm.llvalue array = "llvmbind_params"

external param_types : Llvm.lltype -> Llvm.lltype array
  = "llvmbind_param_types"

external struct_element_types : Llvm.lltype -> Llvm.lltype array
  = "llvmbind_struct_element_types"

external get_mdnode_operands : Llvm.llvalue -> Llvm.llvalue array
  = "llvmbind_mdnode_operands"

external basic_blocks : Llvm.llvalue -> Llvm.llbasicblock array
  = "llvmbind_basic_blocks"

external indices : Llvm.llvalue -> int array = "llvmbind_indices"

external function_attrs_at : Llvm.llvalue -> int -> Llvm.llattribute array
  = "llvmbind_function_attrs"

external call_site_attrs_at : Llvm.llvalue -> int -> Llvm.llattribute array
  = "llvmbind_call_site_attrs"

(* For a debug intrinsic describing a variable, the position of the
   parameter it is (from 1), or 0 when it is not a parameter. *)
external declared_arg : Llvm.llvalue -> int = "llvmbind_declared_arg"

(* The C integer type of the variables clang's debug information says hold a
   value, as (kind, bits), kind 0 signed, 1 unsigned, 2 _Bool, when they
   agree: for an SSA value its llvm.dbg.value intrinsics, for an alloca its
   llvm.dbg.declare, for a global its variable, for a load the object it
   reads.  None when no variable is described or they disagree. *)
external held_int_kind : Llvm.llvalue -> (int * int) option
  = "llvmbind_held_int_kind"

(* The C integer type of a function's result as its debug information says,
   as (kind, bits) with kind as for [held_int_kind]; None when the function
   carries no subprogram (clang gives a declaration one only when it compiles
   with optimisation), returns void or a type that is not an integer. *)
external function_result_kind : Llvm.llvalue -> (int * int) option
  = "llvmbind_function_result_kind"

(* The integer leaves of the C type of the object (a global variable or an
   alloca) that clang's debug information describes: (place in bits within
   the object's first element, kind, bits), kind as for [held_int_kind] and
   -1 for a leaf that is not an integer (a pointer, a floating type); arrays
   are read through to their elements.  Empty when no single type describes
   the object or the type is not fully described (a union, a bit-field). *)
external int_leaves : Llvm.llvalue -> (int * int * int) list
  = "llvmbind_int_leaves"

external type_attr_value : Llvm.llattribute -> Llvm.lltype
  = "llvmbind_type_attr_value"

external dbg_variable_raw : Llvm.llvalue -> (string * int * int * bool) option
  = "llvmbind_dbg_variable"

external global_dbg_variable_raw :
  Llvm.llvalue -> (string * int * int * bool) option
  = "llvmbind_global_dbg_variable"

(* For an [llvm.dbg.value] with one location operand that is not a kill
   location, that operand: the value the variable holds from the call on. *)
external dbg_value_operand : Llvm.llvalue -> Llvm.llvalue option
  = "llvmbind_dbg_value_operand"

(* The line and column of the loop start in a terminator's [llvm.loop]
   metadata, which clang -g attaches to every branch back to a loop's header,
   at the first character of the loop statement. *)
external loop_start : Llvm.llvalue -> (int * int) option
  = "llvmbind_loop_start"

(* Whether an instruction's debug location lies in code the inliner copied in
   from another function. *)
external debug_inlined : Llvm.llvalue -> bool = "llvmbind_debug_inlined"

(* The line and column of an instruction's debug location in the function
   that holds it now: for code the inliner copied in, the location of the
   outermost call it was copied in for; [None] without a location. *)
external outer_debug_loc : Llvm.llvalue -> (int * int) option
  = "llvmbind_outer_debug_loc"

(* Whether the loop a terminator's [llvm.loop] metadata describes was copied
   in by the inliner. *)
external loop_inlined : Llvm.llvalue -> bool = "llvmbind_loop_inlined"

(* The line and column of an instruction's debug location and of every call
   it was inlined for, innermost first; [] without a location. *)
external debug_chain : Llvm.llvalue -> (int * int) list
  = "llvmbind_debug_chain"

(* The C integer type of one leaf of a memory object, as (signed, bits): the
   leaf of [width] bits reached from the object's element type [elem] by the
   struct fields [path] (arrays on the way read at their first element, every
   element having one type), matched by its place in bits against the leaves
   [int_leaves obj] gives.  [None] when the debug information does not say
   (no description, a leaf of another width or kind, _Bool).  A value drawn
   for such a cell (indeterminate contents) is one of that type's range. *)
let leaf_int_type layout ~obj ~elem ~path ~width =
  let rec place ty path acc =
    match (Llvm.classify_type ty, path) with
    | Llvm.TypeKind.Array, _ -> place (Llvm.element_type ty) path acc
    | Llvm.TypeKind.Struct, i :: rest ->
        let off = Llvm_target.DataLayout.offset_of_element ty i layout in
        place (Llvm.struct_element_types ty).(i) rest
          (acc + (8 * Int64.to_int off))
    | _, [] -> Some acc
    | _ -> None
  in
  match place elem path 0 with
  | None -> None
  | Some at -> (
      match
        List.filter (fun (o, _, b) -> o = at && b = width) (int_leaves obj)
      with
      | [ (_, 0, b) ] -> Some (true, b)
      | [ (_, 1, b) ] -> Some (false, b)
      | _ -> None)

(* Whether the alloca [slot] holds a C unsigned type of [bits] bits, by its
   llvm.dbg.declare. *)
let held_unsigned_slot slot ~bits =
  match held_int_kind slot with Some (1, b) -> b = bits | _ -> false

(* Whether [name], a call of an uninitialised-value marker of the passes
   ([prefix] followed by [u] or [i] and the width), draws for a C unsigned
   variable. *)
let unsigned_marker ~prefix name =
  String.length name > String.length prefix
  && name.[String.length prefix] = 'u'
