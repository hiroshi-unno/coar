(* The pointer-replacing transformation.

   Every region K becomes a global array [p2a_memK], and a pointer value
   becomes an index into the array of the region it points into, 0 being
   NULL. A typed region's array holds cells of its cell type and is indexed by
   cell; a byte region's array holds unsigned chars and is indexed by byte, in
   the layout of the translated types (pointers become int), and its scalars
   are read and written by generated functions that assemble and split the
   bytes (little-endian, as on the x86 machines the front end describes,
   32-bit and 64-bit alike).

   The rules, one per rule of the definition:

   - types: a pointer type becomes int (with the address model, below, the
     integer type as wide as a pointer), everywhere (variables, parameters,
     results, fields, typedefs, casts, sizeof operands);
   - objects: a variable whose address is taken lives in its region. A global
     or static one, or a string literal, has a fixed index; a local one gets a
     fresh block each time its declaring block is entered, and a parameter one
     each time its function is entered, its value copied in from the renamed
     parameter;
   - left values: a variable that is not an object stays a variable; an object
     [v off] or a dereference [*e off] is at index i = base + [off] (array
     indices scaled to cells or bytes; in a byte region field offsets too). In
     a typed region it becomes [p2a_memK[i] fs], fs the field path left inside
     the cell; in a byte region a read is a call of the load function before
     the instruction and a write a call of the store function, a structure
     being read and written scalar by scalar;
   - expressions: an address is its index; pointer arithmetic is index
     arithmetic scaled by the size of the pointed-to type; pointers into one
     region compare as indices; [==] between pointers into different regions
     holds exactly when both are NULL (they cannot point to the same object);
   - allocation: a fresh block from the region's bump allocator, of as many
     cells as the requested bytes hold (a byte region's cells are bytes);
     release does nothing;
   - initialisation: the cells of the static objects are written at the start
     of main (zero, then the initialiser), so the arrays' own initial contents
     never matter.

   In the two safety modes, every pointer location also holds the shadow of
   its value: the first index and the length of the block the value was
   derived from. A pointer variable has two companion variables, a pointer
   parameter two companion parameters, a function returning a pointer a pair
   of globals written before each return, a pointer field two companion
   fields in its structure (so that copying a structure copies the shadows),
   and a region cell holding a pointer directly a place in two parallel
   arrays. The shadow of a value follows the value: it is the block's for an
   address or an allocation, it is not moved by pointer arithmetic or casts,
   and it is (0, 0) for NULL. Before every access through a pointer the index
   is checked against the shadow and the block against the released ones; a
   subscript of an array that is not in a region is checked against the
   array's length. Release checks that the pointer is the start of a live
   block an allocator returned and marks it released, and a local object is
   marked released when its block is left. The two modes check the same
   things and differ only in what a violation does: --assume-safety ends the
   execution normally, so that it stops every execution at its first
   violation; --memory-safety calls a marker. With the split markers (the
   default) the marker names the property violated, in SV-COMP's terms:
   __p2a_violation_valid_deref() for an access or a subscript and
   __p2a_violation_valid_free() for a release, each defined in the output
   as a noreturn function ending the execution with status 77 and 78, and
   only those used are written; the input's own reach_error is then an
   ordinary function of the program. With the reach-error markers every
   violation calls reach_error(), declared only, as consumers that predate
   the split expect; the input's own reach_error is renamed, so that the
   output calls reach_error() for violations alone.

   The safety modes keep a block table per region: at each block's first
   index its kind (static, local, alloca or heap), the cells it occupies (at
   least one, so that two blocks never share a first index) and whether it
   is released. The allocator writes it, main's prelude writes it for the
   static objects, a function that allocates alloca blocks releases them
   when it returns, and a variable-length array is released at the end of
   its scope. Release checks the kind (a heap block).

   --memory-cleanup checks valid-deref and valid-free as --memory-safety
   does, and both check the ends of the execution, when the program
   allocates a heap block: the return from main (the input's main is renamed
   __p2a_main and a new main calls it), exit, and the calls that end the
   execution at once (abort, _Exit, __assert_fail, and reach_error and
   __VERIFIER_error when the program does not define them), except a call
   in the then-branch of a null test of a fresh allocation, which no
   execution reaches since allocation does not fail. At an end,
   --memory-cleanup reports valid-memcleanup when a heap block is not
   released (__p2a_violation_valid_memcleanup(), status 80), and
   --memory-safety reports valid-memtrack when such a block is not tracked
   (__p2a_violation_valid_memtrack(), status 79): no pointer held in a root
   points to it, nor any pointer held in a tracked block. A pointer points
   to the block its shadow names when its value lies in the block or right
   after it. The roots are the globals, the live blocks that are not heap
   blocks, and the variables of the frame the end is in, written to a
   table before the check. The variables holding pointers of the callers of
   a function with an end, which C does not let the check read, are made
   objects (local blocks) for this. Below an end only a halting execution
   is checked: a block lost by an execution that then runs for ever is not
   reported. The check is a fixpoint over the marks of the blocks, or (the
   default) a guessed set S of live heap blocks, drawn from a weak function
   a checking tool may replace, that is reported when it holds a block, no
   root points into it and no live block outside it does: some S passes
   exactly when a live heap block is not tracked. In --memory-safety a
   byte region's parallel shadow arrays say where its pointers are: a
   pointer field stored there has its shadow written to them too, and a
   scalar that is not a pointer clears the shadows of the bytes it
   overwrites. With --memtrack-nonterminating memtrack is also checked at
   every loop's head, and at the entry of every function on a cycle of the
   call graph or holding a backward goto, when a weak probe function chooses
   so, the execution ending there (__p2a_stop) unless the check reports; a
   block lost by an execution that runs for ever is then found too (in
   --memory-cleanup the report is valid-memcleanup).

   memset, memcpy, memmove, realloc, atexit and the string functions strlen,
   strcmp, strcpy, strncpy and strcat are modelled in every mode by
   generated functions that loop over the cells of a region; the safety
   modes check each range they read and write and copy (or clear) the
   shadows of the pointers they copy (or overwrite). atexit numbers the
   functions it registers in a table that exit and the return from main run
   in reverse.

   The address model ([Fragment.address_model], a property of the whole
   program decided before [run]) is for a
   program that converts between pointers and integers.  A pointer is then
   the signed integer as wide as the machine's pointers, so structures are
   laid out as in the input.  A region some such cast observes has a base B
   and a stride s (its cell's bytes; 1 for a byte region), and a pointer
   into it holds the address B + s * index instead of the index: the
   conversions are then conversions between integer types, arithmetic on an
   address held in an integer is integer arithmetic, a step of pointer
   arithmetic adds the bytes of the type pointed to, and a dereference
   computes the index back, (value - B) / s.  The bases are multiples of one
   power of two 2^c, at least 2^16, and each region's addresses stay below
   the next base and below half the address range; the blocks of such a
   region start at multiples of 16 bytes.  So: NULL is 0, the addresses of
   two live objects differ, an object is aligned as malloc aligns, and no
   object's address is a small number or a number of the upper half of the
   range (an error number, a function's number negated).  This is one
   layout that a C program may run in, not the one a compiler's output
   has: a program whose behaviour depends on more of the addresses than
   those facts is outside what the transformation preserves.  A pointer of
   a class that is no region holds the number it was made from.  The
   generated functions (allocators, load and store, the block and string
   models) take and return indices in every region; the conversion to and
   from addresses is made where a pointer's value meets them.  A region
   that no cast observes keeps indices as its pointers' values.

   The address model in a safety mode.  A pointer made from an integer has
   the shadow of the pointer the integer was made from: the shadow follows
   the integer through conversions and through arithmetic and bitwise
   operations (the shadow of the one operand that carries an address; the
   operation does not move it, as pointer arithmetic does not), and through
   the carrier variables, the integer variables as wide as a pointer that
   hold companions as pointer variables do ([NumberPointers.carriers],
   which refuses a program where an address reaches a cast any other way).
   An integer that carries no address is a number, and a pointer made from
   it has the shadow of no block: an access through it is reported.  So an
   integer stepped out of the block its address came from gives a pointer
   that may not be used, even where another object lies at that address.
   The structures of a byte region are laid out as in the input, without
   companion fields (the region's parallel arrays hold the shadows), and
   sizeof is the input's: a program that computes with addresses reaches a
   member by its offset in the input's layout.  An integer variable is not
   a root of memtrack: a block whose address is held only in integers is
   reported as not tracked.

   Contract: [run ()] works in the current project, which must be a copy of
   the input made for the output (see [Rewrite]); it analyses it and rewrites
   it in place. It raises [Unsupported] for a construct outside the fragment
   that only the regions reveal and [Not_implemented] for a construct the
   current stage does not handle; in both cases the project is left in an
   unspecified state and must not be printed. *)

open Cil_types

exception Unsupported of string
exception Not_implemented of string

let unsupported fmt = Format.kasprintf (fun s -> raise (Unsupported s)) fmt
let not_implemented fmt = Format.kasprintf (fun s -> raise (Not_implemented s)) fmt

type safety = Memory_safety | Memory_cleanup | Assume_safety

(* What a violation calls in --memory-safety and --memory-cleanup: one marker
   per property, or reach_error() for every property. *)
type markers = Split | Reach_error

(* How --memory-safety checks valid-memtrack at an end of the execution: by
   computing the tracked blocks (a fixpoint), or by guessing a set of blocks
   and checking in one pass that it is an untracked set holding a live heap
   block. *)
type memtrack_check = Guess | Fixpoint

(* The memory-safety properties a violation is reported as, named as in
   SV-COMP's MemSafety category. *)
type property = Valid_deref | Valid_free | Valid_memtrack | Valid_memcleanup | Uninit_read

let property_name = function
  | Valid_deref -> "valid-deref"
  | Valid_free -> "valid-free"
  | Valid_memtrack -> "valid-memtrack"
  | Valid_memcleanup -> "valid-memcleanup"
  | Uninit_read -> "uninit-read"

(* The split marker of a property: its name before renaming and the exit
   status its definition ends the execution with. *)
let marker_of = function
  | Valid_deref -> ("__p2a_violation_valid_deref", 77)
  | Valid_free -> ("__p2a_violation_valid_free", 78)
  | Valid_memtrack -> ("__p2a_violation_valid_memtrack", 79)
  | Valid_memcleanup -> ("__p2a_violation_valid_memcleanup", 80)
  | Uninit_read -> ("__p2a_violation_uninit_read", 82)

(* The status __p2a_region_exhausted() ends the execution with. *)
let exhausted_status = 81

(* The kinds of block the block table records at a block's first index. *)
let kind_static = 1
let kind_local = 2
let kind_alloca = 3
let kind_heap = 4

(* The kinds of end of the execution an end check is placed at. *)
type end_kind = Main_return | Exit | Abort

let end_kind_name = function Main_return -> "main-return" | Exit -> "exit" | Abort -> "abort"

(* The external functions whose call ends the execution, with the kind of
   end: exit (which runs the atexit functions) and the calls that end it
   without them. reach_error and __VERIFIER_error count only when the input
   does not define them; a defined reach_error ends the execution through
   the __assert_fail its body calls. *)
let end_function_kind name =
  match name with
  | "exit" -> Some Exit
  | "abort" | "_Exit" | "__assert_fail" | "reach_error" | "__VERIFIER_error" -> Some Abort
  | _ -> None

(* The allocators a null test right after the allocation guards: a call in
   the then-branch of such a test is not reached, since an allocation does
   not fail (SV-COMP 2026's rules, and the output's bump allocator).  With
   --allocation-may-fail an allocation that may fail is a branch by then
   (AllocFail), which this shape does not match; the ones left unrewritten
   are those whose failing executions only end, which the reading drops. *)
let failing_allocators = [ "malloc"; "calloc"; "realloc"; "alloca"; "__builtin_alloca" ]

(* The allocators of heap blocks, which free releases. *)
let heap_allocators = [ "malloc"; "calloc"; "realloc" ]

let ity = Cil_const.intType
let ulltype = Cil_const.ulongLongType
let lltype = Cil_const.longLongType
let loc0 = Fileloc.unknown
let mk ?(loc = loc0) node = Cil.new_exp ~loc node
let iconst ?(loc = loc0) n = Cil.integer ~loc n
let int_of e = Cil.mkCast ~newt:ity e
let copy = Cil.copy_exp

let add ?(loc = loc0) a b =
  if Cil.isZero b then a else mk ~loc (BinOp (PlusA, a, b, ity))

let scale ?(loc = loc0) e n =
  if n = 1 then e else mk ~loc (BinOp (Mult, e, iconst ~loc n, ity))

(* The type a pointer becomes: int, or with the address model
   ([Fragment.address_model], set for the whole program before [run]) the
   signed integer type as wide as the machine's pointers, so that a pointer
   holds every address and every number a cast puts in it, and structures
   are laid out as in the input.  Signed, as the index is: GCC sign-extends
   a pointer converted to a wider integer, and an object's address, which
   lies below half the address range, is positive.  Set by [run]. *)
let ptr_type = ref ity

let ptr_kind () =
  match Ast_types.unroll_node !ptr_type with TInt ik -> ik | _ -> assert false

let pconst z = Cil.kinteger64 ~loc:loc0 ~kind:(ptr_kind ()) z

(* Type translation. Named and composite types are rewritten in place, once,
   at the end ([retype]); here they stay as they are. *)
let rec tr_type t =
  match t.tnode with
  | TPtr _ -> !ptr_type
  | TArray (t', len) -> Cil_const.mk_typ ~tattr:t.tattr (TArray (tr_type t', len))
  | TFun (r, args, va) ->
      Cil_const.mk_typ ~tattr:t.tattr
        (TFun
           ( tr_type r,
             Option.map (List.map (fun (n, t, a) -> (n, tr_type t, a))) args,
             va ))
  | _ -> t

(* The shape of a shadow: int where [t] has a pointer, with [t]'s array
   dimensions; [None] when [t] is not a pointer or an array of pointers. *)
let rec ptr_shape t =
  match Ast_types.unroll_node t with
  | TPtr _ -> Some ity
  | TArray (t', len) -> Option.map (fun s -> Cil_const.mk_tarray s len) (ptr_shape t')
  | _ -> None

type region_info = {
  reg : Regions.region;
  byte : bool;
  sigma : typ;  (** cell type, before translation (unsigned char for bytes) *)
  arr : varinfo;  (** p2a_memK *)
  free : varinfo;  (** p2a_memK_free: the next unused index *)
  alloc : fundec;  (** p2a_allocK (n): n fresh cells *)
  mutable alloc0 : fundec option;  (** the same, zeroed (calloc) *)
  mutable zero : varinfo option;  (** a zero cell, when sigma is a structure *)
  mutable next_static : int;
  addr : (Z.t * int) option;
      (** the address model, a region some cast between a pointer and an
          integer observes: its base B and its stride s.  A pointer into it
          holds B + s * index (NULL stays 0); every generated function still
          takes and returns indices *)
  align : int;
      (** every block of the region starts at a multiple of this many cells
          and is as many cells long as a multiple of it (1 unless the
          region's pointers hold addresses, which must be aligned) *)
  access : (string, fundec * fundec) Hashtbl.t;
      (** byte region: load and store function for each scalar type *)
  mutable shadow_arrays : (varinfo * varinfo) option;
      (** safety: the shadows of the pointers held directly in cells *)
  mutable table : (varinfo * varinfo * varinfo) option;
      (** safety: the block table, per block start: its kind, its length in
          cells, released *)
  mutable check : fundec option;  (** safety: the access check *)
  mutable release : fundec option;  (** safety: the checked release *)
  mutable release_alloca : fundec option;
      (** safety: releases the alloca blocks from an index on *)
  mutable release_vla : fundec option;  (** safety: releases one block *)
  mutable flag_read : bool option;
      (** safety: whether anything reads the released flags, once computed
          ([released_flag_read]) *)
  mutable clear : fundec option;
      (** memtrack, byte region: clears the shadows at the bytes a scalar that
          is not a pointer overwrites *)
  mutable mark : varinfo option;
      (** memtrack: per block start, tracked (fixpoint) or guessed (guess) *)
  mutable point : fundec option;
      (** memtrack: what a pointer into this region does to the marks *)
  held : varinfo option;
      (** [inflight], a heap region: per block start, how many values the
          transformation's own temporaries carry between the step that made
          the block reachable only through them and the write that puts them
          where the input does (see [held_step]) *)
}

(* A variable that starts uninitialised (--uninit), for the record: its
   name in the input, its function, its declaration, its scalar count (None
   for a variable-length array), where it is set to its starting state
   ("block-entry", "function-entry", "jump-source", "declaration") and, with
   --uninit=check, whether its reads are checked. *)
type uninit_target = {
  u_name : string;
  u_var : string;  (** its name in the normalised input (the front end renames a shadowing local) *)
  u_func : string;
  u_loc : Fileloc.t;
  u_leaves : int option;
  u_placed : string list;
  u_checked : bool option;
}

(* A cycling bump [cyclic_place] wrote: in function [cb_fn], the counter
   [cb_free] advanced by the block's cell count [cb_count] (a formal or local
   of that function) modulo [cb_k].  Read after the rewriting by
   [Rewrite.bound_cyclic_bumps], which puts the plain bump in its place where
   the value analysis shows that the modulus never acts. *)
type cyclic_bump = { cb_fn : string; cb_free : string; cb_count : string; cb_k : int }

type ctx = {
  st : PointsTo.t;
  regs : Regions.t;
  size : int;  (** length of each region array *)
  unbounded : bool;
      (** --unbounded-regions: the arrays are read as having no length, and
          no index is compared with [size] *)
  counter_stops : bool;
      (** --allocation-counter-stops: with [unbounded], an allocation whose
          block does not fit below the region's last index ends the execution
          instead of the counter cycling (see [make_region]); the modes that
          check memory safety stop whatever this says *)
  safety : safety option;
  infos : (int, region_info) Hashtbl.t;  (** by region id *)
  static_index : (int, int) Hashtbl.t;  (** object variable id -> fixed index *)
  extern_objects : (int, unit) Hashtbl.t;
      (** the ids of the static objects the program declares and does not
          define, whose cells are not initialised *)
  addr_var : (int, varinfo) Hashtbl.t;  (** object variable id -> its index variable *)
  names_used : (string, unit) Hashtbl.t;
  roles : (int, string) Hashtbl.t;
      (** variable id -> role in the record, for the names that are not
          [program]: index (was a pointer), addr (an object's index),
          generated, shadow *)
  mutable pointers : (string * string option * string * int option) list;
      (** the pointer locations of the input: name, function, kind, region *)
  layouts : (int, compinfo) Hashtbl.t;
      (** composite key -> a copy whose fields have the translated types, used
          only to compute the translated layout *)
  mutable pending : instr list;
      (** reversed: loads and checks the expression being translated needs
          first *)
  mutable cur_fd : fundec option;
  (* safety *)
  shadow_vars : (int, varinfo * varinfo) Hashtbl.t;
      (** pointer variable or parameter id -> its companions *)
  carriers : (int, unit) Hashtbl.t;
      (** the address model in a safety mode: the integer variables that
          hold, in companions as a pointer does, the shadow of the address
          they may carry ([NumberPointers.carriers]) *)
  companions : (string, fieldinfo * fieldinfo) Hashtbl.t;
      (** "ckey.field" of a pointer field -> its companion fields *)
  companion_names : (string, unit) Hashtbl.t;  (** "ckey.field" of companions *)
  ret_shadow : (int, varinfo * varinfo) Hashtbl.t;
      (** function id -> the globals its pointer result's shadow is passed in *)
  orig_formals : (int, varinfo list) Hashtbl.t;  (** function id -> its parameters *)
  mutable helpers : global list;  (** reversed; placed before the first function *)
  markers : markers;
  mutable violation_fn : varinfo option;
      (** assume-safety: the function a violation calls; memory-safety with
          the reach-error markers: reach_error *)
  mutable marker_fns : (property * varinfo) list;
      (** memory-safety with the split markers: the markers made so far *)
  mutable violation_calls : (instr * property) list;
      (** memory safety and cleanup: every call of a marker a check makes,
          with the property it reports (the instruction itself, compared
          physically: with the reach-error markers one marker stands for
          every property, so the callee does not say which); not the
          reach_error() an exhausted region calls with those markers, which
          reports no violation *)
  mutable check_index : varinfo option;
  wrap : (int * bool -> varinfo) option;
      (** --wrap-integers: the reduction function of an integer kind (width,
          signed) *)
  (* the ends of the execution *)
  memtrack : memtrack_check option;
      (** memory safety: how valid-memtrack is checked at an end *)
  mutable end_check : fundec option;
      (** memory safety and cleanup: the check an end calls, when the program
          has a heap allocation (without one neither property can fail) *)
  mutable end_points : (int * end_kind) list;
      (** reversed: the output statement of each end check, with its kind *)
  unreached : (int, unit) Hashtbl.t;
      (** statement ids of the calls in the then-branch of a null test of a
          fresh allocation, which no execution reaches *)
  memtrack_roots : (int, unit) Hashtbl.t;
      (** ids of the variables made objects so that a check deeper in the call
          stack sees them as roots *)
  mutable site : (varinfo * varinfo * varinfo * varinfo) option;
      (** memtrack: the roots of the function the end is in, written before
          the check: values, shadow bases, regions, count *)
  mutable site_max : int;
  narrow : bool;
      (** --memtrack-narrow: the guess form's check looks at one strongly
          connected component of the heap regions' target graph at a time,
          and a heap region no root can reach is checked by its block table
          alone (see [fill_end_check]) *)
  mutable site_targets : int list;
      (** the rids of the heap regions a pointer written to the site table
          can point into *)
  mutable guess_fn : varinfo option;
  nonterminating : bool;
      (** memtrack also where an execution that does not halt passes: at
          every loop's head, the entries of [mt3_entry] and the statements
          of [mt3_targets], chosen
          nondeterministically *)
  mt3_entry : (int, unit) Hashtbl.t;
      (** the functions (by [vid]) whose entry holds an MT3 check: those on a
          cycle of the call graph (mt3_functions) *)
  mt3_targets : (int, unit) Hashtbl.t;
      (** the statements (by [sid]) that a backward goto jumps to: each is
          preceded by an MT3 check (mt3_functions) *)
  mutable mt3_check : fundec option;
      (** the memtrack check at those places (the end check in
          --memory-safety; in --memory-cleanup one that reports
          valid-memcleanup) *)
  mutable mt3_points : (int * string) list;  (** reversed *)
  count_heap : bool;
      (** the program has an end check (memory safety with memtrack, memory
          cleanup), which reads the number of live heap blocks *)
  mutable heap_live : varinfo option;
  mutable probe_fn : varinfo option;
  mutable stop_fn : varinfo option;
  fns : (string, varinfo) Hashtbl.t;
      (** the generated functions of the block and string models, by kind
          and regions *)
  atexit_ids : (int, int) Hashtbl.t;
      (** the functions atexit registers, by id, numbered from 1 *)
  mutable atexit_targets : varinfo list;  (** in the order of their numbers *)
  mutable atexit_table : (varinfo * varinfo) option;  (** p2a_atexit_fn, p2a_atexit_n *)
  mutable run_atexit : fundec option;
  mutable exhausted_fn : varinfo option;
      (** safety: the stop at an allocation past the end of a region's array *)
  heap_released : (int, unit) Hashtbl.t;
      (** the ids of the regions a call of free or realloc may release a
          block of *)
  scalar_cells : (int, varinfo * instr) Hashtbl.t;
      (** region id -> the scalar global that holds the region's one cell,
          and the function that makes it arbitrary ([scalar_regions]) *)
  inner_locals : (int, unit) Hashtbl.t;
      (** the ids of the local variables declared in a block nested in their
          function's body, whose block is released when that block ends *)
  mutable cyclic_bumps : cyclic_bump list;
      (** the allocators whose counter cycles ([cyclic_place]) *)
  mutable cyclic_outcomes : (string * string) list;
      (** per allocator of [cyclic_bumps], what the bound analysis after the
          rewriting found (for the record) *)
  mutable overflow_marker : varinfo option;
      (** --check-overflow: the reach_error() the checks call, when the
          program has a signed operation to check (set after [run]) *)
  mutable race_marker : varinfo option;
      (** --check-data-race: the reach_error() a check of a conflicting
          access calls, when the program has a shared location to check (set
          after [run]) *)
  (* --uninit=check *)
  uninit_check : bool;
  init_vars : (int, varinfo) Hashtbl.t;
      (** the variables whose reads are checked, by id -> the variable that
          holds their state (a check target, a structure parameter that
          receives the state of its argument) *)
  check_targets : (int, unit) Hashtbl.t;  (** the check targets, by id *)
  init_formals : (int, unit) Hashtbl.t;
      (** the structure parameters that receive their argument's state *)
  ret_init : (int, varinfo) Hashtbl.t;
      (** function id -> the global its structure result's state is passed
          in *)
  init_comps : (int, compinfo) Hashtbl.t;  (** structure key -> its state structure *)
  mutable init_comptags : global list;  (** reversed *)
  mutable init_check : varinfo option;
  init_struct_checks : (int, varinfo) Hashtbl.t;  (** state structure key -> its check *)
  init_ones : (int, varinfo) Hashtbl.t;  (** state structure key -> all written *)
  mutable uninit_marker : varinfo option;  (** the normal mode's reach_error *)
  init_counters : (int * int, varinfo) Hashtbl.t;
      (** (function id, depth) -> the loop counter of the state writes *)
  elided : (int * int, unit) Hashtbl.t;
      (** (statement id, variable id): the reads of the variable in the
          statement need no check, every path having written it before *)
  mutable cur_sid : int;  (** the input statement being translated *)
  init_jumped : (int, unit) Hashtbl.t;
      (** the checked variables of a block a jump enters, set also at the
          function's start and before the jump *)
  mutable uninit_targets : uninit_target list;
  mutable uninit_elided : (string * Fileloc.t * string) list;
      (** --uninit=check: the reads left unchecked because every path writes
          them first: function, location, variable *)
  mutable uninit_parameters : (string * string) list;
      (** --uninit=check: the structure parameters that receive their
          argument's state: name, function *)
  mutable uninit_generators : (varinfo * string) list;
      (** --uninit=nondet: the functions that draw the starting values, with
          the kind of value each draws (set after [run]) *)
  bad_call : string option;
      (** the function a call through an invalid function pointer calls (see
          [Defunc]); the safety modes call their invalid-dereference marker
          instead *)
  threaded : bool;
      (** the program creates threads: the generated functions that do one
          step of the input are atomic regions ([bracket_atomic]), and the
          byte-region accesses that are not one call are refused *)
  inflight : bool;
      (** memtrack in a program that creates threads: a heap block that only
          a temporary of the transformation holds -- an allocation's result
          before it is written, a pointer result between the callee's release
          of its frame and the caller's write -- is held (see [held_step]),
          since another thread may check memtrack in between and the input
          holds the value there in a register of a live frame *)
  start_fns : (int, unit) Hashtbl.t;  (** the start functions, by id *)
  ptr_results : (int, unit) Hashtbl.t;
      (** a program that creates threads, in a safety mode: the functions
          that return a pointer together with its shadow in a structure
          ([result_comp]), where the others pass the shadow in globals *)
  mutable result_comp : compinfo option;
  mutable pairs : (lval * (exp * exp * exp)) list;
      (** a program that creates threads, in a safety mode: the pointers of
          shared places the current statement reads, each loaded with its
          shadow in one atomic region ([shared_pointer]): the input left
          value, then the temporaries of its value, base and length *)
}

let is_object ctx vi = Hashtbl.mem ctx.st.address_taken vi.vid

let fresh_name ctx base =
  let rec go n =
    let cand = if n = 0 then base else Printf.sprintf "%s_%d" base n in
    if Hashtbl.mem ctx.names_used cand then go (n + 1)
    else (Hashtbl.add ctx.names_used cand (); cand)
  in
  go 0

let emit ctx i = ctx.pending <- i :: ctx.pending

let take_pending ctx =
  let l = List.rev ctx.pending in
  ctx.pending <- [];
  l

let temp ctx ty =
  match ctx.cur_fd with
  | Some fd ->
      (* a temporary is assigned, so it drops the qualifiers (const) of the
         left value it stands for *)
      let v = Cil.makeTempVar fd ~name:"p2a_t" (Ast_types.remove_qualifiers ty) in
      Hashtbl.replace ctx.roles v.vid "generated";
      v
  | None -> not_implemented "an access that needs a temporary outside a function"

let field_key ci f = Printf.sprintf "%d.%s" ci.ckey f.fname
let is_companion ctx f = Hashtbl.mem ctx.companion_names (field_key f.fcomp f)
let companions_of ctx f = Hashtbl.find_opt ctx.companions (field_key f.fcomp f)

(* The address model in a safety mode: the companion fields ("ckey.field"),
   which the translated layout then leaves out.  A program that computes
   with addresses reaches a member by its offset in the input's layout, and
   with pointers as wide as the machine's the translated layout without the
   companions is the input's.  (A byte region keeps the shadows of its
   pointers in parallel arrays, so it needs no companion bytes; the
   structures of the output itself, variables and typed cells, keep their
   companion fields.) *)
let layout_drops : (string, unit) Hashtbl.t option ref = ref None

(* The translated layout: sizes and offsets once pointers are ints, computed by
   the front end's layout rules (its machine description) on copies of the
   composite types whose fields have the translated types. *)
let rec layout_type_in layouts t =
  match Ast_types.unroll_node t with
  | TPtr _ -> !ptr_type
  | TArray (t', len) -> Cil_const.mk_tarray (layout_type_in layouts t') len
  | TComp ci -> Cil_const.mk_tcomp (layout_comp_in layouts ci)
  | _ -> Ast_types.unroll t

and layout_comp_in layouts ci =
  match Hashtbl.find_opt layouts ci.ckey with
  | Some c -> c
  | None ->
      let c = Cil_const.copyCompInfo ~fresh:true ci ("p2a_layout_" ^ ci.cname) in
      Hashtbl.add layouts ci.ckey c;
      (match !layout_drops with
       | Some drops ->
           c.cfields <-
             Option.map
               (List.filter (fun fi ->
                    not (Hashtbl.mem drops (Printf.sprintf "%d.%s" ci.ckey fi.fname))))
               c.cfields
       | None -> ());
      Option.iter
        (List.iter (fun fi ->
             fi.ftype <- layout_type_in layouts fi.ftype;
             fi.fsize_in_bits <- None;
             fi.foffset_in_bits <- None))
        c.cfields;
      c

let layout_type ctx = layout_type_in ctx.layouts
let layout_comp ctx = layout_comp_in ctx.layouts

(* The byte offset, in the translated layout, of the member an offset [off]
   of an object of type [t] reaches: what offsetof(⟦t⟧, off) computes, and
   what a byte region adds for the same path (i ⊕ off).  [None] when an
   index of the path is not a constant.  For a bit-field, the byte holding
   its first bit. *)
let offset_bytes_in layouts t off =
  let rec go t off acc =
    match off with
    | NoOffset -> Some acc
    | Field (f, off') ->
        let c = layout_comp_in layouts f.fcomp in
        let g =
          match c.cfields with
          | Some fs -> List.find (fun g -> g.fname = f.fname) fs
          | None -> assert false
        in
        go f.ftype off' (acc + (fst (Cil.fieldBitsOffset g) / 8))
    | Index (i, off') -> (
        match (Ast_types.unroll_node t, Cil.constFoldToInt i) with
        | TArray (elt, _), Some k ->
            let w = Cil.bitsSizeOf (layout_type_in layouts elt) / 8 in
            go elt off' (acc + (Z.to_int k * w))
        | _ -> None)
  in
  go t off 0

(* The offsetof expressions of the input ([Offsetof]): each was replaced by a
   read of a placeholder variable, declared nowhere, which the translation of
   expressions turns into the offset in the translated layout of the program
   being written (in safety mode its structures hold the shadow fields, so
   the offset is known only here).  Keyed by the placeholder's vid: the type
   whose member is reached and the path. *)
let offsetof_placeholders : (int, typ * offset) Hashtbl.t = Hashtbl.create 8

let start_run () = Hashtbl.reset offsetof_placeholders

let size_bytes ctx t =
  if Ast_types.is_void t then 1 else Cil.bitsSizeOf (layout_type ctx t) / 8

let field_offset ctx ci f =
  let c = layout_comp ctx ci in
  match c.cfields with
  | Some fs -> (
      match List.find_opt (fun g -> g.fname = f.fname) fs with
      | Some g -> fst (Cil.fieldBitsOffset g) / 8
      | None -> assert false)
  | None -> assert false

let info_of_region ctx reg = Hashtbl.find ctx.infos reg.Regions.rid

let info_of_node ctx n =
  match Regions.find ctx.regs n with
  | Some reg -> Some (info_of_region ctx reg)
  | None -> None

let info_of_exp ctx e = info_of_node ctx (PointsTo.ptee ctx.st e)

(* The regions a heap block (malloc, calloc) can be in: the only regions in
   which valid-memtrack and valid-memcleanup can fail. *)
let is_heap_region (r : Regions.region) =
  List.exists
    (function
      | Regions.Alloc s -> List.mem s.PointsTo.allocator heap_allocators
      | Regions.Var _ -> false)
    r.objects

let heap_infos ctx =
  List.filter_map
    (fun (r : Regions.region) -> if is_heap_region r then Some (info_of_region ctx r) else None)
    ctx.regs.list

(* The region a pointer held in [n]'s class points into, when it is one with
   heap blocks. *)
let heap_target ctx n =
  match Regions.find ctx.regs (PointsTo.pt ctx.st n) with
  | Some r when is_heap_region r -> Some (info_of_region ctx r)
  | _ -> None

(* In a safety mode, the shadow of a pointer held in a byte region is in the
   region's parallel arrays, at the pointer's first byte: whether it is held
   directly or as a field of a structure, which a pointer to the field can
   reach either way. The companion fields of a structure stored in the
   region are written too and never read. A region whose pointers point
   nowhere needs none of this. *)
let byte_shadows ctx info =
  ctx.safety <> None && info.byte
  && (!layout_drops <> None
      (* no companion bytes to fall back on *)
      || Regions.find ctx.regs (PointsTo.pt ctx.st info.reg.rep) <> None)

let info_of_var ctx vi =
  match info_of_node ctx (PointsTo.var_node ctx.st vi) with
  | Some i -> i
  | None -> assert false (* an object is in a region by construction *)

(* Cells a value of type [t] occupies: sigma cells in a typed region (t is
   sigma or an array of it), bytes of the translated layout in a byte region. *)
let units ctx info t =
  if info.byte then size_bytes ctx t
  else if Regions.same_type (Regions.elem t) info.sigma || Ast_types.is_void t then
    Regions.cells_of t
  else
    not_implemented "a %a in a region of %a cells" Cil_datatype.Typ.pretty t
      Cil_datatype.Typ.pretty info.sigma

(* Cells one step of pointer arithmetic on [e] moves. *)
let step_cells ctx e =
  match (info_of_exp ctx e, Ast_types.unroll_node (Cil.typeOf e)) with
  | Some info, TPtr t -> units ctx info t
  | None, _ -> 1 (* a pointer that only ever holds NULL *)
  | Some _, _ -> assert false

(* What one step of pointer arithmetic on [e] adds to its value: cells, or
   in a region whose pointers hold addresses the cells' bytes.  With the
   address model a pointer of no region holds a number (or NULL), which
   steps by the bytes of the type it points to, as an address does. *)
let step ctx e =
  match (info_of_exp ctx e, Ast_types.unroll_node (Cil.typeOf e)) with
  | Some info, TPtr t -> (
      match info.addr with Some (_, s) -> s * units ctx info t | None -> units ctx info t)
  | None, TPtr t when !Fragment.address_model -> size_bytes ctx t
  | None, _ -> 1
  | Some _, _ -> assert false

(* [e], an integer of the kind (bits, signed) [from], converted to the
   integer type [t] as C converts it.  With --wrap-integers a conversion
   that is not the identity on every value of the source is written as the
   reduction it is (the pass that writes the input's reductions has run by
   now), through a temporary; a constant is converted here. *)
let convert ctx ~from t e loc =
  let bits_f, signed_f = from in
  let bits_t, signed_t =
    match Ast_types.unroll_node t with
    | TInt ik -> (Cil.bitsSizeOfInt ik, Cil.isSigned ik)
    | TEnum ei -> (Cil.bitsSizeOfInt ei.ekind, Cil.isSigned ei.ekind)
    | _ -> assert false
  in
  let identity =
    (signed_f = signed_t && bits_t >= bits_f) || ((not signed_f) && signed_t && bits_t > bits_f)
  in
  let cast = Cil.mkCast ~newt:t e in
  match ctx.wrap with
  | Some w when not identity -> (
      match Cil.constFoldToInt cast with
      | Some _ -> Cil.constFold true cast
      | None ->
          let tmp = temp ctx t in
          emit ctx (Call (Some (Cil.var tmp), Var (w (bits_t, signed_t)), [ e ], loc));
          Cil.evar tmp)
  | _ -> cast

let ptr_bits () = (Cil.bitsSizeOfInt (ptr_kind ()), true)

(* The value of a pointer to the cell at index [i] of [info]: the index, or
   its address in a region whose pointers hold addresses.  [nullable]: [i]
   may be 0, standing for NULL (the result of a function that may return
   NULL), which stays 0. *)
let of_index ?(nullable = false) info i =
  match info.addr with
  | None -> i
  | Some (b, s) -> (
      let wide e = Cil.mkCast ~newt:!ptr_type e in
      let pbin op x y = mk (BinOp (op, x, y, !ptr_type)) in
      match Cil.constFoldToInt i with
      | Some z when Z.equal z Z.zero && nullable -> pconst Z.zero
      | Some z -> pconst (Z.add b (Z.mul (Z.of_int s) z))
      | None ->
          let off = if s = 1 then wide i else pbin Mult (pconst (Z.of_int s)) (wide i) in
          let base =
            if nullable then
              pbin Mult (pconst b) (wide (mk (BinOp (Ne, copy i, iconst 0, ity))))
            else pconst b
          in
          pbin PlusA base off)

(* The index of the cell a pointer value [v] of [info] points to (the
   inverse of [of_index]).  [nullable]: [v] may be NULL, whose index is 0. *)
let to_index ?(nullable = false) info v =
  match info.addr with
  | None -> v
  | Some (b, s) ->
      let pbin op x y = mk (BinOp (op, x, y, !ptr_type)) in
      let d = pbin MinusA v (pconst b) in
      let d = if s = 1 then d else pbin Div d (pconst (Z.of_int s)) in
      let i = Cil.mkCast ~newt:ity d in
      if nullable then
        mk (BinOp (Mult, mk (BinOp (Ne, copy v, pconst Z.zero, ity)), i, ity))
      else i

let base_index ctx vi =
  match Hashtbl.find_opt ctx.static_index vi.vid with
  | Some n -> iconst n
  | None -> (
      match Hashtbl.find_opt ctx.addr_var vi.vid with
      | Some a -> Cil.evar a
      | None -> not_implemented "object %s has no index variable" vi.vname)

(* ---- generated globals of the safety modes ---- *)

(* The function named [name] in the output: one of the input, or one this
   transformation has already declared or defined. *)
let find_function ctx name =
  List.find_map
    (function
      | GFun (fd, _) when fd.svar.vname = name -> Some fd.svar
      | GFunDecl (_, vi, _) when vi.vname = name -> Some vi
      | _ -> None)
    ((Ast.get ()).globals @ ctx.helpers)
  |> function
  | Some vi -> vi
  | None -> raise Not_found

(* The function [name] of the output, declared with the given type and
   function-type attributes when there is none yet. *)
let declare_function ?(attrs = []) ctx name ret args =
  try find_function ctx name
  with Not_found ->
    let t =
      Cil_const.mk_tfun ~tattr:attrs ret
        (Some (List.map (fun (n, t) -> (n, t, [])) args))
        false
    in
    let vi = Cil.makeGlobalVar name t in
    Cil.setFormalsDecl vi t;
    Hashtbl.replace ctx.names_used name ();
    ctx.helpers <- GFunDecl (Cil.empty_funspec (), vi, loc0) :: ctx.helpers;
    vi

let add_helper ctx fd =
  Hashtbl.replace ctx.roles fd.svar.vid "generated";
  List.iter (fun v -> Hashtbl.replace ctx.roles v.vid "generated") (fd.sformals @ fd.slocals);
  ctx.helpers <- GFun (fd, loc0) :: ctx.helpers

(* A local of the generated function [fd] with a name no other variable has:
   the end check reads the program's globals, which a local of the same name
   would hide. *)
let fresh_local ctx fd base ty =
  let v = Cil.makeLocalVar fd (fresh_name ctx base) ty in
  Hashtbl.replace ctx.roles v.vid "generated";
  v

let stmt i = Cil.mkStmtOneInstr ~valid_sid:true i
let if_stmt c th el = Cil.mkStmt ~valid_sid:true (If (c, Cil.mkBlock th, Cil.mkBlock el, loc0))

(* [if (c1) s; else if (c2) s; ... else rest]: a disjunction written as
   nested conditionals, the form the front end normalises [||] into, so that
   the output reads back unchanged. *)
let rec if_any conds then_ rest =
  match conds with
  | [] -> rest
  | c :: cs -> [ if_stmt c (then_ ()) (if_any cs then_ rest) ]

let noreturn = [ ("noreturn", []) ]

(* _Exit, which a violation calls to end the execution: the input's when it
   declares it as the C library does (a void function of one integer, or of
   unspecified parameters), declared otherwise. An input that defines _Exit
   or gives the name to anything else would change what a violation does,
   and is refused. *)
let exit_function ?attrs ctx =
  let refuse () =
    unsupported "the name _Exit, which the output calls when a violation ends the execution, is defined or declared otherwise by the input"
  in
  List.iter
    (function
      | GFun (fd, _) when fd.svar.vname = "_Exit" -> refuse ()
      | (GVar (vi, _, _) | GVarDecl (vi, _)) when vi.vname = "_Exit" && not (Ast_types.is_fun vi.vtype) ->
          refuse ()
      | GFunDecl (_, vi, _) when vi.vname = "_Exit" -> (
          match Ast_types.unroll_node vi.vtype with
          | TFun (r, None, _) when Ast_types.is_void r -> ()
          | TFun (r, Some [ (_, t, _) ], false)
            when Ast_types.is_void r && Ast_types.is_integral t -> ()
          | _ -> refuse ())
      | GType (ti, _) when ti.tname = "_Exit" -> refuse ()
      | GEnumTag (ei, _) when List.exists (fun it -> it.einame = "_Exit") ei.eitems ->
          refuse ()
      | _ -> ())
    (Ast.get ()).globals;
  declare_function ?attrs ctx "_Exit" Cil_const.voidType [ ("status", ity) ]

(* The split marker of [prop], defined on first use as a noreturn function
   that ends the execution with the property's status. Its body ends with
   the return the front end gives every function body of type void, so that
   the output reads back unchanged. *)
let split_marker ctx prop =
  match List.assoc_opt prop ctx.marker_fns with
  | Some f -> f
  | None ->
      let name, status = marker_of prop in
      let exit_f = exit_function ~attrs:noreturn ctx in
      let fd = Cil.emptyFunction (fresh_name ctx name) in
      Cil.update_var_type fd.svar
        (Cil_const.mk_tfun ~tattr:noreturn Cil_const.voidType (Some []) false);
      fd.sbody.bstmts <-
        [ stmt (Call (None, Var exit_f, [ iconst status ], loc0));
          Cil.mkStmt ~valid_sid:true (Return (None, loc0)) ];
      add_helper ctx fd;
      Hashtbl.replace ctx.roles fd.svar.vid "marker";
      ctx.marker_fns <- ctx.marker_fns @ [ (prop, fd.svar) ];
      fd.svar

(* The call a violation of [prop] makes, not recorded as one (see
   [violation]). *)
(* --assume-safety's cut, __ptr2arr_assume(c): the execution ends when c is
   0. llvm2lts reads a call of it as a guard on its transition, the
   argument a premise rather than a branch to the end. *)
let cut_fn ctx =
  match ctx.violation_fn with
  | Some f -> f
  | None ->
      let exit_f = exit_function ctx in
      let fd = Cil.emptyFunction (fresh_name ctx "__ptr2arr_assume") in
      Cil.setReturnType fd Cil_const.voidType;
      let c = Cil.makeFormalVar fd "c" ity in
      fd.sbody.bstmts <-
        [ if_stmt
            (mk (UnOp (LNot, Cil.evar c, ity)))
            [ stmt (Call (None, Var exit_f, [ iconst 0 ], loc0)) ]
            [] ];
      add_helper ctx fd;
      ctx.violation_fn <- Some fd.svar;
      fd.svar

let violation_call ctx prop loc =
  match ctx.safety with
  | Some Assume_safety -> Call (None, Var (cut_fn ctx), [ iconst 0 ], loc)
  | Some (Memory_safety | Memory_cleanup) -> (
      match ctx.markers with
      | Split -> Call (None, Var (split_marker ctx prop), [], loc)
      | Reach_error ->
          (* the input's own reach_error was renamed (see [run]), so this
             declares a new one *)
          let f =
            match ctx.violation_fn with
            | Some f -> f
            | None ->
                let f = declare_function ctx "reach_error" Cil_const.voidType [] in
                Hashtbl.replace ctx.roles f.vid "marker";
                ctx.violation_fn <- Some f;
                f
          in
          Call (None, Var f, [], loc))
  | None -> assert false

(* The call a violation of [prop] makes, recorded in [violation_calls] in
   the modes that report violations. *)
let violation ctx prop loc =
  let i = violation_call ctx prop loc in
  (match ctx.safety with
   | Some (Memory_safety | Memory_cleanup) ->
       ctx.violation_calls <- (i, prop) :: ctx.violation_calls
   | Some Assume_safety | None -> ());
  i

(* The negation of a violation condition, as a cut's argument: a comparison
   with its predicate flipped, anything else compared with 0. *)
let negate_cond c =
  let flip op =
    match op with
    | Lt -> Some Ge | Ge -> Some Lt | Gt -> Some Le | Le -> Some Gt
    | Eq -> Some Ne | Ne -> Some Eq
    | _ -> None
  in
  match c.enode with
  | BinOp (op, a, b, t) when flip op <> None -> (
      match flip op with Some op' -> mk (BinOp (op', a, b, t)) | None -> assert false)
  | _ -> mk (BinOp (Eq, c, iconst 0, ity))

(* [rest] when none of [conds] holds, and a violation of [prop] at the first
   that does, the conditions tried in order. In --assume-safety the
   violation ends the execution, so the conditions become one cut each,
   __ptr2arr_assume(!c), in the same order: the same executions end at the
   same point, and the check has no branch, which a verifier reading the
   cut as a guard sees as premises of one transition. *)
let violation_if_any ctx prop conds rest =
  match ctx.safety with
  | Some Assume_safety ->
      List.map (fun c -> stmt (Call (None, Var (cut_fn ctx), [ negate_cond c ], loc0))) conds
      @ rest
  | _ -> if_any conds (fun () -> [ stmt (violation ctx prop loc0) ]) rest

(* An allocation past the end of a region's array: the output cannot
   represent the execution from there on, which says nothing about the
   input. With the split markers and in --assume-safety the execution stops
   at __p2a_region_exhausted(), defined as _Exit(81), which a consumer reads
   as "unknown" (neither a violation nor its absence); with the reach-error
   markers, whose consumers can express no "unknown", it calls reach_error()
   as any violation does, which over-reports and never under-reports. *)
let exhausted_call ctx loc =
  match (ctx.safety, ctx.markers) with
  | Some (Memory_safety | Memory_cleanup), Reach_error -> violation_call ctx Valid_deref loc
  | _ ->
      let f =
        match ctx.exhausted_fn with
        | Some f -> f
        | None ->
            let exit_f = exit_function ~attrs:noreturn ctx in
            let fd = Cil.emptyFunction (fresh_name ctx "__p2a_region_exhausted") in
            Cil.update_var_type fd.svar
              (Cil_const.mk_tfun ~tattr:noreturn Cil_const.voidType (Some []) false);
            fd.sbody.bstmts <-
              [ stmt (Call (None, Var exit_f, [ iconst exhausted_status ], loc0));
                Cil.mkStmt ~valid_sid:true (Return (None, loc0)) ];
            add_helper ctx fd;
            Hashtbl.replace ctx.roles fd.svar.vid "exhausted";
            ctx.exhausted_fn <- Some fd.svar;
            fd.svar
      in
      Call (None, Var f, [], loc)

(* ---- uninitialised reads (--uninit=check) ---- *)

(* The variable holding the state of a variable whose reads are checked. *)
let tracked ctx v = Hashtbl.find_opt ctx.init_vars v.vid

(* The state type of a value of type [t]: [t] with every scalar unsigned char
   (0 not written, 1 written); an array of states for an array, a structure
   of states for a structure. A companion field of the safety modes has no
   state: it is not a field of the program. *)
let rec init_type ctx t =
  match Ast_types.unroll_node t with
  | TArray (t', len) -> Cil_const.mk_tarray (init_type ctx t') len
  | TComp ci when ci.cstruct -> Cil_const.mk_tcomp (init_comp ctx ci)
  | _ -> Cil_const.ucharType

and init_comp ctx ci =
  match Hashtbl.find_opt ctx.init_comps ci.ckey with
  | Some c -> c
  | None ->
      let fields =
        List.filter_map
          (fun f ->
            if is_companion ctx f then None
            else Some (f.fname, init_type ctx f.ftype, None, None, [], loc0))
          (Option.value ~default:[] ci.cfields)
      in
      let c =
        Cil_const.mkCompInfo true (fresh_name ctx ("p2a_init_" ^ ci.cname)) (fun _ -> Some fields) []
      in
      Hashtbl.add ctx.init_comps ci.ckey c;
      ctx.init_comptags <- GCompTag (c, loc0) :: ctx.init_comptags;
      c

let init_field ctx (f : fieldinfo) =
  let c = init_comp ctx f.fcomp in
  match List.find_opt (fun g -> g.fname = f.fname) (Option.value ~default:[] c.cfields) with
  | Some g -> g
  | None -> assert false

(* The state offset of an output offset (its indices translated already). *)
let rec init_offset ctx = function
  | NoOffset -> NoOffset
  | Index (e, o) -> Index (copy e, init_offset ctx o)
  | Field (f, o) -> Field (init_field ctx f, init_offset ctx o)

(* The state of the left value [x off'] of a checked variable, [off'] an
   output offset. *)
let init_lval ctx sv off' = (Var sv, init_offset ctx off')

(* The call an uninitialised read makes: reach_error() in the normal mode
   (the input's own renamed, see [run]), otherwise the safety mode's
   violation of uninit-read (its split marker __p2a_violation_uninit_read,
   reach_error with the reach-error markers, the end of the execution in
   --assume-safety). *)
let uninit_violation ctx loc =
  match ctx.safety with
  | None ->
      let f =
        match ctx.uninit_marker with
        | Some f -> f
        | None ->
            let f = declare_function ctx "reach_error" Cil_const.voidType [] in
            Hashtbl.replace ctx.roles f.vid "marker";
            ctx.uninit_marker <- Some f;
            f
      in
      Call (None, Var f, [], loc)
  | Some _ -> violation ctx Uninit_read loc

(* The loop counter of state writes at [depth] in [fd]. *)
let init_counter ctx fd depth =
  match Hashtbl.find_opt ctx.init_counters (fd.svar.vid, depth) with
  | Some v -> v
  | None ->
      let v = fresh_local ctx fd "p2a_k" ity in
      Hashtbl.add ctx.init_counters (fd.svar.vid, depth) v;
      v

(* The statements that set every scalar of the state left value [lv] (of
   state type [t]) to [c]. *)
let rec init_fill ctx fd ?(depth = 0) lv t c =
  match Ast_types.unroll_node t with
  | TArray (t', len) ->
      let k = init_counter ctx fd depth in
      Cil.mkForIncr ~iter:k ~first:(iconst 0) ~stopat:(iconst (Cil.lenOfArray len))
        ~incr:(iconst 1)
        ~body:(init_fill ctx fd ~depth:(depth + 1) (Cil.addOffsetLval (Index (Cil.evar k, NoOffset)) lv) t' c)
        ()
  | TComp ci ->
      List.concat_map
        (fun f -> init_fill ctx fd ~depth (Cil.addOffsetLval (Field (f, NoOffset)) lv) f.ftype c)
        (Option.value ~default:[] ci.cfields)
  | _ -> [ stmt (Set (lv, Cil.mkCast ~newt:Cil_const.ucharType (iconst c), loc0)) ]

(* p2a_uninit_check(s): an uninitialised read when the state s is 0. *)
let init_check_fn ctx =
  match ctx.init_check with
  | Some f -> f
  | None ->
      let fd = Cil.emptyFunction (fresh_name ctx "p2a_uninit_check") in
      Cil.setReturnType fd Cil_const.voidType;
      let s = Cil.makeFormalVar fd "s" Cil_const.ucharType in
      fd.sbody.bstmts <-
        [ if_stmt (mk (BinOp (Eq, Cil.mkCast ~newt:ity (Cil.evar s), iconst 0, ity)))
            [ stmt (uninit_violation ctx loc0) ] [];
          Cil.mkStmt ~valid_sid:true (Return (None, loc0)) ];
      add_helper ctx fd;
      ctx.init_check <- Some fd.svar;
      fd.svar

(* p2a_uninit_check_S(v), for the state structure S of a structure read
   whole: an uninitialised read when no scalar of v is written. *)
(* The name of the structure a state structure is the state of. *)
let init_comp_base c =
  let p = "p2a_init_" in
  let n = String.length p in
  if String.length c.cname > n && String.sub c.cname 0 n = p then
    String.sub c.cname n (String.length c.cname - n)
  else c.cname

let init_struct_check_fn ctx c =
  match Hashtbl.find_opt ctx.init_struct_checks c.ckey with
  | Some f -> f
  | None ->
      let fd = Cil.emptyFunction (fresh_name ctx ("p2a_uninit_check_" ^ init_comp_base c)) in
      Cil.setReturnType fd Cil_const.voidType;
      let v = Cil.makeFormalVar fd "v" (Cil_const.mk_tcomp c) in
      (* w: some scalar is written; one return, the front end's normal form *)
      let w = fresh_local ctx fd "w" ity in
      let rec any lv t =
        match Ast_types.unroll_node t with
        | TArray (t', len) ->
            let k = fresh_local ctx fd "k" ity in
            Cil.mkForIncr ~iter:k ~first:(iconst 0) ~stopat:(iconst (Cil.lenOfArray len))
              ~incr:(iconst 1)
              ~body:(any (Cil.addOffsetLval (Index (Cil.evar k, NoOffset)) lv) t')
              ()
        | TComp ci ->
            List.concat_map
              (fun f -> any (Cil.addOffsetLval (Field (f, NoOffset)) lv) f.ftype)
              (Option.value ~default:[] ci.cfields)
        | _ -> [ if_stmt (Cil.mkCast ~newt:ity (mk (Lval lv))) [ stmt (Set (Cil.var w, iconst 1, loc0)) ] [] ]
      in
      fd.sbody.bstmts <-
        (stmt (Set (Cil.var w, iconst 0, loc0)) :: any (Cil.var v) (Cil_const.mk_tcomp c))
        @ [ if_stmt (mk (BinOp (Eq, Cil.evar w, iconst 0, ity))) [ stmt (uninit_violation ctx loc0) ] [];
            Cil.mkStmt ~valid_sid:true (Return (None, loc0)) ];
      add_helper ctx fd;
      Hashtbl.add ctx.init_struct_checks c.ckey fd.svar;
      fd.svar

(* p2a_init_ones_S(): the state of a structure every scalar of which is
   written (a value that comes from no checked variable). *)
let init_ones_fn ctx c =
  match Hashtbl.find_opt ctx.init_ones c.ckey with
  | Some f -> f
  | None ->
      let t = Cil_const.mk_tcomp c in
      let fd = Cil.emptyFunction (fresh_name ctx ("p2a_init_ones_" ^ init_comp_base c)) in
      Cil.setReturnType fd t;
      let r = fresh_local ctx fd "r" t in
      fd.sbody.bstmts <-
        init_fill ctx fd (Cil.var r) t 1
        @ [ Cil.mkStmt ~valid_sid:true (Return (Some (Cil.evar r), loc0)) ];
      add_helper ctx fd;
      Hashtbl.add ctx.init_ones c.ckey fd.svar;
      fd.svar

let byte_array ctx name =
  let v =
    Cil.makeGlobalVar (fresh_name ctx name)
      (Cil_const.mk_tarray Cil_const.ucharType (Some (iconst ctx.size)))
  in
  Hashtbl.replace ctx.roles v.vid "generated";
  ctx.helpers <- GVar (v, { init = None }, loc0) :: ctx.helpers;
  v

let int_array ctx name role =
  let v = Cil.makeGlobalVar (fresh_name ctx name) (Cil_const.mk_tarray ity (Some (iconst ctx.size))) in
  Hashtbl.replace ctx.roles v.vid role;
  ctx.helpers <- GVar (v, { init = None }, loc0) :: ctx.helpers;
  v

let shadow_arrays ctx info =
  match info.shadow_arrays with
  | Some p -> p
  | None ->
      let k = info.reg.rid in
      let p =
        ( int_array ctx (Printf.sprintf "p2a_mem%d__base" k) "shadow",
          int_array ctx (Printf.sprintf "p2a_mem%d__len" k) "shadow" )
      in
      info.shadow_arrays <- Some p;
      p

(* The block table of a region: at the first index of every block, its kind
   (kind_static .. kind_heap; 0 at every other index), the cells it occupies
   (at least one, so that blocks never share a first index) and whether it is
   released. The allocator writes the first two; the blocks lie one after the
   other from index 1, so the blocks below the next free index are
   enumerated by stepping by their lengths. *)
let block_table ctx info =
  match info.table with
  | Some p -> p
  | None ->
      let k = info.reg.rid in
      let p =
        ( byte_array ctx (Printf.sprintf "p2a_mem%d__kind" k),
          int_array ctx (Printf.sprintf "p2a_mem%d__blen" k) "generated",
          byte_array ctx (Printf.sprintf "p2a_mem%d__freed" k) )
      in
      info.table <- Some p;
      p

let freed_array ctx info =
  let _, _, f = block_table ctx info in
  f

let uchar_one = Cil.mkCast ~newt:Cil_const.ucharType (iconst 1)
let bin op a b = mk (BinOp (op, a, b, ity))
let aidx a i = (Var a, Index (i, NoOffset))
let rd a i = mk (Lval (aidx a i))

(* p2a_heap_live: the number of heap blocks (kind_heap) allocated and not
   released, over all regions.  The allocator counts a heap block in, a
   successful release (free, and realloc's release of the old block) counts
   it out; nothing else allocates or releases a heap block, so the count is
   exactly the number of heap blocks whose released flag is 0.  It is a
   64-bit unsigned integer: a count that wrapped would need 2^64 live blocks,
   more than an address space of 64 bits holds distinct non-null addresses.
   The end checks read it: 0 means no heap block is live, so nothing is left
   unreleased (memcleanup) and nothing is unreachable (memtrack), and the walk
   over the block tables, whose invariant needs a fact about every table
   cell, is not needed. *)
let heap_live ctx =
  match ctx.heap_live with
  | Some v -> v
  | None ->
      let v = Cil.makeGlobalVar (fresh_name ctx "p2a_heap_live") ulltype in
      Hashtbl.replace ctx.roles v.vid "generated";
      ctx.helpers <- GVar (v, { init = None }, loc0) :: ctx.helpers;
      ctx.heap_live <- Some v;
      v

let heap_live_step ctx op =
  let v = heap_live ctx in
  Set (Cil.var v, mk (BinOp (op, Cil.evar v, Cil.kinteger ~loc:loc0 IULongLong 1, ulltype)), loc0)

(* The comparisons of an index with the length N of a region's array (and of
   the atexit table, which has the same length). With --unbounded-regions an
   array has no length: every index is below it, so the comparison is not
   emitted. [below_size] is [None] for "always", [at_or_above_size] [None]
   for "never". *)
let below_size ctx e = if ctx.unbounded then None else Some (bin Lt e (iconst ctx.size))
let at_or_above_size ctx e = if ctx.unbounded then None else Some (bin Ge e (iconst ctx.size))

(* [th] when the index [e] is below the length. *)
let when_below ctx e th = match below_size ctx e with None -> th | Some c -> [ if_stmt c th [] ]

(* [held_step ctx info b op]: the count of carried values of block [b] of
   heap region [info] moves by one ([PlusA] or [MinusA]); nothing for a
   region without the count, or for [b] = 0 (NULL). Every increment is
   matched by one decrement on every path that continues: the increment is
   made in the same atomic step as the one that leaves the temporary the
   only holder, and the decrement right after the write that hands the value
   on (or after the call, when the result is dropped). A count above 0 makes
   the block a root of the memtrack check, so a decrement made late only
   delays a report, which a later check still makes: a block lost stays
   lost. *)
let held_step ctx info b op =
  match info.held with
  | None -> []
  | Some h ->
      [ if_stmt
          (bin Gt (copy b) (iconst 0))
          (when_below ctx (copy b)
             [ stmt (Set (aidx h (copy b), bin op (rd h (copy b)) (iconst 1), loc0)) ])
          [] ]

(* [unheld info b body]: [body] when block [b] of [info] carries no value
   (see [held_step]); [body] itself for a region without the count. *)
let unheld info b body =
  match info.held with
  | None -> body
  | Some h -> [ if_stmt (bin Eq (rd h (copy b)) (iconst 0)) body [] ]

(* The loop over the blocks of a region below its next free index: [body b]
   for each block's first index b. The table never reaches past the array:
   the walk stops there (an allocation beyond it is caught at its first
   access); an unbounded array has no end to stop at. *)
let blocks_loop ?from ctx info fd body =
  (* the first block starts at the region's first index, which is past 1 in
     a region whose blocks are aligned *)
  let from = match from with Some f -> f | None -> iconst info.align in
  let _, blen, _ = block_table ctx info in
  let b = fresh_local ctx fd "p2a_b" ity in
  Cil.mkFor
    ~start:[ stmt (Set (Cil.var b, from, loc0)) ]
    ~guard:(bin Lt (Cil.evar b) (Cil.evar info.free))
    ~next:[ stmt (Set (Cil.var b, bin PlusA (Cil.evar b) (rd blen (Cil.evar b)), loc0)) ]
    ~body:
      ((match at_or_above_size ctx (Cil.evar b) with
        | Some c -> [ if_stmt c [ Cil.mkStmt ~valid_sid:true (Break loc0) ] [] ]
        | None -> [])
       @ body (Cil.evar b))
    ()

(* p2a_release_allocaK(from): the alloca blocks (and variable-length
   arrays) from index [from] on are released, [from] being the next free index
   when the function that allocated them was entered: called as it returns,
   which ends their lifetime. *)
let release_alloca_fn ctx info =
  match info.release_alloca with
  | Some f -> f.svar
  | None ->
      let kind, _, freed = block_table ctx info in
      let fd =
        Cil.emptyFunction (fresh_name ctx (Printf.sprintf "p2a_release_alloca%d" info.reg.rid))
      in
      Cil.setReturnType fd Cil_const.voidType;
      let from = Cil.makeFormalVar fd "from" ity in
      fd.sbody.bstmts <-
        blocks_loop ~from:(Cil.evar from) ctx info fd (fun b ->
            [ if_stmt
                (bin Eq (Cil.mkCast ~newt:ity (rd kind b)) (iconst kind_alloca))
                [ stmt (Set (aidx freed (copy b), uchar_one, loc0)) ]
                [] ]);
      add_helper ctx fd;
      info.release_alloca <- Some fd;
      fd.svar

(* p2a_release_vlaK(i): the variable-length array whose block starts at i is
   released, at the end of its scope. *)
let release_vla_fn ctx info =
  match info.release_vla with
  | Some f -> f.svar
  | None ->
      let _, _, freed = block_table ctx info in
      let fd =
        Cil.emptyFunction (fresh_name ctx (Printf.sprintf "p2a_release_vla%d" info.reg.rid))
      in
      Cil.setReturnType fd Cil_const.voidType;
      let i = Cil.makeFormalVar fd "i" ity in
      fd.sbody.bstmts <-
        [ if_stmt (bin Gt (Cil.evar i) (iconst 0))
            (when_below ctx (Cil.evar i) [ stmt (Set (aidx freed (Cil.evar i), uchar_one, loc0)) ])
            [] ];
      add_helper ctx fd;
      info.release_vla <- Some fd;
      fd.svar

(* Can a block of the region be read after its release, so that an access
   must also check that its block is not released? A heap block that a call
   of free or realloc may release, a variable-length array and an
   address-taken local declared in a nested block (each at the end of its
   scope) are released while the function that holds the pointer still runs;
   a heap block no such call can reach is never released. An alloca block,
   and an address-taken local of the function's outermost block or a
   parameter, is released when the function returns, and a pointer to it
   outlives that function only
   when it is stored where the function's frame does not hold it: in a cell
   of any region (a pointer into the region in memory, which the region's
   class reaches as some region's successor), in a global variable, or as a
   function's result. When none of these holds, no execution reads a
   released block, and the check of the released flag can be left out: the
   flags are not read by an access (and under --assume-safety, where nothing
   else reads them, not written either: [released_flag_read]). The test is on
   the points-to classes, which over-approximate, so it errs towards keeping
   the check. *)
(* The regions a call of free or realloc may release a block of: those its
   pointer argument may point into. A heap block of any other region is never
   released. *)
let released_regions st regs file =
  let tbl = Hashtbl.create 8 in
  let v =
    object
      inherit Visitor.frama_c_inplace

      method! vinst i =
        (match i with
         | Call (_, Var f, p :: _, _) | Local_init (_, ConsInit (f, p :: _, _), _)
           when List.mem f.vname [ "free"; "realloc" ] && not (PointsTo.is_defined f) -> (
             match Regions.find regs (PointsTo.ptee st p) with
             | Some reg -> Hashtbl.replace tbl reg.Regions.rid ()
             | None -> ())
         | _ -> ());
        Cil.SkipChildren
    end
  in
  Visitor.visitFramacFileSameGlobals v file;
  tbl

(* The local variables declared in a block nested in their function's body:
   an object among them has its block released when that block ends, while
   the function still runs. *)
let inner_scope_locals file =
  let tbl = Hashtbl.create 8 in
  let rec block ~top b =
    if not top then List.iter (fun v -> Hashtbl.replace tbl v.vid ()) b.blocals;
    List.iter
      (fun s ->
        match s.skind with
        | If (_, b1, b2, _) -> block ~top:false b1; block ~top:false b2
        | Loop (_, b', _, _, _) | Switch (_, b', _, _) | Block b' -> block ~top:false b'
        | _ -> ())
      b.bstmts
  in
  List.iter (function GFun (fd, _) -> block ~top:true fd.sbody | _ -> ()) file.globals;
  tbl

(* Can a pointer into region [reg] outlive the function that holds it: is
   one stored in a cell of any region (some region's successor is [reg]), in
   a global variable, or returned by a function? *)
let pointers_escape st (regs : Regions.t) file (reg : Regions.region) =
  let k = PointsTo.find reg.rep in
  let into n =
    match (PointsTo.find n).pt with Some p -> PointsTo.find p == k | None -> false
  in
  List.exists (fun (r : Regions.region) -> into r.rep) regs.list
  || Hashtbl.fold (fun _ n acc -> acc || into n) st.PointsTo.rets false
  || List.exists
       (function
         | GVar (vi, _, _) | GVarDecl (vi, _) -> (
             match Hashtbl.find_opt st.PointsTo.vars vi.vid with Some n -> into n | None -> false)
         | _ -> false)
       file.globals

let may_read_released ctx info =
  let released_in_scope =
    Hashtbl.mem ctx.heap_released info.reg.rid
    || List.exists
         (function
           | Regions.Alloc site -> site.PointsTo.allocator = "__fc_vla_alloc"
           | Regions.Var v -> Hashtbl.mem ctx.inner_locals v.vid)
         info.reg.objects
  in
  let released_at_return =
    List.exists
      (function
        | Regions.Alloc site -> List.mem site.PointsTo.allocator [ "alloca"; "__builtin_alloca" ]
        | Regions.Var v -> not v.vglob)
      info.reg.objects
  in
  released_in_scope
  || (released_at_return && pointers_escape ctx.st ctx.regs (Ast.get ()) info.reg)

(* Does anything read a released flag of the region? Writing one is otherwise
   a dead store, and the marking can be left out: the output then behaves as
   before at every step, since the flags enter no condition. In
   --assume-safety the readers are the access check, which reads them only
   under [may_read_released], and the checked release (free, realloc), whose
   regions [may_read_released] covers as released in scope; the end checks,
   which read every flag, exist only in --memory-safety and --memory-cleanup,
   where the flags are always kept. Leaving the marking out matters to a
   termination prover: releasing the alloca blocks as a function returns is a
   loop over the block table whose termination rests on every block length
   being positive, a fact about array contents that a function with no such
   loop never needs. *)
let released_flag_read ctx info =
  match info.flag_read with
  | Some r -> r
  | None ->
      let r = ctx.safety <> Some Assume_safety || may_read_released ctx info in
      info.flag_read <- Some r;
      r

(* p2a_checkK(i, w, base, len): the w cells at i lie in the block [base,
   base + len), and the block is not released (checked only where a block
   of the region may be read after its release, [may_read_released]). The
   block's first index is checked to be in the array before it is used. *)
let check_fn ctx info =
  match info.check with
  | Some f -> f.svar
  | None ->
      let fd = Cil.emptyFunction (fresh_name ctx (Printf.sprintf "p2a_check%d" info.reg.rid)) in
      Cil.setReturnType fd Cil_const.voidType;
      let i = Cil.makeFormalVar fd "i" ity in
      let w = Cil.makeFormalVar fd "w" ity in
      let b = Cil.makeFormalVar fd "base" ity in
      let l = Cil.makeFormalVar fd "len" ity in
      let v = Cil.evar in
      let bin op a b = mk (BinOp (op, a, b, ity)) in
      let off = bin MinusA (v i) (v b) in
      let conds =
        [ bin Lt (v b) (iconst 0) ]
        @ Option.to_list (at_or_above_size ctx (v b))
        @ [ bin Lt off (iconst 0);
          bin Gt (bin PlusA (bin MinusA (v i) (v b)) (v w)) (v l) ]
        @
        if may_read_released ctx info then
          [ mk (Lval (Var (freed_array ctx info), Index (v b, NoOffset))) ]
        else []
      in
      fd.sbody.bstmts <- violation_if_any ctx Valid_deref conds [];
      add_helper ctx fd;
      info.check <- Some fd;
      fd.svar

(* p2a_freeK(i, base): release of the block whose pointer is i, with shadow
   base. NULL is a no-op; otherwise i must be the start of a block an
   allocator returned that is not yet released. *)
let release_fn ctx info =
  match info.release with
  | Some f -> f.svar
  | None ->
      let kind, _, freed = block_table ctx info in
      let fd = Cil.emptyFunction (fresh_name ctx (Printf.sprintf "p2a_free%d" info.reg.rid)) in
      Cil.setReturnType fd Cil_const.voidType;
      let i = Cil.makeFormalVar fd "i" ity in
      let b = Cil.makeFormalVar fd "base" ity in
      let v = Cil.evar in
      let bin op a b = mk (BinOp (op, a, b, ity)) in
      let cell a = (Var a, Index (v b, NoOffset)) in
      let bad =
        [ bin Ne (v i) (v b); bin Lt (v b) (iconst 0) ]
        @ Option.to_list (at_or_above_size ctx (v b))
        @ [ bin Ne (Cil.mkCast ~newt:ity (mk (Lval (cell kind)))) (iconst kind_heap);
          mk (Lval (cell freed)) ]
      in
      fd.sbody.bstmts <-
        [ if_stmt (bin Ne (v i) (iconst 0))
            (violation_if_any ctx Valid_free bad
               (stmt (Set (cell freed, Cil.mkCast ~newt:Cil_const.ucharType (iconst 1), loc0))
                :: (if ctx.count_heap then [ stmt (heap_live_step ctx MinusA) ] else [])))
            [] ];
      add_helper ctx fd;
      info.release <- Some fd;
      fd.svar

(* p2a_check_index(j, n): 0 <= j < n, for a subscript of an array that is not
   in a region. *)
let check_index_fn ctx =
  match ctx.check_index with
  | Some f -> f
  | None ->
      let fd = Cil.emptyFunction (fresh_name ctx "p2a_check_index") in
      Cil.setReturnType fd Cil_const.voidType;
      let j = Cil.makeFormalVar fd "j" lltype in
      let n = Cil.makeFormalVar fd "n" lltype in
      let bin op a b = mk (BinOp (op, a, b, ity)) in
      fd.sbody.bstmts <-
        violation_if_any ctx Valid_deref
          [ bin Lt (Cil.evar j) (Cil.kinteger ~loc:loc0 ILongLong 0);
            bin Ge (Cil.evar j) (Cil.evar n) ]
          [];
      add_helper ctx fd;
      ctx.check_index <- Some fd.svar;
      fd.svar

(* A byte region stores its cells as bytes. A float or a double in one is
   read and written through the integer of its width and the reinterpretation
   functions (see [accessors]); a long double has no such function (eighty
   bits of value and padding after them, whose bytes the consumers do not
   define), so a byte region that holds an object, or is accessed at a type,
   with a long double leaf is refused. A typed region keeps floating-point
   cells as values of their own type, which the transformation only copies. *)
let refuse_long_doubles_in_byte_regions (regs : Regions.t) =
  List.iter
    (fun (reg : Regions.region) ->
      match reg.kind with
      | Regions.Typed _ -> ()
      | Regions.Byte why ->
          let objects =
            List.filter_map
              (function Regions.Var v -> Some v.vtype | Regions.Alloc _ -> None)
              reg.objects
          in
          if List.exists (fun t -> Fragment.has_long_double (Hashtbl.create 4) t) (objects @ reg.cell_types)
          then
            unsupported
              "long-double-in-byte-region: region %d holds a long double and is a \
               byte region (%s)"
              reg.rid why)
    regs.list

(* ---- byte regions ---- *)

(* Byte-region scalars: the type a scalar is read and written as. *)
let scalar_tag t =
  let of_ikind = function
    | IBool -> "bool" | IChar -> "char" | ISChar -> "schar" | IUChar -> "uchar"
    | IInt -> "int" | IUInt -> "uint" | IShort -> "short" | IUShort -> "ushort"
    | ILong -> "long" | IULong -> "ulong" | ILongLong -> "llong"
    | IULongLong -> "ullong"
    | IInt128 | IUInt128 -> not_implemented "a 128-bit integer in a byte region"
  in
  match Ast_types.unroll_node t with
  | TPtr _ -> Some (of_ikind (ptr_kind ()), !ptr_type)
  | TInt ik -> Some (of_ikind ik, Cil_const.mk_tint ik)
  | TEnum ei -> Some (of_ikind ei.ekind, Cil_const.mk_tint ei.ekind)
  | TFloat ((FFloat | FFloat32) as k) -> Some ("float", Cil_const.mk_tfloat k)
  | TFloat ((FDouble | FFloat64) as k) -> Some ("double", Cil_const.mk_tfloat k)
  | TFloat FLongDouble -> unsupported "long-double-in-byte-region: a long double in a byte region"
  | _ -> None

(* The load and store functions of a byte region for scalar type [t]:
   [p2a_loadK_t(i)] assembles the value from the bytes at i, least significant
   first; [p2a_storeK_t(i, v)] splits it back. The bytes are combined in an
   unsigned long long, and the conversions between it and the scalar type are
   the C conversions: to an unsigned type modulo 2^w, to a signed type the
   two's-complement reinterpretation gcc defines.  A float or a double is
   not converted but reinterpreted: the load passes the unsigned integer of
   its width to [__p2a_b2f_N] and the store takes [__p2a_f2b_N] of the value
   (see [Fragment.float_bits_functions]), the IEEE 754 binary32 or binary64
   encoding, which is the representation in memory on the x86 machines. *)
let accessors ctx info t =
  let tag, ty =
    match scalar_tag t with Some p -> p | None -> assert false
  in
  match Hashtbl.find_opt info.access tag with
  | Some p -> p
  | None ->
      let k = info.reg.rid in
      let n = size_bytes ctx t in
      let c256 = Cil.kinteger ~loc:loc0 IULongLong 256 in
      let cell j i = (Var info.arr, Index (add (Cil.evar i) (iconst j), NoOffset)) in
      let ld = Cil.emptyFunction (fresh_name ctx (Printf.sprintf "p2a_load%d_%s" k tag)) in
      Cil.setReturnType ld ty;
      let i = Cil.makeFormalVar ld "i" ity in
      let u = Cil.makeLocalVar ld "u" ulltype in
      let body = ref [ stmt (Set (Cil.var u, Cil.kinteger ~loc:loc0 IULongLong 0, loc0)) ] in
      for j = n - 1 downto 0 do
        body :=
          stmt
            (Set
               ( Cil.var u,
                 mk
                   (BinOp
                      ( PlusA,
                        mk (BinOp (Mult, Cil.evar u, copy c256, ulltype)),
                        mk (CastE (ulltype, mk (Lval (cell j i)))),
                        ulltype )),
                 loc0 ))
          :: !body
      done;
      (* with --wrap-integers the conversions that are reductions are written
         as such, so that the functions also mean their C meaning when
         integers are read as mathematical integers *)
      let kind_of ty =
        match Ast_types.unroll_node ty with
        | TInt IBool -> None
        | TInt ik -> Some (Cil.bitsSizeOfInt ik, Cil.isSigned ik)
        | _ -> None
      in
      let float_bits =
        match Ast_types.unroll_node ty with
        | TFloat (FFloat | FFloat32) -> Some (32, Cil_const.uintType)
        | TFloat (FDouble | FFloat64) -> Some (64, ulltype)
        | _ -> None
      in
      let result =
        match (float_bits, ctx.wrap, kind_of ty) with
        | Some (w, bt), _, _ ->
            (* the value is below 2^w: the conversion to the w-bit
               unsigned type is exact *)
            let f, _ = Fragment.float_bits_functions w in
            let b2f = declare_function ctx f ty [ ("b", bt) ] in
            let r = Cil.makeLocalVar ld "r" ty in
            [ stmt (Call (Some (Cil.var r), Var b2f, [ mk (CastE (bt, Cil.evar u)) ], loc0));
              Cil.mkStmt ~valid_sid:true (Return (Some (Cil.evar r), loc0)) ]
        | None, Some w, Some k ->
            let r = Cil.makeLocalVar ld "r" ty in
            [ stmt (Call (Some (Cil.var r), Var (w k), [ Cil.evar u ], loc0));
              Cil.mkStmt ~valid_sid:true (Return (Some (Cil.evar r), loc0)) ]
        | None, _, _ -> [ Cil.mkStmt ~valid_sid:true (Return (Some (mk (CastE (ty, Cil.evar u))), loc0)) ]
      in
      ld.sbody.bstmts <- List.rev !body @ result;
      let sf = Cil.emptyFunction (fresh_name ctx (Printf.sprintf "p2a_store%d_%s" k tag)) in
      Cil.setReturnType sf Cil_const.voidType;
      let i' = Cil.makeFormalVar sf "i" ity in
      let v = Cil.makeFormalVar sf "v" ty in
      let u' = Cil.makeLocalVar sf "u" ulltype in
      let first =
        match (float_bits, ctx.wrap, kind_of ty) with
        | Some (w, bt), _, _ ->
            let _, f = Fragment.float_bits_functions w in
            let f2b = declare_function ctx f bt [ ("v", ty) ] in
            let b = Cil.makeLocalVar sf "b" bt in
            [ Call (Some (Cil.var b), Var f2b, [ Cil.evar v ], loc0);
              Set (Cil.var u', mk (CastE (ulltype, Cil.evar b)), loc0) ]
        | None, Some w, Some _ -> [ Call (Some (Cil.var u'), Var (w (64, false)), [ Cil.evar v ], loc0) ]
        | None, _, _ -> [ Set (Cil.var u', mk (CastE (ulltype, Cil.evar v)), loc0) ]
      in
      let body = ref (List.rev_map stmt first) in
      for j = 0 to n - 1 do
        body :=
          stmt (Set (Cil.var u', mk (BinOp (Div, Cil.evar u', copy c256, ulltype)), loc0))
          :: stmt
               (Set
                  ( cell j i',
                    mk
                      (CastE
                         ( Cil_const.ucharType,
                           mk (BinOp (Mod, Cil.evar u', copy c256, ulltype)) )),
                    loc0 ))
          :: !body
      done;
      sf.sbody.bstmts <- List.rev !body;
      List.iter
        (fun fd ->
          Hashtbl.replace ctx.roles fd.svar.vid "generated";
          List.iter
            (fun v -> Hashtbl.replace ctx.roles v.vid "generated")
            (fd.sformals @ fd.slocals))
        [ ld; sf ];
      Hashtbl.add info.access tag (ld, sf);
      (ld, sf)

(* A one-byte scalar of a byte region is its cell itself: the load and store
   functions would assemble it from that one byte and split it back into it,
   so its reads and writes go to the cell directly, with the C conversions
   between the scalar's type and unsigned char the functions make (an
   unsigned char goes through unsigned long long and back unchanged). Not
   with --wrap-integers, whose functions write the conversions that are
   reductions explicitly. *)
let direct_byte ctx t =
  ctx.wrap = None
  && match scalar_tag t with Some _ -> size_bytes ctx t = 1 | None -> false

let byte_cell info i = (Var info.arr, Index (i, NoOffset))

let read_byte info t i loc =
  match scalar_tag t with
  | Some (_, ty) -> mk ~loc (CastE (ty, mk ~loc (Lval (byte_cell info i))))
  | None -> assert false

let write_byte info i v loc = Set (byte_cell info i, mk ~loc (CastE (Cil_const.ucharType, v)), loc)

(* Bit-fields of a byte region.  A bit-field occupies [width] bits from bit
   [shift] of the byte its offset names, over [nb] bytes; the bytes are
   least significant first, as the load and store functions read them, so
   the field is the value of those bytes divided by 2^shift modulo 2^width
   (gcc's layout on the little-endian x86 machine descriptions).  Written
   with division and remainder by powers of two, not shifts and masks: the
   consumers read integers mathematically (llvm2lts's Int modes), where these
   are what the bit operations compute on non-negative values. *)
let bit_place ctx f =
  let c = layout_comp ctx f.fcomp in
  let g =
    match c.cfields with
    | Some fs -> List.find (fun g -> g.fname = f.fname) fs
    | None -> assert false
  in
  let off, width = Cil.fieldBitsOffset g in
  let shift = off mod 8 in
  (shift, width, (shift + width + 7) / 8)

let ull z = Cil.kinteger64 ~loc:loc0 ~kind:IULongLong z
let pow2 k = Z.shift_left Z.one k

(* The bit-field the last field of a left value is, if it is one. *)
let last_bitfield (_, off) =
  let rec last = function
    | Field (f, NoOffset) -> Some f
    | Field (_, o) | Index (_, o) -> last o
    | NoOffset -> None
  in
  match last off with Some f when f.fbitfield <> None -> Some f | _ -> None

(* [u := the nb bytes from i] *)
let gather_bytes info i nb u loc =
  Set (u, ull Z.zero, loc)
  :: List.init nb (fun k ->
         let j = nb - 1 - k in
         Set
           ( u,
             mk
               (BinOp
                  ( PlusA,
                    mk (BinOp (Mult, mk (Lval u), ull (Z.of_int 256), ulltype)),
                    mk (CastE (ulltype, mk (Lval (byte_cell info (add (copy i) (iconst j)))))),
                    ulltype )),
             loc ))

(* The instructions reading bit-field [f] at byte [i] into a temporary, and
   the value: the field's bits, sign-extended for a signed field. *)
(* In a program that creates threads, an access to a byte region that is not
   one call of a generated function (a structure copied scalar by scalar, a
   bit-field gathered from its bytes) would be several steps where the input
   has one, and is refused. *)
let byte_aggregate_refused ctx t =
  if ctx.threaded then
    unsupported "concurrency: %a copied whole through a byte region in a program that creates threads \
                 (several steps where the input has one)" Cil_datatype.Typ.pretty t

let byte_bitfield_refused ctx f =
  if ctx.threaded then
    unsupported "concurrency: the bit-field %s accessed in a byte region in a program that creates \
                 threads (several steps where the input has one)" f.fname

let load_bitfield ctx info i f loc =
  byte_bitfield_refused ctx f;
  let shift, width, nb = bit_place ctx f in
  let u = Cil.var (temp ctx ulltype) in
  let ins =
    gather_bytes info i nb u loc
    @ [ Set (u, mk (BinOp (Div, mk (Lval u), ull (pow2 shift), ulltype)), loc);
        Set (u, mk (BinOp (Mod, mk (Lval u), ull (pow2 width), ulltype)), loc) ]
  in
  let ft = Ast_types.unroll f.ftype in
  let signed = match Ast_types.unroll_node ft with TInt k -> Cil.isSigned k | TEnum ei -> Cil.isSigned ei.ekind | _ -> false in
  let ll = Cil_const.longLongType in
  let value =
    if signed then
      (* u - 2^width when the sign bit, bit width-1, is set *)
      mk ~loc
        (CastE
           ( ft,
             mk
               (BinOp
                  ( MinusA,
                    mk (CastE (ll, mk (Lval u))),
                    mk
                      (CastE
                         ( ll,
                           mk
                             (BinOp
                                ( Mult,
                                  mk (BinOp (Div, mk (Lval u), ull (pow2 (width - 1)), ulltype)),
                                  ull (pow2 width),
                                  ulltype )) )),
                    ll )) ))
    else mk ~loc (CastE (ft, mk (Lval u)))
  in
  (ins, value)

(* The output left value of the cell at index [i] (then [rest]) of a typed
   region: its array's element, or the scalar that holds the region's one
   cell (--scalar-cells, where every access is to that cell). *)
let cell_lval ctx info i rest =
  match Hashtbl.find_opt ctx.scalar_cells info.reg.rid with
  | Some (c, _) -> (Var c, rest)
  | None -> (Var info.arr, Index (i, rest))

(* The functions that open and close an atomic region of the consumer. *)
let atomic_markers ctx =
  ( declare_function ctx "__VERIFIER_atomic_begin" Cil_const.voidType [],
    declare_function ctx "__VERIFIER_atomic_end" Cil_const.voidType [] )

(* ---- expressions and left values ---- *)

(* An expression of the input translated and made an int. The translation of a
   pointer is already an int; the type that decides whether a cast is needed
   is the input's, since the types of the variables are rewritten only at the
   end ([Cil.typeOf] on a translated expression would still see pointers). *)

(* --uninit=check: the check of a read of the input left value (host, off)
   whose output offset is [off']: the state of a scalar must be written,
   and a structure read whole must have some scalar written (C11 leaves the
   read of an uninitialised object undefined, and a structure is read as one
   object). Nothing for a variable that is not checked, or whose read every
   path writes before (see [elided]). *)
let init_read ctx (host, off) off' loc =
  match host with
  | Var v -> (
      match tracked ctx v with
      | Some _ when Hashtbl.mem ctx.elided (ctx.cur_sid, v.vid) ->
          ctx.uninit_elided <- (Option.fold ~none:"" ~some:(fun fd -> fd.svar.vname) ctx.cur_fd, loc, v.vname)
                               :: ctx.uninit_elided
      | Some sv -> (
          let state = mk ~loc (Lval (init_lval ctx sv off')) in
          match Ast_types.unroll_node (Cil.typeOfLval (host, off)) with
          | TComp ci when ci.cstruct ->
              emit ctx (Call (None, Var (init_struct_check_fn ctx (init_comp ctx ci)), [ state ], loc))
          | TArray _ -> ()
          | _ -> emit ctx (Call (None, Var (init_check_fn ctx), [ state ], loc)))
      | _ -> ())
  | Mem _ -> ()

let rec to_int ctx e =
  let e' = tr_exp ctx e in
  match Ast_types.unroll_node (Cil.typeOf e) with
  | TPtr _ | TArray _ | TInt IInt -> e'
  | _ -> mk ~loc:e.eloc (CastE (ity, e'))

and tr_offset ctx = function
  | NoOffset -> NoOffset
  | Field (f, off) -> Field (f, tr_offset ctx off)
  | Index (e, off) -> Index (tr_exp ctx e, tr_offset ctx off)

(* [base ⊕ off] for a value of type [t] at index [base]. In a typed region the
   array indices select a cell and what remains is the path inside the cell
   (returned translated and as in the input); in a byte region the whole
   offset is a byte displacement. *)
and linearize ctx info base t off =
  match (Ast_types.unroll_node t, off) with
  | _, NoOffset -> (base, NoOffset, NoOffset)
  | TArray (t', _), Index (j, off') ->
      let j = scale (to_int ctx j) (units ctx info t') in
      linearize ctx info (add base j) t' off'
  | TComp ci, Field (f, off') when info.byte ->
      linearize ctx info (add base (iconst (field_offset ctx ci f))) f.ftype off'
  | _, off ->
      if info.byte then assert false;
      (base, tr_offset ctx off, off)

(* The region, the index and the in-cell path of a left value that lies in a
   region; [None] for a variable that is not an object. *)
and address ctx (host, off) =
  match host with
  | Var vi when is_object ctx vi ->
      let info = info_of_var ctx vi in
      let i, rest, rest_in = linearize ctx info (base_index ctx vi) vi.vtype off in
      Some (info, i, rest, rest_in)
  | Var _ -> None
  | Mem e -> (
      match (info_of_exp ctx e, Ast_types.unroll_node (Cil.typeOf e)) with
      | Some info, TPtr t ->
          let i, rest, rest_in = linearize ctx info (ptr_index ctx info e) t off in
          Some (info, i, rest, rest_in)
      | None, _ -> not_implemented "a dereference of a pointer that is always NULL"
      | Some _, _ -> assert false)

(* The index of the cell the pointer [e] of [info] points to.  Where a
   pointer holds its index this is its value; where it holds an address the
   index is computed back from it, except for the forms whose index is known
   without the address: the address of an object, and a step from such a
   pointer (the steps are then in cells, with no division). *)
and ptr_index ctx info e =
  if info.addr = None then to_int ctx e
  else
    match e.enode with
    | CastE (_, e') when Ast_types.is_ptr (Cil.typeOf e') || Ast_types.is_array (Cil.typeOf e') ->
        ptr_index ctx info e'
    | BinOp (((PlusPI | MinusPI) as op), p, k, _) ->
        let op = if op = PlusPI then PlusA else MinusA in
        let k = scale ~loc:e.eloc (to_int ctx k) (step_cells ctx p) in
        mk ~loc:e.eloc (BinOp (op, ptr_index ctx info p, k, ity))
    | (AddrOf lv | StartOf lv)
      when not (Hashtbl.mem ctx.st.exempt e.eid || Hashtbl.mem ctx.st.pthread_objects e.eid) -> (
        match address ctx lv with
        | Some (_, i, NoOffset, _) -> i
        | _ -> assert false (* as in [tr_exp] *))
    | _ -> to_index info (tr_exp ctx e)

(* A left value that is a C left value of the output (a variable or a typed
   region's cell). *)
and tr_lval ctx ((host, off) as lv) =
  match address ctx lv with
  | Some (info, i, rest, _) ->
      if info.byte then assert false;
      cell_lval ctx info i rest
  | None -> (host, tr_offset ctx off)

(* The value of a left value of type [t] at byte index [i]: loaded into a
   temporary by instructions queued before the current one. *)
and load_bytes ctx info i t loc =
  match scalar_tag t with
  | Some _ when direct_byte ctx t -> read_byte info t i loc
  | Some (_, ty) ->
      let tmp = temp ctx ty in
      let ld, _ = accessors ctx info t in
      emit ctx (Call (Some (Cil.var tmp), Var ld.svar, [ i ], loc));
      mk ~loc (Lval (Cil.var tmp))
  | None ->
      byte_aggregate_refused ctx t;
      let tmp = temp ctx (tr_type t) in
      List.iter (emit ctx) (copy_in ctx info i t (Cil.var tmp) loc);
      mk ~loc (Lval (Cil.var tmp))

(* Instructions that load an aggregate of type [t] at byte index [i] into the
   output left value [dst], scalar by scalar. *)
and copy_in ctx info i t dst loc =
  match Ast_types.unroll_node t with
  | TComp ci when ci.cstruct ->
      List.concat_map
        (fun f ->
          let i_f = add (copy i) (iconst (field_offset ctx ci f)) in
          if is_companion ctx f && byte_shadows ctx info then []
          else if f.fbitfield <> None && f.fname = Cil.missingFieldName then
            [] (* an unnamed bit-field is padding: no value to copy *)
          else if f.fbitfield <> None then begin
            let ins, v = load_bitfield ctx info i_f f loc in
            ins @ [ Set (Cil.addOffsetLval (Field (f, NoOffset)) dst, v, loc) ]
          end
          else
          copy_in ctx info i_f f.ftype (Cil.addOffsetLval (Field (f, NoOffset)) dst) loc
          @
          (* the shadows of a pointer field come from the parallel arrays,
             not from the companion bytes (see [byte_shadows]) *)
          match companions_of ctx f with
          | Some (fb, fl) when byte_shadows ctx info ->
              let rec reads i t cb cl =
                match Ast_types.unroll_node t with
                | TArray (t', len) ->
                    List.concat
                      (List.init (Cil.lenOfArray len) (fun j ->
                           let at o = Cil.addOffsetLval (Index (iconst j, NoOffset)) o in
                           reads (add (copy i) (iconst (j * size_bytes ctx t'))) t' (at cb) (at cl)))
                | _ ->
                    let sb, sl = shadow_arrays ctx info in
                    [ Set (cb, mk (Lval (Var sb, Index (copy i, NoOffset))), loc);
                      Set (cl, mk (Lval (Var sl, Index (copy i, NoOffset))), loc) ]
              in
              reads i_f f.ftype
                (Cil.addOffsetLval (Field (fb, NoOffset)) dst)
                (Cil.addOffsetLval (Field (fl, NoOffset)) dst)
          | _ -> [])
        (Option.value ~default:[] ci.cfields)
  | TArray (t', len) ->
      List.concat
        (List.init (Cil.lenOfArray len) (fun j ->
             copy_in ctx info
               (add (copy i) (iconst (j * size_bytes ctx t')))
               t'
               (Cil.addOffsetLval (Index (iconst j, NoOffset)) dst)
               loc))
  | _ -> (
      match scalar_tag t with
      | Some _ when direct_byte ctx t -> [ Set (dst, read_byte info t i loc, loc) ]
      | Some _ ->
          let ld, _ = accessors ctx info t in
          [ Call (Some dst, Var ld.svar, [ i ], loc) ]
      | None -> not_implemented "a %a in a byte region" Cil_datatype.Typ.pretty t)

(* Safety: the check before an access to [lv] at index [i] of [info]. *)
and access_check ctx lv info i rest_in loc =
  if ctx.safety <> None then begin
    let w = if info.byte then size_bytes ctx (Cil.typeOfLval lv) else 1 in
    let has_index = function
      | Index _ -> true
      | _ -> false
    in
    let rec any_index = function
      | NoOffset -> false
      | Index _ -> true
      | Field (_, o) -> any_index o
    in
    let shadow =
      match lv with
      | Mem e, _ -> Some (shadow_of ctx e)
      | Var v, off when any_index off || has_index off ->
          Some (base_index ctx v, iconst (units ctx (info_of_var ctx v) v.vtype))
      | Var _, _ -> None
    in
    Option.iter
      (fun (b, l) ->
        emit ctx (Call (None, Var (check_fn ctx info), [ copy i; iconst w; b; l ], loc)))
      shadow;
    if not info.byte then index_checks ctx info.sigma rest_in loc
  end

(* Safety: the subscripts of arrays that are not in a region, along [off]
   from type [t]. *)
and index_checks ctx t off loc =
  if ctx.safety <> None then
    match (Ast_types.unroll_node t, off) with
    | _, NoOffset -> ()
    | TArray (t', len), Index (j, off') ->
        (match len with
         | Some _ ->
             let n = Cil.lenOfArray len in
             emit ctx
               (Call
                  ( None,
                    Var (check_index_fn ctx),
                    [ mk ~loc (CastE (lltype, tr_exp ctx j));
                      Cil.kinteger ~loc ILongLong n ],
                    loc ))
         | None -> ());
        index_checks ctx t' off' loc
    | TComp _, Field (f, off') -> index_checks ctx f.ftype off' loc
    | _ -> ()

(* A pointer held in a place other threads may write (a global, a cell of a
   region), read with its shadow in a program that creates threads checked
   in a safety mode: the value and the shadow are read in one atomic region
   into temporaries, once per statement, since a reader taking them in
   separate steps could pair one value with another's shadow and reach a
   violation the input does not have.  A local pointer and its companions
   are the thread's own. *)
and shared_pointer ctx ((host, _) as lv) =
  ctx.threaded && ctx.safety <> None
  && Ast_types.is_ptr (Cil.typeOfLval lv)
  && match host with Var v -> v.vglob || is_object ctx v | Mem _ -> true

and pair ctx ?check lv loc =
  match List.find_opt (fun (l, _) -> Cil_datatype.LvalStructEq.equal l lv) ctx.pairs with
  | Some (_, p) -> p
  | None ->
      let v = read_lval_plain ctx ?check lv loc in
      let b, l = read_shadow_plain ctx lv loc in
      let begin_, end_ = atomic_markers ctx in
      let t = temp ctx ity and tb = temp ctx ity and tl = temp ctx ity in
      List.iter (emit ctx)
        [ Call (None, Var begin_, [], loc); Set (Cil.var t, v, loc); Set (Cil.var tb, b, loc);
          Set (Cil.var tl, l, loc); Call (None, Var end_, [], loc) ];
      let ev x = mk ~loc (Lval (Cil.var x)) in
      let p = (ev t, ev tb, ev tl) in
      ctx.pairs <- (lv, p) :: ctx.pairs;
      p

and read_lval ctx ?check lv loc =
  if shared_pointer ctx lv then
    let v, _, _ = pair ctx ?check lv loc in
    v
  else read_lval_plain ctx ?check lv loc

and read_lval_plain ctx ?(check = true) lv loc =
  match address ctx lv with
  | Some (info, i, rest, rest_in) ->
      if check then begin
        access_check ctx lv info i rest_in loc;
        (* a checked variable in a region (a root of the end checks) *)
        match lv with
        | Var v, off when tracked ctx v <> None -> init_read ctx lv (tr_offset ctx off) loc
        | _ -> ()
      end;
      if info.byte then
        match last_bitfield lv with
        | Some f ->
            let ins, v = load_bitfield ctx info i f loc in
            List.iter (emit ctx) ins;
            v
        | None -> load_bytes ctx info i (Cil.typeOfLval lv) loc
      else mk ~loc (Lval (cell_lval ctx info i rest))
  | None ->
      let host, off = lv in
      (if check then
         match host with Var v -> index_checks ctx v.vtype off loc | Mem _ -> ());
      (* the subscripts' bounds are checked first: a read out of an array's
         bounds is reported as such, not as uninitialised *)
      let off' = tr_offset ctx off in
      if check then init_read ctx lv off' loc;
      mk ~loc (Lval (host, off'))

(* ---- shadows ---- *)

(* Where the shadow of the pointer held in the input left value [lv] lives:
   input left values (companion fields or companion variables), or the
   parallel arrays of a region at an index. *)
and shadow_place ctx ((host, off) as lv) =
  let rec split = function
    (* the last field of the offset, with what precedes and follows it *)
    | NoOffset -> None
    | Index (j, o) -> (
        match split o with
        | Some (pre, f, suf) -> Some (Index (j, pre), f, suf)
        | None -> None)
    | Field (f, o) -> (
        match split o with
        | Some (pre, g, suf) -> Some (Field (f, pre), g, suf)
        | None -> Some (NoOffset, f, o))
  in
  let with_field pre f suf = Cil.addOffset (Field (f, suf)) pre in
  let in_byte_region () =
    match host with
    | Var v when not (is_object ctx v) -> None
    | _ -> (
        match address ctx lv with
        | Some (info, i, _, _) when byte_shadows ctx info -> Some (`Cells (info, i))
        | _ -> None)
  in
  match split off with
  | Some (pre, f, suf) -> (
      match in_byte_region () with
      | Some c -> c
      | None -> (
          match companions_of ctx f with
          | Some (fb, fl) -> `Lvals ((host, with_field pre fb suf), (host, with_field pre fl suf))
          | None ->
              not_implemented
                "a pointer in the flexible array member %s outside a byte region, in a safety mode"
                f.fname))
  | None -> (
      match host with
      | Var v when not (is_object ctx v) -> (
          match Hashtbl.find_opt ctx.shadow_vars v.vid with
          | Some (vb, vl) -> `Lvals ((Var vb, off), (Var vl, off))
          | None -> not_implemented "pointer %s has no shadow" v.vname)
      | _ -> (
          match address ctx lv with
          | Some (info, i, _, _) -> `Cells (info, i)
          | None -> assert false))

and read_shadow ctx lv loc =
  if shared_pointer ctx lv then
    let _, b, l = pair ctx lv loc in
    (b, l)
  else read_shadow_plain ctx lv loc

and read_shadow_plain ctx lv loc =
  match shadow_place ctx lv with
  | `Lvals (lb, ll) -> (read_lval ctx ~check:false lb loc, read_lval ctx ~check:false ll loc)
  | `Cells (info, i) ->
      let sb, sl = shadow_arrays ctx info in
      ( mk ~loc (Lval (Var sb, Index (i, NoOffset))),
        mk ~loc (Lval (Var sl, Index (copy i, NoOffset))) )

(* The shadow of a pointer value: the block the value was derived from. *)
and shadow_of ctx e =
  let loc = e.eloc in
  let none () = (iconst ~loc 0, iconst ~loc 0) in
  if Fragment.is_null_constant e then none ()
  else
    match e.enode with
    | Lval lv -> read_shadow ctx lv loc
    | CastE (_, e')
      when not (Ast_types.is_ptr (Cil.typeOf e') || Ast_types.is_array (Cil.typeOf e')) ->
      (* a function number converted to a data pointer: no block; a pointer
         made from an integer: the block the integer's address came from *)
      if !Fragment.address_model && Ast_types.is_integral (Cil.typeOf e') then int_shadow ctx e'
      else none ()
    | CastE (_, e') -> shadow_of ctx e'
    | BinOp ((PlusPI | MinusPI), p, _, _) -> shadow_of ctx p
    | (AddrOf _ | StartOf _) when Hashtbl.mem ctx.st.exempt e.eid -> none ()
    | AddrOf (Var v, _) | StartOf (Var v, _) when is_object ctx v ->
        (base_index ctx v, iconst ~loc (units ctx (info_of_var ctx v) v.vtype))
    | AddrOf (Mem e', _) | StartOf (Mem e', _) -> shadow_of ctx e'
    | _ -> none ()

(* Does the integer [e] carry, by its text, the address of a pointer it was
   made from?  (See [int_shadow].) *)
and carries_address ctx e =
  match e.enode with
  | CastE (_, e') ->
      Ast_types.is_ptr (Cil.typeOf e') || Ast_types.is_array (Cil.typeOf e')
      || (Ast_types.is_integral (Cil.typeOf e') && carries_address ctx e')
  | Lval (Var v, NoOffset) -> Hashtbl.mem ctx.carriers v.vid
  | BinOp ((PlusA | MinusA | Mult | Div | Mod | Shiftlt | Shiftrt | BAnd | BXor | BOr), a, b, _) ->
      carries_address ctx a || carries_address ctx b
  | UnOp ((Neg | BNot), a, _) -> carries_address ctx a
  | _ -> false

(* The shadow of an integer value (the address model in a safety mode): the
   block of the pointer the integer was made from, followed through the
   expression's text.  A conversion of a pointer has the pointer's shadow, a
   conversion between integers keeps it, a carrier variable holds it, an
   arithmetic or bitwise operation has the shadow of the one operand that
   carries an address, and anything else, an operation on two addresses
   included, is a number: the shadow of no block, so that an access through
   a pointer made from it is reported.  Like pointer arithmetic, integer
   arithmetic does not move the shadow. *)
and int_shadow ctx e =
  let loc = e.eloc in
  let none () = (iconst ~loc 0, iconst ~loc 0) in
  match e.enode with
  | CastE (_, e') when Ast_types.is_ptr (Cil.typeOf e') || Ast_types.is_array (Cil.typeOf e') ->
      shadow_of ctx e'
  | CastE (_, e') when Ast_types.is_integral (Cil.typeOf e') -> int_shadow ctx e'
  | Lval ((Var v, NoOffset) as lv) when Hashtbl.mem ctx.carriers v.vid -> read_shadow ctx lv loc
  | BinOp ((PlusA | MinusA | Mult | Div | Mod | Shiftlt | Shiftrt | BAnd | BXor | BOr), a, b, _) -> (
      match (carries_address ctx a, carries_address ctx b) with
      | true, false -> int_shadow ctx a
      | false, true -> int_shadow ctx b
      | _ -> none ())
  | UnOp ((Neg | BNot), a, _) -> int_shadow ctx a
  | _ -> none ()

and tr_exp ctx e =
  let loc = e.eloc in
  let m node = mk ~loc node in
  match e.enode with
  | Const _ -> e
  | Lval (Var v, NoOffset) when Hashtbl.mem offsetof_placeholders v.vid -> (
      let base, off = Hashtbl.find offsetof_placeholders v.vid in
      match (offset_bytes_in ctx.layouts base off, Ast_types.unroll_node v.vtype) with
      | Some k, TInt kind -> Cil.kinteger64 ~loc ~kind (Z.of_int k)
      | _ -> assert false (* [Offsetof] registers only paths it could lay out *))
  | Lval lv -> read_lval ctx lv loc
  | (SizeOf _ | SizeOfE _)
    when !layout_drops <> None
         || Fragment.holds_byte_union
              (match e.enode with SizeOf t -> t | SizeOfE e' -> Cil.typeOf e' | _ -> assert false) ->
      (* the input's size: the output's structures also hold companions; and
         the size, in the translated layout, of a type that holds a union
         kept in bytes, which the output does not write as a union *)
      let t = match e.enode with SizeOf t -> t | SizeOfE e' -> Cil.typeOf e' | _ -> assert false in
      let kind = match Ast_types.unroll_node (Cil.typeOf e) with TInt k -> k | _ -> IULong in
      Cil.kinteger64 ~loc ~kind (Z.of_int (size_bytes ctx t))
  | SizeOf t -> m (SizeOf (tr_type t))
  | SizeOfE e' -> m (SizeOf (tr_type (Cil.typeOf e')))
  | AlignOf (t, k) when Fragment.holds_byte_union t ->
      ignore k;
      let kind = match Ast_types.unroll_node (Cil.typeOf e) with TInt k -> k | _ -> IULong in
      Cil.kinteger64 ~loc ~kind (Z.of_int (Cil.bytesAlignOf (layout_type ctx t)))
  | AlignOf (t, k) -> m (AlignOf (tr_type t, k))
  | AlignOfE (e', k) -> m (AlignOf (tr_type (Cil.typeOf e'), k))
  | UnOp (op, e', t) -> m (UnOp (op, tr_exp ctx e', tr_type t))
  | BinOp (((PlusPI | MinusPI) as op), p, k, _) ->
      let op = if op = PlusPI then PlusA else MinusA in
      let k = scale ~loc (to_int ctx k) (step ctx p) in
      m (BinOp (op, to_int ctx p, k, !ptr_type))
  | BinOp (MinusPP, a, b, t) ->
      let d = m (BinOp (MinusA, tr_exp ctx a, tr_exp ctx b, !ptr_type)) in
      let n = step ctx a in
      let d = if n = 1 then d else m (BinOp (Div, d, iconst ~loc n, !ptr_type)) in
      Cil.mkCast ~newt:(tr_type t) d
  | BinOp (((Lt | Gt | Le | Ge | Eq | Ne) as op), a, b, t)
    when Ast_types.is_ptr (Cil.typeOf a) ->
      compare_pointers ctx ~loc op a b t
  | BinOp (op, a, b, t) -> m (BinOp (op, tr_exp ctx a, tr_exp ctx b, tr_type t))
  | CastE (t, e')
    when Ast_types.is_ptr t
         && (Fragment.is_fnid (Cil.typeOf e') || Fragment.is_nonobj (Cil.typeOf e')) ->
      (* a function pointer converted to a data pointer: minus its number.
         A data pointer is an index, never negative, so a function never
         equals an object; NULL stays 0.  A number of a value that points to
         no object (a nondeterministic pointer) is read the same way: its
         numbers are above every function number *)
      m (UnOp (Neg, Cil.mkCast ~newt:ity (tr_exp ctx e'), ity))
  | CastE (t, e') when Fragment.is_fnid t && Ast_types.is_ptr (Cil.typeOf e') ->
      (* back: the number; an object's index gives a number no function has
         (0 or less), which a call through it treats as invalid *)
      Cil.mkCast ~newt:t (m (UnOp (Neg, to_int ctx e', ity)))
  | CastE (t, e') ->
      let src = Cil.typeOf e' in
      if Ast_types.is_ptr t then
        if Ast_types.is_ptr src || Ast_types.is_array src then tr_exp ctx e'
        else if !Fragment.number_pointers && Fragment.int_pointer_cast t e' = Some true then
          (* a pointer that is a number (its class holds no object and is
             never dereferenced): the index holds the number, converted as
             GCC converts an integer to a pointer; NumberPointers admits the
             cast only when the index's type loses nothing of it.  With the
             address model, any integer: an address a cast took from a
             pointer is the pointer's value again, and a pointer is as wide
             as the machine's *)
          convert ctx
            ~from:(Cil.bitsSizeOf src, Cil.isSignedInteger src)
            !ptr_type (tr_exp ctx e') loc
        else iconst ~loc 0 (* otherwise the fragment admits only the null constant *)
      else if !Fragment.number_pointers && Fragment.int_pointer_cast t e' = Some false then
        (* back: the number, converted from the signed index as GCC converts
           a pointer to an integer (it sign-extends into a wider type) *)
        convert ctx ~from:(ptr_bits ()) (tr_type t) (tr_exp ctx e') loc
      else if Ast_types.is_ptr src then
        (* a pointer converted to _Bool is its comparison with NULL *)
        Cil.mkCast ~newt:t (m (BinOp (Ne, tr_exp ctx e', iconst ~loc 0, ity)))
      else m (CastE (tr_type t, tr_exp ctx e'))
  | (AddrOf _ | StartOf _) when Hashtbl.mem ctx.st.exempt e.eid -> e
  | (AddrOf (Var v, off) | StartOf (Var v, off)) when Hashtbl.mem ctx.st.pthread_objects e.eid ->
      (* the address of a pthread object passed to a pthread function: an
         address of the variable, which stays one (an index in it is checked
         as any subscript of an array outside the regions is) *)
      index_checks ctx v.vtype off loc;
      let lv = (Var v, tr_offset ctx off) in
      m (match e.enode with StartOf _ -> StartOf lv | _ -> AddrOf lv)
  | AddrOf lv | StartOf lv -> (
      match address ctx lv with
      | Some (info, i, NoOffset, _) -> of_index info i
      | Some (_, _, _, _) ->
          (* a typed region has no pointer to a field of a cell, by the
             definition of typed regions *)
          assert false
      | None -> assert false (* an address is only taken of an object *))

and compare_pointers ctx ~loc op a b t =
  let m node = mk ~loc node in
  let ta = tr_exp ctx a and tb = tr_exp ctx b in
  let null e = Fragment.is_null_constant e in
  let same =
    null a || null b
    ||
    match (info_of_exp ctx a, info_of_exp ctx b) with
    | Some x, Some y -> x.reg.rid = y.reg.rid
    | None, None -> true
    | _ -> false
  in
  let ordered = match op with Lt | Gt | Le | Ge -> true | _ -> false in
  (* a pointer whose value is a number that means the same in every class:
     one that is a number (its class is no region), and with the address
     model one that holds an address *)
  let numeric e =
    !Fragment.number_pointers
    && match info_of_exp ctx e with None -> true | Some info -> info.addr <> None
  in
  if numeric a && numeric b then
    if ordered then
      (* addresses are ordered as unsigned integers, and the signed value
         holds the address's bits *)
      let ut =
        Cil_const.mk_tint
          (match ptr_kind () with ILong -> IULong | ILongLong -> IULongLong | _ -> IUInt)
      in
      let u e = convert ctx ~from:(ptr_bits ()) ut e loc in
      m (BinOp (op, u ta, u tb, tr_type t))
    else
      (* two addresses, or two numbers, or one of each, are equal exactly
         when the values are: no address of an object is a number a program
         writes or NULL, and the regions' addresses do not overlap *)
      m (BinOp (op, ta, tb, tr_type t))
  else if same then m (BinOp (op, ta, tb, tr_type t))
  else
    match op with
    | Eq | Ne ->
        (* Pointers into different regions never point to the same object, so
           they are equal exactly when both are NULL. *)
        let z e = m (BinOp (Eq, e, iconst ~loc 0, ity)) in
        let both = m (BinOp (LAnd, z ta, z tb, ity)) in
        if op = Eq then both else m (UnOp (LNot, both, ity))
    | _ when ctx.safety = Some Assume_safety ->
        (* Pointers into different regions never point into one object, and
           an ordered comparison of pointers that do not is undefined (C11
           6.5.8p5; a null pointer points to no object), so every execution
           that evaluates this one violates and ends there: the cut runs
           before the statement, which the front end has made evaluate the
           comparison whenever it runs (&&, || and ?: are statements by
           then), and the value, never used, is 0. *)
        emit ctx (Call (None, Var (cut_fn ctx), [ iconst ~loc 0 ], loc));
        iconst ~loc 0
    | _ -> unsupported "an ordered comparison of pointers into different regions"

(* The parallel shadow arrays of a byte region say where its pointers are
   (see [byte_shadows], and memtrack reads them so): every pointer stored in
   the region (a pointer field of a structure included) has its shadow
   written there, and a scalar that is not a pointer clears the shadows at
   the bytes it overwrites (a pointer that is no longer there must not track
   a block). *)
let tracks_byte_pointers ctx info = byte_shadows ctx info

(* p2a_clearK(i, w): the shadows at the w bytes from i are those of no
   pointer. *)
let clear_fn ctx info =
  match info.clear with
  | Some f -> f.svar
  | None ->
      let sb, sl = shadow_arrays ctx info in
      let fd = Cil.emptyFunction (fresh_name ctx (Printf.sprintf "p2a_clear%d" info.reg.rid)) in
      Cil.setReturnType fd Cil_const.voidType;
      let i = Cil.makeFormalVar fd "i" ity in
      let w = Cil.makeFormalVar fd "w" ity in
      let j = Cil.makeLocalVar fd "j" ity in
      let at = bin PlusA (Cil.evar i) (Cil.evar j) in
      fd.sbody.bstmts <-
        Cil.mkForIncr ~iter:j ~first:(iconst 0) ~stopat:(Cil.evar w) ~incr:(iconst 1)
          ~body:
            [ if_stmt (bin Ge at (iconst 0))
                (when_below ctx (copy at)
                   [ stmt (Set (aidx sb (copy at), iconst 0, loc0));
                     stmt (Set (aidx sl (copy at), iconst 0, loc0)) ])
                [] ]
          ();
      add_helper ctx fd;
      info.clear <- Some fd;
      fd.svar

(* After a store of a scalar of input type [t] at byte [i]: the clearing of
   the shadows it overwrites, when it is not a pointer. *)
let clear_after ctx info i t loc =
  if tracks_byte_pointers ctx info && not (Ast_types.is_ptr t) then
    [ Call (None, Var (clear_fn ctx info), [ copy i; iconst (size_bytes ctx t) ], loc) ]
  else []

(* The instructions writing the output value [v] into bit-field [f] at byte
   [i]: its bytes read, the field's bits replaced by v modulo 2^width (C's
   conversion to the field's width), the bytes written back. *)
let store_bitfield ctx info i f v loc =
  byte_bitfield_refused ctx f;
  let shift, width, nb = bit_place ctx f in
  let u = Cil.var (temp ctx ulltype) and nv = Cil.var (temp ctx ulltype) in
  let lu = mk (Lval u) in
  gather_bytes info i nb u loc
  @ [ Set
        ( nv,
          mk
            (BinOp
               ( Mult,
                 mk (BinOp (Mod, mk (CastE (ulltype, v)), ull (pow2 width), ulltype)),
                 ull (pow2 shift),
                 ulltype )),
          loc );
      Set
        ( u,
          mk
            (BinOp
               ( PlusA,
                 mk
                   (BinOp
                      ( MinusA,
                        lu,
                        mk
                          (BinOp
                             ( Mult,
                               mk
                                 (BinOp
                                    ( Mod,
                                      mk (BinOp (Div, mk (Lval u), ull (pow2 shift), ulltype)),
                                      ull (pow2 width),
                                      ulltype )),
                               ull (pow2 shift),
                               ulltype )),
                        ulltype )),
                 mk (Lval nv),
                 ulltype )),
          loc ) ]
  @ List.concat
      (List.init nb (fun j ->
           [ Set
               ( byte_cell info (add (copy i) (iconst j)),
                 mk (CastE (Cil_const.ucharType, mk (BinOp (Mod, mk (Lval u), ull (Z.of_int 256), ulltype)))),
                 loc );
             Set (u, mk (BinOp (Div, mk (Lval u), ull (Z.of_int 256), ulltype)), loc) ]))
  @
  if tracks_byte_pointers ctx info then
    [ Call (None, Var (clear_fn ctx info), [ copy i; iconst nb ], loc) ]
  else []

(* The shadows of the pointers of a field of shape [t] (a pointer, or an
   array of them) at byte [i], read from the companion left values [cb] and
   [cl], written to the parallel arrays. *)
let rec parallel_shadows ctx info i t cb cl loc =
  match Ast_types.unroll_node t with
  | TArray (t', len) ->
      List.concat
        (List.init (Cil.lenOfArray len) (fun j ->
             let at o = Cil.addOffsetLval (Index (iconst j, NoOffset)) o in
             parallel_shadows ctx info
               (add (copy i) (iconst (j * size_bytes ctx t')))
               t' (at cb) (at cl) loc))
  | _ ->
      let sb, sl = shadow_arrays ctx info in
      [ Set (aidx sb (copy i), mk (Lval cb), loc); Set (aidx sl (copy i), mk (Lval cl), loc) ]

(* Instructions that store the output value [v] (of input type [t]) at byte
   index [i]; an aggregate is stored scalar by scalar from a left value. *)
let rec copy_out ctx info i t src loc =
  match Ast_types.unroll_node t with
  | TComp ci when ci.cstruct ->
      List.concat_map
        (fun f ->
          if is_companion ctx f && !layout_drops <> None then []
          else
          let i_f = add (copy i) (iconst (field_offset ctx ci f)) in
          (if f.fbitfield <> None && f.fname = Cil.missingFieldName then []
           else if f.fbitfield <> None then
             store_bitfield ctx info i_f f
               (mk ~loc (Lval (Cil.addOffsetLval (Field (f, NoOffset)) src))) loc
           else copy_out ctx info i_f f.ftype (Cil.addOffsetLval (Field (f, NoOffset)) src) loc)
          @
          match companions_of ctx f with
          | Some (fb, fl) when tracks_byte_pointers ctx info ->
              parallel_shadows ctx info i_f f.ftype
                (Cil.addOffsetLval (Field (fb, NoOffset)) src)
                (Cil.addOffsetLval (Field (fl, NoOffset)) src)
                loc
          | _ -> [])
        (Option.value ~default:[] ci.cfields)
  | TArray (t', len) ->
      List.concat
        (List.init (Cil.lenOfArray len) (fun j ->
             copy_out ctx info
               (add (copy i) (iconst (j * size_bytes ctx t')))
               t'
               (Cil.addOffsetLval (Index (iconst j, NoOffset)) src)
               loc))
  | _ when direct_byte ctx t ->
      write_byte info i (mk ~loc (Lval src)) loc :: clear_after ctx info i t loc
  | _ ->
      let _, sf = accessors ctx info t in
      Call (None, Var sf.svar, [ i; mk ~loc (Lval src) ], loc) :: clear_after ctx info i t loc

let store_bytes ctx info i t v loc =
  match scalar_tag t with
  | Some _ when direct_byte ctx t -> write_byte info i v loc :: clear_after ctx info i t loc
  | Some _ ->
      let _, sf = accessors ctx info t in
      Call (None, Var sf.svar, [ i; v ], loc) :: clear_after ctx info i t loc
  | None -> (
      byte_aggregate_refused ctx t;
      match v.enode with
      | Lval src -> copy_out ctx info i t src loc
      | _ ->
          let tmp = temp ctx (tr_type t) in
          Set (Cil.var tmp, v, loc) :: copy_out ctx info i t (Cil.var tmp) loc)

(* The instructions that write the output value [v] into the input left value
   [lv] (its checks and address loads are queued). *)
let write_lval ctx ?(check = true) lv v loc =
  match address ctx lv with
  | Some (info, i, rest, rest_in) ->
      if check then access_check ctx lv info i rest_in loc;
      if info.byte then
        match last_bitfield lv with
        | Some f -> store_bitfield ctx info i f v loc
        | None -> store_bytes ctx info i (Cil.typeOfLval lv) v loc
      else [ Set (cell_lval ctx info i rest, v, loc) ]
  | None ->
      let host, off = lv in
      (if check then
         match host with Var v -> index_checks ctx v.vtype off loc | Mem _ -> ());
      [ Set ((host, tr_offset ctx off), v, loc) ]

(* The region and the index of an input left value that lies in a region. *)
let lval_place ctx lv =
  match address ctx lv with Some (info, i, _, _) -> Some (info, i) | None -> None

let write_shadow ctx lv (b, l) loc =
  if ctx.safety = None then []
  else
    match shadow_place ctx lv with
    | `Lvals (lb, ll) ->
        let companions = write_lval ctx ~check:false lb b loc @ write_lval ctx ~check:false ll l loc in
        (* a pointer field in a byte region: its shadow in the parallel
           arrays too (see [tracks_byte_pointers]) *)
        let parallel =
          match lval_place ctx lv with
          | Some (info, i) when tracks_byte_pointers ctx info ->
              let sb, sl = shadow_arrays ctx info in
              [ Set (aidx sb i, copy b, loc); Set (aidx sl (copy i), copy l, loc) ]
          | _ -> []
        in
        companions @ parallel
    | `Cells (info, i) ->
        let sb, sl = shadow_arrays ctx info in
        [ Set ((Var sb, Index (i, NoOffset)), b, loc);
          Set ((Var sl, Index (copy i, NoOffset)), l, loc) ]

let is_pointer_lval lv = Ast_types.is_ptr (Cil.typeOfLval lv)

(* Is [lv] a carrier variable (an integer variable with companions)? *)
let is_carrier ctx = function
  | Var v, NoOffset -> Hashtbl.mem ctx.carriers v.vid
  | _ -> false

(* The shape of the companions of variable [v]: a pointer's, an array of
   pointers', or a carrier's. *)
let var_shape ctx v =
  match ptr_shape v.vtype with
  | Some s -> Some s
  | None -> if Hashtbl.mem ctx.carriers v.vid then Some ity else None

(* The shadow of [e], read into temporaries by queued instructions: the
   shadow is written after the value, and writing the value may change what
   the shadow's expression reads ([c = c->next] reads c's successor's shadow
   through c). *)
let captured_shadow ctx e loc =
  let b, l =
    if Ast_types.is_integral (Cil.typeOf e) then int_shadow ctx e else shadow_of ctx e
  in
  let keep x =
    if Cil.isIntegerConstant x then x
    else begin
      let t = temp ctx ity in
      emit ctx (Set (Cil.var t, x, loc));
      Cil.evar t
    end
  in
  let b = keep b in
  let l = keep l in
  (b, l)

(* The region of the input left value [lv], without translating it. *)
let lval_info ctx (host, _) =
  match host with
  | Var v when is_object ctx v -> Some (info_of_var ctx v)
  | Var _ -> None
  | Mem e -> info_of_exp ctx e

let rec has_index = function
  | NoOffset -> false
  | Index _ -> true
  | Field (_, o) -> has_index o

(* A call whose result goes to the input left value [ret]. The result goes
   into a temporary first when its place is in a byte region (a store is a
   call), and in a safety mode whenever the place is checked: the store, and
   so the check, comes after the call returns, as in C, so that a violation
   is reported after what the call does (a nondeterministic draw, say). The
   instructions the arguments need come before the call, those of the place
   after it. *)
(* The writes of a pointer and its shadow into a shared place, one atomic
   region in a program that creates threads checked in a safety mode (see
   [shared_pointer]); the checks and address loads they queue come before. *)
let shared_write ctx lv writes loc =
  if shared_pointer ctx lv then
    let begin_, end_ = atomic_markers ctx in
    (Call (None, Var begin_, [], loc) :: writes) @ [ Call (None, Var end_, [], loc) ]
  else writes

(* The structure a function returns a pointer and its shadow in (see
   [ptr_results]). *)
let result_comp ctx =
  match ctx.result_comp with
  | Some c -> c
  | None ->
      let fields = List.map (fun n -> (n, ity, None, None, [], loc0)) [ "value"; "base"; "length" ] in
      let c = Cil_const.mkCompInfo true (fresh_name ctx "p2a_pointer_result") (fun _ -> Some fields) [] in
      ctx.result_comp <- Some c;
      c

let result_field ctx name =
  match List.find_opt (fun f -> f.fname = name) (Option.value ~default:[] (result_comp ctx).cfields) with
  | Some f -> f
  | None -> assert false

let call_into ctx ret mk_call loc =
  match ret with
  | None -> [ mk_call None ]
  | Some lv ->
      let info = lval_info ctx lv in
      let byte = match info with Some i -> i.byte | None -> false in
      let checked = ctx.safety <> None && (info <> None || has_index (snd lv)) in
      if byte || checked then begin
        let before = take_pending ctx in
        let tmp = temp ctx (tr_type (Cil.typeOfLval lv)) in
        let call = mk_call (Some (Cil.var tmp)) in
        let w = write_lval ctx lv (mk ~loc (Lval (Cil.var tmp))) loc in
        let after = take_pending ctx in
        before @ (call :: after) @ w
      end
      else
        match address ctx lv with
        | Some (info, i, rest, _) -> [ mk_call (Some (cell_lval ctx info i rest)) ]
        | None -> [ mk_call (Some (tr_lval ctx lv)) ]

(* --uninit=check: where the value written into a checked variable comes
   from, for its state. *)
type init_source =
  | Value of exp  (** an input expression *)
  | Result of varinfo  (** the result of a call of this function *)

(* The state instructions of a write into the input left value (host, off):
   a scalar is written; a structure written whole takes the state of the
   structure it is copied from when that is a checked variable (or the
   state a function passes its result's in), and is written whole
   otherwise. Placed before the write, so that the subscripts of the state
   are those of the left value before it changes. *)
let init_write ctx (host, off) src loc =
  match host with
  | Var v -> (
      match tracked ctx v with
      | None -> []
      | Some sv -> (
          let slv = init_lval ctx sv (tr_offset ctx off) in
          match Ast_types.unroll_node (Cil.typeOfLval (host, off)) with
          | TComp ci when ci.cstruct -> (
              let c = init_comp ctx ci in
              let ones () = Call (Some slv, Var (init_ones_fn ctx c), [], loc) in
              match src with
              | Value { enode = Lval ((Var y, offy) as ly); _ }
                when tracked ctx y <> None
                     && Ast_types.is_struct_or_union (Cil.typeOfLval ly) ->
                  let sy = Option.get (tracked ctx y) in
                  [ Set (slv, mk ~loc (Lval (init_lval ctx sy (tr_offset ctx offy))), loc) ]
              | Result f -> (
                  match Hashtbl.find_opt ctx.ret_init f.vid with
                  | Some g -> [ Set (slv, mk ~loc (Lval (Cil.var g)), loc) ]
                  | None -> [ ones () ])
              | Value _ -> [ ones () ])
          | TArray _ -> []
          | _ -> [ Set (slv, Cil.mkCast ~newt:Cil_const.ucharType (iconst 1), loc) ]))
  | Mem _ -> []

(* The state of the structure [e] a function returns, into the global [g]
   its callers read it from. *)
let init_write_global ctx g e loc =
  match e.enode with
  | Lval ((Var y, offy) as ly)
    when tracked ctx y <> None && Ast_types.is_struct_or_union (Cil.typeOfLval ly) ->
      let sy = Option.get (tracked ctx y) in
      [ Set (Cil.var g, mk ~loc (Lval (init_lval ctx sy (tr_offset ctx offy))), loc) ]
  | _ -> (
      match Ast_types.unroll_node g.vtype with
      | TComp c -> [ Call (Some (Cil.var g), Var (init_ones_fn ctx c), [], loc) ]
      | _ -> assert false)

(* The state arguments of a call of [f]: one per structure parameter that
   receives its argument's state, the state of a checked variable, or the
   state of a structure written whole for any other argument. *)
let init_args ctx f args loc =
  match Hashtbl.find_opt ctx.orig_formals f.vid with
  | None -> []
  | Some formals ->
      let rec go fs as_ =
        match (fs, as_) with
        | fv :: fs', a :: as' ->
            (if Hashtbl.mem ctx.init_formals fv.vid then
               let c =
                 match Ast_types.unroll_node fv.vtype with
                 | TComp ci -> init_comp ctx ci
                 | _ -> assert false
               in
               match a.enode with
               | Lval (Var y, offy) when tracked ctx y <> None ->
                   let sy = Option.get (tracked ctx y) in
                   [ mk ~loc (Lval (init_lval ctx sy (tr_offset ctx offy))) ]
               | _ ->
                   let t = temp ctx (Cil_const.mk_tcomp c) in
                   emit ctx (Call (Some (Cil.var t), Var (init_ones_fn ctx c), [], loc));
                   [ Cil.evar t ]
             else [])
            @ go fs' as'
        | _ -> []
      in
      go formals args

(* ---- initialisers ---- *)

let tr_init ctx i =
  let rec go = function
    | SingleInit e -> SingleInit (tr_exp ctx e)
    | CompoundInit (t, l) ->
        CompoundInit (tr_type t, List.map (fun (o, i) -> (tr_offset ctx o, go i)) l)
  in
  go i

(* Safety: the initialiser of a variable that is not an object, of input type
   [t], rebuilt so that every structure lists its companion fields, each
   initialised with the shadow of its pointer field's initialiser. CIL prints
   a structure's initialiser positionally, so the companions must be listed. *)
let rec tr_init_safe ctx t i =
  match (Ast_types.unroll_node t, i) with
  | TComp ci, CompoundInit (ct, l) when ci.cstruct ->
      let find f =
        List.find_map (function Field (g, NoOffset), i when g == f -> Some i | _ -> None) l
      in
      let entries =
        List.concat_map
          (fun f ->
            if is_companion ctx f then []
            else
              let fi = match find f with Some i -> i | None -> Cil.makeZeroInit ~loc:loc0 f.ftype in
              let own = (Field (f, NoOffset), tr_init_safe ctx f.ftype fi) in
              match companions_of ctx f with
              | Some (fb, fl) ->
                  let b, l = shadow_init ctx f.ftype fi in
                  [ own; (Field (fb, NoOffset), b); (Field (fl, NoOffset), l) ]
              | None -> [ own ])
          (Option.value ~default:[] ci.cfields)
      in
      CompoundInit (tr_type ct, entries)
  | TArray (t', _), CompoundInit (ct, l) ->
      CompoundInit (tr_type ct, List.map (fun (o, i) -> (o, tr_init_safe ctx t' i)) l)
  | _, SingleInit e -> SingleInit (tr_exp ctx e)
  | _, CompoundInit (ct, l) ->
      CompoundInit (tr_type ct, List.map (fun (o, i) -> (tr_offset ctx o, tr_init ctx i)) l)

(* The initialisers of the two companions of a pointer (or array of pointers)
   initialised with [i]. *)
and shadow_init ctx t i =
  match (Ast_types.unroll_node t, i) with
  | TArray (t', _), CompoundInit (_, l) ->
      let sh = match ptr_shape t with Some s -> s | None -> assert false in
      let pairs = List.map (fun (o, i) -> (o, shadow_init ctx t' i)) l in
      ( CompoundInit (sh, List.map (fun (o, (b, _)) -> (o, b)) pairs),
        CompoundInit (sh, List.map (fun (o, (_, l)) -> (o, l)) pairs) )
  | _, SingleInit e ->
      let b, l = shadow_of ctx e in
      (SingleInit b, SingleInit l)
  | _, CompoundInit _ -> assert false

(* A character array initialised by a string literal: the initialiser is the
   literal's array itself, [Lval (Var lit)]. *)
let literal_init e =
  match e.enode with
  | Lval (Var lit, NoOffset) when Ast_info.is_string_literal lit -> (
      match Globals.Vars.get_string_literal lit with
      | Str s -> Some s
      | Wstr _ -> not_implemented "a wide string literal")
  | _ -> None

let rec last_field = function
  | NoOffset -> None
  | Index (_, o) -> last_field o
  | Field (f, o) -> ( match last_field o with Some g -> Some g | None -> Some f)

(* The instructions that write initialiser [i] into the input left value
   (host, off) of a variable [v] (an object, its cells already allocated, or
   one whose initialiser is written as stores), each store preceded by the
   loads and checks its value needs, and a pointer's shadow written beside
   it. With [implicit], the parts the initialiser leaves out are written as
   zero, as C requires of a local aggregate's initialiser. The companion
   fields are written with their pointer field, never on their own. *)
let init_stores ctx ~implicit ~loc v i =
  let write off e acc =
    let e' = tr_exp ctx e in
    let lv = (Var v, off) in
    let w = write_lval ctx ~check:false lv e' loc in
    let sh =
      if is_pointer_lval lv && ctx.safety <> None then
        write_shadow ctx lv (captured_shadow ctx e loc) loc
      else []
    in
    let pre = take_pending ctx in
    List.rev_append (pre @ w @ sh) acc
  in
  let rec leaves off init acc =
    match last_field off with
    | Some f when is_companion ctx f -> acc
    | _ -> (
        match init with
        | SingleInit e -> (
            match literal_init e with
            | Some s ->
                (* one store per character, then the terminating zero and, for
                   a longer array, the zeros C requires of the rest *)
                let t = Cil.typeOfLval (Var v, off) in
                let n =
                  match Ast_types.unroll_node t with
                  | TArray (_, len) -> Cil.lenOfArray len
                  | _ -> String.length s + 1
                in
                let elt = Ast_types.direct_element_type t in
                let acc = ref acc in
                for j = 0 to n - 1 do
                  if j <= String.length s || implicit then
                    let c = if j < String.length s then Char.code s.[j] else 0 in
                    acc :=
                      write
                        (Cil.addOffset (Index (iconst j, NoOffset)) off)
                        (Cil.mkCast ~newt:elt (Cil.kinteger ~loc IChar c))
                        !acc
                done;
                !acc
            | None -> write off e acc)
        | CompoundInit (ct, initl) ->
            Cil.foldLeftCompound ~implicit
              ~doinit:(fun o i _ acc -> leaves (Cil.addOffset o off) i acc)
              ~ct ~initl ~acc)
  in
  List.rev (leaves NoOffset i [])

(* ---- allocation and calls ---- *)

(* The largest number of cells a block can have: an index is an int. *)
let max_cells = Z.of_int 2147483647

(* __ptr2arr_assume(c), which ends the execution when c is 0: --assume-safety's
   cut where that mode is on, otherwise the same function made for this use
   (the cut's slot holds reach_error under the reach-error markers).  A
   consumer reads it as a premise on the execution rather than as a branch. *)
let assume_fn ctx =
  if ctx.safety = Some Assume_safety then cut_fn ctx
  else
    match Hashtbl.find_opt ctx.fns "assume" with
    | Some f -> f
    | None ->
        let exit_f = exit_function ctx in
        let fd = Cil.emptyFunction (fresh_name ctx "__ptr2arr_assume") in
        Cil.setReturnType fd Cil_const.voidType;
        let c = Cil.makeFormalVar fd "c" ity in
        fd.sbody.bstmts <-
          [ if_stmt
              (mk (UnOp (LNot, Cil.evar c, ity)))
              [ stmt (Call (None, Var exit_f, [ iconst 0 ], loc0)) ]
              [] ];
        add_helper ctx fd;
        Hashtbl.replace ctx.fns "assume" fd.svar;
        fd.svar

(* [cells_of ctx e]: the cell count [e] (a translated expression of an
   integer type, any width, read as an unsigned long long) as an int, on
   the premise that it is at most INT_MAX.
   A block's cells are numbered by ints, so a longer block cannot be
   represented: converted, its count wrapped to a small or negative length,
   a block of 2^32 bytes got no cells and a pointer into it was truncated to
   another block's address or to NULL, and a verifier found violations no
   execution has.  The execution stops where such a block is requested, as
   a premise ([assume_fn]) rather than a branch, which in a verifier's
   search would double the paths at every allocation.  What is lost: from
   the heap, the executions in which a block of 2^31 cells or more is
   allocated; an allocation that fails, returning NULL, is still explored,
   by the failure branch every external malloc, calloc and realloc gets
   (or, for the [p = malloc(n); if (!p) abort();] shape left without one,
   an end of the execution that observes nothing).  On the stack (alloca, a
   variable-length array) such a block is undefined behaviour in practice
   (a stack overflow).  A count that folds to a constant in range needs no
   premise; it is kept as written unless it is a literal, since a [sizeof]
   in it measures the translated layout, which folding here would read as
   the input's.  [~fits]: the count is known to be at most INT_MAX
   ([fits_cells]), and is converted as it is. *)
let cells_of ?(fits = false) ctx e =
  match Cil.constFoldToInt e with
  | _ when fits -> int_of e
  | Some z when Z.geq z Z.zero && Z.leq z max_cells ->
      let rec literal e =
        match e.enode with
        | Const (CInt64 _) -> true
        | CastE (_, e) -> literal e
        | _ -> false
      in
      if literal e then iconst (Z.to_int z) else int_of e
  | _ ->
      let t = temp ctx ulltype in
      emit ctx (Set (Cil.var t, Cil.mkCast ~newt:ulltype e, loc0));
      let fits = mk (BinOp (Le, Cil.evar t, Cil.kinteger64 ~loc:loc0 ~kind:IULongLong max_cells, ity)) in
      emit ctx (Call (None, Var (assume_fn ctx), [ fits ], loc0));
      int_of (Cil.evar t)

(* Whether Frama-C's value analysis bounds the product of the arguments at
   positions [args] of the allocation call of statement [sid] by INT_MAX:
   the intervals the integer scan of --integers=auto keeps for them (of
   their exact values, recorded only where the analysis covers every
   execution soundly), when there are.  A block's cell count is at most its
   byte count, and an element count is one, so the count then needs no
   premise ([cells_of]): an allocation whose size the analysis bounds, as a
   length checked against a small constant, costs the verifier nothing
   more. *)
let fits_cells ~sid args =
  let ivs = List.map (fun i -> Hashtbl.find_opt IntScan.alloc_args (sid, i)) args in
  if ivs = [] || List.mem None ivs then false
  else
    let lo, hi =
      List.fold_left
        (fun (lo, hi) iv ->
          match iv with
          | Some (a, b) -> (Z.mul lo a, Z.mul hi b)
          | None -> (lo, hi))
        (Z.one, Z.one) ivs
    in
    Z.geq lo Z.zero
    && List.for_all (function Some (a, _) -> Z.geq a Z.zero | None -> false) ivs
    && Z.leq hi max_cells

(* The cells requested by an allocation of [n] bytes, and, when it differs,
   the cells the block holds whole (the length the safety checks use). In a
   byte region, the bytes (sizeof is translated with everything else, so it
   measures the translated layout). In a typed region of cell type sigma: k
   for [k * sizeof(sigma)], [sizeof(sigma) * k] and [sizeof(sigma)] (1);
   otherwise the bytes divided by the translated cell size, rounded up, and
   rounded down for the length. *)
let alloc_cells ?(fits = false) ctx info n =
  if info.byte then (cells_of ~fits ctx (tr_exp ctx n), None)
  else
    let n' = PointsTo.strip_casts n in
    let is_sigma = function
      | SizeOf t -> Regions.same_type t info.sigma
      | SizeOfE e -> Regions.same_type (Cil.typeOf e) info.sigma
      | _ -> false
    in
    match n'.enode with
    | e when is_sigma e -> (iconst 1, None)
    | BinOp (Mult, k, s, _) when is_sigma (PointsTo.strip_casts s).enode -> (cells_of ~fits ctx (tr_exp ctx k), None)
    | BinOp (Mult, s, k, _) when is_sigma (PointsTo.strip_casts s).enode -> (cells_of ~fits ctx (tr_exp ctx k), None)
    | _ ->
        Options.warning ~current:true
          "allocation of %a bytes in a region of %a: cells rounded up"
          Cil_datatype.Exp.pretty n Cil_datatype.Typ.pretty info.sigma;
        (* The division is done in the type of the byte count (size_t),
           before the conversion to a cell index: converted first, a count
           of INT_MAX bytes or more (a size_t of ILP32 reaches 2^32 - 1) was
           read as a negative length, and every access to the block then
           failed its check.  The quotient is the conversion's only
           operand, and it is right whenever the block's cells fit in an
           int. *)
        let t = Cil.typeOf n in
        let bytes () = tr_exp ctx n in
        let size () =
          mk
            (CastE
               ( t,
                 if !layout_drops <> None then iconst (size_bytes ctx info.sigma)
                 else mk (SizeOf (tr_type info.sigma)) ))
        in
        let quotient () = mk (BinOp (Div, bytes (), size (), t)) in
        let partial =
          mk
            (CastE
               ( t,
                 mk
                   (BinOp
                      ( Ne,
                        mk (BinOp (Mod, bytes (), size (), t)),
                        Cil.kinteger ~loc:loc0 IInt 0,
                        Cil_const.intType )) ))
        in
        let up = cells_of ~fits ctx (mk (BinOp (PlusA, quotient (), partial, t))) in
        (* the cells the block holds whole: a cell that only partly fits in
           the requested bytes is outside the block for the safety checks
           (it fits in an int whenever [up] does, which [cells_of] assumes) *)
        let whole = int_of (quotient ()) in
        (up, Some whole)

(* [held_call ctx info b op]: [held_step] as a call of a generated function,
   p2a_holdK(b) or p2a_handK(b), for the places that emit instructions; it is
   one atomic step in a program that creates threads, as the generated
   functions are, since two threads may carry the same block. *)
let held_call ctx info b op =
  match info.held with
  | None -> []
  | Some _ ->
      let name = match op with PlusA -> "hold" | _ -> "hand" in
      let key = Printf.sprintf "%s%d" name info.reg.rid in
      let f =
        match Hashtbl.find_opt ctx.fns key with
        | Some f -> f
        | None ->
            let fd = Cil.emptyFunction (fresh_name ctx (Printf.sprintf "p2a_%s%d" name info.reg.rid)) in
            Cil.setReturnType fd Cil_const.voidType;
            let bv = Cil.makeFormalVar fd "b" ity in
            fd.sbody.bstmts <- held_step ctx info (Cil.evar bv) op;
            add_helper ctx fd;
            Hashtbl.replace ctx.fns key fd.svar;
            fd.svar
      in
      [ Call (None, Var f, [ b ], loc0) ]

(* A call of the allocator of [info] for [cells] cells; in the safety modes
   the kind of the block is passed too, for the block table. *)
let call_alloc ?(zeroed = false) ~kind info cells loc ret =
  let cells =
    (* a block of an aligned region is a whole number of alignments long, so
       that the next one starts aligned too *)
    if info.align = 1 then cells
    else
      let a = info.align in
      match Cil.constFoldToInt cells with
      | Some z -> iconst ((Z.to_int z + a - 1) / a * a)
      | None -> bin Mult (bin Div (bin PlusA cells (iconst (a - 1))) (iconst a)) (iconst a)
  in
  let fd =
    if zeroed then match info.alloc0 with Some f -> f | None -> assert false
    else info.alloc
  in
  let args = if info.table = None then [ cells ] else [ cells; iconst kind ] in
  Call (ret, Var fd.svar, args, loc)

let alloc_info ctx sid =
  match info_of_node ctx (PointsTo.alloc_node ctx.st sid) with
  | Some i -> i
  | None -> assert false

(* An allocation of [cells] into the input left value [ret]. In the safety
   modes the block's index and length become the shadow of the result, and a
   block from malloc or calloc is recorded as one that free may release. *)
let alloc_into ctx info ~zeroed ~heap (cells, whole) ret loc =
  let kind = if heap then kind_heap else kind_alloca in
  (* a region held in a scalar: the new block's cell is arbitrary *)
  let arbitrary =
    match Hashtbl.find_opt ctx.scalar_cells info.reg.rid with
    | Some (_, call) -> [ call ]
    | None -> []
  in
  (fun is -> is @ arbitrary)
  @@
  match ctx.safety with
  | None when info.addr <> None -> (
      (* the allocator returns an index, the pointer holds its address *)
      match ret with
      | None -> [ call_alloc ~zeroed ~kind info cells loc None ]
      | Some lv ->
          let t = temp ctx ity in
          let before = take_pending ctx in
          let call = call_alloc ~zeroed ~kind info cells loc (Some (Cil.var t)) in
          let w = write_lval ctx lv (of_index info (Cil.evar t)) loc in
          let after = take_pending ctx in
          before @ (call :: after) @ w)
  | None -> call_into ctx ret (call_alloc ~zeroed ~kind info cells loc) loc
  | Some _ ->
      let tc = temp ctx ity and t = temp ctx ity in
      let len, set_len =
        match whole with
        | None -> (Cil.evar tc, [])
        | Some w ->
            let tl = temp ctx ity in
            (Cil.evar tl, [ Set (Cil.var tl, w, loc) ])
      in
      let before = take_pending ctx in
      let alloc =
        (Set (Cil.var tc, cells, loc) :: set_len)
        @ [ call_alloc ~zeroed ~kind info (Cil.evar tc) loc (Some (Cil.var t)) ]
      in
      (* the place of the result is checked and written after the
         allocation, as in C *)
      let w =
        match ret with
        | None -> []
        | Some lv ->
            shared_write ctx lv
              (write_lval ctx lv (of_index info (Cil.evar t)) loc
               @ write_shadow ctx lv (Cil.evar t, len) loc)
              loc
      in
      let after = take_pending ctx in
      (* the allocator counted a heap block as held by [t] until here *)
      let handed = if heap then held_call ctx info (Cil.evar t) MinusA else [] in
      before @ alloc @ after @ w @ handed

(* p2a_atexit(id): the function numbered id is registered, as atexit does
   (it returns 0; beyond the table's length, the registration fails, -1). *)
let atexit_fn ctx =
  match Hashtbl.find_opt ctx.fns "atexit" with
  | Some f -> f
  | None ->
      let fn, n = match ctx.atexit_table with Some p -> p | None -> assert false in
      let fd = Cil.emptyFunction (fresh_name ctx "p2a_atexit") in
      Cil.setReturnType fd ity;
      let id = Cil.makeFormalVar fd "id" ity in
      let r = Cil.makeLocalVar fd "r" ity in
      fd.sbody.bstmts <-
        (let registered =
           [ stmt (Set (aidx fn (Cil.evar n), Cil.evar id, loc0));
             stmt (Set (Cil.var n, bin PlusA (Cil.evar n) (iconst 1), loc0));
             stmt (Set (Cil.var r, iconst 0, loc0)) ]
         in
         match below_size ctx (Cil.evar n) with
         | Some c -> [ if_stmt c registered [ stmt (Set (Cil.var r, iconst (-1), loc0)) ] ]
         | None -> registered)
        @ [ Cil.mkStmt ~valid_sid:true (Return (Some (Cil.evar r), loc0)) ];
      add_helper ctx fd;
      Hashtbl.replace ctx.fns "atexit" fd.svar;
      fd.svar

(* ---- the block and string functions ---- *)

(* A region whose cells are characters (or bytes): the string functions read
   and write it a cell at a time. *)
let char_region info =
  info.byte
  || match Ast_types.unroll_node info.sigma with TInt (IChar | ISChar | IUChar) -> true | _ -> false

let cell_signed info =
  (not info.byte)
  && match Ast_types.unroll_node info.sigma with TInt ik -> Cil.isSigned ik | _ -> false

(* Does the region hold pointers in its cells directly, with their shadows in
   the parallel arrays (which a copy must copy and memset must clear)? *)
let direct_pointers ctx info =
  ctx.safety <> None
  && (Ast_types.is_ptr info.sigma
     || (info.byte && Regions.find ctx.regs (PointsTo.pt ctx.st info.reg.rep) <> None))

(* The cells the byte count [n] of a block function stands for in [info]:
   bytes in a byte region or a region of one-byte cells, otherwise the
   count [Regions.size_in_cells] reads off the expression (the region would
   be a byte region if it could not). *)
let block_cells ctx info n =
  if info.byte || Cil.bitsSizeOf info.sigma <= 8 then to_int ctx n
  else
    match Regions.size_in_cells info.sigma n with
    | Some (Regions.Count k) -> to_int ctx k
    | Some (Regions.Const c) -> iconst c
    | None -> unsupported "a size that is not a whole number of cells"

(* A value used more than once, in a temporary when it is not a constant. *)
let kept ctx e loc =
  if Cil.isIntegerConstant e then e
  else begin
    let t = temp ctx ity in
    emit ctx (Set (Cil.var t, e, loc));
    Cil.evar t
  end

(* The zero of a region's cell: 0, or a global structure left zero. *)
let zero_value ctx info =
  let cell = tr_type info.sigma in
  if Ast_types.is_struct info.sigma then begin
    let z =
      match info.zero with
      | Some z -> z
      | None ->
          let z = Cil.makeGlobalVar (fresh_name ctx (Printf.sprintf "p2a_zero%d" info.reg.rid)) cell in
          info.zero <- Some z;
          z
    in
    Cil.evar z
  end
  else Cil.mkCast ~newt:cell (iconst 0)

(* A generated function of the models, made once per key. *)
let model_fn ctx key make =
  match Hashtbl.find_opt ctx.fns key with
  | Some f -> f
  | None ->
      let fd = make () in
      add_helper ctx fd;
      Hashtbl.replace ctx.fns key fd.svar;
      fd.svar

(* The value of an integer [v] converted to the cell type of a character
   region [info], by the instructions before it: with --wrap-integers the
   conversion is the reduction to 8 bits. *)
let to_char_cell ctx fd info v =
  let cell = if info.byte then Cil_const.ucharType else tr_type info.sigma in
  match ctx.wrap with
  | Some w ->
      let t = fresh_local ctx fd "p2a_c" cell in
      ([ stmt (Call (Some (Cil.var t), Var (w (8, cell_signed info)), [ v ], loc0)) ], Cil.evar t)
  | None -> ([], Cil.mkCast ~newt:cell v)

(* safety: p2a_checkK(i, w, base, len) as an instruction, at [loc] (the
   location of what it guards, which the record's source map reads). *)
let check_call ?(loc = loc0) ctx info i w (b, l) =
  Call (None, Var (check_fn ctx info), [ i; w; b; l ], loc)

(* The parameters of a pointer argument of a generated function: its index,
   and in a safety mode its shadow. *)
let ptr_params ctx fd name =
  let i = Cil.makeFormalVar fd name ity in
  if ctx.safety = None then (i, None)
  else
    let b = Cil.makeFormalVar fd (name ^ "_base") ity in
    let l = Cil.makeFormalVar fd (name ^ "_len") ity in
    (i, Some (Cil.evar b, Cil.evar l))

let checked ctx info i w sh =
  match sh with Some sh -> [ stmt (check_call ctx info i w sh) ] | None -> []

(* p2a_memsetK(i, n, v): the n cells from i are v; the shadows of the
   pointers they held are cleared. *)
let memset_fn ctx info =
  model_fn ctx (Printf.sprintf "memset%d" info.reg.rid) (fun () ->
      let fd = Cil.emptyFunction (fresh_name ctx (Printf.sprintf "p2a_memset%d" info.reg.rid)) in
      Cil.setReturnType fd Cil_const.voidType;
      let i = Cil.makeFormalVar fd "i" ity in
      let n = Cil.makeFormalVar fd "n" ity in
      let cell = if info.byte then Cil_const.ucharType else tr_type info.sigma in
      let v = Cil.makeFormalVar fd "v" cell in
      let j = Cil.makeLocalVar fd "j" ity in
      let at () = bin PlusA (Cil.evar i) (Cil.evar j) in
      let clear =
        if direct_pointers ctx info then
          let sb, sl = shadow_arrays ctx info in
          [ stmt (Set (aidx sb (at ()), iconst 0, loc0)); stmt (Set (aidx sl (at ()), iconst 0, loc0)) ]
        else []
      in
      fd.sbody.bstmts <-
        Cil.mkForIncr ~iter:j ~first:(iconst 0) ~stopat:(Cil.evar n) ~incr:(iconst 1)
          ~body:(stmt (Set (aidx info.arr (at ()), Cil.evar v, loc0)) :: clear)
          ();
      fd)

(* p2a_memcpyK(d, s, n) and p2a_memmoveK(d, s, n): the n cells from s are
   copied to the n cells from d, with the shadows of the pointers they hold;
   memmove copies backwards when d lies after s, so that overlapping ranges
   are copied as if through a buffer. *)
let memcpy_fn ctx info ~move =
  let name = if move then "memmove" else "memcpy" in
  model_fn ctx (Printf.sprintf "%s%d" name info.reg.rid) (fun () ->
      let fd = Cil.emptyFunction (fresh_name ctx (Printf.sprintf "p2a_%s%d" name info.reg.rid)) in
      Cil.setReturnType fd Cil_const.voidType;
      let d = Cil.makeFormalVar fd "d" ity in
      let s = Cil.makeFormalVar fd "s" ity in
      let n = Cil.makeFormalVar fd "n" ity in
      let j = Cil.makeLocalVar fd "j" ity in
      let one () =
        let src a = rd a (bin PlusA (Cil.evar s) (Cil.evar j)) in
        let dst a = aidx a (bin PlusA (Cil.evar d) (Cil.evar j)) in
        stmt (Set (dst info.arr, src info.arr, loc0))
        ::
        (if direct_pointers ctx info then
           let sb, sl = shadow_arrays ctx info in
           [ stmt (Set (dst sb, src sb, loc0)); stmt (Set (dst sl, src sl, loc0)) ]
         else [])
      in
      let forward () =
        Cil.mkForIncr ~iter:j ~first:(iconst 0) ~stopat:(Cil.evar n) ~incr:(iconst 1) ~body:(one ()) ()
      in
      let backward () =
        Cil.mkFor
          ~start:[ stmt (Set (Cil.var j, bin MinusA (Cil.evar n) (iconst 1), loc0)) ]
          ~guard:(bin Ge (Cil.evar j) (iconst 0))
          ~next:[ stmt (Set (Cil.var j, bin MinusA (Cil.evar j) (iconst 1), loc0)) ]
          ~body:(one ()) ()
      in
      fd.sbody.bstmts <-
        (if move then [ if_stmt (bin Le (Cil.evar d) (Cil.evar s)) (forward ()) (backward ()) ]
         else forward ());
      fd)

(* p2a_free_no_object(i): free of a pointer that points to no block of any
   region (the points-to analysis gives it no object).  NULL is a no-op; any
   other value (a negative number: a function's, or one a nondeterministic
   integer was converted to) is not a pointer an allocator returned, which is
   a valid-free violation. *)
let release_no_object_fn ctx =
  model_fn ctx "free_no_object" (fun () ->
      let fd = Cil.emptyFunction (fresh_name ctx "p2a_free_no_object") in
      Cil.setReturnType fd Cil_const.voidType;
      let i = Cil.makeFormalVar fd "i" ity in
      fd.sbody.bstmts <-
        violation_if_any ctx Valid_free
          [ mk (BinOp (Ne, Cil.evar i, iconst 0, ity)) ]
          [];
      fd)

(* p2a_reallocK(p, n) (with p's shadow in a safety mode): realloc in the
   region of p. NULL allocates n cells; otherwise p is released (checked as
   free checks it) and, unless n is 0 (the result is then NULL, as glibc
   does), n fresh cells get the first min(old length, n) cells of p with the
   shadows of the pointers they hold. Without the shadow (the normal mode)
   the old length is unknown and n cells are copied: past the old block they
   are cells of other blocks, which C leaves the new block's contents
   arbitrary in anyway. *)
let realloc_fn ctx info =
  model_fn ctx (Printf.sprintf "realloc%d" info.reg.rid) (fun () ->
      let fd = Cil.emptyFunction (fresh_name ctx (Printf.sprintf "p2a_realloc%d" info.reg.rid)) in
      Cil.setReturnType fd ity;
      let p, sh = ptr_params ctx fd "p" in
      let n = Cil.makeFormalVar fd "n" ity in
      let r = Cil.makeLocalVar fd "r" ity in
      let m = Cil.makeLocalVar fd "m" ity in
      let j = Cil.makeLocalVar fd "j" ity in
      let alloc = stmt (call_alloc ~kind:kind_heap info (Cil.evar n) loc0 (Some (Cil.var r))) in
      let copy_cells =
        let src a = rd a (bin PlusA (Cil.evar p) (Cil.evar j)) in
        let dst a = aidx a (bin PlusA (Cil.evar r) (Cil.evar j)) in
        let one =
          stmt (Set (dst info.arr, src info.arr, loc0))
          ::
          (if direct_pointers ctx info then
             let sb, sl = shadow_arrays ctx info in
             [ stmt (Set (dst sb, src sb, loc0)); stmt (Set (dst sl, src sl, loc0)) ]
           else [])
        in
        let one =
          if sh = None then
            when_below ctx
              (bin PlusA (Cil.evar r) (Cil.evar j))
              (when_below ctx (bin PlusA (Cil.evar p) (Cil.evar j)) one)
          else one
        in
        Cil.mkForIncr ~iter:j ~first:(iconst 0) ~stopat:(Cil.evar m) ~incr:(iconst 1) ~body:one ()
      in
      let release, bound =
        match sh with
        | Some (b, l) ->
            ( [ stmt (Call (None, Var (release_fn ctx info), [ Cil.evar p; b ], loc0)) ],
              [ stmt (Set (Cil.var m, l, loc0));
                if_stmt (bin Lt (Cil.evar n) (Cil.evar m)) [ stmt (Set (Cil.var m, Cil.evar n, loc0)) ] [] ] )
        | None -> ([], [ stmt (Set (Cil.var m, Cil.evar n, loc0)) ])
      in
      fd.sbody.bstmts <-
        [ if_stmt (bin Eq (Cil.evar p) (iconst 0)) [ alloc ]
            (release
            @ [ if_stmt (bin Eq (Cil.evar n) (iconst 0))
                  [ stmt (Set (Cil.var r, iconst 0, loc0)) ]
                  ((stmt (call_alloc ~kind:kind_heap info (Cil.evar n) loc0 (Some (Cil.var r)))
                    :: bound)
                  @ copy_cells) ]);
          Cil.mkStmt ~valid_sid:true (Return (Some (Cil.evar r), loc0)) ];
      fd)

(* The string functions, over character regions: one generated function per
   function and regions, each reading (and writing) a cell at a time, every
   access checked in a safety mode. *)
let str_fn ctx name (infos : region_info list) make =
  model_fn ctx (String.concat "_" (name :: List.map (fun i -> string_of_int i.reg.rid) infos)) (fun () ->
      let fd =
        Cil.emptyFunction
          (fresh_name ctx
             (Printf.sprintf "p2a_%s%s" name
                (String.concat "_" (List.map (fun i -> string_of_int i.reg.rid) infos))))
      in
      make fd;
      fd)

let char_at info i = Cil.mkCast ~newt:ity (rd info.arr i)

(* strlen(s): the cells before the first 0. *)
let strlen_fn ctx info =
  str_fn ctx "strlen" [ info ] (fun fd ->
      Cil.setReturnType fd ity;
      let i, sh = ptr_params ctx fd "s" in
      let n = Cil.makeLocalVar fd "n" ity in
      let at () = bin PlusA (Cil.evar i) (Cil.evar n) in
      fd.sbody.bstmts <-
        (stmt (Set (Cil.var n, iconst 0, loc0)) :: checked ctx info (at ()) (iconst 1) sh)
        @ Cil.mkWhile
            ~guard:(bin Ne (char_at info (at ())) (iconst 0))
            ~body:
              (stmt (Set (Cil.var n, bin PlusA (Cil.evar n) (iconst 1), loc0))
              :: checked ctx info (at ()) (iconst 1) sh)
            ()
        @ [ Cil.mkStmt ~valid_sid:true (Return (Some (Cil.evar n), loc0)) ])

(* strcmp(a, b): the difference of the first unsigned characters that differ,
   0 when the strings are equal. *)
let strcmp_fn ctx ia ib =
  str_fn ctx "strcmp" [ ia; ib ] (fun fd ->
      Cil.setReturnType fd ity;
      let a, sa = ptr_params ctx fd "a" in
      let b, sb = ptr_params ctx fd "b" in
      let k = Cil.makeLocalVar fd "k" ity in
      let r = Cil.makeLocalVar fd "r" ity in
      let go = Cil.makeLocalVar fd "go" ity in
      let ca = Cil.makeLocalVar fd "ca" ity in
      let cb = Cil.makeLocalVar fd "cb" ity in
      let at x = bin PlusA (Cil.evar x) (Cil.evar k) in
      let uchar info x = Cil.mkCast ~newt:ity (Cil.mkCast ~newt:Cil_const.ucharType (rd info.arr (at x))) in
      fd.sbody.bstmts <-
        [ stmt (Set (Cil.var k, iconst 0, loc0)); stmt (Set (Cil.var r, iconst 0, loc0));
          stmt (Set (Cil.var go, iconst 1, loc0)) ]
        @ Cil.mkWhile ~guard:(Cil.evar go)
            ~body:
              (checked ctx ia (at a) (iconst 1) sa
              @ checked ctx ib (at b) (iconst 1) sb
              @ [ stmt (Set (Cil.var ca, uchar ia a, loc0)); stmt (Set (Cil.var cb, uchar ib b, loc0));
                  if_stmt (bin Ne (Cil.evar ca) (Cil.evar cb))
                    [ stmt (Set (Cil.var r, bin MinusA (Cil.evar ca) (Cil.evar cb), loc0));
                      stmt (Set (Cil.var go, iconst 0, loc0)) ]
                    [ if_stmt (bin Eq (Cil.evar ca) (iconst 0))
                        [ stmt (Set (Cil.var go, iconst 0, loc0)) ]
                        [ stmt (Set (Cil.var k, bin PlusA (Cil.evar k) (iconst 1), loc0)) ] ] ])
            ()
        @ [ Cil.mkStmt ~valid_sid:true (Return (Some (Cil.evar r), loc0)) ])

(* strcpy(d, s), strncpy(d, s, n) and strcat(d, s): the characters of s up to
   its 0 (strncpy: n cells, padded with 0) written from d (strcat: from d's
   0). *)
let strcpy_fn ctx name id is =
  str_fn ctx name [ id; is ] (fun fd ->
      Cil.setReturnType fd Cil_const.voidType;
      let d, sd = ptr_params ctx fd "d" in
      let s, ss = ptr_params ctx fd "s" in
      let n = if name = "strncpy" then Some (Cil.makeFormalVar fd "n" ity) else None in
      let k = Cil.makeLocalVar fd "k" ity in
      let e = Cil.makeLocalVar fd "e" ity in
      let c = Cil.makeLocalVar fd "c" ity in
      let go = Cil.makeLocalVar fd "go" ity in
      let src () = bin PlusA (Cil.evar s) (Cil.evar k) in
      let dst () = bin PlusA (bin PlusA (Cil.evar d) (Cil.evar e)) (Cil.evar k) in
      let write () =
        let pre, v = to_char_cell ctx fd id (Cil.evar c) in
        checked ctx id (dst ()) (iconst 1) sd @ pre @ [ stmt (Set (aidx id.arr (dst ()), v, loc0)) ]
      in
      let read () = checked ctx is (src ()) (iconst 1) ss @ [ stmt (Set (Cil.var c, char_at is (src ()), loc0)) ] in
      let find_end =
        if name = "strcat" then
          let at () = bin PlusA (Cil.evar d) (Cil.evar e) in
          checked ctx id (at ()) (iconst 1) sd
          @ Cil.mkWhile
              ~guard:(bin Ne (char_at id (at ())) (iconst 0))
              ~body:
                (stmt (Set (Cil.var e, bin PlusA (Cil.evar e) (iconst 1), loc0))
                :: checked ctx id (at ()) (iconst 1) sd)
              ()
        else []
      in
      let incr = stmt (Set (Cil.var k, bin PlusA (Cil.evar k) (iconst 1), loc0)) in
      let copy =
        match n with
        | None ->
            stmt (Set (Cil.var go, iconst 1, loc0))
            :: Cil.mkWhile ~guard:(Cil.evar go)
                 ~body:
                   (read () @ write ()
                   @ [ if_stmt (bin Eq (Cil.evar c) (iconst 0)) [ stmt (Set (Cil.var go, iconst 0, loc0)) ] [ incr ] ])
                 ()
        | Some n ->
            (* go: the source's 0 is not reached yet *)
            stmt (Set (Cil.var go, iconst 1, loc0))
            :: Cil.mkWhile
                 ~guard:(bin Lt (Cil.evar k) (Cil.evar n))
                 ~body:
                   ([ if_stmt (Cil.evar go)
                        (read ()
                        @ [ if_stmt (bin Eq (Cil.evar c) (iconst 0)) [ stmt (Set (Cil.var go, iconst 0, loc0)) ] [] ])
                        [ stmt (Set (Cil.var c, iconst 0, loc0)) ] ]
                   @ write () @ [ incr ])
                 ()
      in
      fd.sbody.bstmts <-
        [ stmt (Set (Cil.var k, iconst 0, loc0)); stmt (Set (Cil.var e, iconst 0, loc0)) ]
        @ find_end @ copy)

(* The pointer argument [e] of a modelled function: its region, its index
   (kept in a temporary) and, in a safety mode, its shadow. *)
let ptr_arg ctx fname e loc =
  match info_of_exp ctx e with
  | None -> unsupported "%s of a pointer that is only ever NULL" fname
  | Some info ->
      let i = kept ctx (ptr_index ctx info e) loc in
      let sh = if ctx.safety = None then None else Some (captured_shadow ctx e loc) in
      (info, i, sh)

let sh_args = function Some (b, l) -> [ b; l ] | None -> []

(* The result of memset, memcpy, memmove, strcpy, strncpy and strcat: their
   first argument, with its shadow. *)
let first_result ctx ret d i sh loc =
  match ret with
  | None -> []
  | Some lv ->
      let v = match info_of_exp ctx d with Some info -> of_index info (copy i) | None -> i in
      shared_write ctx lv
        (write_lval ctx lv v loc
        @ (match sh with
           | Some (b, l) when is_pointer_lval lv -> write_shadow ctx lv (b, l) loc
           | _ -> ignore d; []))
        loc

(* memset(d, c, n): the cells as the bytes c makes them. An integer cell of
   w bytes gets the w-byte pattern of c (computed here when c is a constant;
   a variable c only for one-byte cells); a float or a double cell the value
   whose IEEE 754 encoding is that pattern, for a constant c; a pointer or a
   structure cell only for c = 0 (NULL, the zero structure). *)
let model_memset ctx ret d c n loc =
  let info, i, sh = ptr_arg ctx "memset" d loc in
  let cells = kept ctx (block_cells ctx info n) loc in
  Option.iter (fun sh -> emit ctx (check_call ~loc ctx info (copy i) (copy cells) sh)) sh;
  let cell = if info.byte then Cil_const.ucharType else tr_type info.sigma in
  let int_kind t =
    match Ast_types.unroll_node t with
    | TInt ik -> Some ik
    | TEnum ei -> Some ei.ekind
    | _ -> None
  in
  let value =
    let c' = Cil.constFoldToInt c in
    match ((if info.byte then Some IUChar else int_kind info.sigma), c') with
    | Some ik, Some z ->
        let w = Cil.bitsSizeOfInt ik / 8 in
        let b = Z.logand z (Z.of_int 255) in
        let u = ref Z.zero in
        for _ = 1 to w do u := Z.add (Z.mul !u (Z.of_int 256)) b done;
        let u =
          if ik = IBool then (if Z.equal b Z.zero then Z.zero else Z.one)
          else if Cil.isSigned ik && Z.geq !u (Z.shift_left Z.one ((8 * w) - 1)) then
            Z.sub !u (Z.shift_left Z.one (8 * w))
          else !u
        in
        Some (Cil.kinteger64 ~loc ~kind:ik u)
    | Some ik, None when Cil.bitsSizeOfInt ik = 8 -> (
        let v = tr_exp ctx c in
        match ctx.wrap with
        | Some w ->
            let t = temp ctx cell in
            emit ctx (Call (Some (Cil.var t), Var (w (8, Cil.isSigned ik)), [ v ], loc));
            Some (Cil.evar t)
        | None -> Some (Cil.mkCast ~newt:cell v))
    | Some _, None -> unsupported "memset of cells wider than a byte with a value that is not a constant"
    | None, Some z when Z.equal z Z.zero -> Some (zero_value ctx info)
    | None, Some z when (match Ast_types.unroll_node info.sigma with
                         | TFloat (FFloat | FFloat32 | FDouble | FFloat64) -> true
                         | _ -> false) ->
        (* a float or a double cell: the value whose encoding is the byte
           pattern (all-zero bits are +0.0, the zero value above) *)
        let w = Cil.bitsSizeOf info.sigma / 8 in
        let b = Z.logand z (Z.of_int 255) in
        let u = ref Z.zero in
        for _ = 1 to w do u := Z.add (Z.mul !u (Z.of_int 256)) b done;
        let bt = if w = 4 then Cil_const.uintType else ulltype in
        let b2f, _ = Fragment.float_bits_functions (8 * w) in
        let f = declare_function ctx b2f cell [ ("b", bt) ] in
        let t = temp ctx cell in
        emit ctx
          (Call (Some (Cil.var t), Var f,
                 [ Cil.kinteger64 ~loc ~kind:(if w = 4 then IUInt else IULongLong) !u ], loc));
        Some (Cil.evar t)
    | None, _ -> unsupported "memset of pointer or structure cells with a value other than 0"
  in
  let v = Option.get value in
  Call (None, Var (memset_fn ctx info), [ i; cells; v ], loc) :: first_result ctx ret d i sh loc

(* The prefix of the function that writes arbitrary values into a range of
   a region array: [__p2a_nondet_range_<array>(i, n)].  A downstream reading
   the output's IR finds the array from the name, exactly as it does for
   [__p2a_arbitrary_<array>], and reads the call as "cells i .. i+n-1 of the
   array get arbitrary values of the cell type, the others keep theirs"
   (nothing when n <= 0).  The prefix does not begin with
   [__p2a_arbitrary_], so a reader that knows only that name translates the
   definition, the loop below, instead of taking the call for the whole
   array. *)
let nondet_range_prefix = "__p2a_nondet_range_"

(* The function a __VERIFIER_nondet_memory call that the library models left
   (LibModels.range_left) becomes for region [info]: (i, n), the first cell
   and the number of cells.  Its C definition draws each cell in a loop, so
   the C reading is the one a byte-by-byte model gives; for a region whose
   cells a downstream can take as one range it is named
   [__p2a_nondet_range_<array>], otherwise ([p2a_nondet_memoryK]) it is an
   ordinary generated function: when the region's cells hold pointers whose
   shadows a write must clear (the safety modes), or when the region is kept
   in a scalar rather than an array.  Refused for a cell that is not an
   integer other than _Bool (the library models leave a call only for a
   pointer to integers, but the region may unify it with other objects). *)
let nondet_range_fn ctx info =
  let cell = if info.byte then Cil_const.ucharType else tr_type info.sigma in
  let kind =
    match Ast_types.unroll_node cell with
    | TInt (IBool | IInt128 | IUInt128) -> None
    | TInt k -> Some k
    | TEnum ei -> Some ei.ekind
    | _ -> None
  in
  let kind =
    match kind with
    | Some k -> k
    | None ->
        unsupported "__VERIFIER_nondet_memory into a region of cells of type %a" Cil_datatype.Typ.pretty
          info.sigma
  in
  model_fn ctx (Printf.sprintf "nondet_memory%d" info.reg.rid) (fun () ->
      let clears = direct_pointers ctx info in
      let named = (not clears) && Ast_types.is_array info.arr.vtype in
      let name =
        if named then begin
          let name = nondet_range_prefix ^ info.arr.vname in
          if Hashtbl.mem ctx.names_used name then
            not_implemented "the name %s, which the output needs for a region" name;
          Hashtbl.add ctx.names_used name ();
          name
        end
        else fresh_name ctx (Printf.sprintf "p2a_nondet_memory%d" info.reg.rid)
      in
      let fd = Cil.emptyFunction name in
      Cil.setReturnType fd Cil_const.voidType;
      let i = Cil.makeFormalVar fd "i" ity in
      let n = Cil.makeFormalVar fd "n" ity in
      let j = Cil.makeLocalVar fd "j" ity in
      let v = Cil.makeLocalVar fd "v" cell in
      let suffix, nt = LibModels.nondet_of_ikind kind in
      let nd = declare_function ctx ("__VERIFIER_nondet_" ^ suffix) nt [] in
      let at () = bin PlusA (Cil.evar i) (Cil.evar j) in
      let clear =
        if clears then
          let sb, sl = shadow_arrays ctx info in
          [ stmt (Set (aidx sb (at ()), iconst 0, loc0)); stmt (Set (aidx sl (at ()), iconst 0, loc0)) ]
        else []
      in
      fd.sbody.bstmts <-
        Cil.mkForIncr ~iter:j ~first:(iconst 0) ~stopat:(Cil.evar n) ~incr:(iconst 1)
          ~body:
            (stmt (Call (Some (Cil.var v), Var nd, [], loc0))
            :: stmt (Set (aidx info.arr (at ()), Cil.mkCast ~newt:cell (Cil.evar v), loc0))
            :: clear)
          ();
      fd)

(* __VERIFIER_nondet_memory(d, n), left by the library models: the cells the
   n bytes from d cover get arbitrary values (in a safety mode, after the
   check that they lie in d's block, as memset's). *)
let model_nondet_memory ctx d n loc =
  let info, i, sh = ptr_arg ctx "__VERIFIER_nondet_memory" d loc in
  let cells = kept ctx (block_cells ctx info n) loc in
  Option.iter (fun sh -> emit ctx (check_call ~loc ctx info (copy i) (copy cells) sh)) sh;
  [ Call (None, Var (nondet_range_fn ctx info), [ i; cells ], loc) ]

(* memcpy(d, s, n), memmove(d, s, n): within one region (the analysis unifies
   what d and s point to); the source range is checked, then the
   destination's. *)
let model_memcpy ctx ~move ret d s n loc =
  let name = if move then "memmove" else "memcpy" in
  let info, i, sh = ptr_arg ctx name d loc in
  let info', j, sh' = ptr_arg ctx name s loc in
  if info != info' then unsupported "%s between two regions" name;
  let cells = kept ctx (block_cells ctx info n) loc in
  Option.iter (fun sh -> emit ctx (check_call ~loc ctx info (copy j) (copy cells) sh)) sh';
  Option.iter (fun sh -> emit ctx (check_call ~loc ctx info (copy i) (copy cells) sh)) sh;
  Call (None, Var (memcpy_fn ctx info ~move), [ i; j; cells ], loc) :: first_result ctx ret d i sh loc

(* realloc(p, n): the result's shadow is the new block and its length (NULL's
   when n is 0, the cells then being 0 too). *)
let model_realloc ctx ~sid ret p n loc =
  let info = alloc_info ctx sid in
  let cells, whole = alloc_cells ~fits:(fits_cells ~sid [ 1 ]) ctx info n in
  let cells = kept ctx cells loc in
  let len = match whole with Some w -> kept ctx w loc | None -> copy cells in
  let ip =
    if info.addr = None then kept ctx (to_int ctx p) loc
    else begin
      let v = temp ctx !ptr_type in
      emit ctx (Set (Cil.var v, tr_exp ctx p, loc));
      kept ctx (to_index ~nullable:true info (Cil.evar v)) loc
    end
  in
  let sh = if ctx.safety = None then None else Some (captured_shadow ctx p loc) in
  let r = temp ctx ity in
  let call = Call (Some (Cil.var r), Var (realloc_fn ctx info), (ip :: sh_args sh) @ [ cells ], loc) in
  let w =
    match ret with
    | None -> []
    | Some lv ->
        shared_write ctx lv
          (write_lval ctx lv (of_index ~nullable:true info (Cil.evar r)) loc
          @ if ctx.safety <> None then write_shadow ctx lv (Cil.evar r, len) loc else [])
          loc
  in
  let before = take_pending ctx in
  let after_w = w @ take_pending ctx in
  (* a new block was counted as held by [r] until here (see [held_step]) *)
  before @ (call :: after_w) @ held_call ctx info (Cil.evar r) MinusA

let model_string ctx ~sid:_ ret name args loc =
  let str_arg e =
    let info, i, sh = ptr_arg ctx name e loc in
    if not (char_region info) then unsupported "%s of a region whose cells are not characters" name;
    (info, i, sh)
  in
  match (name, args) with
  | "strlen", [ s ] ->
      let info, i, sh = str_arg s in
      call_into ctx ret (fun r -> Call (r, Var (strlen_fn ctx info), i :: sh_args sh, loc)) loc
  | "strcmp", [ a; b ] ->
      let ia, i, sa = str_arg a in
      let ib, j, sb = str_arg b in
      call_into ctx ret
        (fun r -> Call (r, Var (strcmp_fn ctx ia ib), (i :: sh_args sa) @ (j :: sh_args sb), loc))
        loc
  | ("strcpy" | "strcat"), [ d; s ] | "strncpy", [ d; s; _ ] ->
      let id, i, sd = str_arg d in
      let is, j, ss = str_arg s in
      let n = match args with [ _; _; n ] -> [ to_int ctx n ] | _ -> [] in
      Call (None, Var (strcpy_fn ctx name id is), (i :: sh_args sd) @ (j :: sh_args ss) @ n, loc)
      :: first_result ctx ret d i sd loc
  | _ -> unsupported "%s with %d arguments" name (List.length args)

(* A call. The allocators and the release are the external functions of those
   names; a function the program defines is an ordinary call whatever its name,
   as it is for the points-to analysis and the fragment check. *)
(* The guards of the reading of the kernel's get_user and put_user (see
   [AsmModels.user_access]) whose pointer points to no object: each was
   assigned 0, and the branch it guards is dropped (it dereferences that
   pointer).  By variable id; reset by [run]. *)
let user_never : (int, unit) Hashtbl.t = Hashtbl.create 8

(* The guards whose value is never 1, the value that allows an access of
   the program's memory: the branch of [guard == 1] is dropped. *)
let user_no_access : (int, unit) Hashtbl.t = Hashtbl.create 8

let tr_call ctx ~sid ret f args loc =
  let name = if PointsTo.is_defined f then "" else f.vname in
  match name with
  | "malloc" | "alloca" | "__builtin_alloca" | "__fc_vla_alloc" -> (
      let info = alloc_info ctx sid in
      match args with
      | [ n ] ->
          let cells = alloc_cells ~fits:(fits_cells ~sid [ 0 ]) ctx info n in
          alloc_into ctx info ~zeroed:false ~heap:(f.vname = "malloc") cells ret loc
      | _ -> unsupported "%s with %d arguments" f.vname (List.length args))
  | "calloc" -> (
      let info = alloc_info ctx sid in
      match args with
      | [ n; s ] ->
          let bytes = mk (BinOp (Mult, n, s, Cil.typeOf n)) in
          let cells =
            match (PointsTo.strip_casts s).enode with
            | SizeOf t when (not info.byte) && Regions.same_type t info.sigma ->
                (cells_of ~fits:(fits_cells ~sid [ 0 ]) ctx (tr_exp ctx n), None)
            | _ -> alloc_cells ~fits:(fits_cells ~sid [ 0; 1 ]) ctx info bytes
          in
          alloc_into ctx info ~zeroed:true ~heap:true cells ret loc
      | _ -> unsupported "calloc with %d arguments" (List.length args))
  | "free" -> (
      match (ctx.safety, args) with
      | Some _, [ e ] -> (
          match info_of_exp ctx e with
          | Some info ->
              let b, _ = shadow_of ctx e in
              let i =
                if info.addr = None then to_int ctx e
                else to_index ~nullable:true info (kept ctx (tr_exp ctx e) loc)
              in
              [ Call (None, Var (release_fn ctx info), [ i; b ], loc) ]
          | None ->
              (* a pointer the analysis gives no object: one that only ever
                 holds NULL, or a value that points to no object (a
                 function's number, or a pointer made from a
                 nondeterministic integer), which is nonzero in the output *)
              [
                Call
                  ( None,
                    Var (release_no_object_fn ctx),
                    [ (if !Fragment.address_model then
                         mk ~loc (BinOp (Ne, tr_exp ctx e, pconst Z.zero, ity))
                       else to_int ctx e) ],
                    loc );
              ])
      | _ -> [])
  | "__fc_vla_free" -> (
      (* the end of a variable-length array's lifetime *)
      match (ctx.safety, args) with
      | Some _, [ e ] -> (
          match info_of_exp ctx e with
          | Some info when released_flag_read ctx info ->
              [ Call (None, Var (release_vla_fn ctx info), [ ptr_index ctx info e ], loc) ]
          | Some _ -> []
          | None -> [])
      | _ -> [])
  | "__p2a_user_ok" -> (
      (* whether the kernel's user access succeeds: never for a pointer whose
         class holds no object of the program (the guard is recorded, and
         the access it guards dropped), and for any other non-null pointer
         a nondeterministic choice.  Only the normal mode reads them *)
      match (ctx.safety, args, ret) with
      | None, [ p ], Some ((Var v, NoOffset) as lv) -> (
          let p = PointsTo.strip_casts p in
          match info_of_exp ctx p with
          | Some info when info.reg.Regions.objects <> [] ->
              let nd = declare_function ctx "__VERIFIER_nondet_int" ity [] in
              let tmp = temp ctx ity in
              let ne a = mk ~loc (BinOp (Ne, a, iconst ~loc 0, ity)) in
              let choice = mk ~loc (BinOp (BAnd, ne (tr_exp ctx p), ne (Cil.evar tmp), ity)) in
              (* a region whose pointers hold addresses, which numbers made
                 into pointers also reach: a success touches no memory *)
              let v_ok =
                if info.addr = None then choice
                else begin
                  Hashtbl.replace user_no_access v.vid ();
                  mk ~loc (BinOp (Mult, choice, iconst ~loc 2, ity))
                end
              in
              Call (Some (Cil.var tmp), Var nd, [], loc) :: write_lval ctx lv v_ok loc
          | _ ->
              (* no class, or a region no object of the program lies in
                 (one only numbers made into pointers reach) *)
              Hashtbl.replace user_never v.vid ();
              Hashtbl.replace user_no_access v.vid ();
              write_lval ctx lv (iconst ~loc 0) loc)
      | _ -> unsupported "%s outside the normal mode" f.vname)
  | "__VERIFIER_nondet_memory" -> (
      match args with
      | [ d; n ] -> model_nondet_memory ctx d n loc
      | _ -> unsupported "__VERIFIER_nondet_memory with %d arguments" (List.length args))
  | "__VERIFIER_nondet_String" ->
      not_implemented "__VERIFIER_nondet_String (a block of arbitrary length)"
  | "memset" -> (
      match args with
      | [ d; c; n ] -> model_memset ctx ret d c n loc
      | _ -> unsupported "memset with %d arguments" (List.length args))
  | ("memcpy" | "memmove") as m -> (
      match args with
      | [ d; s; n ] -> model_memcpy ctx ~move:(m = "memmove") ret d s n loc
      | _ -> unsupported "%s with %d arguments" m (List.length args))
  | "realloc" -> (
      match args with
      | [ p; n ] -> model_realloc ctx ~sid ret p n loc
      | _ -> unsupported "realloc with %d arguments" (List.length args))
  | ("strlen" | "strcmp" | "strcpy" | "strncpy" | "strcat") as m -> model_string ctx ~sid ret m args loc
  | "atexit" -> (
      match args with
      | [ a ] -> (
          match Fragment.atexit_target a with
          | Some g when Hashtbl.mem ctx.atexit_ids g.vid ->
              let id = iconst (Hashtbl.find ctx.atexit_ids g.vid) in
              call_into ctx ret (fun r -> Call (r, Var (atexit_fn ctx), [ id ], loc)) loc
          | _ -> unsupported "atexit of something other than a function the program defines")
      | _ -> unsupported "atexit with %d arguments" (List.length args))
  | _ ->
      let args' = List.map (tr_exp ctx) args in
      let shadows =
        match (ctx.safety, Hashtbl.find_opt ctx.orig_formals f.vid) with
        | Some _, Some formals ->
            let rec go fs as_ =
              match (fs, as_) with
              | fv :: fs', a :: as' ->
                  (if Ast_types.is_ptr fv.vtype then
                     let b, l = shadow_of ctx a in
                     [ b; l ]
                   else [])
                  @ go fs' as'
              | _ -> []
            in
            go formals args
        | _ -> []
      in
      let inits = if ctx.uninit_check then init_args ctx f args loc else [] in
      if Hashtbl.mem ctx.ptr_results f.vid then begin
        (* the pointer and its shadow come back in a structure *)
        let r = temp ctx (Cil_const.mk_tcomp (result_comp ctx)) in
        let call = Call (Some (Cil.var r), Var f, args' @ shadows @ inits, loc) in
        let field n = mk ~loc (Lval (Var r, Field (result_field ctx n, NoOffset))) in
        let before = take_pending ctx in
        (* the callee counted a heap block it returns as held by the result
           until here (see [held_step]) *)
        let handed =
          match heap_target ctx (PointsTo.ret_node ctx.st f) with
          | Some info -> held_call ctx info (field "base") MinusA
          | None -> []
        in
        match ret with
        | Some lv ->
            let w = write_lval ctx lv (field "value") loc in
            let sh = write_shadow ctx lv (field "base", field "length") loc in
            let after = take_pending ctx in
            before @ (call :: after) @ shared_write ctx lv (w @ sh) loc @ handed
        | None -> before @ (call :: handed)
      end
      else
      let call = call_into ctx ret (fun r -> Call (r, Var f, args' @ shadows @ inits, loc)) loc in
      let result_shadow =
        match (ctx.safety, ret, Hashtbl.find_opt ctx.ret_shadow f.vid) with
        | Some _, Some lv, Some (rb, rl) when is_pointer_lval lv ->
            write_shadow ctx lv (Cil.evar rb, Cil.evar rl) loc
        | Some _, Some lv, None when is_pointer_lval lv ->
            (* an external function returning a pointer is outside the
               fragment; NULL's shadow is the safe default *)
            write_shadow ctx lv (iconst 0, iconst 0) loc
        | _ -> []
      in
      call @ result_shadow

let tr_instr ctx ~sid i =
  assert (ctx.pending = []);
  ctx.cur_sid <- sid;
  ctx.pairs <- [];
  let is =
    match i with
    | Set (lv, e, loc) ->
        let v = tr_exp ctx e in
        let sh =
          if (is_pointer_lval lv || is_carrier ctx lv) && ctx.safety <> None then
            write_shadow ctx lv (captured_shadow ctx e loc) loc
          else []
        in
        let init = if ctx.uninit_check then init_write ctx lv (Value e) loc else [] in
        init @ shared_write ctx lv (write_lval ctx lv v loc @ sh) loc
    | Call (None, Var f, [], loc)
      when ctx.safety <> None && Some f.vname = ctx.bad_call && PointsTo.is_defined f ->
        (* a call through NULL or an invalid function pointer: an invalid
           dereference in the safety modes (in the normal mode the function
           is kept, and ends the execution as abort does) *)
        [ violation ctx Valid_deref loc ]
    | Call ((Some lv as ret), Var f, ([ a ] as args), loc)
      when is_carrier ctx lv && PointsTo.is_reduction f ->
        (* a reduction of an integer keeps the address it carries *)
        let sh = captured_shadow ctx a loc in
        let call = tr_call ctx ~sid ret f args loc in
        call @ write_shadow ctx lv sh loc
    | Call (ret, Var f, args, loc) ->
        let call = tr_call ctx ~sid ret f args loc in
        let init =
          match ret with
          | Some lv when ctx.uninit_check -> init_write ctx lv (Result f) loc
          | _ -> []
        in
        call @ init
    | Call (_, Mem _, _, _) ->
        (* refused by the fragment check, unless -ptr2arr-unsupported=warn *)
        unsupported "a call through a function pointer"
    | Local_init (v, AssignInit i, loc) ->
        if is_object ctx v then init_stores ctx ~implicit:true ~loc v i
        else if ctx.safety = None then [ Local_init (v, AssignInit (tr_init ctx i), loc) ]
        else begin
          let init = Local_init (v, AssignInit (tr_init_safe ctx v.vtype i), loc) in
          (* the companions of a pointer or an array of pointers *)
          let shadows =
            match (var_shape ctx v, i) with
            | None, _ -> []
            | Some _, SingleInit e ->
                write_shadow ctx (Var v, NoOffset) (captured_shadow ctx e loc) loc
            | Some _, CompoundInit (ct, initl) ->
                let rec leaves off init acc =
                  match init with
                  | SingleInit e ->
                      List.rev_append
                        (write_shadow ctx (Var v, off) (captured_shadow ctx e loc) loc)
                        acc
                  | CompoundInit (ct, initl) ->
                      Cil.foldLeftCompound ~implicit:false
                        ~doinit:(fun o i _ acc -> leaves (Cil.addOffset o off) i acc)
                        ~ct ~initl ~acc
                in
                List.rev (leaves NoOffset (CompoundInit (ct, initl)) [])
          in
          init :: shadows
        end
    | Local_init (v, ConsInit (f, args, Plain_func), loc) -> (
        if is_object ctx v then tr_call ctx ~sid (Some (Cil.var v)) f args loc
        else
          match tr_call ctx ~sid (Some (Cil.var v)) f args loc with
          | Call (Some (Var v', NoOffset), Var g, args', _) :: rest when v' == v ->
              Local_init (v, ConsInit (g, args', Plain_func), loc) :: rest
          | is -> is)
    | Local_init (_, ConsInit (_, _, Constructor), _) ->
        unsupported "a C++ constructor call"
    | Skip loc -> [ Skip loc ]
    | Code_annot _ -> [] (* annotations about pointers would no longer type *)
    | Asm _ -> unsupported "inline assembly"
  in
  (* a variable declared by an initialisation that became something else is
     declared at the top of its block instead *)
  (match i with
   | Local_init (v, _, _)
     when not (List.exists (function Local_init (v', _, _) -> v' == v | _ -> false) is) ->
       v.vdefined <- false
   | _ -> ());
  take_pending ctx @ is

let gen_stmt skip i =
  let s = stmt i in
  Hashtbl.replace skip s.sid ();
  s

(* ---- functions ---- *)

let block_sids b =
  let h = Hashtbl.create 16 in
  let v =
    object
      inherit Visitor.frama_c_inplace

      method! vstmt s =
        Hashtbl.replace h s.sid ();
        Cil.DoChildren
    end
  in
  ignore (Visitor.visitFramacBlock v b);
  h

(* The statements of a function numbered in the order a visitor meets them:
   for each statement id, its number and the greatest number in its subtree.
   The statements under a block are then the numbers from its first
   statement's to the greatest under its last one, so whether a statement
   is under a block is a comparison, where [block_sids] visits the block
   (and a function whose blocks nest n deep visited each statement n
   times).  The numbering holds for a block as long as no statement under
   it has been changed since it was made. *)
let stmt_ranges fd =
  let first = Hashtbl.create 256 and last = Hashtbl.create 256 in
  let next = ref 0 in
  let v =
    object
      inherit Visitor.frama_c_inplace

      method! vstmt s =
        Hashtbl.replace first s.sid !next;
        incr next;
        Cil.DoChildrenPost
          (fun s ->
            Hashtbl.replace last s.sid (!next - 1);
            s)
    end
  in
  ignore (Visitor.visitFramacFunction v fd);
  (first, last)

(* Whether a statement is under [b], as [block_sids] would say on entering
   [b], read with [ranges] from [stmt_ranges].  A statement of [b] the
   numbering knows stands for its subtree; one in [alias] is a statement made
   to hold another's kind (its children unchanged) and stands for itself and
   that one's strict subtree; any other is visited.  Adjacent intervals are
   merged, so a block whose statements were all numbered is one interval. *)
let under_block (first, last) alias b =
  let extra = Hashtbl.create 8 and ivs = ref [] in
  let add lo hi =
    match !ivs with
    | (l, h) :: rest when h + 1 = lo -> ivs := (l, hi) :: rest
    | _ -> ivs := (lo, hi) :: !ivs
  in
  List.iter
    (fun t ->
      match (Hashtbl.find_opt first t.sid, Hashtbl.find_opt last t.sid) with
      | Some lo, Some hi -> add lo hi
      | _ -> (
          match Hashtbl.find_opt alias t.sid with
          | Some orig when Hashtbl.mem first orig && Hashtbl.mem last orig ->
              Hashtbl.replace extra t.sid ();
              let lo = Hashtbl.find first orig + 1 and hi = Hashtbl.find last orig in
              if lo <= hi then add lo hi
          | _ ->
              Hashtbl.iter
                (fun sid () -> Hashtbl.replace extra sid ())
                (block_sids (Cil.mkBlock [ t ]))))
    b.bstmts;
  let ivs = !ivs in
  fun sid ->
    Hashtbl.mem extra sid
    ||
    match Hashtbl.find_opt first sid with
    | Some i -> List.exists (fun (l, h) -> l <= i && i <= h) ivs
    | None -> false

(* ---- the ends of the execution: memtrack and memcleanup ---- *)

(* Does a value of input type [t] hold a pointer? *)
let rec has_ptr t =
  match Ast_types.unroll_node t with
  | TPtr _ -> true
  | TArray (t', _) -> has_ptr t'
  | TComp ci -> ci.cstruct && List.exists (fun f -> has_ptr f.ftype) (Option.value ~default:[] ci.cfields)
  | _ -> false


(* The pointers held in a value of input type [t] at the output left value
   [lv]: [k value base] for each, [base] the shadow's first index. A pointer
   field's shadow is in its companion field; the caller gives the place of a
   pointer's (or an array of pointers') shadow at the top, [base], when there
   is one. Arrays are walked by loops over fresh counters from [newvar]. *)
let rec slots ctx ~newvar t lv base k =
  match Ast_types.unroll_node t with
  | TPtr _ -> ( match base with Some b -> k (mk (Lval lv)) (mk (Lval b)) | None -> [])
  | TArray (t', (Some _ as len)) when has_ptr t' ->
      let j = newvar () in
      let at o = Cil.addOffsetLval (Index (Cil.evar j, NoOffset)) o in
      Cil.mkForIncr ~iter:j ~first:(iconst 0) ~stopat:(iconst (Cil.lenOfArray len)) ~incr:(iconst 1)
        ~body:(slots ctx ~newvar t' (at lv) (Option.map at base) k)
        ()
  | TComp ci when ci.cstruct ->
      List.concat_map
        (fun f ->
          if is_companion ctx f || not (has_ptr f.ftype) then []
          else
            let at g o = Cil.addOffsetLval (Field (g, NoOffset)) o in
            let base = Option.map (fun (fb, _) -> at fb lv) (companions_of ctx f) in
            slots ctx ~newvar f.ftype (at f lv) base k)
        (Option.value ~default:[] ci.cfields)
  | _ -> []

(* How many pointers [slots] visits. *)
let rec count_slots ctx t =
  match Ast_types.unroll_node t with
  | TPtr _ -> 1
  | TArray (t', (Some _ as len)) -> Cil.lenOfArray len * count_slots ctx t'
  | TComp ci when ci.cstruct ->
      List.fold_left
        (fun n f -> if is_companion ctx f then n else n + count_slots ctx f.ftype)
        0
        (Option.value ~default:[] ci.cfields)
  | _ -> 0

(* The place of the shadow of a variable that is not an object: its companion
   variables, for a pointer or an array of pointers. *)
let var_shadow_base ctx v =
  match Hashtbl.find_opt ctx.shadow_vars v.vid with Some (vb, _) -> Some (Var vb, NoOffset) | None -> None

(* The table the roots of the function an end is in are passed to the check
   in: values, shadow bases, regions and their count. *)
let site_arrays ctx =
  match ctx.site with
  | Some p -> p
  | None ->
      let arr name = int_array ctx name "generated" in
      (* the roots' values are pointers' values *)
      let val_arr name =
        let v =
          Cil.makeGlobalVar (fresh_name ctx name)
            (Cil_const.mk_tarray !ptr_type (Some (iconst ctx.size)))
        in
        Hashtbl.replace ctx.roles v.vid "generated";
        ctx.helpers <- GVar (v, { init = None }, loc0) :: ctx.helpers;
        v
      in
      let n = Cil.makeGlobalVar (fresh_name ctx "p2a_site_n") ity in
      Hashtbl.replace ctx.roles n.vid "generated";
      ctx.helpers <- GVar (n, { init = None }, loc0) :: ctx.helpers;
      let p = (val_arr "p2a_site_val", arr "p2a_site_base", arr "p2a_site_reg", n) in
      ctx.site <- Some p;
      p

(* memtrack: the instructions, at an end in a function, that write the roots
   of its frame to the site table: the pointers held in [vars] (the
   variables in scope that are not objects, the parameters included) that
   can point to a heap block. *)
let site_roots ctx fd vars loc =
  let sval, sbase, sreg, sn = site_arrays ctx in
  let roots =
    List.filter_map
      (fun v ->
        if is_object ctx v || not (has_ptr v.vtype) then None
        else
          Option.map (fun info -> (v, info)) (heap_target ctx (PointsTo.var_node ctx.st v)))
      vars
  in
  let total = List.fold_left (fun n (v, _) -> n + count_slots ctx v.vtype) 0 roots in
  ctx.site_max <- max ctx.site_max total;
  List.iter
    (fun (_, info) ->
      if not (List.mem info.reg.rid ctx.site_targets) then
        ctx.site_targets <- info.reg.rid :: ctx.site_targets)
    roots;
  let rec loops t =
    match Ast_types.unroll_node t with
    | TArray (t', _) -> has_ptr t'
    | TComp ci -> List.exists (fun f -> loops f.ftype) (Option.value ~default:[] ci.cfields)
    | _ -> false
  in
  let looped = List.exists (fun (v, _) -> loops v.vtype) roots in
  let newvar () =
    let j = Cil.makeLocalVar fd (fresh_name ctx "p2a_j") ity in
    Hashtbl.replace ctx.roles j.vid "generated";
    j
  in
  (* the next free entry: a constant when every root is one pointer, a
     counter otherwise *)
  let counter =
    if looped then begin
      let k = Cil.makeLocalVar fd (fresh_name ctx "p2a_k") ity in
      Hashtbl.replace ctx.roles k.vid "generated";
      Some k
    end
    else None
  in
  let next = ref 0 in
  let entry info value base =
    let at, step =
      match counter with
      | Some k -> (Cil.evar k, [ stmt (Set (Cil.var k, bin PlusA (Cil.evar k) (iconst 1), loc)) ])
      | None ->
          let n = !next in
          incr next;
          (iconst n, [])
    in
    [ stmt (Set (aidx sval at, value, loc));
      stmt (Set (aidx sbase (copy at), base, loc));
      stmt (Set (aidx sreg (copy at), iconst info.reg.rid, loc)) ]
    @ step
  in
  let start = match counter with Some k -> [ stmt (Set (Cil.var k, iconst 0, loc)) ] | None -> [] in
  let writes =
    List.concat_map
      (fun (v, info) -> slots ctx ~newvar v.vtype (Var v, NoOffset) (var_shadow_base ctx v) (entry info))
      roots
  in
  let count = match counter with Some k -> Cil.evar k | None -> iconst !next in
  start @ writes @ [ stmt (Set (Cil.var sn, count, loc)) ]

(* The calls an end is, outside a guard of a fresh allocation: the external
   functions ending the execution (see [end_function_kind]). *)
let end_call_kind f =
  if PointsTo.is_defined f then None else end_function_kind f.vorig_name

(* The statements no execution reaches: the then-branch of a test that a
   fresh allocation is null, [p = malloc(...); ... if (p == 0) ...] or
   [if (!p)], with only instructions that do not write p between (a copy
   [q = p] tests the allocation as well). *)
let find_unreached file tbl =
  let var_of e =
    match (PointsTo.strip_casts e).enode with Lval (Var v, NoOffset) -> Some v | _ -> None
  in
  let null_tested c =
    match (PointsTo.strip_casts c).enode with
    | UnOp (LNot, x, _) -> var_of x
    | BinOp (Eq, a, b, _) when Fragment.is_null_constant b -> var_of a
    | BinOp (Eq, a, b, _) when Fragment.is_null_constant a -> var_of b
    | _ -> None
  in
  let allocator f = (not (PointsTo.is_defined f)) && List.mem f.vname failing_allocators in
  let rec block b =
    let fresh = ref [] in
    let drop v = fresh := List.filter (fun w -> w != v) !fresh in
    let add v = drop v; fresh := v :: !fresh in
    List.iter
      (fun s ->
        (match s.skind with
         | Instr (Call (Some (Var v, NoOffset), Var f, _, _)) when allocator f -> add v
         | Instr (Local_init (v, ConsInit (f, _, Plain_func), _)) when allocator f -> add v
         | Instr (Set ((Var q, NoOffset), e, _)) -> (
             match var_of e with
             | Some v when List.memq v !fresh -> add q
             | _ -> drop q)
         | Instr (Call (Some (Var q, _), _, _, _) | Local_init (q, _, _)) -> drop q
         | Instr (Set ((Var q, _), _, _)) -> drop q
         | Instr _ -> ()
         | If (c, th, _, _) ->
             (match null_tested c with
              | Some v when List.memq v !fresh ->
                  Hashtbl.iter (fun sid () -> Hashtbl.replace tbl sid ()) (block_sids th)
              | _ -> ());
             fresh := []
         | _ -> fresh := []);
        match s.skind with
        | If (_, b1, b2, _) -> block b1; block b2
        | Loop (_, b', _, _, _) | Switch (_, b', _, _) | Block b' -> block b'
        | _ -> ())
      b.bstmts
  in
  List.iter (function GFun (fd, _) -> block fd.sbody | _ -> ()) file.globals

(* The functions atexit registers, in the order of the calls (each once). *)
let atexit_handlers file =
  let acc = ref [] in
  let v =
    object
      inherit Visitor.frama_c_inplace

      method! vinst i =
        (match i with
         | Call (_, Var f, [ a ], _) | Local_init (_, ConsInit (f, [ a ], _), _)
           when f.vname = Fragment.atexit_function && not (PointsTo.is_defined f) -> (
             match Fragment.atexit_target a with
             | Some g when not (List.memq g !acc) -> acc := g :: !acc
             | _ -> ())
         | _ -> ());
        Cil.SkipChildren
    end
  in
  Visitor.visitFramacFileSameGlobals v file;
  List.rev !acc

(* Where MT3 checks memtrack in executions that do not halt.  Such an
   execution runs some statement infinitely often.  If its call depth is
   bounded, a frame at some fixed depth runs for ever, and its way back to that
   statement crosses infinitely often the back edge of a CIL [Loop] (the head
   of the loop's body holds a check) or a goto whose target is not after it
   (the target holds a check).  If its depth is unbounded, it makes infinitely
   many calls that do not return, which a finite call graph allows only along
   a cycle, whose functions are entered infinitely often (their entries hold a
   check).  A check at a later point finds a leak an earlier one would have: a
   block once unreachable stays so.  So these places see every leak the checks
   at every function's entry saw, and the leaks of goto-only loops too.
   Returns the functions whose entry gets a check (by [vid]), the targets of
   the backward gotos (by statement [sid]), and the functions holding some
   check. *)
let mt3_functions ?(handlers = []) file =
  let callees = Hashtbl.create 16 and entry = Hashtbl.create 16 and sites = Hashtbl.create 16 (* global-ok: local to one call *)
  and targets = Hashtbl.create 16 in
  let add f g = Hashtbl.replace callees f.vid (g.vid :: Option.value ~default:[] (Hashtbl.find_opt callees f.vid)) in
  let funcs = List.filter_map (function GFun (fd, _) -> Some fd | _ -> None) file.globals in
  List.iter
    (fun fd ->
      (* statements numbered in preorder, the order sequential flow follows *)
      let pos = Hashtbl.create 64 and gotos = ref [] and n = ref 0 in
      let v =
        object
          inherit Visitor.frama_c_inplace

          method! vstmt s =
            Hashtbl.replace pos s.sid !n;
            incr n;
            (match s.skind with
             | Goto (t, _) -> gotos := (s.sid, !t.sid) :: !gotos
             | Loop _ -> Hashtbl.replace sites fd.svar.vid ()
             | _ -> ());
            Cil.DoChildren

          method! vinst i =
            (match i with
             | Call (_, Var f, _, _) | Local_init (_, ConsInit (f, _, _), _) ->
                 if PointsTo.is_defined f then add fd.svar f
                 else if end_call_kind f = Some Exit then List.iter (fun h -> add fd.svar h) handlers
             | _ -> ());
            Cil.SkipChildren
        end
      in
      ignore (Visitor.visitFramacFunction v fd);
      let at sid = Option.value ~default:max_int (Hashtbl.find_opt pos sid) in
      List.iter
        (fun (g, t) ->
          if at t <= at g then begin
            Hashtbl.replace targets t ();
            Hashtbl.replace sites fd.svar.vid ()
          end)
        !gotos)
    funcs;
  (* on a cycle: reachable from its own callees *)
  let reaches f =
    let seen = Hashtbl.create 16 in
    let rec go g =
      g = f
      || (not (Hashtbl.mem seen g))
         && (Hashtbl.replace seen g ();
             List.exists go (Option.value ~default:[] (Hashtbl.find_opt callees g)))
    in
    List.exists go (Option.value ~default:[] (Hashtbl.find_opt callees f))
  in
  List.iter (fun fd -> if reaches fd.svar.vid then Hashtbl.replace entry fd.svar.vid ()) funcs;
  Hashtbl.iter (fun f () -> Hashtbl.replace sites f ()) entry;
  (entry, targets, sites)

(* D22 (a): the functions that are proper ancestors, in the call graph, of a
   function holding an end; the variables of theirs that hold pointers are
   made objects, so that a check at the end sees their blocks among the live
   local blocks.  [sites]: further functions holding a check (MT3). *)
let memtrack_root_vars ?sites ?(handlers = []) file unreached =
  let callers = Hashtbl.create 16 and has_end = Hashtbl.create 16 in
  let add_caller f g =
    Hashtbl.replace callers f.vid (g.vid :: Option.value ~default:[] (Hashtbl.find_opt callers f.vid))
  in
  let funcs = List.filter_map (function GFun (fd, _) -> Some fd | _ -> None) file.globals in
  List.iter
    (fun fd ->
      let v =
        object (self)
          inherit Visitor.frama_c_inplace

          method! vinst i =
            (match i with
             | Call (_, Var f, _, _) | Local_init (_, ConsInit (f, _, _), _) ->
                 let sid = match self#current_stmt with Some s -> s.sid | None -> -1 in
                 if PointsTo.is_defined f then add_caller f fd.svar
                 else if end_call_kind f <> None && not (Hashtbl.mem unreached sid) then begin
                   Hashtbl.replace has_end fd.svar.vid ();
                   (* exit runs the functions atexit registered, below this
                      frame *)
                   if end_call_kind f = Some Exit then List.iter (fun h -> add_caller h fd.svar) handlers
                 end
             | _ -> ());
            Cil.SkipChildren
        end
      in
      ignore (Visitor.visitFramacFunction v fd))
    funcs;
  (* the callers, transitively, of the functions holding an end *)
  let ancestors = Hashtbl.create 16 in
  let rec up f =
    List.iter
      (fun g ->
        if not (Hashtbl.mem ancestors g) then begin
          Hashtbl.replace ancestors g ();
          up g
        end)
      (Option.value ~default:[] (Hashtbl.find_opt callers f))
  in
  Option.iter (Hashtbl.iter (fun f () -> Hashtbl.replace has_end f ())) sites;
  Hashtbl.iter (fun f () -> up f) has_end;
  List.concat_map
    (fun fd ->
      if Hashtbl.mem ancestors fd.svar.vid then
        List.filter (fun v -> has_ptr v.vtype) (fd.sformals @ fd.slocals)
      else [])
    funcs

type frame = {
  objs : varinfo list;
  kind : [ `Block | `Loop | `Switch ];
  under : int -> bool;  (** whether a statement id is under the block *)
  vars : varinfo list;  (** the variables the block declares, as in the input *)
}

(* Safety: the stores that mark the blocks of local objects released. *)
(* A variable made an object only so that an end check sees it as a root
   (its address is never taken) is alone in its region: nothing points into
   the region, so its blocks are allocated and released last in, first out
   (a deeper activation, in a recursion, releases its block first). Such a
   region is used as a stack: releasing the block gives its cells back by
   moving the next free index back to the block's first index, so that a
   variable declared in a loop's body does not use up the region's array.
   No pointer can reach the cells given back, and the blocks past the next
   free index are not enumerated, so the block needs no released mark.  Not
   in a program that creates threads: two threads running the function
   allocate and release in the region in no common order. *)
let reusable ctx v =
  (not ctx.threaded)
  && Hashtbl.mem ctx.memtrack_roots v.vid
  &&
  match (info_of_var ctx v).reg.objects with
  | [ Regions.Var v' ] -> v' == v
  | _ -> false

let mark_released ctx objs loc =
  if ctx.safety = None then []
  else
    List.filter_map
      (fun v ->
        let info = info_of_var ctx v in
        if reusable ctx v then Some (Set (Cil.var info.free, base_index ctx v, loc))
        else if not (released_flag_read ctx info) then None
        else
          let freed = freed_array ctx info in
          Some
            (Set
               ( (Var freed, Index (base_index ctx v, NoOffset)),
                 Cil.mkCast ~newt:Cil_const.ucharType (iconst 1),
                 loc )))
      objs

(* MT3: the weak function whose result decides nondeterministically whether
   memtrack is checked here (a checking tool may replace it), and the
   function that ends the execution after a check that found nothing, without
   reporting anything. *)
let probe_fn ctx =
  match ctx.probe_fn with
  | Some f -> f
  | None ->
      let nd = declare_function ctx "__VERIFIER_nondet_int" ity [] in
      let fd = Cil.emptyFunction (fresh_name ctx "__p2a_probe") in
      Cil.setReturnType fd ity;
      fd.svar.vattr <- Ast_attributes.add ("weak", []) fd.svar.vattr;
      let r = Cil.makeLocalVar fd "r" ity in
      fd.sbody.bstmts <-
        [ stmt (Call (Some (Cil.var r), Var nd, [], loc0));
          Cil.mkStmt ~valid_sid:true (Return (Some (bin Ne (Cil.evar r) (iconst 0)), loc0)) ];
      add_helper ctx fd;
      ctx.probe_fn <- Some fd.svar;
      fd.svar

let stop_fn ctx =
  match ctx.stop_fn with
  | Some f -> f
  | None ->
      let exit_f = exit_function ~attrs:noreturn ctx in
      let fd = Cil.emptyFunction (fresh_name ctx "__p2a_stop") in
      Cil.update_var_type fd.svar (Cil_const.mk_tfun ~tattr:noreturn Cil_const.voidType (Some []) false);
      fd.sbody.bstmts <-
        [ stmt (Call (None, Var exit_f, [ iconst 0 ], loc0)); Cil.mkStmt ~valid_sid:true (Return (None, loc0)) ];
      add_helper ctx fd;
      Hashtbl.replace ctx.roles fd.svar.vid "stop";
      ctx.stop_fn <- Some fd.svar;
      fd.svar

(* In a program that creates threads, an end check is one step: the
   statement entering an atomic region, put before the site table is written
   and the check runs, and never left, since what follows the check is an
   end of the process (exit or an end like it, the return from main, or
   [__p2a_stop]), which LLVMFront reads as ending the process inside the
   region.  The check walks every region; another thread's step between two
   of its reads would show it a state no execution passes through (a pointer
   written into a cell already walked, a block released meanwhile), and a
   step between the check and the end could lose a block after the last
   check.  In a program without threads it is nothing. *)
let enter_atomic ctx loc =
  if not ctx.threaded then []
  else begin
    let vi = declare_function ctx "__VERIFIER_atomic_begin" Cil_const.voidType [] in
    (* the input's own declaration may come after a function a check is
       placed in (an input's reach_error defined first): the generated
       declarations, which go before the first function, declare it too *)
    if not (List.exists (function GFunDecl (_, vi', _) -> vi' == vi | _ -> false) ctx.helpers)
    then ctx.helpers <- GFunDecl (Cil.empty_funspec (), vi, loc0) :: ctx.helpers;
    [ stmt (Call (None, Var vi, [], loc)) ]
  end

(* An MT3 probe ([kind] for the record): when the probe says so, memtrack is
   checked with [roots] in the site table, and the execution ends.  The places
   are those an execution that does not halt passes after every block it lost
   (a loop's head, a backward goto's target, the entry of a recursive
   function) and, in a program that creates threads, those where a thread may
   end or wait for ever; there the check is atomic ([enter_atomic], nothing
   in a program without threads). *)
let thread_probe ctx fd c roots kind =
  let q = Cil.makeLocalVar fd (fresh_name ctx "p2a_q") ity in
  Hashtbl.replace ctx.roles q.vid "generated";
  let test =
    if_stmt (Cil.evar q)
      (enter_atomic ctx loc0 @ roots
      @ [ stmt (Call (None, Var c.svar, [], loc0)); stmt (Call (None, Var (stop_fn ctx), [], loc0)) ])
      []
  in
  ctx.mt3_points <- (test.sid, kind) :: ctx.mt3_points;
  [ stmt (Call (Some (Cil.var q), Var (probe_fn ctx), [], loc0)); test ]

(* The functions of the pthread interface (and POSIX semaphores) at whose
   call a thread can wait for ever. *)
let blocking_calls =
  [ "pthread_join"; "pthread_mutex_lock"; "pthread_cond_wait"; "pthread_cond_timedwait";
    "pthread_barrier_wait"; "pthread_rwlock_rdlock"; "pthread_rwlock_wrlock"; "pthread_spin_lock";
    "sem_wait" ]

let rewrite_function ctx fd =
  ctx.cur_fd <- Some fd;
  (* index variables for the object locals and parameters *)
  let objs = List.filter (is_object ctx) (fd.sformals @ fd.slocals) in
  List.iter
    (fun v ->
      let a = Cil.makeLocalVar fd ~insert:false (v.vname ^ "_addr") ity in
      Hashtbl.replace ctx.roles a.vid "addr";
      Hashtbl.replace ctx.addr_var v.vid a)
    objs;
  let formal_objs = List.filter (is_object ctx) fd.sformals in
  (* safety: the regions this function allocates alloca blocks or
     variable-length arrays in, each with a local holding the next free index
     at entry; the blocks allocated from there on are released when the
     function returns *)
  let alloca_marks =
    if ctx.safety = None then []
    else
      List.filter_map
        (fun (r : Regions.region) ->
          let here = function
            | Regions.Alloc site ->
                List.mem site.PointsTo.allocator [ "alloca"; "__builtin_alloca"; "__fc_vla_alloc" ]
                && (site.func = fd.svar.vname || site.func = fd.svar.vorig_name)
            | Regions.Var _ -> false
          in
          if List.exists here r.objects && released_flag_read ctx (info_of_region ctx r) then begin
            let info = info_of_region ctx r in
            let v = Cil.makeLocalVar fd (fresh_name ctx (Printf.sprintf "p2a_alloca%d" r.rid)) ity in
            Hashtbl.replace ctx.roles v.vid "generated";
            Some (info, v)
          end
          else None)
        ctx.regs.list
  in
  let release_allocas loc =
    List.map
      (fun (info, v) -> Call (None, Var (release_alloca_fn ctx info), [ Cil.evar v ], loc))
      alloca_marks
  in
  (* safety: companions of the pointer parameters, as extra parameters.  A
     start function of a program that creates threads gets none:
     pthread_create passes its argument alone, so the function may not read
     its pointer parameter (refused), nor be called otherwise (refused where
     the threads are found, see [run]) *)
  let start_fn = ctx.threaded && Hashtbl.mem ctx.start_fns fd.svar.vid in
  if start_fn && ctx.safety <> None then begin
    let named = Hashtbl.create 4 in
    let v =
      object
        inherit Visitor.frama_c_inplace
        method! vvrbl vi = Hashtbl.replace named vi.vid (); Cil.SkipChildren
      end
    in
    ignore (Visitor.visitFramacBlock v fd.sbody);
    List.iter
      (fun p ->
        if Ast_types.is_ptr p.vtype && Hashtbl.mem named p.vid then
          unsupported
            "concurrency: start function %s reads its pointer argument %s in a safety mode \
             (pthread_create passes no shadow with it)"
            fd.svar.vname p.vname)
      (Hashtbl.find ctx.orig_formals fd.svar.vid)
  end;
  let formal_shadows =
    if ctx.safety = None || start_fn then []
    else
      List.filter_map
        (fun v ->
          if Ast_types.is_ptr v.vtype then begin
            if fd.svar.vname = "main" then
              not_implemented "a pointer parameter of main in a safety mode";
            let vb = Cil.makeFormalVar fd (fresh_name ctx (v.vname ^ "__base")) ity in
            let vl = Cil.makeFormalVar fd (fresh_name ctx (v.vname ^ "__len")) ity in
            Hashtbl.replace ctx.roles vb.vid "shadow";
            Hashtbl.replace ctx.roles vl.vid "shadow";
            if not (is_object ctx v) then Hashtbl.replace ctx.shadow_vars v.vid (vb, vl);
            Some (v, vb, vl)
          end
          else None)
        (Hashtbl.find ctx.orig_formals fd.svar.vid)
  in
  (* --uninit=check: the state of each checked local (declared in the
     function's outermost block, so that it is in scope wherever its
     variable's block can be entered from), and a state parameter after the
     shadow parameters for each structure parameter that receives its
     argument's state *)
  if ctx.uninit_check then begin
    (* the reads of a scalar checked local that every path writes first
       need no check; a local all of whose reads are so needs no state *)
    let fully_elided = Hashtbl.create 8 in
    if Sys.getenv_opt "P2A_UNINIT_NO_ELIDE" = None then begin
      let scalar v =
        Hashtbl.mem ctx.check_targets v.vid
        && match Ast_types.unroll_node v.vtype with TComp _ | TArray _ -> false | _ -> true
      in
      let must = UninitMust.analyse fd ~tracked:scalar in
      let unelided = Hashtbl.create 8 in
      List.iter (fun v -> if scalar v then Hashtbl.replace fully_elided v.vid ()) fd.slocals;
      let reads =
        object (self)
          inherit Visitor.frama_c_inplace

          method! vexpr e =
            match e.enode with
            | SizeOfE _ | AlignOfE _ -> Cil.SkipChildren
            | Lval (Var v, _) when scalar v ->
                (match self#current_stmt with
                 | Some st' -> (
                     match Hashtbl.find_opt must st'.sid with
                     | Some set when UninitMust.S.mem v.vid set ->
                         Hashtbl.replace ctx.elided (st'.sid, v.vid) ()
                     | _ -> Hashtbl.replace unelided v.vid ())
                 | None -> Hashtbl.replace unelided v.vid ());
                Cil.DoChildren
            | _ -> Cil.DoChildren
        end
      in
      ignore (Visitor.visitFramacFunction reads fd);
      Hashtbl.iter (fun id () -> Hashtbl.remove fully_elided id) unelided
    end;
    List.iter
      (fun v ->
        if Hashtbl.mem fully_elided v.vid then
          ctx.uninit_elided <- (fd.svar.vname, v.vdecl, v.vname) :: ctx.uninit_elided
        else if Hashtbl.mem ctx.check_targets v.vid then begin
          let sv = Cil.makeLocalVar fd (fresh_name ctx (v.vname ^ "__init")) (init_type ctx v.vtype) in
          Hashtbl.replace ctx.roles sv.vid "init";
          Hashtbl.replace ctx.init_vars v.vid sv
        end)
      fd.slocals;
    List.iter
      (fun v ->
        if Hashtbl.mem ctx.init_formals v.vid then begin
          let sv = Cil.makeFormalVar fd (fresh_name ctx (v.vname ^ "__init")) (init_type ctx v.vtype) in
          Hashtbl.replace ctx.roles sv.vid "init";
          Hashtbl.replace ctx.init_vars v.vid sv
        end)
      (Hashtbl.find ctx.orig_formals fd.svar.vid)
  end;
  (* statements this pass created: generated instructions are not translated
     again, and a statement wrapped behind the instructions its translation
     needs has its own part translated already *)
  let skip = Hashtbl.create 16 and done_ = Hashtbl.create 16 in
  (* --uninit=check: the states of the checked variables of a block a jump
     enters without passing its start are set where the function starts and
     right before each such jump, so that the variables start anew each time
     their block is entered *)
  let init_entry =
    if not ctx.uninit_check then []
    else begin
      let jumps = UninitTargets.jumps fd in
      let blocks = ref [] in
      List.iter
        (fun v ->
          match tracked ctx v with
          | Some _ when Hashtbl.mem ctx.check_targets v.vid ->
              (match
                 List.find_opt
                   (fun (t : UninitTargets.target) -> t.var == v)
                   (UninitTargets.targets fd)
               with
               | Some t -> (
                   match List.assq_opt t.block !blocks with
                   | Some l -> l := v :: !l
                   | None -> blocks := (t.block, ref [ v ]) :: !blocks)
               | None -> ())
          | _ -> ())
        fd.slocals;
      let before = Hashtbl.create 4 in
      let entry =
        List.concat_map
          (fun (b, vars) ->
            let sources = UninitTargets.jump_sources jumps b in
            if sources = [] then []
            else begin
              let resets () =
                List.concat_map
                  (fun v ->
                    let sv = Option.get (tracked ctx v) in
                    init_fill ctx fd (Cil.var sv) sv.vtype 0)
                  (List.rev !vars)
              in
              List.iter
                (fun v -> Hashtbl.replace ctx.init_jumped v.vid ())
                !vars;
              List.iter
                (fun src ->
                  let prev = match Hashtbl.find_opt before src.sid with Some (_, l) -> l | None -> [] in
                  Hashtbl.replace before src.sid (src, prev @ resets ()))
                sources;
              resets ()
            end)
          (List.rev !blocks)
      in
      (* the labels stay on the jump, so that a jump to them sets the states
         too *)
      Hashtbl.iter
        (fun _ (src, resets) ->
          let inner = Cil.mkStmt ~valid_sid:true src.skind in
          List.iter (fun r -> Hashtbl.replace skip r.sid ()) resets;
          src.skind <- Block (Cil.mkBlock (resets @ [ inner ])))
        before;
      entry
    end
  in
  (* the variables declared by an initialisation (in C, at that point of
     their block) whose initialisation has been visited: a check before it
     must not read such a variable, which C does not have in scope yet *)
  let declared = Hashtbl.create 16 in
  let in_scope v = (not v.vdefined) || Hashtbl.mem declared v.vid in
  let frames = ref [] in
  (* the variables in scope at each statement a backward goto jumps to (an
     MT3 check goes before it), taken when the visit reaches it *)
  let target_scope = Hashtbl.create 4 in
  let next_kind = ref `Block in
  (* a statement [wrap] made to hold another's kind -> that statement *)
  let alias = Hashtbl.create 64 in
  let wrap s pre k =
    match pre with
    | [] -> s.skind <- k
    | pre ->
        let inner = Cil.mkStmt ~valid_sid:true k in
        Hashtbl.replace alias inner.sid s.sid;
        Hashtbl.replace done_ inner.sid ();
        s.skind <- Block (Cil.mkBlock (List.map (gen_stmt skip) pre @ [ inner ]))
  in
  (* numbered when the visit below enters the function's body, before it
     changes anything *)
  let ranges = lazy (stmt_ranges fd) in
  let visitor =
    object (self)
      inherit Visitor.frama_c_inplace

      method! vinst i =
        let sid = match self#current_stmt with Some s -> s.sid | None -> -1 in
        (match i with Local_init (v, _, _) -> Hashtbl.replace declared v.vid () | _ -> ());
        Cil.ChangeTo (tr_instr ctx ~sid i)

      method! vstmt_aux s =
        if Hashtbl.mem ctx.mt3_targets s.sid then
          Hashtbl.replace target_scope s.sid
            (List.filter in_scope (List.concat_map (fun f -> f.vars) !frames));
        if Hashtbl.mem skip s.sid then Cil.SkipChildren
        else
          let runs_atexit f = end_call_kind f = Some Exit && ctx.run_atexit <> None in
          match s.skind with
          | Instr (Call (_, Var f, _, loc) as i)
            when end_call_kind f <> None
                 && (not (Hashtbl.mem ctx.unreached s.sid))
                 && (ctx.end_check <> None || runs_atexit f) ->
              (* an end of the execution: the call's arguments are
                 evaluated (and checked), then the end check runs, with the
                 roots of this frame for memtrack, then the call *)
              let is = tr_instr ctx ~sid:s.sid i in
              let pre, call =
                match List.rev is with c :: rest -> (List.rev rest, c) | [] -> assert false
              in
              let roots =
                if ctx.safety <> Some Memory_safety || ctx.end_check = None then []
                else
                  site_roots ctx fd
                    (List.filter in_scope (List.concat_map (fun f -> f.vars) !frames)
                    @ Hashtbl.find ctx.orig_formals fd.svar.vid)
                    loc
              in
              (* exit runs the functions atexit registered first *)
              let atexit =
                match ctx.run_atexit with
                | Some r when runs_atexit f -> [ stmt (Call (None, Var r.svar, [], loc)) ]
                | _ -> []
              in
              let check =
                match ctx.end_check with
                | Some c ->
                    ctx.end_points <- (s.sid, Option.get (end_call_kind f)) :: ctx.end_points;
                    [ stmt (Call (None, Var c.svar, [], loc)) ]
                | None -> []
              in
              let atomic = if check = [] then [] else enter_atomic ctx loc in
              s.skind <-
                Block (Cil.mkBlock (List.map stmt pre @ atexit @ atomic @ roots @ check @ [ stmt call ]));
              Cil.SkipChildren
          | Instr (Call (_, Var f, _, loc) as i)
            when ctx.threaded && ctx.mt3_check <> None && List.mem f.vname blocking_calls
                 && not (PointsTo.is_defined f) -> (
              (* a thread that waits here for ever passed this point after
                 every block it lost: memtrack may be checked here, with the
                 roots of this frame, before the call *)
              match ctx.mt3_check with
              | None -> assert false
              | Some c ->
                  let roots =
                    site_roots ctx fd
                      (List.filter in_scope (List.concat_map (fun f -> f.vars) !frames)
                      @ Hashtbl.find ctx.orig_formals fd.svar.vid)
                      loc
                  in
                  let probe = thread_probe ctx fd c roots "before-wait" in
                  s.skind <- Block (Cil.mkBlock (probe @ List.map stmt (tr_instr ctx ~sid:s.sid i)));
                  Cil.SkipChildren)
          | _ ->
          begin
          (match s.skind with
           | Loop _ -> next_kind := `Loop
           | Switch _ -> next_kind := `Switch
           | _ -> ());
          if not (Hashtbl.mem done_ s.sid) then begin
            let leaving pred =
              (* the frames left, innermost first, up to and including the
                 first one [pred] stops at *)
              let rec go = function
                | [] -> []
                | f :: rest -> if pred f then [ f ] else f :: go rest
              in
              List.concat_map (fun f -> f.objs) (go !frames)
            in
            ctx.cur_sid <- s.sid;
            ctx.pairs <- [];
            match s.skind with
            | Return (eo, loc) ->
                let eo', ret_sh =
                  match eo with
                  | Some e when Hashtbl.mem ctx.ptr_results fd.svar.vid ->
                      (* the pointer and its shadow in one structure *)
                      let v = tr_exp ctx e in
                      let b, l = shadow_of ctx e in
                      let r = temp ctx (Cil_const.mk_tcomp (result_comp ctx)) in
                      let f n = (Var r, Field (result_field ctx n, NoOffset)) in
                      (* the frame released below may hold the block's last
                         pointer: the result holds it until the caller writes
                         it (see [held_step]) *)
                      let held =
                        match heap_target ctx (PointsTo.ret_node ctx.st fd.svar) with
                        | Some info -> held_call ctx info (mk ~loc (Lval (f "base"))) PlusA
                        | None -> []
                      in
                      ( Some (mk ~loc (Lval (Cil.var r))),
                        [ Set (f "value", v, loc); Set (f "base", b, loc); Set (f "length", l, loc) ] @ held )
                  | _ -> (
                      let eo' = Option.map (tr_exp ctx) eo in
                      match (eo, Hashtbl.find_opt ctx.ret_shadow fd.svar.vid) with
                      | Some e, Some (rb, rl) when ctx.safety <> None ->
                          let b, l = shadow_of ctx e in
                          (eo', [ Set (Cil.var rb, b, loc); Set (Cil.var rl, l, loc) ])
                      | _ -> (eo', []))
                in
                let ret_init =
                  match (eo, Hashtbl.find_opt ctx.ret_init fd.svar.vid) with
                  | Some e, Some g -> init_write_global ctx g e loc
                  | _ -> []
                in
                let ret_sh = ret_sh @ ret_init in
                let released =
                  mark_released ctx (List.concat_map (fun f -> f.objs) !frames @ formal_objs) loc
                  @ release_allocas loc
                in
                let pre = take_pending ctx in
                (* the return from a start function ends its thread, whose
                   frame is no root once released: a thread that lost a
                   block and then ended passed here after it, so memtrack
                   may be checked here, with an empty site table *)
                let ends_thread =
                  match ctx.mt3_check with
                  | Some c when ctx.threaded && Hashtbl.mem ctx.start_fns fd.svar.vid ->
                      let _, _, _, sn = site_arrays ctx in
                      List.map
                        (fun s -> Hashtbl.replace skip s.sid (); s)
                        (thread_probe ctx fd c [ stmt (Set (Cil.var sn, iconst 0, loc)) ] "thread-end")
                  | _ -> []
                in
                if ends_thread = [] then wrap s (pre @ ret_sh @ released) (Return (eo', loc))
                else begin
                  let inner = Cil.mkStmt ~valid_sid:true (Return (eo', loc)) in
                  Hashtbl.replace done_ inner.sid ();
                  s.skind <-
                    Block
                      (Cil.mkBlock
                         (List.map (gen_stmt skip) (pre @ ret_sh @ released) @ ends_thread @ [ inner ]))
                end
            | If (e, b1, b2, loc) ->
                let e' = tr_exp ctx e in
                let never =
                  match e.enode with
                  | Lval (Var v, NoOffset) | BinOp (Ne, { enode = Lval (Var v, NoOffset); _ }, _, _) ->
                      Hashtbl.mem user_never v.vid
                  | BinOp (Eq, { enode = Lval (Var v, NoOffset); _ }, c, _)
                    when Cil.constFoldToInt ~machdep:true c = Some Z.one ->
                      Hashtbl.mem user_no_access v.vid
                  | _ -> false
                in
                let b1 = if never then Cil.mkBlock [] else b1 in
                wrap s (take_pending ctx) (If (e', b1, b2, loc))
            | Switch (e, b, l, loc) ->
                let e' = tr_exp ctx e in
                wrap s (take_pending ctx) (Switch (e', b, l, loc))
            | Break loc ->
                wrap s (mark_released ctx (leaving (fun f -> f.kind <> `Block)) loc) (Break loc)
            | Continue loc ->
                wrap s (mark_released ctx (leaving (fun f -> f.kind = `Loop)) loc) (Continue loc)
            | Goto (target, loc) ->
                let left =
                  List.concat_map
                    (fun f -> if f.under !target.sid then [] else f.objs)
                    (let rec upto = function
                       | [] -> []
                       | f :: rest -> if f.under !target.sid then [] else f :: upto rest
                     in
                     upto !frames)
                in
                wrap s (mark_released ctx left loc) (Goto (target, loc))
            | _ -> ()
          end;
          Cil.DoChildren
        end

      method! vblock b =
        let vars = b.blocals in
        (* the variables in scope in this block, for an MT3 check at its head *)
        let scope = List.filter in_scope (vars @ List.concat_map (fun f -> f.vars) !frames) in
        let objs = List.filter (is_object ctx) b.blocals in
        let kind = !next_kind in
        next_kind := `Block;
        let under = if ctx.safety <> None then under_block (Lazy.force ranges) alias b else fun _ -> false in
        b.blocals <- List.filter (fun v -> not (is_object ctx v)) b.blocals;
        let prelude =
          List.map
            (fun v ->
              let info = info_of_var ctx v in
              let a = Hashtbl.find ctx.addr_var v.vid in
              b.blocals <- a :: b.blocals;
              gen_stmt skip
                (call_alloc ~kind:kind_local info (iconst (units ctx info v.vtype)) v.vdecl
                   (Some (Cil.var a))))
            objs
        in
        (* safety: the companions of the pointer locals, NULL's shadow until
           assigned (an uninitialised pointer is then caught when used) *)
        let shadows =
          if ctx.safety = None then []
          else
            List.concat_map
              (fun v ->
                match var_shape ctx v with
                | Some shape when not (Hashtbl.mem ctx.shadow_vars v.vid) ->
                    let vb = Cil.makeLocalVar fd ~insert:false (fresh_name ctx (v.vname ^ "__base")) shape in
                    let vl = Cil.makeLocalVar fd ~insert:false (fresh_name ctx (v.vname ^ "__len")) shape in
                    Hashtbl.replace ctx.roles vb.vid "shadow";
                    Hashtbl.replace ctx.roles vl.vid "shadow";
                    Hashtbl.replace ctx.shadow_vars v.vid (vb, vl);
                    b.blocals <- b.blocals @ [ vb; vl ];
                    fd.slocals <- fd.slocals @ [ vb; vl ];
                    if Ast_types.is_ptr v.vtype || Ast_types.is_integral v.vtype then
                      [ gen_stmt skip (Set (Cil.var vb, iconst 0, v.vdecl));
                        gen_stmt skip (Set (Cil.var vl, iconst 0, v.vdecl)) ]
                    else []
                | _ -> [])
              b.blocals
        in
        (* --uninit=check: the checked variables of this block start
           unwritten *)
        let resets =
          if not ctx.uninit_check then []
          else
            List.concat_map
              (fun v ->
                match tracked ctx v with
                | Some sv when Hashtbl.mem ctx.check_targets v.vid ->
                    init_fill ctx fd (Cil.var sv) sv.vtype 0
                | _ -> [])
              vars
        in
        frames := { objs; kind; under; vars } :: !frames;
        Cil.DoChildrenPost
          (fun b ->
            frames := List.tl !frames;
            (* the end of a block that ends with a jump is not reached; marks
               there would be dead code the front end normalises away *)
            let rec ends_with_jump stmts =
              match List.rev stmts with
              | { skind = Return _ | Goto _ | Break _ | Continue _; _ } :: _ -> true
              | { skind = Block b'; _ } :: _ -> ends_with_jump b'.bstmts
              | _ -> false
            in
            let released =
              if ends_with_jump b.bstmts then []
              else List.map (gen_stmt skip) (mark_released ctx objs loc0)
            in
            (* MT3: memtrack is checked when the probe says so, and the
               execution then ends *)
            let mt3_probe ?(scope = scope) c point =
              thread_probe ctx fd c
                (site_roots ctx fd (scope @ Hashtbl.find ctx.orig_formals fd.svar.vid) loc0)
                point
            in
            (* at the head of a loop's body, and at the entry of a function of
               mt3_entry (after its local blocks are allocated) *)
            let probe =
              match ctx.mt3_check with
              | Some c when kind = `Loop -> mt3_probe c "loop-head"
              | Some c when b == fd.sbody && Hashtbl.mem ctx.mt3_entry fd.svar.vid ->
                  mt3_probe c "function-entry"
              | _ -> []
            in
            (* before a statement a backward goto jumps to: the statement keeps
               its labels (the gotos jump to it) and becomes a block of the
               check and its former kind *)
            Option.iter
              (fun c ->
                List.iter
                  (fun (st : stmt) ->
                    if Hashtbl.mem ctx.mt3_targets st.sid then begin
                      Hashtbl.remove ctx.mt3_targets st.sid;
                      let scope = Option.value ~default:scope (Hashtbl.find_opt target_scope st.sid) in
                      let body = Cil.mkStmt ~valid_sid:true st.skind in
                      st.skind <- Block (Cil.mkBlock (mt3_probe ~scope c "goto-target" @ [ body ]))
                    end)
                  b.bstmts)
              ctx.mt3_check;
            b.bstmts <- prelude @ shadows @ resets @ probe @ b.bstmts @ released;
            b)
    end
  in
  ignore (Visitor.visitFramacFunction visitor fd);
  (* object parameters: the parameter is renamed v_in, the object gets a block
     at entry and the value passed in (with its shadow, in a safety mode) *)
  let entry =
    List.concat_map
      (fun v ->
        if not (is_object ctx v) then []
        else begin
          let info = info_of_var ctx v in
          let a = Hashtbl.find ctx.addr_var v.vid in
          let orig = v.vname in
          v.vname <- fresh_name ctx (orig ^ "_in");
          fd.sbody.blocals <- a :: fd.sbody.blocals;
          let store =
            if info.byte then store_bytes ctx info (Cil.evar a) v.vtype (Cil.evar v) v.vdecl
            else [ Set ((Var info.arr, Index (Cil.evar a, NoOffset)), Cil.evar v, v.vdecl) ]
          in
          let shadow =
            match List.find_opt (fun (v', _, _) -> v' == v) formal_shadows with
            | Some (_, vb, vl) ->
                write_shadow ctx (Var v, NoOffset) (Cil.evar vb, Cil.evar vl) v.vdecl
            | None -> []
          in
          let pre = take_pending ctx in
          List.map stmt
            ((call_alloc ~kind:kind_local info (iconst (units ctx info v.vtype)) v.vdecl
                (Some (Cil.var a))
              :: pre)
            @ store @ shadow)
        end)
      formal_objs
  in
  let saves =
    List.map (fun (info, v) -> stmt (Set (Cil.var v, Cil.evar info.free, loc0))) alloca_marks
  in
  fd.sbody.bstmts <- saves @ entry @ init_entry @ fd.sbody.bstmts;
  fd.slocals <-
    List.filter (fun v -> not (is_object ctx v)) fd.slocals
    @ List.filter_map (fun v -> Hashtbl.find_opt ctx.addr_var v.vid) objs
      |> List.filter (fun a -> not (List.memq a fd.sformals));
  ctx.cur_fd <- None

(* The violation markers the output calls, for the record: name, property
   and the status the marker's definition exits with. With the reach-error
   markers the one marker stands for every property and the output only
   declares it, so it has no status of its own. *)
let violations ctx =
  match (ctx.safety, ctx.markers) with
  | Some (Memory_safety | Memory_cleanup), Split ->
      List.map
        (fun (prop, vi) -> (vi.vname, property_name prop, Some (snd (marker_of prop))))
        ctx.marker_fns
  | Some (Memory_safety | Memory_cleanup), Reach_error -> (
      match ctx.violation_fn with
      | Some vi ->
          (vi.vname, "valid-memsafety", None)
          :: (if ctx.init_check <> None || Hashtbl.length ctx.init_struct_checks > 0 then
                [ (vi.vname, property_name Uninit_read, None) ]
              else [])
      | None -> [])
  | _ -> (
      (match ctx.overflow_marker with
       | Some vi -> [ (vi.vname, "no-overflow", None) ]
       | None -> [])
      @ (match ctx.race_marker with
         | Some vi -> [ (vi.vname, "no-data-race", None) ]
         | None -> [])
      @
      match ctx.uninit_marker with
      | Some vi -> [ (vi.vname, property_name Uninit_read, None) ]
      | None -> [])

(* ---- regions, static objects, types ---- *)

(* The generated globals of a region: the array, the next free index, the
   allocator. *)
let make_region ?addr ctx (reg : Regions.region) ~byte sigma =
  let k = reg.rid in
  (* the blocks of a region whose pointers hold addresses are aligned as
     malloc aligns (16 bytes on the x86 machines, 32-bit and 64-bit; a
     variable needs no more): each starts at a multiple of [align] cells,
     the fewest whose bytes are a multiple of 16 *)
  let align =
    match addr with
    | Some (_, _, s) ->
        let rec gcd a b = if b = 0 then a else gcd b (a mod b) in
        16 / gcd 16 s
    | None -> 1
  in
  (* the indices whose addresses lie in the region's own range *)
  let last_index =
    match addr with
    | Some (_, range, s) ->
        Z.to_int (Z.min (Z.of_int 0x7fffffff) (Z.pred (Z.div range (Z.of_int s))))
    | None -> 0x7fffffff
  in
  if (not ctx.unbounded) && ctx.size - 1 > last_index then
    unsupported
      "region %d's array is longer than the addresses the address model gives the region" k;
  let addr = Option.map (fun (base, _, s) -> (base, s)) addr in
  let cell = tr_type sigma in
  let arr =
    Cil.makeGlobalVar (fresh_name ctx (Printf.sprintf "p2a_mem%d" k))
      (Cil_const.mk_tarray cell (Some (iconst ctx.size)))
  in
  let free = Cil.makeGlobalVar (fresh_name ctx (Printf.sprintf "p2a_mem%d_free" k)) ity in
  (* the safety modes' block table, written by the allocator *)
  let table =
    if ctx.safety = None then None
    else
      Some
        ( byte_array ctx (Printf.sprintf "p2a_mem%d__kind" k),
          int_array ctx (Printf.sprintf "p2a_mem%d__blen" k) "generated",
          byte_array ctx (Printf.sprintf "p2a_mem%d__freed" k) )
  in
  let held =
    if ctx.inflight && table <> None && is_heap_region reg then
      Some (int_array ctx (Printf.sprintf "p2a_mem%d__held" k) "generated")
    else None
  in
  (* p2a_allocK(n): the index of n fresh cells. In the safety modes
     p2a_allocK(n, kind) also records the block in the table: it occupies
     max(1, n) cells, so that a block of no cells (malloc(0)) does not share
     its first index with the next one, while its shadow length stays n; and
     a block that does not fit in the array stops the execution (see
     [exhausted_call]). *)
  (* The cycle: the counter runs through [1, k] and starts again from 1
     (k at most 2^31 - 1; [cyclic_place] below fixes k and the block sizes
     it admits). Used with
     --unbounded-regions, where no block exhausts the array, so the counter
     must not end an execution either.
     Precondition: 1 <= free and 1 <= c. Guarantees: 1 <= free <= 2^31 - 1
     afterwards, free advances by c until it would leave that range, and no
     operation is undefined.
     Why each part: [free + c] in signed int overflows after about 2^31
     allocations in a program that allocates without bound (a
     non-terminating recursion that mallocs); signed overflow read as
     undefined stops the execution there, so every execution is finite and a
     non-terminating program looks terminating. Plain unsigned wrapping is
     not enough: the counter becomes negative, and the block checks' assumption
     [base >= 0] stops the execution instead; wrapping modulo 2^31 reaches 0,
     which the program reads as a failed allocation (NULL) and aborts on. The
     range [1, 2^31 - 1] avoids both. In a region whose pointers hold
     addresses the range ends at the last index whose address is the
     region's own ([last_index]), for the same reason. Once 2^31 - 1 cells
     have been allocated in all, blocks share indices with earlier ones,
     which one allocation of INT_MAX bytes in a byte region already does; so
     the modes that check memory safety and --allocation-counter-stops use
     [stopping_bump] instead. *)
  (* [cyclic_place r c], with r already set to free and 1 <= c: the cycle
     above over the range [1, k], k = min(last_index, 2^30), after a premise
     ([assume_fn]) that c <= k - 1: free := ((free - 1 + c) mod k) + 1,
     computed in unsigned int; the block starts at the old counter (r is not
     changed).
     Why k and the premise: the block [r, r + c - 1] starts wherever the
     counter is, and the rewritten program's own index arithmetic on it
     (base + offset, one past the end, the zeroing loop's r + i) is int
     arithmetic.  With r <= k and c <= k - 1, r + c <= 2k - 1 <= 2^31 - 1,
     so no index into a block, nor the one past its end, overflows.  With the
     range [1, last_index] and only c <= 2^31 - 1, a second block could run
     past 2^31 - 1 (a string of length 2 after one of length 2^31 - 2), and a
     block of 2^31 - 1 cells had no index one past its end (blocks start at
     1, index 0 being NULL); a question that reads signed overflow as
     undefined answered through either.
     Why not a branch that restarts a non-fitting block at index 1: it does
     the same without the smaller range, but a block start that depends on a
     branch cost answers that the counter alone did not (a string copy
     between two alloca'd blocks, proved terminating in seconds, then timed
     out).
     Guarantees: with 1 <= free <= k on entry, every execution that passes
     the premise has 1 <= r <= k, r + c <= 2^31 - 1 and 1 <= free <= k
     afterwards; no operation here is undefined.  Every execution that
     allocates fewer than k cells in all gets the same blocks as without the
     cycle; an execution that allocates without bound stays infinite.  What
     is lost: the executions that request a block of k cells or more (2^30
     in a region without addresses), as [cells_of]'s premise loses those of
     2^31 cells or more.  Regions whose addresses end below 2^30 keep the
     range they had, and a block may still run past their last index, as
     before. *)
  let cyclic_place ~fn r c =
    let k = min last_index (1 lsl 30) in
    (match c.enode with
     | Lval (Var cv, NoOffset) ->
         ctx.cyclic_bumps <-
           { cb_fn = fn; cb_free = free.vname; cb_count = cv.vname; cb_k = k } :: ctx.cyclic_bumps
     | _ -> ());
    let uity = Cil_const.uintType in
    let u e = Cil.mkCast ~newt:uity e in
    let ub op a b = mk (BinOp (op, a, b, uity)) in
    let uconst n = Cil.kinteger ~loc:loc0 IUInt n in
    ignore r;
    [ stmt (Call (None, Var (assume_fn ctx), [ bin Le c (iconst (k - 1)) ], loc0));
      stmt
        (Set
           ( Cil.var free,
             Cil.mkCast ~newt:ity
               (ub PlusA
                  (ub Mod (ub PlusA (ub MinusA (u (Cil.evar free)) (uconst 1)) (u c)) (uconst k))
                  (uconst 1)),
             loc0 )) ]
  in
  (* [stopping_bump r c], with r already set to free: the execution ends where
     the block [r, r + c - 1] does not fit below [last_index], as a premise
     ([assume_fn]) rather than a branch, and otherwise free := r + c. Used
     with --unbounded-regions in the modes that check memory safety, and in
     the others with --allocation-counter-stops, instead of [cyclic_place],
     whose blocks share indices with live ones once the cells allocated in
     all pass the range: one malloc(INT_MAX) in a byte region does it, and a
     solver that picks extreme sizes finds that execution at once.
     Precondition: 1 <= r = free <= last_index (the counter starts there and
     only this bump moves it). Guarantees: free = r + c <= last_index
     afterwards, so the addition cannot overflow (the range's last index is
     never handed out, which costs nothing); for c < 1 the premise holds and
     free does not grow. What is lost: the executions that allocate more than
     last_index - 1 cells in one region in all; a violation such an execution
     shows earlier is still seen. A termination question needs the cycle
     instead, so that an execution allocating without bound stays
     infinite. *)
  let stopping_bump r c =
    [ stmt
        (Call
           ( None,
             Var (assume_fn ctx),
             [ bin Le c (bin MinusA (iconst last_index) (Cil.evar r)) ],
             loc0 ));
      stmt (Set (Cil.var free, bin PlusA (Cil.evar free) c, loc0)) ]
  in
  let mk_alloc ?zero ~zeroed () =
    let name = Printf.sprintf (if zeroed then "p2a_alloc0_%d" else "p2a_alloc%d") k in
    let fd = Cil.emptyFunction (fresh_name ctx name) in
    Cil.setReturnType fd ity;
    let n = Cil.makeFormalVar fd "n" ity in
    let r = Cil.makeLocalVar fd "r" ity in
    let body =
      match table with
      | None ->
          let bump = stmt (Set (Cil.var free, mk (BinOp (PlusA, Cil.evar free, Cil.evar n, ity)), loc0)) in
          stmt (Set (Cil.var r, Cil.evar free, loc0))
          ::
          (if not ctx.unbounded then [ bump ]
           else if ctx.counter_stops then
             (* n < 1 passes the premise (last_index - r >= 0) and moves the
                counter down or not at all, as without --unbounded-regions *)
             stopping_bump r (Cil.evar n)
           else
             (* cyclic_place needs n >= 1; a smaller n cannot overflow upwards *)
             [ if_stmt (bin Lt (Cil.evar n) (iconst 1)) [ bump ]
                 (cyclic_place ~fn:fd.svar.vname r (Cil.evar n)) ])
      | Some (kind, blen, _) ->
          let kd = Cil.makeFormalVar fd "kind" ity in
          let c = Cil.makeLocalVar fd "c" ity in
          [ stmt (Set (Cil.var r, Cil.evar free, loc0));
            stmt (Set (Cil.var c, Cil.evar n, loc0));
            if_stmt (bin Lt (Cil.evar c) (iconst 1)) [ stmt (Set (Cil.var c, iconst 1, loc0)) ] [] ]
          (* a block that does not fit in the array: the execution stops; an
             unbounded array fits every block *)
          @ (if ctx.unbounded then []
             else
               [ if_stmt
                   (bin Gt (bin PlusA (Cil.evar r) (Cil.evar c)) (iconst ctx.size))
                   [ stmt (exhausted_call ctx loc0) ]
                   [] ])
          @ (match ctx.safety with
             | _ when not ctx.unbounded ->
                 [ stmt (Set (Cil.var free, bin PlusA (Cil.evar free) (Cil.evar c), loc0)) ]
             (* a checking mode must not let a block share cells with a live
                one: cycling, the block after a malloc(INT_MAX) in a byte
                region started at the same index, and freeing both was
                reported as a double free that no execution has *)
             | Some (Memory_safety | Memory_cleanup) -> stopping_bump r (Cil.evar c)
             | _ when ctx.counter_stops -> stopping_bump r (Cil.evar c)
             | _ -> cyclic_place ~fn:fd.svar.vname r (Cil.evar c))
          @ when_below ctx (Cil.evar r)
                 [ stmt (Set (aidx kind (Cil.evar r), Cil.mkCast ~newt:Cil_const.ucharType (Cil.evar kd), loc0));
                   stmt (Set (aidx blen (Cil.evar r), Cil.evar c, loc0)) ]
          @ (if ctx.count_heap then
               [ if_stmt (bin Eq (Cil.evar kd) (iconst kind_heap)) [ stmt (heap_live_step ctx PlusA) ] [] ]
             else [])
          @
          (* the caller's temporary is the block's only holder until it writes
             it (see [held_step]); counted inside this atomic step *)
          match held with
          | Some h ->
              [ if_stmt (bin Eq (Cil.evar kd) (iconst kind_heap))
                  (when_below ctx (Cil.evar r)
                     [ stmt (Set (aidx h (Cil.evar r), bin PlusA (rd h (Cil.evar r)) (iconst 1), loc0)) ])
                  [] ]
          | None -> []
    in
    let body =
      if not zeroed then body
      else
        let i = Cil.makeLocalVar fd "i" ity in
        body
        @ Cil.mkForIncr ~iter:i ~first:(iconst 0) ~stopat:(Cil.evar n) ~incr:(iconst 1)
            ~body:
              [ stmt
                  (Set
                     ( (Var arr, Index (add (Cil.evar r) (Cil.evar i), NoOffset)),
                       (match zero with
                        | Some z -> z
                        | None -> Cil.mkCast ~newt:cell (iconst 0)),
                       loc0 )) ]
            ()
    in
    fd.sbody.bstmts <- body @ [ Cil.mkStmt ~valid_sid:true (Return (Some (Cil.evar r), loc0)) ];
    fd
  in
  let info =
    { reg; byte; sigma; arr; free; alloc = mk_alloc ~zeroed:false (); alloc0 = None;
      zero = None; next_static = align; addr; align; access = Hashtbl.create 4;
      shadow_arrays = None;
      table; check = None; release = None; release_alloca = None; release_vla = None;
      flag_read = None; clear = None; mark = None; point = None; held }
  in
  let needs_zeroed =
    List.exists
      (function Regions.Alloc s -> s.PointsTo.allocator = "calloc" | _ -> false)
      reg.objects
  in
  if needs_zeroed then begin
    let zero =
      if Ast_types.is_struct sigma then begin
        let z = Cil.makeGlobalVar (fresh_name ctx (Printf.sprintf "p2a_zero%d" k)) cell in
        info.zero <- Some z;
        Some (Cil.evar z)
      end
      else None
    in
    info.alloc0 <- Some (mk_alloc ?zero ~zeroed:true ())
  end;
  info

(* The call that tells a downstream reading the output's IR that region
   array [arr] starts with arbitrary contents.  The region arrays are C
   globals, so C starts them at 0, while their cells beyond the static
   objects stand for heap and local objects, whose contents are
   indeterminate; a reader of the IR alone would take the 0.  The function
   is named after the array, exactly (a downstream finds the array from the
   name, so a renamed function would name another one), takes and returns
   nothing and does nothing, so the C reading is unchanged. *)
let arbitrary_call ctx arr =
  let name = "__p2a_arbitrary_" ^ arr.vname in
  if Hashtbl.mem ctx.names_used name then
    not_implemented "the name %s, which the output needs for a region" name;
  Hashtbl.add ctx.names_used name ();
  let fd = Cil.emptyFunction name in
  Cil.update_var_type fd.svar (Cil_const.mk_tfun Cil_const.voidType (Some []) false);
  fd.sbody.bstmts <- [ Cil.mkStmt ~valid_sid:true (Return (None, loc0)) ];
  add_helper ctx fd;
  Call (None, Var fd.svar, [], loc0)

(* main's prelude: first each region array made arbitrary (above), then every
   cell of every static object written as C requires (zero, then the
   initialiser), so a static object's cells are as C says whichever reading
   is taken.  Safety mode's shadow arrays and block tables keep C's zeros:
   their meaning depends on them. *)
let static_init ctx main_fd (inits : (varinfo * init_or_str option) list) =
  ctx.cur_fd <- Some main_fd;
  let stmts = ref [] in
  let emit_i i = stmts := stmt i :: !stmts in
  let emit_stmts l = stmts := List.rev_append l !stmts in
  Hashtbl.fold (fun rid info acc -> (rid, info) :: acc) ctx.infos []
  |> List.sort (fun (a, _) (b, _) -> compare a b)
  |> List.iter (fun (_, info) -> emit_i (arbitrary_call ctx info.arr));
  List.iter
    (fun (v, init) ->
      let info = info_of_var ctx v in
      let base = Hashtbl.find ctx.static_index v.vid in
      let n = units ctx info v.vtype in
      let cell = tr_type info.sigma in
      let zero () =
        if Ast_types.is_struct info.sigma then begin
          let z =
            match info.zero with
            | Some z -> z
            | None ->
                let z =
                  Cil.makeGlobalVar
                    (fresh_name ctx (Printf.sprintf "p2a_zero%d" info.reg.rid))
                    cell
                in
                info.zero <- Some z;
                z
          in
          Cil.evar z
        end
        else Cil.mkCast ~newt:cell (iconst 0)
      in
      let at i = (Var info.arr, Index (i, NoOffset)) in
      (match info.table with
       | Some (kind, blen, _) ->
           emit_i (Set (aidx kind (iconst base), Cil.mkCast ~newt:Cil_const.ucharType (iconst kind_static), v.vdecl));
           (* the cells up to the next block, for the walk over the blocks:
              in a region whose blocks are aligned, a whole number of
              alignments *)
           emit_i
             (Set
                ( aidx blen (iconst base),
                  iconst ((max 1 n + info.align - 1) / info.align * info.align),
                  v.vdecl ))
       | None -> ());
      (* the cells a string initialiser writes next are not zeroed first: a
         loop over them (a string literal of 9 characters or more) is a loop
         every path from the start goes round, for nothing *)
      let first =
        match init with
        | Some (StrInit (Str s)) -> min n (String.length s)
        | _ -> 0
      in
      if Hashtbl.mem ctx.extern_objects v.vid then ()
      else if n - first <= 8 then
        for j = first to n - 1 do
          emit_i (Set (at (iconst (base + j)), zero (), v.vdecl))
        done
      else begin
        let it = Cil.makeLocalVar main_fd (fresh_name ctx "p2a_i") ity in
        Hashtbl.replace ctx.roles it.vid "generated";
        emit_stmts
          (Cil.mkForIncr ~iter:it ~first:(iconst (base + first)) ~stopat:(iconst (base + n))
             ~incr:(iconst 1)
             ~body:[ stmt (Set (at (Cil.evar it), zero (), v.vdecl)) ]
             ())
      end;
      match init with
      | Some (CInit i) ->
          List.iter emit_i (init_stores ctx ~implicit:false ~loc:v.vdecl v i)
      | Some (StrInit (Str s)) ->
          String.iteri
            (fun j c ->
              emit_i
                (Set
                   ( at (iconst (base + j)),
                     Cil.mkCast ~newt:cell (Cil.kinteger ~loc:loc0 IChar (Char.code c)),
                     v.vdecl )))
            s
      | Some (StrInit (Wstr _)) -> not_implemented "a wide string literal"
      | None -> ())
    inits;
  ctx.cur_fd <- None;
  List.rev !stmts

(* memtrack: the global telling a pass something happened (fixpoint: a block
   was marked; guess: a pointer reached a guessed block). *)
let mt_flag ctx =
  match List.find_map (function GVar (v, _, _) when v.vname = "p2a_mt_flag" -> Some v | _ -> None) ctx.helpers with
  | Some v -> v
  | None ->
      let v = Cil.makeGlobalVar (fresh_name ctx "p2a_mt_flag") ity in
      Hashtbl.replace ctx.roles v.vid "generated";
      ctx.helpers <- GVar (v, { init = None }, loc0) :: ctx.helpers;
      v

(* memtrack: per block of a heap region, marked (fixpoint: tracked; guess: in
   the guessed set S). *)
let mark_array ctx info =
  match info.mark with
  | Some m -> m
  | None ->
      let suffix = if ctx.memtrack = Some Fixpoint then "mark" else "S" in
      let m = byte_array ctx (Printf.sprintf "p2a_mem%d__%s" info.reg.rid suffix) in
      info.mark <- Some m;
      m

(* memtrack: p2a_mt_pointK(v, b), for a pointer of value v and shadow b into
   heap region K: the pointer points to the block b when b is a block's first
   index and v lies in the block or right after it (a pointer moved past it
   by arithmetic points to no block). Fixpoint: the block is marked tracked,
   and the flag set if it was not. Guess: the flag is set if the block is in
   S. *)
let point_fn ctx info =
  match info.point with
  | Some f -> f.svar
  | None ->
      let kind, blen, _ = block_table ctx info in
      let mark = mark_array ctx info in
      let flag = mt_flag ctx in
      let fd = Cil.emptyFunction (fresh_name ctx (Printf.sprintf "p2a_mt_point%d" info.reg.rid)) in
      Cil.setReturnType fd Cil_const.voidType;
      (* the value is the pointer's: an address where the region's pointers
         hold addresses *)
      let v = Cil.makeFormalVar fd "v" (if info.addr = None then ity else !ptr_type) in
      let b = Cil.makeFormalVar fd "b" ity in
      let eb = Cil.evar b
      and off = bin MinusA (to_index ~nullable:true info (Cil.evar v)) (Cil.evar b) in
      let action =
        match ctx.memtrack with
        | Some Fixpoint ->
            [ if_stmt (mk (UnOp (LNot, rd mark eb, ity)))
                [ stmt (Set (aidx mark (copy eb), uchar_one, loc0));
                  stmt (Set (Cil.var flag, iconst 1, loc0)) ]
                [] ]
        | _ -> [ if_stmt (rd mark eb) [ stmt (Set (Cil.var flag, iconst 1, loc0)) ] [] ]
      in
      let rec all conds body =
        match conds with [] -> body | c :: cs -> [ if_stmt c (all cs body) [] ]
      in
      fd.sbody.bstmts <-
        all
          ([ bin Gt (copy eb) (iconst 0) ]
           @ Option.to_list (below_size ctx (copy eb))
           @ [ bin Ne (Cil.mkCast ~newt:ity (rd kind (copy eb))) (iconst 0);
            bin Ge off (iconst 0);
            bin Le (copy off) (rd blen (copy eb)) ])
          action;
      add_helper ctx fd;
      info.point <- Some fd;
      fd.svar

(* The weak function the guess form draws each block's membership in S
   from: a nondeterministic choice for a verifier, which a checking tool can
   replace by its own definition to try every choice. *)
let guess_fn ctx =
  match ctx.guess_fn with
  | Some f -> f
  | None ->
      let nd = declare_function ctx "__VERIFIER_nondet_int" ity [] in
      let fd = Cil.emptyFunction (fresh_name ctx "__p2a_guess") in
      Cil.setReturnType fd ity;
      fd.svar.vattr <- Ast_attributes.add ("weak", []) fd.svar.vattr;
      let r = Cil.makeLocalVar fd "r" ity in
      fd.sbody.bstmts <-
        [ stmt (Call (Some (Cil.var r), Var nd, [], loc0));
          Cil.mkStmt ~valid_sid:true (Return (Some (bin Ne (Cil.evar r) (iconst 0)), loc0)) ];
      add_helper ctx fd;
      ctx.guess_fn <- Some fd.svar;
      fd.svar

(* The body of the end check. memcleanup: a heap block not released is a
   violation. memtrack: a heap block not released that no root reaches is
   one; the roots are the pointers held in globals, in the live blocks that
   are not heap blocks (static, local and alloca blocks: the locals of the
   callers the variables made objects for this are among them) and in the
   site table (the frame the end is in). *)
let fill_end_check ?(memtrack = false) ?(prop = Valid_memtrack) ?(at_return = false) ctx file check =
  Cil.setReturnType check Cil_const.voidType;
  let heaps = heap_infos ctx in
  let is_heap info = List.memq info heaps in
  let narrow = memtrack && ctx.narrow in
  let newvar () = fresh_local ctx check "p2a_j" ity in
  let live = bin Ne (Cil.evar (heap_live ctx)) (Cil.kinteger ~loc:loc0 IULongLong 0) in
  let body =
    match (if memtrack then ctx.memtrack else None) with
    | None ->
        (* some heap block is not released exactly when the count is not 0 *)
        [ if_stmt live [ stmt (violation ctx Valid_memcleanup loc0) ] [] ]
    | Some form ->
        let flag = mt_flag ctx in
        let point info v b = [ stmt (Call (None, Var (point_fn ctx info), [ v; b ], loc0)) ] in
        (* the pointers held in the globals *)
        let seen = Hashtbl.create 16 in
        let globals =
          List.concat_map
            (function
              | (GVar (v, _, _) | GVarDecl (v, _))
                when (not (Hashtbl.mem seen v.vid)) && (not (Ast_types.is_fun v.vtype))
                     && (not (Ast_info.is_string_literal v)) && (not (is_object ctx v))
                     && has_ptr v.vtype -> (
                  Hashtbl.replace seen v.vid ();
                  match heap_target ctx (PointsTo.var_node ctx.st v) with
                  | Some info ->
                      slots ctx ~newvar v.vtype (Var v, NoOffset) (var_shadow_base ctx v) (point info)
                  | None -> [])
              | _ -> [])
            file.globals
        in
        (* the site table *)
        let sval, sbase, sreg, sn = site_arrays ctx in
        let site =
          let i = newvar () in
          let ei = Cil.evar i in
          let rec chain = function
            | [] -> []
            | info :: rest ->
                [ if_stmt
                    (bin Eq (rd sreg ei) (iconst info.reg.rid))
                    (point info (rd sval (copy ei)) (rd sbase (copy ei)))
                    (chain rest) ]
          in
          Cil.mkForIncr ~iter:i ~first:(iconst 0) ~stopat:(Cil.evar sn) ~incr:(iconst 1)
            ~body:(chain heaps) ()
        in
        (* the regions whose cells may hold a pointer into a heap region: the
           pointers in the cells of block b *)
        let scanned =
          List.filter_map
            (fun (r : Regions.region) ->
              let info = info_of_region ctx r in
              match heap_target ctx r.rep with
              | Some target when info.byte || has_ptr info.sigma -> Some (info, target)
              | _ -> None)
            ctx.regs.list
        in
        let cells info target b =
          let _, blen, _ = block_table ctx info in
          let i = newvar () in
          let ei = Cil.evar i in
          let inner =
            if info.byte then begin
              let sb, _ = shadow_arrays ctx info in
              let ld, _ = accessors ctx info ity in
              let t = fresh_local ctx check "p2a_p" ity in
              [ if_stmt (bin Ne (rd sb ei) (iconst 0))
                  (stmt (Call (Some (Cil.var t), Var ld.svar, [ copy ei ], loc0))
                   :: point target (Cil.evar t) (rd sb (copy ei)))
                  [] ]
            end
            else if Ast_types.is_ptr info.sigma then begin
              let sb, _ = shadow_arrays ctx info in
              point target (rd info.arr ei) (rd sb (copy ei))
            end
            else slots ctx ~newvar info.sigma (aidx info.arr ei) None (point target)
          in
          Cil.mkForIncr ~iter:i ~first:(copy b) ~stopat:(bin PlusA (copy b) (rd blen (copy b)))
            ~incr:(iconst 1) ~body:inner ()
        in
        (* the contents of the live blocks of the scanned regions; for a heap
           region only those [scan_heap] admits (fixpoint: tracked; guess:
           not in S) *)
        let scan ~heap_cond =
          List.concat_map
            (fun (info, target) ->
              let _, _, freed = block_table ctx info in
              blocks_loop ctx info check (fun b ->
                  let live body = [ if_stmt (mk (UnOp (LNot, rd freed b, ity))) body [] ] in
                  if is_heap info then live [ if_stmt (heap_cond info (copy b)) (cells info target b) [] ]
                  else live (cells info target b)))
            scanned
        in

        (match form with
         | Guess when narrow ->
             (* --memtrack-narrow.  The region partition is sound and gives
                each region one target, so a pointer held in a global, in a
                site-table entry or in a cell of region R points into the
                target of its class or into no heap block.  [reached] is
                the closure of the roots' targets: the heap regions a
                tracked block can lie in.  A block of any other heap region
                is tracked by nothing, so it is lost exactly when it is not
                released, which its block table alone tells.

                Among the reached regions, take the strongly connected
                components of the target graph in topological order.  If
                some block is lost, let C be the first component holding a
                lost block and S the lost blocks of C.  A pointer into C
                comes from a root, from a cell of a region of C, or from a
                cell of a region of an earlier component or of an
                unreached region; the last two hold no lost block that is
                not released (C is first, and an unreleased block of an
                unreached region is reported above), so no root and no live
                block outside S points into S.  Conversely, an S with no
                such pointer is not tracked, whatever component it is drawn
                in.  So the guess of S is confined to one component, chosen
                nondeterministically, and the roots and cells scanned are
                those whose target is in it.  The guess function draws the
                choice, so a checking tool that tries every choice of the
                guess tries every component too. *)
             let holds_roots (r : Regions.region) =
               List.exists
                 (function
                   | Regions.Var v -> (not at_return) || v.vglob
                   | Regions.Alloc s -> not (List.mem s.PointsTo.allocator heap_allocators))
                 r.objects
             in
             let target_of (info : region_info) =
               if info.byte || has_ptr info.sigma then heap_target ctx info.reg.rep else None
             in
             let seen = Hashtbl.create 16 in
             let global_roots =
               List.filter_map
                 (function
                   | (GVar (v, _, _) | GVarDecl (v, _))
                     when (not (Hashtbl.mem seen v.vid)) && (not (Ast_types.is_fun v.vtype))
                          && (not (Ast_info.is_string_literal v)) && (not (is_object ctx v))
                          && has_ptr v.vtype ->
                       Hashtbl.replace seen v.vid ();
                       Option.map (fun info -> (v, info)) (heap_target ctx (PointsTo.var_node ctx.st v))
                   | _ -> None)
                 file.globals
             in
             let reached = ref [] in
             let rec add info =
               if not (List.memq info !reached) then begin
                 reached := info :: !reached;
                 Option.iter add (target_of info)
               end
             in
             List.iter (fun (_, info) -> add info) global_roots;
             List.iter
               (fun (r : Regions.region) ->
                 if holds_roots r then Option.iter add (target_of (info_of_region ctx r)))
               ctx.regs.list;
             (* after main returns the site table is empty *)
             if not at_return then
               List.iter
                 (fun (h : region_info) -> if List.mem h.reg.rid ctx.site_targets then add h)
                 heaps;
             let is_reached info = List.memq info !reached in
             let lost_heaps = List.filter (fun h -> not (is_reached h)) heaps in
             let live_heaps = List.filter is_reached heaps in
             let lost =
               List.concat_map
                 (fun info ->
                   let kind, _, freed = block_table ctx info in
                   blocks_loop ctx info check (fun b ->
                       [ if_stmt (bin Eq (Cil.mkCast ~newt:ity (rd kind b)) (iconst kind_heap))
                           [ if_stmt (mk (UnOp (LNot, rd freed (copy b), ity)))
                               (unheld info b [ stmt (violation ctx prop loc0) ])
                               [] ]
                           [] ]))
                 lost_heaps
             in
             (* the strongly connected components of the reached heap
                regions (Tarjan; each region has at most one target) *)
             let comps =
               let index = Hashtbl.create 8 and low = Hashtbl.create 8 and on = Hashtbl.create 8 in
               let stack = ref [] and next = ref 0 and out = ref [] in
               let rec visit (h : region_info) =
                 let id = h.reg.rid in
                 Hashtbl.replace index id !next;
                 Hashtbl.replace low id !next;
                 incr next;
                 stack := h :: !stack;
                 Hashtbl.replace on id ();
                 (match target_of h with
                  | Some t when is_reached t ->
                      let tid = t.reg.rid in
                      if not (Hashtbl.mem index tid) then begin
                        visit t;
                        Hashtbl.replace low id (min (Hashtbl.find low id) (Hashtbl.find low tid))
                      end
                      else if Hashtbl.mem on tid then
                        Hashtbl.replace low id (min (Hashtbl.find low id) (Hashtbl.find index tid))
                  | _ -> ());
                 if Hashtbl.find low id = Hashtbl.find index id then begin
                   let rec pop acc =
                     match !stack with
                     | x :: rest ->
                         stack := rest;
                         Hashtbl.remove on x.reg.rid;
                         if x == h then x :: acc else pop (x :: acc)
                     | [] -> acc
                   in
                   out := pop [] :: !out
                 end
               in
               List.iter (fun h -> if not (Hashtbl.mem index h.reg.rid) then visit h) live_heaps;
               List.rev !out
             in
             let g = fresh_local ctx check "p2a_g" ity in
             let any = fresh_local ctx check "p2a_any" ity in
             let guess = guess_fn ctx in
             let one comp =
               let in_c info = List.memq info comp in
               let draw =
                 List.concat_map
                   (fun info ->
                     let kind, _, freed = block_table ctx info in
                     let mark = mark_array ctx info in
                     blocks_loop ctx info check (fun b ->
                         [ stmt (Set (aidx mark b, Cil.mkCast ~newt:Cil_const.ucharType (iconst 0), loc0));
                           if_stmt (bin Eq (Cil.mkCast ~newt:ity (rd kind (copy b))) (iconst kind_heap))
                             [ if_stmt (mk (UnOp (LNot, rd freed (copy b), ity)))
                                 (unheld info b
                                    [ stmt (Call (Some (Cil.var g), Var guess, [], loc0));
                                      if_stmt (Cil.evar g)
                                        [ stmt (Set (aidx mark (copy b), uchar_one, loc0));
                                          stmt (Set (Cil.var any, iconst 1, loc0)) ]
                                        [] ])
                                 [] ]
                             [] ]))
                   comp
               in
               let globals_c =
                 List.concat_map
                   (fun (v, info) ->
                     if in_c info then
                       slots ctx ~newvar v.vtype (Var v, NoOffset) (var_shadow_base ctx v) (point info)
                     else [])
                   global_roots
               in
               let site_c =
                 let heaps_c = List.filter (fun h -> List.mem h.reg.rid ctx.site_targets) comp in
                 if at_return || heaps_c = [] then []
                 else begin
                   let sval, sbase, sreg, sn = site_arrays ctx in
                   let i = newvar () in
                   let ei = Cil.evar i in
                   let rec chain = function
                     | [] -> []
                     | info :: rest ->
                         [ if_stmt
                             (bin Eq (rd sreg ei) (iconst info.reg.rid))
                             (point info (rd sval (copy ei)) (rd sbase (copy ei)))
                             (chain rest) ]
                   in
                   Cil.mkForIncr ~iter:i ~first:(iconst 0) ~stopat:(Cil.evar sn) ~incr:(iconst 1)
                     ~body:(chain heaps_c) ()
                 end
               in
               (* the cells that may point into the component: of the regions
                  that hold roots or are reached; a heap block of the
                  component is skipped when it is in S *)
               let scan_c =
                 List.concat_map
                   (fun (r : Regions.region) ->
                     let info = info_of_region ctx r in
                     match target_of info with
                     | Some target when in_c target && (holds_roots r || is_reached info) ->
                         let _, _, freed = block_table ctx info in
                         blocks_loop ctx info check (fun b ->
                             let body =
                               if in_c info then
                                 [ if_stmt
                                     (mk (UnOp (LNot, rd (mark_array ctx info) (copy b), ity)))
                                     (cells info target b) [] ]
                               else cells info target b
                             in
                             [ if_stmt (mk (UnOp (LNot, rd freed b, ity))) body [] ])
                     | _ -> [])
                   ctx.regs.list
               in
               [ stmt (Set (Cil.var flag, iconst 0, loc0)); stmt (Set (Cil.var any, iconst 0, loc0)) ]
               @ draw @ globals_c @ site_c @ scan_c
               @ [ if_stmt (Cil.evar any)
                     [ if_stmt (mk (UnOp (LNot, Cil.evar flag, ity)))
                         [ stmt (violation ctx prop loc0) ]
                         [] ]
                     [] ]
             in
             let c = fresh_local ctx check "p2a_c" ity in
             let rec choose = function
               | [] -> []
               | [ comp ] -> one comp
               | comp :: rest ->
                   [ stmt (Call (Some (Cil.var c), Var guess, [], loc0));
                     if_stmt (Cil.evar c) (one comp) (choose rest) ]
             in
             lost @ choose comps
         | Fixpoint ->
             (* the marks start at the non-heap blocks, the roots add the
                blocks they point to, and the marked blocks' pointers add
                theirs until nothing changes *)
             List.concat_map
               (fun info ->
                 let kind, _, _ = block_table ctx info in
                 let mark = mark_array ctx info in
                 blocks_loop ctx info check (fun b ->
                     [ stmt (Set (aidx mark b, Cil.mkCast ~newt:Cil_const.ucharType (iconst 0), loc0));
                       if_stmt (bin Ne (Cil.mkCast ~newt:ity (rd kind (copy b))) (iconst kind_heap))
                         [ stmt (Set (aidx mark (copy b), uchar_one, loc0)) ]
                         (match info.held with
                          | Some h ->
                              [ if_stmt (bin Gt (rd h (copy b)) (iconst 0))
                                  [ stmt (Set (aidx mark (copy b), uchar_one, loc0)) ]
                                  [] ]
                          | None -> []) ]))
               heaps
             @ globals @ site
             @ [ stmt (Set (Cil.var flag, iconst 1, loc0)) ]
             @ Cil.mkWhile ~guard:(Cil.evar flag)
                 ~body:
                   (stmt (Set (Cil.var flag, iconst 0, loc0))
                   :: scan ~heap_cond:(fun info b -> rd (mark_array ctx info) b))
                 ()
             @ List.concat_map
                 (fun info ->
                   let kind, _, freed = block_table ctx info in
                   let mark = mark_array ctx info in
                   blocks_loop ctx info check (fun b ->
                       [ if_stmt (bin Eq (Cil.mkCast ~newt:ity (rd kind b)) (iconst kind_heap))
                           [ if_stmt (mk (UnOp (LNot, rd freed (copy b), ity)))
                               [ if_stmt (mk (UnOp (LNot, rd mark (copy b), ity)))
                                   [ stmt (violation ctx prop loc0) ]
                                   [] ]
                               [] ]
                           [] ]))
                 heaps
         | Guess ->
             (* S is guessed among the live heap blocks; a violation when S
                holds one, no root points into S, and no live block outside
                S does *)
             let g = fresh_local ctx check "p2a_g" ity in
             let any = fresh_local ctx check "p2a_any" ity in
             let guess = guess_fn ctx in
             [ stmt (Set (Cil.var flag, iconst 0, loc0)); stmt (Set (Cil.var any, iconst 0, loc0)) ]
             @ List.concat_map
                 (fun info ->
                   let kind, _, freed = block_table ctx info in
                   let mark = mark_array ctx info in
                   blocks_loop ctx info check (fun b ->
                       [ stmt (Set (aidx mark b, Cil.mkCast ~newt:Cil_const.ucharType (iconst 0), loc0));
                         if_stmt (bin Eq (Cil.mkCast ~newt:ity (rd kind (copy b))) (iconst kind_heap))
                           [ if_stmt (mk (UnOp (LNot, rd freed (copy b), ity)))
                               (unheld info b
                                  [ stmt (Call (Some (Cil.var g), Var guess, [], loc0));
                                    if_stmt (Cil.evar g)
                                      [ stmt (Set (aidx mark (copy b), uchar_one, loc0));
                                        stmt (Set (Cil.var any, iconst 1, loc0)) ]
                                      [] ])
                               [] ]
                           [] ]))
                 heaps
             @ globals @ site
             @ scan ~heap_cond:(fun info b -> mk (UnOp (LNot, rd (mark_array ctx info) b, ity)))
             @ [ if_stmt (Cil.evar any)
                   [ if_stmt (mk (UnOp (LNot, Cil.evar flag, ity)))
                       [ stmt (violation ctx prop loc0) ]
                       [] ]
                   [] ])
  in
  (* with no live heap block no block is unreachable: the memtrack walk runs
     only when the count is not 0 *)
  let body =
    match (if memtrack then ctx.memtrack else None) with
    | None -> body
    | Some _ -> [ if_stmt (copy live) body [] ]
  in
  check.sbody.bstmts <- body;
  add_helper ctx check

(* p2a_run_atexit(): the functions atexit registered, the latest first, each
   once, called by number (a function registered meanwhile runs too, before
   the ones registered earlier). *)
let fill_run_atexit ctx fd =
  Cil.setReturnType fd Cil_const.voidType;
  match ctx.atexit_table with
  | None -> ()
  | Some (fn, n) ->
      let k = fresh_local ctx fd "p2a_k" ity in
      let rec chain = function
        | [] -> []
        | g :: rest ->
            [ if_stmt
                (bin Eq (Cil.evar k) (iconst (Hashtbl.find ctx.atexit_ids g.vid)))
                [ stmt (Call (None, Var g, [], loc0)) ]
                (chain rest) ]
      in
      fd.sbody.bstmts <-
        Cil.mkWhile
          ~guard:(bin Gt (Cil.evar n) (iconst 0))
          ~body:
            ([ stmt (Set (Cil.var n, bin MinusA (Cil.evar n) (iconst 1), loc0));
               stmt (Set (Cil.var k, rd fn (Cil.evar n), loc0)) ]
            @ chain ctx.atexit_targets)
          ();
      add_helper ctx fd

(* The end at the return from main: the input's main is renamed and a new
   main calls it, then runs the end check with the globals as the only roots
   (main's frame is gone), then returns its result. The static objects are
   initialised by the new main, before the call. *)
let wrap_main ctx file main statics ~run_atexit check =
  let nm = Cil.emptyFunction "main" in
  let ret = Cil.getReturnType main.svar.vtype in
  Cil.setReturnType nm ret;
  let args = List.map (fun v -> Cil.evar (Cil.makeFormalVar nm v.vname v.vtype)) main.sformals in
  main.svar.vname <- fresh_name ctx "__p2a_main";
  let init = static_init ctx nm statics in
  let r =
    if Ast_types.is_void ret then None
    else begin
      let r = Cil.makeLocalVar nm (fresh_name ctx "p2a_r") ret in
      Some r
    end
  in
  let roots =
    match (ctx.safety, check) with
    | Some Memory_safety, Some _ ->
        let _, _, _, sn = site_arrays ctx in
        [ stmt (Set (Cil.var sn, iconst 0, loc0)) ]
    | _ -> []
  in
  let chk = Option.map (fun c -> stmt (Call (None, Var c.svar, [], loc0))) check in
  let atexit =
    match run_atexit with Some f -> [ stmt (Call (None, Var f.svar, [], loc0)) ] | None -> []
  in
  let atomic = if chk = None then [] else enter_atomic ctx loc0 in
  nm.sbody.bstmts <-
    init
    @ [ stmt (Call (Option.map Cil.var r, Var main.svar, args, loc0)) ]
    @ atexit @ atomic @ roots @ Option.to_list chk
    @ [ Cil.mkStmt ~valid_sid:true (Return (Option.map Cil.evar r, loc0)) ];
  Option.iter (fun c -> ctx.end_points <- (c.sid, Main_return) :: ctx.end_points) chk;
  Hashtbl.replace ctx.roles nm.svar.vid "generated";
  List.iter (fun v -> Hashtbl.replace ctx.roles v.vid "generated") (nm.sformals @ nm.slocals);
  file.globals <-
    List.concat_map
      (function GFun (fd, _) as g when fd == main -> [ g; GFun (nm, loc0) ] | g -> [ g ])
      file.globals

(* Safety: the companion fields of every pointer field (and array of
   pointers), placed right after it, so that a structure carries the shadows
   of the pointers it holds. *)
let add_companion_fields ctx ~opaque file =
  List.iter
    (function
      | GCompTag (ci, _) when ci.cstruct && not (Hashtbl.mem opaque ci.ckey) ->
          let taken = Hashtbl.create 8 in
          Option.iter (List.iter (fun f -> Hashtbl.replace taken f.fname ())) ci.cfields;
          let fresh base =
            let rec go n =
              let c = if n = 0 then base else Printf.sprintf "%s_%d" base n in
              if Hashtbl.mem taken c then go (n + 1) else (Hashtbl.replace taken c (); c)
            in
            go 0
          in
          Option.iter
            (fun fields ->
              let fields' =
                List.concat_map
                  (fun f ->
                    match ptr_shape f.ftype with
                    | Some _
                      when (match Ast_types.unroll_node f.ftype with
                            | TArray (_, None) -> true
                            | _ -> false) ->
                        (* a flexible array member of pointers gets no
                           companions: C allows one flexible member, the
                           last.  Its elements lie past the structure, in a
                           byte region, whose parallel arrays hold their
                           shadows *)
                        [ f ]
                    | Some shape ->
                        let mk_f suffix =
                          let name = fresh (f.fname ^ suffix) in
                          { f with
                            fname = name; forig_name = name; ftype = shape; faddrof = false;
                            fsize_in_bits = None; foffset_in_bits = None; fattr = [] }
                        in
                        let fb = mk_f "__base" and fl = mk_f "__len" in
                        Hashtbl.replace ctx.companions (field_key ci f) (fb, fl);
                        Hashtbl.replace ctx.companion_names (field_key ci fb) ();
                        Hashtbl.replace ctx.companion_names (field_key ci fl) ();
                        [ f; fb; fl ]
                    | None -> [ f ])
                  fields
              in
              List.iteri (fun j f -> f.forder <- j) fields';
              ci.cfields <- Some fields')
            ci.cfields
      | _ -> ())
    file.globals

(* pthread_create's declaration: the start function's argument is a pointer of
   the program, an index once translated, and the start function's type is
   translated as every function's is (taking and returning void pointers, it
   becomes a function from int to int); the handle and the attributes stay
   pointers to pthread objects (see Pthread). *)
let retype_create vi =
  match Ast_types.unroll_node vi.vtype with
  | TFun (r, Some [ h; a; (sn, st, sa); (an, _, _) ], va) ->
      let start =
        match Ast_types.unroll_node st with
        | TPtr phi -> Cil_const.mk_typ ~tattr:st.tattr (TPtr (tr_type phi))
        | _ -> st
      in
      let t = Cil_const.mk_typ ~tattr:vi.vtype.tattr (TFun (r, Some [ h; a; (sn, start, sa); (an, !ptr_type, []) ], va)) in
      Cil.update_var_type vi t;
      Cil.setFormalsDecl vi t
  | _ -> ()

(* A member's type without const, at every array level (the type itself
   when it has none).  The cells of a
   region are written when its static objects are initialised at the start
   of main, member by member, which a const member forbids; the input cannot
   assign one, so dropping it changes none of the input's writes. *)
let rec drop_const (t : typ) =
  let u = Ast_types.unroll t in
  match u.tnode with
  | TArray (t', len) ->
      let t'' = drop_const t' in
      if t'' == t' && not (Ast_attributes.contains "const" u.tattr) then t
      else Cil_const.mk_typ ~tattr:(Ast_attributes.drop "const" u.tattr) (TArray (t'', len))
  | node when Ast_attributes.contains "const" u.tattr ->
      Cil_const.mk_typ ~tattr:(Ast_attributes.drop "const" u.tattr) node
  | _ -> t

(* Translate every type that names a pointer, now that no expression of the
   original remains to be translated.  The library's types of a program
   using pthreads ([opaque]) stay as they are: the library reads them. *)
let retype ~opaque file =
  List.iter
    (function
      | GType (ti, _) -> ti.ttype <- tr_type ti.ttype
      | GCompTag (ci, _) when Hashtbl.mem opaque ci.ckey -> ()
      | GFunDecl (_, vi, _) when Pthread.is_create vi -> retype_create vi
      | GCompTag (ci, _) ->
          Option.iter
            (List.iter (fun fi ->
                 fi.ftype <- drop_const (tr_type fi.ftype);
                 fi.fsize_in_bits <- None;
                 fi.foffset_in_bits <- None))
            ci.cfields
      | GVar (vi, _, _) when not (Ast_info.is_string_literal vi) ->
          Cil.update_var_type vi (tr_type vi.vtype)
      | GVarDecl (vi, _) when not (Ast_types.is_fun vi.vtype) ->
          Cil.update_var_type vi (tr_type vi.vtype)
      | GFun (fd, _) ->
          List.iter (fun v -> Cil.update_var_type v (tr_type v.vtype)) fd.sformals;
          List.iter (fun v -> Cil.update_var_type v (tr_type v.vtype)) fd.slocals;
          Cil.setReturnType fd (tr_type (Cil.getReturnType fd.svar.vtype));
          Cil.setFormals fd fd.sformals;
          Cil.unsafeSetFormalsDecl fd.svar fd.sformals
      | _ -> ())
    file.globals

(* With the reach-error markers, reach_error() is the violation marker, so
   whatever the input names reach_error at file scope is renamed: its own
   reach_error function (its definition, declarations and calls share one
   variable), and equally a variable, a typedef or an enumeration constant of
   that name, since the marker's declaration would clash with any of them.
   __VERIFIER_error, the older name of the same error event, is renamed
   alike, so that a consumer reading it as the error event never takes the
   input's for a violation. The new name of a variable or function is
   recorded as a name of the program. A renamed function the input only
   declares stays declared: a consumer reads its call as the end of the
   execution, not a violation (llvm2lts recognises the __p2a_input_ names).
   A formal parameter or a block-scope local of either name is renamed too,
   each to a fresh name of its own: a check placed in its scope calls the
   file-scope marker, and a local of the marker's name there would capture
   that call (C rejects the call of an int, and a function pointer would be
   called in place of the marker). A local and its uses share one variable,
   so the new name holds everywhere in its scope (a static local is lifted
   to file scope by the front end under a name of its own).
   [rename_error_events ~fresh ~renamed file] is that renaming for any pass
   that places reach_error() (this one with the reach-error markers or the
   uninitialised-read checks, the signed-overflow checks): [fresh base]
   returns a name no identifier of the program has, starting with [base],
   and records it as taken; [renamed v] is called on each variable renamed,
   function, global or local. Requires: [fresh] knows every name of the
   program, so the fresh names clash with none. Ensures: no variable,
   typedef or enumeration constant of the file, at any scope, is named
   reach_error or __VERIFIER_error. *)
let rename_error_events ~fresh ~renamed file =
  let rename_locals original =
    List.iter
      (function
        | GFun (fd, _) ->
            let formal = ref false in
            List.iter
              (fun v ->
                if v.vname = original then begin
                  v.vname <- fresh ("__p2a_input_" ^ original);
                  renamed v;
                  if List.memq v fd.sformals then formal := true
                end)
              (fd.sformals @ fd.slocals);
            (* the function's type and its formals declaration carry the
               parameter names its prototype is printed with *)
            if !formal then begin
              Cil.setFormals fd fd.sformals;
              Cil.unsafeSetFormalsDecl fd.svar fd.sformals
            end
        | _ -> ())
      file.globals
  in
  let rename original =
    let name = lazy (fresh ("__p2a_input_" ^ original)) in
    List.iter
      (function
        | GFun ({ svar = vi; _ }, _) | GFunDecl (_, vi, _) | GVar (vi, _, _) | GVarDecl (vi, _)
          when vi.vname = original ->
            vi.vname <- Lazy.force name;
            renamed vi
        | GType (ti, _) when ti.tname = original -> ti.tname <- Lazy.force name
        | GEnumTag (ei, _) | GEnumTagDecl (ei, _) ->
            List.iter
              (fun it -> if it.einame = original then it.einame <- Lazy.force name)
              ei.eitems
        | _ -> ())
      file.globals
  in
  (* the file-scope names first, so that an input's own reach_error keeps
     the unsuffixed __p2a_input_ name its consumers look for first *)
  rename "reach_error";
  rename "__VERIFIER_error";
  rename_locals "reach_error";
  rename_locals "__VERIFIER_error"

let rename_input_error_events ctx file =
  rename_error_events ~fresh:(fresh_name ctx)
    ~renamed:(fun v -> Hashtbl.replace ctx.roles v.vid "program")
    file

(* The regions held in one scalar instead of an array: a region whose only
   object is a block alloca allocates with room for one cell of an integer
   type wider than a byte, at a statement no loop holds of a function no
   cycle of calls holds (so one call of it allocates the block at most once,
   and no two calls of it are live together), into which no pointer is moved
   by arithmetic or indexing, no left value reaches past the cell (a field
   or an index), no block function writes, and no pointer outlives the
   function that holds it (stored in memory, in a global or returned). Then
   every valid pointer into the region points to the block of the one live
   call, so the cell is one variable, made arbitrary again where each call
   allocates it: a termination proof needs no invariant about an array, as
   for the same program with a local variable. The pointers and the checks
   are kept as they are; only the cell's contents move. *)
let scalar_regions ?(thread_fns = Hashtbl.create 1) st (regs : Regions.t) file =
  let ints t =
    match Ast_types.unroll_node t with
    | TInt _ | TEnum _ -> Cil.bitsSizeOf t > 8
    | _ -> false
  in
  let moved = Hashtbl.create 8 in
  let mark e =
    match Regions.find regs (PointsTo.ptee st e) with
    | Some r -> Hashtbl.replace moved r.Regions.rid ()
    | None -> ()
  in
  let v =
    object
      inherit Visitor.frama_c_inplace

      method! vexpr e =
        (match e.enode with
         | BinOp ((PlusPI | MinusPI), p, _, _) -> mark p
         | _ -> ());
        Cil.DoChildren

      method! vlval lv =
        (match lv with Mem e, (Field _ | Index _) -> mark e | _ -> ());
        Cil.DoChildren
    end
  in
  Visitor.visitFramacFileSameGlobals v file;
  let in_loop = Hashtbl.create 16 and sizes = Hashtbl.create 8 in
  let calls = Hashtbl.create 16 in
  List.iter
    (function
      | GFun (fd, _) ->
          let rec block ~loop b =
            List.iter
              (fun s ->
                if loop then Hashtbl.replace in_loop s.sid ();
                (match s.skind with
                 | Instr (Call (_, Var f, [ n ], _) | Local_init (_, ConsInit (f, [ n ], _), _))
                   when List.mem f.vname [ "alloca"; "__builtin_alloca" ] -> Hashtbl.replace sizes s.sid n
                 | Instr (Call (_, Var f, _, _) | Local_init (_, ConsInit (f, _, _), _))
                   when PointsTo.is_defined f -> Hashtbl.add calls fd.svar.vname f.vname
                 | _ -> ());
                match s.skind with
                | If (_, b1, b2, _) -> block ~loop b1; block ~loop b2
                | Loop (_, b', _, _, _) -> block ~loop:true b'
                | Switch (_, b', _, _) | Block b' -> block ~loop b'
                | _ -> ())
              b.bstmts
          in
          block ~loop:false fd.sbody
      | _ -> ())
    file.globals;
  (* a function no cycle of calls holds: it does not reach itself *)
  let recursive f =
    let seen = Hashtbl.create 16 in
    let rec reach g =
      List.exists
        (fun h -> h = f || ((not (Hashtbl.mem seen h)) && (Hashtbl.add seen h (); reach h)))
        (Hashtbl.find_all calls g)
    in
    reach f
  in
  List.filter
    (fun (reg : Regions.region) ->
      match (reg.kind, reg.objects) with
      | Regions.Typed sigma, [ Regions.Alloc site ] ->
          ints sigma
          && List.mem site.PointsTo.allocator [ "alloca"; "__builtin_alloca" ]
          && (not (recursive site.func))
          (* two threads may run a function a created thread runs at once:
             two calls of it live together, as in a recursive one *)
          && (not (Hashtbl.mem thread_fns site.func))
          && (not (Hashtbl.mem in_loop site.sid))
          && (match Hashtbl.find_opt sizes site.sid with
              | Some n -> Regions.size_in_cells sigma n = Some (Regions.Const 1)
              | None -> false)
          && (not reg.field_address) && reg.mem_sizes = []
          && (not (Hashtbl.mem moved reg.rid))
          && not (pointers_escape st regs file reg)
      | _ -> false)
    regs.list

(* The body of a generated function made one atomic step, in a program that
   creates threads: [__VERIFIER_atomic_begin] first, [__VERIFIER_atomic_end]
   before each return.  Such a function does what one step of the input
   does -- an allocation (reading and advancing the region's next free
   index), a scalar access spread over a byte region's bytes, a library call
   the transformation models by a loop (memset, memcpy, memmove, realloc,
   the string functions), atexit's registration -- and another thread
   running between its accesses would see states the input never has (a
   torn value, a block given twice).  Every way out of the body leaves the
   region (a region left open would stop every other thread for good).
   Regions do not nest downstream: LLVMFront's [__VERIFIER_atomic_end] makes
   no thread the owner, so a call of such a function inside an atomic region
   of the input, or inside another such function (realloc's allocation),
   ends the outer region at its own end. *)
let bracket_atomic ctx fd =
  let begin_ = declare_function ctx "__VERIFIER_atomic_begin" Cil_const.voidType [] in
  let end_ = declare_function ctx "__VERIFIER_atomic_end" Cil_const.voidType [] in
  let rec walk b =
    List.iter
      (fun s ->
        match s.skind with
        | Return (_, loc) ->
            let r = Cil.mkStmt ~valid_sid:true s.skind in
            s.skind <- Block (Cil.mkBlock [ stmt (Call (None, Var end_, [], loc)); r ])
        | If (_, b1, b2, _) -> walk b1; walk b2
        | Loop (_, b', _, _, _) | Switch (_, b', _, _) | Block b' -> walk b'
        | _ -> ())
      b.bstmts
  in
  (* a function without a return at its end (a generated void function) ends
     there too, and must leave the region there *)
  let falls_through =
    match List.rev fd.sbody.bstmts with { skind = Return _; _ } :: _ -> false | _ -> true
  in
  walk fd.sbody;
  fd.sbody.bstmts <-
    (stmt (Call (None, Var begin_, [], loc0)) :: fd.sbody.bstmts)
    @ if falls_through then [ stmt (Call (None, Var end_, [], loc0)) ] else []

(* [uninit_targets]: with --uninit=check, the variables that start
   uninitialised, each with its function, found before the passes that run
   ahead of this one added their temporaries (which they write before they
   read). *)
let run ~size ?(unbounded = false) ?(counter_stops = false) ?(scalar_cells = false) ~safety ?(markers = Split) ?(memtrack_check = Guess) ?(check_memtrack = true)
    ?(nonterminating = false) ?(narrow = false) ?wrap ?bad_call ?(uninit = "keep") ?(uninit_targets = []) () =
  let file = Ast.get () in
  Hashtbl.reset user_never;
  Hashtbl.reset user_no_access;
  (ptr_type :=
     if not !Fragment.address_model then ity
     else
       let bits = Cil.bitsSizeOf Cil_const.voidPtrType in
       if bits = Cil.bitsSizeOf ity then ity
       else if bits = Cil.bitsSizeOf Cil_const.longType then Cil_const.longType
       else lltype);
  (* A thread's frame is a root of memtrack until the thread ends, and the
     ends are found by the frames released as functions return: in a program
     that creates threads and checks the ends, pthread_exit in a start
     function's body is its return (the value is not read: the fragment
     check refuses a join that would read it), and one in a deeper frame,
     whose callers' frames would stay live, is refused. *)
  if Pthread.creates_threads file
     && ((safety = Some Memory_safety && check_memtrack) || safety = Some Memory_cleanup)
  then begin
    let starts = Pthread.start_functions file in
    List.iter
      (function
        | GFun (fd, _) ->
            let start = List.memq fd.svar starts in
            let rec block b = List.iter stmt_ b.bstmts
            and stmt_ s =
              match s.skind with
              | Instr (Call (None, Var f, [ e ], loc))
                when f.vname = "pthread_exit" && not (PointsTo.is_defined f) ->
                  if start then
                    s.skind <-
                      Return (Some (Cil.mkCast ~newt:(Cil.getReturnType fd.svar.vtype) e), loc)
                  else
                    unsupported
                      "concurrency: pthread_exit in %s, which is not a start function, when \
                       valid-memtrack or valid-memcleanup is checked (the frames of its callers \
                       would stay roots)"
                      fd.svar.vname
              | Instr (Call (_, Var f, _, _) | Local_init (_, ConsInit (f, _, _), _))
                when f.vname = "pthread_exit" && not (PointsTo.is_defined f) ->
                  unsupported "concurrency: a pthread_exit call of an unexpected form in %s"
                    fd.svar.vname
              | If (_, b1, b2, _) -> block b1; block b2
              | Loop (_, b', _, _, _) | Switch (_, b', _, _) | Block b' -> block b'
              | _ -> ()
            in
            block fd.sbody
        | _ -> ())
      file.globals
  end;
  let st = PointsTo.analyse () in
  (* the ends of the execution are checked in --memory-safety (memtrack) and
     --memory-cleanup, when the program allocates a heap block: without one
     neither property can fail.  Without [check_memtrack], --memory-safety
     checks valid-deref and valid-free only, and so no end. *)
  let ends =
    ((safety = Some Memory_safety && check_memtrack) || safety = Some Memory_cleanup)
    && Hashtbl.fold
         (fun _ (site : PointsTo.site) acc -> acc || List.mem site.allocator heap_allocators)
         st.sites false
  in
  let unreached = Hashtbl.create 8 and memtrack_roots = Hashtbl.create 8 in
  let handlers = atexit_handlers file in
  if ends then find_unreached file unreached;
  let mt3_entry, mt3_targets, mt3_sites =
    if ends && nonterminating then mt3_functions ~handlers file
    else (Hashtbl.create 1, Hashtbl.create 1, Hashtbl.create 1)
  in
  (* memtrack's roots in the callers of the functions it is checked in: at
     the ends in --memory-safety, and with checks where executions that do
     not halt pass, in the functions holding one *)
  if ends && (safety = Some Memory_safety || nonterminating) then
    List.iter
      (fun v ->
        if not (Hashtbl.mem st.address_taken v.vid) then begin
          Hashtbl.replace st.address_taken v.vid v;
          Hashtbl.replace memtrack_roots v.vid ()
        end)
      (memtrack_root_vars ?sites:(if nonterminating then Some mt3_sites else None) ~handlers file
         unreached);
  (* A variable whose type contains a union kept in bytes is an object, its
     address taken or not: a member of the union is read at its own type
     from the bytes another member wrote, which a byte region does and a
     variable of the output cannot. *)
  if Hashtbl.length Fragment.byte_unions > 0 then begin
    let force (v : varinfo) =
      if (not (Ast_types.is_fun v.vtype)) && Fragment.holds_byte_union v.vtype
         && not (Hashtbl.mem st.address_taken v.vid)
      then Hashtbl.replace st.address_taken v.vid v
    in
    List.iter
      (function
        | GVar (v, _, _) | GVarDecl (v, _) -> force v
        | GFun (fd, _) -> List.iter force (fd.sformals @ fd.slocals)
        | _ -> ())
      file.globals
  end;
  (* In a program that creates threads, a check in one thread reads the roots
     of the frames of the others, which no C expression in the check names:
     every variable, in every function, that is not an object and may hold a
     pointer into a heap region is made one, so that its block is among the
     live local blocks the check walks.  The check reads a root only to find
     a heap block it points into, and the blocks of the other variables are
     walked through the cells of the live blocks, so the variables that hold
     no pointer into a heap region can stay.  A start function's parameter
     receives pthread_create's argument without its shadow, so one that may
     point into a heap region is refused. *)
  if ends && Pthread.creates_threads file && (safety = Some Memory_safety || nonterminating) then begin
    let heap_reps =
      Hashtbl.fold
        (fun sid (site : PointsTo.site) acc ->
          if List.mem site.allocator heap_allocators then PointsTo.find (PointsTo.alloc_node st sid) :: acc
          else acc)
        st.sites []
    in
    let into_heap v =
      let n = PointsTo.find (PointsTo.pt st (PointsTo.var_node st v)) in
      List.exists (fun r -> r == n) heap_reps
    in
    let starts = Pthread.start_functions file in
    List.iter
      (function
        | GFun (fd, _) ->
            if List.memq fd.svar starts then
              List.iter
                (fun v ->
                  if has_ptr v.vtype && into_heap v then
                    unsupported
                      "concurrency: the parameter %s of start function %s may point into the \
                       heap, a root of valid-memtrack that pthread_create passes without its \
                       shadow"
                      v.vname fd.svar.vname)
                fd.sformals;
            List.iter
              (fun v ->
                if has_ptr v.vtype && into_heap v && not (Hashtbl.mem st.address_taken v.vid) then begin
                  Hashtbl.replace st.address_taken v.vid v;
                  Hashtbl.replace memtrack_roots v.vid ()
                end)
              (fd.sformals @ fd.slocals)
        | _ -> ())
      file.globals
  end;
  let regs = Regions.compute st in
  let carriers =
    if !Fragment.address_model && safety <> None then
      match NumberPointers.carriers (NumberPointers.candidates ()) st regs with
      | Ok c -> c
      | Error (loc, why) ->
          unsupported "int-pointer-cast: %a: in a safety mode, %s" Fileloc.pretty loc why
    else Hashtbl.create 1
  in
  refuse_long_doubles_in_byte_regions regs;
  (* in a program that creates threads, a generated function that does one
     step of the input is an atomic region ([bracket_atomic]) *)
  let threaded = Pthread.creates_threads file in
  if threaded && safety <> None then
    List.iter
      (fun (r : Regions.region) ->
        match r.kind with
        | Regions.Byte why ->
            unsupported
              "concurrency: region %d is a byte region (%s) in a safety mode in a program that \
               creates threads (the shadows of its pointers are not grouped with them)"
              r.rid why
        | Regions.Typed _ -> ())
      regs.list;
  (* the library's types of a program using pthreads, laid out as they are *)
  let opaque = Pthread.opaque_comps file in
  let ctx =
    { st; regs; size; unbounded; counter_stops; safety; infos = Hashtbl.create 8; static_index = Hashtbl.create 8;
      extern_objects = Hashtbl.create 4;
      addr_var = Hashtbl.create 8; names_used = Hashtbl.create 64;
      roles = Hashtbl.create 32; pointers = []; layouts = Hashtbl.create 8;
      pending = []; cur_fd = None; shadow_vars = Hashtbl.create 16; carriers;
      companions = Hashtbl.create 8; companion_names = Hashtbl.create 8;
      ret_shadow = Hashtbl.create 8; orig_formals = Hashtbl.create 16; helpers = [];
      markers; violation_fn = None; marker_fns = []; violation_calls = []; check_index = None; wrap;
      memtrack =
        (if (safety = Some Memory_safety && check_memtrack)
            || (safety = Some Memory_cleanup && nonterminating)
         then Some memtrack_check
         else None);
      end_check = None; end_points = []; unreached; memtrack_roots; site = None; site_max = 0;
      narrow = narrow && safety = Some Memory_safety && check_memtrack && memtrack_check = Guess && ends;
      site_targets = [];
      guess_fn = None; nonterminating = nonterminating && ends; mt3_entry; mt3_targets; mt3_check = None;
      mt3_points = []; count_heap = ends; heap_live = None; probe_fn = None; stop_fn = None; fns = Hashtbl.create 8;
      atexit_ids = Hashtbl.create 4; atexit_targets = []; atexit_table = None; run_atexit = None;
      exhausted_fn = None; heap_released = released_regions st regs file;
      inner_locals = inner_scope_locals file; scalar_cells = Hashtbl.create 4;
      cyclic_bumps = []; cyclic_outcomes = []; overflow_marker = None; race_marker = None; uninit_targets = []; uninit_elided = [];
      uninit_parameters = [];
      uninit_check = uninit = "check"; init_vars = Hashtbl.create 8;
      check_targets = Hashtbl.create 8; init_formals = Hashtbl.create 4;
      ret_init = Hashtbl.create 4; init_comps = Hashtbl.create 4; init_comptags = [];
      init_check = None; init_struct_checks = Hashtbl.create 4; init_ones = Hashtbl.create 4;
      uninit_marker = None; init_counters = Hashtbl.create 8; elided = Hashtbl.create 16;
      cur_sid = -1; init_jumped = Hashtbl.create 4;
      uninit_generators = []; bad_call; threaded; ptr_results = Hashtbl.create 4;
      inflight = threaded && ends && safety = Some Memory_safety && check_memtrack;
      start_fns =
        (let t = Hashtbl.create 4 in
         if threaded then List.iter (fun f -> Hashtbl.replace t f.vid ()) (Pthread.start_functions file);
         t);
      result_comp = None; pairs = [] }
  in
  layout_drops :=
    if !Fragment.address_model && safety <> None then Some ctx.companion_names else None;
  Hashtbl.iter (fun key ci -> Hashtbl.replace ctx.layouts key ci) opaque;
  (* every ordinary identifier of the program is taken: variables, functions,
     parameters, locals, typedef names and enumeration constants *)
  let note_name n = Hashtbl.replace ctx.names_used n () in
  let note vi = note_name vi.vname in
  List.iter
    (function
      | GVar (vi, _, _) | GVarDecl (vi, _) | GFunDecl (_, vi, _) -> note vi
      | GFun (fd, _) ->
          note fd.svar;
          List.iter note fd.sformals;
          List.iter note fd.slocals
      | GType (ti, _) -> note_name ti.tname
      | GEnumTag (ei, _) | GEnumTagDecl (ei, _) ->
          List.iter (fun it -> note_name it.einame) ei.eitems
      | _ -> ())
    file.globals;
  List.iter
    (function
      | GFun (fd, _) -> Hashtbl.replace ctx.orig_formals fd.svar.vid fd.sformals
      | _ -> ())
    file.globals;
  if ((safety = Some Memory_safety || safety = Some Memory_cleanup) && markers = Reach_error)
     || (uninit = "check" && safety = None)
  then rename_input_error_events ctx file;
  (* --uninit=check: the variables whose reads are checked are the targets
     whose address the input never takes (a variable made an object only to
     be a root of the end checks included) other than variable-length
     arrays, whose elements are a block of a region; the structure
     parameters that receive their argument's state are those some call
     passes a checked variable (or such a parameter) in, to a fixpoint; and
     a function returning a structure passes its result's state in a global
     when one of its returns returns a checked variable *)
  if uninit = "check" then begin
    let checked (t : UninitTargets.target) =
      t.vla = None
      && ((not (Hashtbl.mem st.address_taken t.var.vid)) || Hashtbl.mem memtrack_roots t.var.vid)
    in
    List.iter
      (fun (_, (t : UninitTargets.target)) ->
        if checked t then Hashtbl.replace ctx.check_targets t.var.vid ())
      uninit_targets;
    let is_checked v =
      Hashtbl.mem ctx.check_targets v.vid || Hashtbl.mem ctx.init_formals v.vid
    in
    let calls = ref [] and returns = ref [] in
    List.iter
      (function
        | GFun (fd, _) ->
            let v =
              object
                inherit Visitor.frama_c_inplace

                method! vinst i =
                  (match i with
                   | Call (_, Var f, args, _) | Local_init (_, ConsInit (f, args, _), _) ->
                       calls := (f, args) :: !calls
                   | _ -> ());
                  Cil.SkipChildren

                method! vstmt_aux st' =
                  (match st'.skind with
                   | Return (Some e, _) -> returns := (fd, e) :: !returns
                   | _ -> ());
                  Cil.DoChildren
              end
            in
            ignore (Visitor.visitFramacFunction v fd)
        | _ -> ())
      file.globals;
    let changed = ref true in
    while !changed do
      changed := false;
      List.iter
        (fun (f, args) ->
          match Hashtbl.find_opt ctx.orig_formals f.vid with
          | Some formals ->
              let rec go fs as_ =
                match (fs, as_) with
                | fv :: fs', a :: as' ->
                    (match (Ast_types.unroll_node fv.vtype, a.enode) with
                     | TComp ci, Lval (Var y, _)
                       when ci.cstruct && is_checked y
                            && (not (Hashtbl.mem ctx.init_formals fv.vid))
                            && not (Hashtbl.mem st.address_taken fv.vid) ->
                         Hashtbl.replace ctx.init_formals fv.vid ();
                         changed := true
                     | _ -> ());
                    go fs' as'
                | _ -> ()
              in
              go formals args
          | None -> ())
        !calls
    done;
    List.iter
      (fun (fd, e) ->
        match (Ast_types.unroll_node (Cil.getReturnType fd.svar.vtype), e.enode) with
        | TComp ci, Lval (Var y, _)
          when ci.cstruct && is_checked y && not (Hashtbl.mem ctx.ret_init fd.svar.vid) ->
            let g =
              Cil.makeGlobalVar (fresh_name ctx (fd.svar.vname ^ "__ret_init"))
                (init_type ctx (Cil.getReturnType fd.svar.vtype))
            in
            Hashtbl.replace ctx.roles g.vid "init";
            ctx.helpers <- GVar (g, { init = None }, loc0) :: ctx.helpers;
            Hashtbl.replace ctx.ret_init fd.svar.vid g
        | _ -> ())
      (List.rev !returns)
  end;
  if safety <> None then add_companion_fields ctx ~opaque file;
  (* the address model: the regions some cast between a pointer and an
     integer observes, numbered j = 1 .. m, get the bases j * 2^c, c the
     largest with (m + 1) * 2^c <= 2^(W-1) for pointers of W bits.  Every
     address of an object is then in [2^c, 2^(W-1)): none is NULL, a small
     number, a number of the upper half of the range (an error number, a
     function's number negated), or an address of another region.  The
     stride of a typed region is its cell's size, which is the same in the
     input's layout and the output's, pointers being as wide in both. *)
  let observed =
    if !Fragment.address_model then
      List.filter (fun (r : Regions.region) -> (PointsTo.find r.rep).observed) regs.list
    else []
  in
  let range =
    let w = Cil.bitsSizeOf Cil_const.voidPtrType and m = List.length observed in
    let rec bits n = if n <= 1 then 0 else 1 + bits ((n + 1) / 2) in
    let c = w - 1 - bits (m + 1) in
    if observed <> [] && c < 16 then
      unsupported "int-pointer-cast: too many regions (%d) hold addresses that casts observe" m;
    Z.shift_left Z.one (max c 0)
  in
  List.iter
    (fun (r : Regions.region) ->
      let addr s =
        let rec pos j = function
          | [] -> None
          | (o : Regions.region) :: rest -> if o.rid = r.rid then Some j else pos (j + 1) rest
        in
        Option.map (fun j -> (Z.mul (Z.of_int j) range, range, s)) (pos 1 observed)
      in
      let info =
        match r.kind with
        | Regions.Typed sigma ->
            (* the stride of an observed region is the input's size of a
               cell, which is what the program can see of two cells'
               addresses (in a safety mode the output's cell also holds the
               companions of its pointers, and is larger) *)
            let s =
              if Ast_types.is_void sigma then 1 else max 1 (Cil.bitsSizeOf sigma / 8)
            in
            make_region ?addr:(addr s) ctx r ~byte:false sigma
        | Regions.Byte _ -> make_region ?addr:(addr 1) ctx r ~byte:true Cil_const.ucharType
      in
      Hashtbl.add ctx.infos r.rid info)
    regs.list;
  (* --scalar-cells: the regions held in one scalar, made arbitrary where
     their block is allocated, as the region's array is at main's head *)
  if scalar_cells then
    List.iter
      (fun (r : Regions.region) ->
        match r.kind with
        | Regions.Typed sigma ->
            let c = Cil.makeGlobalVar (fresh_name ctx (Printf.sprintf "p2a_cell%d" r.rid)) (tr_type sigma) in
            Hashtbl.replace ctx.roles c.vid "generated";
            ctx.helpers <- GVar (c, { init = None }, loc0) :: ctx.helpers;
            Hashtbl.replace ctx.scalar_cells r.rid (c, arbitrary_call ctx c)
        | Regions.Byte _ -> ())
      (scalar_regions
         ~thread_fns:
           (let names = Hashtbl.create 8 in
            if threaded then
              Hashtbl.iter (fun _ (f : varinfo) -> Hashtbl.replace names f.vname ()) (Pthread.thread_functions file);
            names)
         st regs file);
  (* the pointer locations, while the types still say which they are *)
  let pointer_loc ?func kind vi =
    if Ast_types.is_ptr vi.vtype && not (is_object ctx vi) then begin
      Hashtbl.replace ctx.roles vi.vid "index";
      let reg =
        Option.map
          (fun (r : Regions.region) -> r.rid)
          (Regions.find regs (PointsTo.pt st (PointsTo.var_node st vi)))
      in
      ctx.pointers <- (vi.vorig_name, func, kind, reg) :: ctx.pointers
    end
  in
  List.iter
    (function
      | GVar (vi, _, _) when not (Ast_info.is_string_literal vi) -> pointer_loc "global" vi
      | GFun (fd, _) ->
          let func = fd.svar.vname in
          List.iter (pointer_loc ~func "formal") fd.sformals;
          List.iter (pointer_loc ~func "local") fd.slocals;
          if Ast_types.is_ptr (Cil.getReturnType fd.svar.vtype) then
            ctx.pointers <-
              ( func, Some func, "result",
                Option.map
                  (fun (r : Regions.region) -> r.rid)
                  (Regions.find regs (PointsTo.pt st (PointsTo.ret_node st fd.svar))) )
              :: ctx.pointers
      | GCompTag (ci, _) ->
          Option.iter
            (List.iter (fun fi ->
                 if Ast_types.is_ptr fi.ftype then
                   ctx.pointers <- (ci.cname ^ "." ^ fi.fname, None, "field", None) :: ctx.pointers))
            ci.cfields
      | _ -> ())
    file.globals;
  ctx.pointers <- List.rev ctx.pointers;
  (* fixed indices of the static objects, in the order of the globals *)
  let statics = ref [] in
  let defined = Hashtbl.create 16 in
  List.iter (function GVar (vi, _, _) -> Hashtbl.replace defined vi.vid () | _ -> ()) file.globals;
  let place vi init =
    let info = info_of_var ctx vi in
    Hashtbl.replace ctx.static_index vi.vid info.next_static;
    (* in the safety modes a block occupies at least one cell (see
       the allocator) *)
    let n = units ctx info vi.vtype in
    let n = (n + info.align - 1) / info.align * info.align in
    info.next_static <- info.next_static + (if safety = None then n else max 1 n);
    statics := (vi, init) :: !statics
  in
  List.iter
    (function
      | GVar (vi, ii, _) when is_object ctx vi -> place vi ii.init
      | GVarDecl (vi, _)
        when is_object ctx vi
             && (not (Ast_types.is_fun vi.vtype))
             && (not (Hashtbl.mem defined vi.vid))
             && not (Hashtbl.mem ctx.static_index vi.vid) ->
          (* an object the program only declares (another translation unit
             defines it): a static block whose cells keep the arbitrary
             contents the region's array starts with *)
          Hashtbl.replace ctx.extern_objects vi.vid ();
          (try place vi None
           with Cil.SizeOfError _ ->
             unsupported
               "external-object: the address of %s is taken, which is declared with an incomplete \
                type and not defined"
               vi.vname)
      | _ -> ())
    file.globals;
  let statics = List.rev !statics in
  (* safety: the globals that pass a pointer result's shadow, and the
     companions of the global pointers (with the shadows of their
     initialisers, which are constants) *)
  if safety <> None then begin
    (* in a program that creates threads two calls of a function may run at
       once, so a pointer result's shadow comes back in a structure, not in
       globals; a start function's result is never read (a join's result is
       refused), so it passes none, unless the program also calls it *)
    let starts = if threaded then Pthread.start_functions file else [] in
    let called_directly f =
      List.exists (fun (_, g, _, _) -> g == f) (Pthread.calls file)
    in
    List.iter
      (fun f ->
        if called_directly f then
          unsupported
            "concurrency: start function %s is also called in a safety mode (it has no shadow \
             parameters)"
            f.vname)
      starts;
    List.iter
      (function
        | GFun (fd, _) when threaded && Ast_types.is_ptr (Cil.getReturnType fd.svar.vtype) ->
            if List.memq fd.svar starts then begin
              if called_directly fd.svar then
                unsupported
                  "concurrency: %s is a start function and is also called, and returns a pointer \
                   (its shadow would pass through globals two threads share)"
                  fd.svar.vname
            end
            else Hashtbl.replace ctx.ptr_results fd.svar.vid ()
        | GFun (fd, _) when Ast_types.is_ptr (Cil.getReturnType fd.svar.vtype) ->
            let g suffix =
              let v = Cil.makeGlobalVar (fresh_name ctx (fd.svar.vname ^ suffix)) ity in
              Hashtbl.replace ctx.roles v.vid "shadow";
              ctx.helpers <- GVar (v, { init = None }, loc0) :: ctx.helpers;
              v
            in
            let rb = g "__ret_base" in
            let rl = g "__ret_len" in
            Hashtbl.replace ctx.ret_shadow fd.svar.vid (rb, rl)
        | _ -> ())
      file.globals;
    List.iter
      (function
        | (GVar (vi, _, _) | GVarDecl (vi, _))
          when (not (is_object ctx vi)) && (not (Ast_types.is_fun vi.vtype))
               && (not (Ast_info.is_string_literal vi))
               && not (Hashtbl.mem ctx.shadow_vars vi.vid) -> (
            match var_shape ctx vi with
            | Some shape ->
                let g suffix = Cil.makeGlobalVar (fresh_name ctx (vi.vname ^ suffix)) shape in
                let vb = g "__base" and vl = g "__len" in
                Hashtbl.replace ctx.roles vb.vid "shadow";
                Hashtbl.replace ctx.roles vl.vid "shadow";
                Hashtbl.replace ctx.shadow_vars vi.vid (vb, vl);
                let init =
                  List.find_map
                    (function
                      | GVar (v', { init = Some (CInit i) }, _) when v' == vi -> Some i
                      | _ -> None)
                    file.globals
                in
                let ib, il =
                  match init with
                  | Some i ->
                      let b, l = shadow_init ctx vi.vtype i in
                      let rec fold = function
                        | SingleInit e -> SingleInit (Cil.constFold true e)
                        | CompoundInit (t, l) ->
                            CompoundInit (t, List.map (fun (o, i) -> (o, fold i)) l)
                      in
                      (Some (CInit (fold b)), Some (CInit (fold l)))
                  | None -> (None, None)
                in
                if ctx.pending <> [] then
                  not_implemented "a global pointer initialised by reading a region";
                ctx.helpers <-
                  GVar (vl, { init = il }, loc0) :: GVar (vb, { init = ib }, loc0) :: ctx.helpers
            | None -> ())
        | _ -> ())
      file.globals
  end;

  let main =
    List.find_map
      (function GFun (fd, _) when fd.svar.vname = "main" -> Some fd | _ -> None)
      file.globals
  in
  let main =
    match main with Some m -> m | None -> not_implemented "a program without main"
  in
  (* the end check, called at each end of the execution (see [rewrite_function]
     and [wrap_main]) *)
  if ends then begin
    ctx.end_check <-
      Some
        (Cil.emptyFunction
           (fresh_name ctx (if safety = Some Memory_safety then "p2a_memtrack" else "p2a_memcleanup")));
    if ctx.nonterminating then
      ctx.mt3_check <-
        (if safety = Some Memory_safety then ctx.end_check
         else Some (Cil.emptyFunction (fresh_name ctx "p2a_memtrack")))
  end;
  (* atexit: the registered functions, numbered, and the function that runs
     them at the ends that run them (exit and the return from main) *)
  List.iteri
    (fun k g -> Hashtbl.replace ctx.atexit_ids g.vid (k + 1))
    handlers;
  ctx.atexit_targets <- handlers;
  if handlers <> [] then begin
    let fn = int_array ctx "p2a_atexit_fn" "generated" in
    let n = Cil.makeGlobalVar (fresh_name ctx "p2a_atexit_n") ity in
    Hashtbl.replace ctx.roles n.vid "generated";
    ctx.helpers <- GVar (n, { init = None }, loc0) :: ctx.helpers;
    ctx.atexit_table <- Some (fn, n);
    ctx.run_atexit <- Some (Cil.emptyFunction (fresh_name ctx "p2a_run_atexit"))
  end;
  (* rewrite the bodies (types are still the original ones) *)
  List.iter (function GFun (fd, _) -> rewrite_function ctx fd | _ -> ()) file.globals;
  if uninit = "check" then begin
    ctx.uninit_parameters <-
      List.concat_map
        (function
          | GFun (fd, _) ->
              List.filter_map
                (fun v ->
                  if Hashtbl.mem ctx.init_formals v.vid then Some (v.vname, fd.svar.vname) else None)
                (Hashtbl.find ctx.orig_formals fd.svar.vid)
          | _ -> [])
        file.globals;
    ctx.uninit_targets <-
      List.map
        (fun (func, (t : UninitTargets.target)) ->
          let checked = Hashtbl.mem ctx.check_targets t.var.vid in
          { u_name = t.var.vorig_name; u_var = t.var.vname; u_func = func; u_loc = t.var.vdecl;
            u_leaves = (if t.vla <> None then None else Some (UninitTargets.leaves t.var.vtype));
            u_placed =
              (if not checked then []
               else if Hashtbl.mem ctx.init_jumped t.var.vid then
                 [ "block-entry"; "function-entry"; "jump-source" ]
               else [ "block-entry" ]);
            u_checked = Some checked })
        uninit_targets
  end;
  (* global initialisers of variables that are not objects *)
  List.iter
    (function
      | GVar (vi, ({ init = Some (CInit i) } as ii), _) when not (is_object ctx vi) ->
          let i' = if safety = None then tr_init ctx i else tr_init_safe ctx vi.vtype i in
          if ctx.pending <> [] then
            not_implemented "a global initialiser that reads a byte region";
          let rec fold = function
            | SingleInit e -> SingleInit (Cil.constFold true e)
            | CompoundInit (t, l) -> CompoundInit (t, List.map (fun (o, i) -> (o, fold i)) l)
          in
          ii.init <- Some (CInit (fold i'))
      | _ -> ())
    file.globals;
  Option.iter (fill_run_atexit ctx) ctx.run_atexit;
  (match (ctx.end_check, ctx.run_atexit) with
   | None, None -> main.sbody.bstmts <- static_init ctx main statics @ main.sbody.bstmts
   | check, run_atexit ->
       (* --memtrack-narrow: main's return gets a check of its own, which
          reads only what can still be a root then: the globals, in a
          program without threads (another thread's frame is still a root
          when main returns) *)
       let ret_check =
         match check with
         | Some _ when ctx.narrow && not ctx.threaded ->
             Some (Cil.emptyFunction (fresh_name ctx "p2a_memtrack_ret"))
         | _ -> check
       in
       wrap_main ctx file main statics ~run_atexit ret_check;
       Option.iter
         (fun check -> fill_end_check ~memtrack:(safety = Some Memory_safety) ctx file check)
         check;
       (match ret_check with
        | Some r when ctx.narrow && not ctx.threaded ->
            fill_end_check ~memtrack:true ~at_return:true ctx file r
        | _ -> ());
       (match ctx.mt3_check with
        | Some c when safety = Some Memory_cleanup ->
            fill_end_check ~memtrack:true ~prop:Valid_memcleanup ctx file c
        | _ -> ());
       (* the site table holds the roots of the largest frame *)
       Option.iter
         (fun (sval, sbase, sreg, _) ->
           List.iter
             (fun v ->
               Cil.update_var_type v
                 (Cil_const.mk_tarray ity (Some (iconst (max 1 ctx.site_max)))))
             [ sval; sbase; sreg ])
         ctx.site);
  (* drop the declarations of the objects and of the front end's allocators *)
  file.globals <-
    List.filter
      (function
        | GVar (vi, _, _) | GVarDecl (vi, _) -> not (is_object ctx vi)
        | GFunDecl (_, vi, _) -> not (List.mem vi.vname [ "__fc_vla_alloc"; "__fc_vla_free" ])
        | _ -> true)
      file.globals;
  let rec drop_statics b =
    b.bstatics <- List.filter (fun v -> not (is_object ctx v)) b.bstatics;
    List.iter
      (fun s ->
        match s.skind with
        | Block b' -> drop_statics b'
        | If (_, b1, b2, _) -> drop_statics b1; drop_statics b2
        | Loop (_, b', _, _, _) | Switch (_, b', _, _) -> drop_statics b'
        | _ -> ())
      b.bstmts
  in
  List.iter (function GFun (fd, _) -> drop_statics fd.sbody | _ -> ()) file.globals;
  (* the generated functions that do one step of the input, atomic in a
     program that creates threads (atexit's run at an end is not: the
     handlers it calls run as the input's code does) *)
  if threaded then begin
    let generated_fd vi =
      List.find_map (function GFun (fd, _) when fd.svar == vi -> Some fd | _ -> None) ctx.helpers
    in
    Hashtbl.iter (fun _ vi -> Option.iter (bracket_atomic ctx) (generated_fd vi)) ctx.fns;
    List.iter
      (fun (r : Regions.region) ->
        let info = Hashtbl.find ctx.infos r.rid in
        bracket_atomic ctx info.alloc;
        Option.iter (bracket_atomic ctx) info.alloc0;
        Hashtbl.iter (fun _ (ld, sf) -> bracket_atomic ctx ld; bracket_atomic ctx sf) info.access)
      regs.list;
    if safety <> None then
      List.iter
        (fun (r : Regions.region) ->
          let info = Hashtbl.find ctx.infos r.rid in
          List.iter (Option.iter (bracket_atomic ctx))
            [ info.check; info.release; info.release_alloca; info.release_vla ])
        regs.list
  end;
  retype ~opaque file;
  (* A union kept in bytes is written nowhere in the output as a union: the
     objects that hold one are in byte regions.  Its definition becomes a
     structure of the same size and alignment in the translated layout, an
     array of unsigned integers, so that the definitions of the structures
     that have it as a field stay well formed. *)
  if Hashtbl.length Fragment.byte_unions > 0 then begin
    List.iter
      (function
        | GCompTag (ci, _) when (not ci.cstruct) && Hashtbl.mem Fragment.byte_unions ci.ckey -> (
            match ci.cfields with
            | Some (f0 :: _) ->
                let lt = Cil_const.mk_tcomp (layout_comp ctx ci) in
                let size = Cil.bitsSizeOf lt / 8 and align = Cil.bytesAlignOf lt in
                (* no object of the output has this type, so where no
                   integer type has the alignment, bytes do *)
                let word =
                  Option.value ~default:Cil_const.ucharType
                    (List.find_opt
                       (fun w -> Cil.bytesAlignOf w = align && size mod (Cil.bitsSizeOf w / 8) = 0)
                       [ Cil_const.ulongLongType; Cil_const.uintType; Cil_const.ushortType; Cil_const.ucharType ])
                in
                let words =
                  { f0 with
                    fname = "__p2a_bytes";
                    forder = 0;
                    ftype = Cil_const.mk_tarray word (Some (iconst (size / (Cil.bitsSizeOf word / 8))));
                    fbitfield = None;
                    falignas = None;
                    fattr = [];
                    faddrof = false;
                    fsize_in_bits = None;
                    foffset_in_bits = None }
                in
                ci.cfields <- Some [ words ];
                ci.cstruct <- true
            | _ -> ())
        | _ -> ())
      file.globals
  end;
  (* the functions returning a pointer with its shadow return the structure *)
  List.iter
    (function
      | GFun (fd, _) when Hashtbl.mem ctx.ptr_results fd.svar.vid ->
          Cil.setReturnType fd (Cil_const.mk_tcomp (result_comp ctx))
      | _ -> ())
    file.globals;
  Option.iter (fun c -> ctx.init_comptags <- GCompTag (c, loc0) :: ctx.init_comptags) ctx.result_comp;
  (* the generated globals go before the first function definition *)
  let generated =
    List.concat_map
      (fun (r : Regions.region) ->
        let info = Hashtbl.find ctx.infos r.rid in
        let free_init =
          { init = Some (CInit (SingleInit (iconst info.next_static))) }
        in
        let accessors =
          Hashtbl.fold (fun tag p acc -> (tag, p) :: acc) info.access []
          |> List.sort compare
          |> List.concat_map (fun (_, (ld, sf)) -> [ GFun (ld, loc0); GFun (sf, loc0) ])
        in
        [ GVar (info.arr, { init = None }, loc0);
          GVar (info.free, free_init, loc0) ]
        @ (match info.zero with Some z -> [ GVar (z, { init = None }, loc0) ] | None -> [])
        @ [ GFun (info.alloc, loc0) ]
        @ (match info.alloc0 with Some f -> [ GFun (f, loc0) ] | None -> [])
        @ accessors)
      regs.list
  in
  (* The generated variables and the prototypes of the generated functions go
     before the first function definition of the input; the definitions go at
     the end of the file, after every declaration of the input, so that a
     function of the input they call (the input's own _Exit) is declared. *)
  let generated = generated @ List.rev ctx.helpers in
  let vars, funs = List.partition (function GVar _ | GFunDecl _ -> true | _ -> false) generated in
  let prototypes =
    List.filter_map
      (function
        | GFun (fd, loc) ->
            Cil.unsafeSetFormalsDecl fd.svar fd.sformals;
            Some (GFunDecl (Cil.empty_funspec (), fd.svar, loc))
        | _ -> None)
      funs
  in
  let rec insert = function
    | (GFun _ as g) :: rest -> vars @ prototypes @ (g :: rest)
    | g :: rest -> g :: insert rest
    | [] -> vars @ prototypes
  in
  file.globals <- insert file.globals @ funs;
  (* the state structures of --uninit=check after the input's last type
     definition, where the front end, which reads every type definition
     first, puts them when it reads the output back *)
  if ctx.init_comptags <> [] then begin
    let is_type = function
      | GType _ | GCompTag _ | GCompTagDecl _ | GEnumTag _ | GEnumTagDecl _ -> true
      | _ -> false
    in
    let last =
      List.fold_left (fun (i, l) g -> (i + 1, if is_type g then i else l)) (0, -1) file.globals
      |> snd
    in
    file.globals <-
      List.concat
        (List.mapi
           (fun i g -> if i = last then g :: List.rev ctx.init_comptags else [ g ])
           file.globals);
    if last < 0 then file.globals <- List.rev ctx.init_comptags @ file.globals
  end;
  let generated_var v =
    if not (Hashtbl.mem ctx.roles v.vid) then Hashtbl.replace ctx.roles v.vid "generated"
  in
  List.iter
    (function
      | GVar (v, _, _) -> generated_var v
      | GFun (fd, _) ->
          generated_var fd.svar;
          List.iter generated_var (fd.sformals @ fd.slocals)
      | _ -> ())
    generated;
  ctx
