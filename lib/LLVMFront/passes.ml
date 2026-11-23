(* The transformations between reading the input and checking it:

   1. the marker pre-pass: every integer scalar slot gets an arbitrary value
      where it comes into existence, so that after mem2reg no read of a
      variable is left without a definition;
   2. optionally simplifycfg, then mem2reg, then optionally licm (both
      with every instruction that may carry UB kept alive across them); markers
      nothing reads are deleted after mem2reg;
   3. tail-call elimination, narrowed to self calls whose result is returned
      as it is;
   4. inlining of every call to a defined function that is not on a cycle of
      calls; a recursive function stays a function, called (in the
      concurrent mode, or when [main] itself recurses, recursion is declined
      instead, so that the result is one procedure).  In the concurrent mode
      (the program creates threads) inlining is always on, since a thread's
      body must be one procedure for the product of the threads' control,
      and before it every [__VERIFIER_atomic_*] function is bracketed by
      [__VERIFIER_atomic_begin] and [__VERIFIER_atomic_end], so that its
      body stays one atomic step after it is inlined; after it the regions
      nested in another lose their [begin] and [end].  After inlining the
      alias-scope metadata the inliner makes from a [noalias] parameter is
      dropped.

   The optional passes and steps 3 and 4 can be switched, to compare the
   verdicts with and without them; the marker, mem2reg and the narrowing are
   always used, since the translation relies on them. *)

type options = {
  simplifycfg : bool;
  licm : bool;
  tail_call_elimination : bool;
  inline : bool;
  inline_keep_loops : bool;
  inline_keep_all_loops : bool;
      (** with [inline]: every function with a loop stays a call, wherever it
          is called (see [loop_functions]) *)
  inline_keep_outside_loops : bool;
      (** with [inline]: every function never called inside a loop stays a
          call (see [functions_outside_loops]) *)
  inline_keep : string list;
  inline_helpers : bool;
      (** without [inline]: only Ptr2Arr's helper functions are inlined (see
          [mark_helpers_always_inline]); every other call stays a call *)
  inline_budget : int option;
      (** with [inline]: the instructions inlining may add (see [over_budget])
      *)
}

(* The direct translation keeps calls as calls, so
   inlining is off by default here; the step stays for comparing with the T2
   route, which inlines. *)
let default =
  {
    simplifycfg = false;
    licm = false;
    tail_call_elimination = true;
    inline = false;
    inline_keep_loops = false;
    inline_keep_all_loops = false;
    inline_keep_outside_loops = false;
    inline_keep = [];
    inline_helpers = false;
    inline_budget = None;
  }

(* The optional passes with the options that keep them from speculating:
   neither may execute an instruction on a path that did not execute it,
   which could introduce UB the program does not have. *)
let simplifycfg_pass = "simplifycfg<no-speculate-blocks>"
let licm_pass = "loop-mssa(licm<no-allowspeculation>)"

let fold_instrs f acc fn =
  Llvm.fold_left_blocks (Llvm.fold_left_instrs f) acc fn

let called_function instr =
  match Llvm.instr_opcode instr with
  | Call -> (
      let callee = Ir.callee instr in
      match Llvm.classify_value callee with
      | Function -> Some callee
      | _ -> None)
  | _ -> None

let calls_named prefix instr =
  match called_function instr with
  | Some fn -> String.starts_with ~prefix (Llvm.value_name fn)
  | None -> false

let is_debug_call = calls_named "llvm.dbg."

(* -- 1. The marker pre-pass ------------------------------------------- *)

(* An integer local variable: an alloca of one integer.  Arrays, structs and
   variable-length arrays get their arbitrary contents in the translation,
   where they are declared. *)
let is_scalar_slot instr =
  Llvm.classify_value instr = Instruction Alloca
  && Ir.is_integer (Ir.allocated_type instr)
  && Llvm.int64_of_const (Llvm.operand instr 0) = Some 1L

(* A slot clang copies a parameter into.  Its declaration is marked after the
   copy, so a marker there would overwrite the argument. *)
let is_parameter_slot slot =
  let found = ref false in
  Llvm.iter_uses
    (fun use ->
      let user = Llvm.user use in
      match Llvm.classify_value user with
      | Instruction Store ->
          if
            Llvm.operand user 1 == slot
            && Llvm.classify_value (Llvm.operand user 0) = Argument
          then found := true
      | _ -> ())
    slot;
  !found

(* The marker of a slot of type [ty]: [<prefix>u<N>] when the debug
   information says the slot holds a C unsigned type of N bits, [<prefix>i<N>]
   otherwise.  The IR's integers carry no signedness, and a reading without
   conversions (mathematical integers) must draw an uninitialised unsigned
   variable from the unsigned range, not the signed one: an [unsigned char]
   read as at most 127 made a branch on [c > 200] unreachable. *)
let marker_function llmodule ty ~unsigned =
  let name =
    Printf.sprintf "%s%s%d" Scope.uninit_marker_prefix
      (if unsigned then "u" else "i")
      (Llvm.integer_bitwidth ty)
  in
  match Llvm.lookup_function name llmodule with
  | Some fn -> fn
  | None -> Llvm.declare_function name (Llvm.function_type ty [||]) llmodule

(* Stores a fresh marker value into [slot] right after [instr], with
   [instr]'s debug location when it has one. *)
let store_marker llmodule ctx ~after slot =
  let ty = Ir.allocated_type slot in
  let builder = Llvm.builder ctx in
  Llvm.position_builder (Llvm.instr_succ after) builder;
  (match Llvm.metadata after (Llvm.mdkind_id ctx "dbg") with
  | Some location -> Llvm.set_current_debug_location builder location
  | None -> ());
  let value =
    Llvm.build_call
      (Llvm.function_type ty [||])
      (marker_function llmodule ty
         ~unsigned:
           (Ir.held_unsigned_slot slot ~bits:(Llvm.integer_bitwidth ty)))
      [||] "uninit" builder
  in
  ignore (Llvm.build_store value slot builder)

(* The blocks of [fn] reachable from its entry block, as a membership test. *)
let reachable_blocks fn =
  let seen = Hashtbl.create 16 in
  let rec visit b =
    let v = Llvm.value_of_block b in
    if not (Hashtbl.mem seen v) then (
      Hashtbl.replace seen v ();
      match Llvm.block_terminator b with
      | None -> ()
      | Some t -> Array.iter visit (Llvm.successors t))
  in
  visit (Llvm.entry_block fn);
  fun b -> Hashtbl.mem seen (Llvm.value_of_block b)

(* Two places per variable: after its alloca in the entry block, for paths
   that bypass its declaration (a goto or switch into its scope, the return
   slot), and at its declaration, so that a variable declared inside a loop
   gets a fresh value on every iteration rather than the last one.  A
   declaration in a block the entry does not reach (CIL's [if (0) { int t;
   lab: ... }], entered only by a goto to [lab]) is never executed, so it
   gets no marker: the entry block's covers every path, and a marker there
   would be a store mem2reg leaves behind with a poison address once it has
   promoted the slot, which the allow-list refuses as an access to an
   untracked object. *)
let insert_markers llmodule =
  let ctx = Llvm.module_context llmodule in
  Llvm.iter_functions
    (fun fn ->
      if not (Llvm.is_declaration fn) then
        let reachable = reachable_blocks fn in
        let sites =
          fold_instrs
            (fun sites instr ->
              if is_scalar_slot instr then (instr, instr) :: sites
              else if calls_named "llvm.dbg.declare" instr then
                match Ir.declared_slot instr with
                (* a parameter's declaration (the debug variable's
                   [arg:]) is never marked: clang copies a [_Bool]
                   parameter through [zext], so the slot's store is not of
                   the argument itself and [is_parameter_slot] misses it *)
                | Some slot
                  when is_scalar_slot slot
                       && reachable (Llvm.instr_parent instr)
                       && Ir.declared_arg instr = 0
                       && not (is_parameter_slot slot) ->
                    (instr, slot) :: sites
                | _ -> sites
              else sites)
            [] fn
        in
        List.iter
          (fun (after, slot) -> store_marker llmodule ctx ~after slot)
          sites)
    llmodule

(* After mem2reg, a marker whose value nothing reads (the variable is written
   on every path before it is read) is dead.  It is deleted rather than left
   for the translation to skip: as an unknown external call it would also
   keep tail-call elimination from moving past it, and so leave recursion
   that the policy converts.  A debug intrinsic that named it is not a use;
   LLVM turns its operand into an empty location. *)
let delete_unused_markers llmodule =
  Llvm.iter_functions
    (fun fn ->
      if not (Llvm.is_declaration fn) then
        List.iter Llvm.delete_instruction
          (fold_instrs
             (fun dead instr ->
               if
                 calls_named Scope.uninit_marker_prefix instr
                 && Llvm.use_begin instr = None
               then instr :: dead
               else dead)
             [] fn))
    llmodule

(* -- 2. LLVM passes --------------------------------------------------- *)

(* simplifycfg deletes the computation of a condition once the branch on it
   is gone (when both successors only jump to one block, or the direction is
   known), and folds instructions it duplicates or bypasses; licm deletes the
   instructions of a loop nothing uses, sinks one whose value is used only
   after the loop to the exits (computed once instead of on every
   iteration), and reassociates an add, sub or mul with invariant operands,
   dropping nsw.  LLVM may, since such an instruction has no side effect in
   its semantics.  The translation reads overflow under nsw/nuw, division by
   zero, an oversized shift and an out-of-bounds read as UB, so these would
   delete or move that UB.  Around either pass every instruction that may
   carry such UB gets a use by a call to an external function marked
   noduplicate: an unknown callee may have side effects, so neither the call
   nor the value it reads is dead; the use is inside the loop, so the
   instruction is not sunk; licm reassociates only an operation with one
   use; and noduplicate keeps simplifycfg from threading the block.  licm
   also moves stores: one executed on every iteration with an invariant
   value before the loop, and one whose value changes into a register
   written back at the exits, so that in a loop without exits the store,
   and the out-of-bounds UB it carries, is gone.  Every store therefore gets
   a call to such a function after it taking the stored-to address, which
   may then read or write that object (also a local one whose address is
   otherwise not taken), so the store is not moved past it.  The calls are
   deleted right after the pass. *)
let keep_prefix = "__llvmfront_keep."

let may_carry_ub instr =
  Ir.is_integer (Llvm.type_of instr)
  &&
  match Llvm.instr_opcode instr with
  | Add | Sub | Mul | Shl | LShr | AShr | SDiv | UDiv | SRem | URem -> true
  | Load -> not (Llvm.is_volatile instr)
  | Call -> calls_named "llvm.abs." instr
  | _ -> false

(* A call after [instr] to the keep function taking [args]' types. *)
let insert_keep llmodule instr args =
  let ctx = Llvm.module_context llmodule in
  let tys = Array.map Llvm.type_of args in
  let fn_ty = Llvm.function_type (Llvm.void_type ctx) tys in
  let name =
    keep_prefix
    ^ String.concat "." (Array.to_list (Array.map Llvm.string_of_lltype tys))
  in
  let keep =
    match Llvm.lookup_function name llmodule with
    | Some fn -> fn
    | None ->
        let fn = Llvm.declare_function name fn_ty llmodule in
        Llvm.add_function_attr fn
          (Llvm.create_enum_attr ctx "noduplicate" 0L)
          Function;
        fn
  in
  let builder = Llvm.builder ctx in
  Llvm.position_builder (Llvm.instr_succ instr) builder;
  ignore (Llvm.build_call fn_ty keep args "" builder)

let insert_keeps llmodule =
  Llvm.iter_functions
    (fun fn ->
      if not (Llvm.is_declaration fn) then
        List.iter
          (fun instr ->
            if Llvm.instr_opcode instr = Store then
              insert_keep llmodule instr [| Llvm.operand instr 1 |]
            else insert_keep llmodule instr [| instr |])
          (List.rev
             (fold_instrs
                (fun acc i ->
                  if may_carry_ub i || Llvm.instr_opcode i = Store then i :: acc
                  else acc)
                [] fn)))
    llmodule

(* licm moves a getelementptr whose operands do not change in a loop before
   the loop.  The translation forms an address where it is used and keeps
   no pointer across program points, so every use in another block (other
   than by a phi) gets its own copy of the address computation right before
   it; a getelementptr has no effect, so computing it again changes
   nothing.  One left without a use is deleted. *)
let rematerialize_addresses llmodule =
  let ctx = Llvm.module_context llmodule in
  let is_gep v = Llvm.classify_value v = Instruction GetElementPtr in
  (* [v] computed right before [user] when it is a getelementptr of another
     block, with its own such operands copied likewise *)
  let rec copy_before user v =
    if is_gep v && Llvm.instr_parent v != Llvm.instr_parent user then (
      let c = Llvm.instr_clone v in
      let builder = Llvm.builder ctx in
      Llvm.position_before user builder;
      Llvm.insert_into_builder c (Llvm.value_name v) builder;
      for k = 0 to Llvm.num_operands v - 1 do
        Llvm.set_operand c k (copy_before c (Llvm.operand v k))
      done;
      c)
    else v
  in
  Llvm.iter_functions
    (fun fn ->
      if not (Llvm.is_declaration fn) then
        List.iter
          (fun gep ->
            let users = ref [] in
            Llvm.iter_uses
              (fun use ->
                let user = Llvm.user use in
                if
                  Llvm.instr_opcode user <> PHI
                  && Llvm.instr_parent user != Llvm.instr_parent gep
                  && not (List.memq user !users)
                then users := user :: !users)
              gep;
            List.iter
              (fun user ->
                let c = copy_before user gep in
                for k = 0 to Llvm.num_operands user - 1 do
                  if Llvm.operand user k == gep then Llvm.set_operand user k c
                done)
              !users;
            if Llvm.use_begin gep = None then Llvm.delete_instruction gep)
          (fold_instrs (fun acc i -> if is_gep i then i :: acc else acc) [] fn))
    llmodule

let delete_keeps llmodule =
  Llvm.iter_functions
    (fun fn ->
      if not (Llvm.is_declaration fn) then
        List.iter Llvm.delete_instruction
          (fold_instrs
             (fun acc i -> if calls_named keep_prefix i then i :: acc else acc)
             [] fn))
    llmodule;
  List.iter Llvm.delete_function
    (Llvm.fold_left_functions
       (fun acc fn ->
         if String.starts_with ~prefix:keep_prefix (Llvm.value_name fn) then
           fn :: acc
         else acc)
       [] llmodule)

let target_machine llmodule =
  Llvm_X86.initialize ();
  let triple = Llvm.target_triple llmodule in
  Llvm_target.TargetMachine.create ~triple (Llvm_target.Target.by_triple triple)

let run_llvm_passes llmodule passes =
  if passes <> "" then (
    let options = Llvm_passbuilder.create_passbuilder_options () in
    Llvm_passbuilder.passbuilder_options_set_verify_each options true;
    let result =
      Llvm_passbuilder.run_passes llmodule passes (target_machine llmodule)
        options
    in
    Llvm_passbuilder.dispose_passbuilder_options options;
    match result with
    | Ok () -> ()
    | Error message ->
        Outcome.stop
          (Internal_error (Printf.sprintf "passes %S: %s" passes message)))

let verify step llmodule =
  match Llvm_analysis.verify_module llmodule with
  | None -> ()
  | Some message ->
      Outcome.stop
        (Internal_error
           (Printf.sprintf "after %s: %s" step (String.trim message)))

(* -- 0. An arbitrary value for a left shift clang's check rejects ------- *)

(* The handler number clang 19 gives the shift checks (ShiftOutOfBounds) in
   [llvm.ubsantrap(i8 N)] *)
let shift_trap_handler = 20L

let is_shift_trap instr =
  calls_named "llvm.ubsantrap" instr
  && Llvm.int64_of_const (Llvm.operand instr 0) = Some shift_trap_handler

(* The non-debug instructions of [block], in order. *)
let block_instrs block =
  List.filter
    (fun i -> not (is_debug_call i))
    (Llvm.fold_right_instrs (fun i acc -> i :: acc) block [])

let users v = Llvm.fold_left_uses (fun acc use -> Llvm.user use :: acc) [] v

(* The reading in which an overflowing signed operation yields an arbitrary
   value of its type, for the left shift.  A C left shift carries no [nsw],
   so the translation cannot see its overflow; the route compiles with clang's
   [-fsanitize=shift-base -fsanitize-trap=shift-base], whose check of a signed
   left shift branches to a block holding only [llvm.ubsantrap(i8 20)] and
   [unreachable] when the shifted value is negative or a bit would reach or
   pass the sign bit (C11 makes both undefined), and otherwise to the block
   that starts with the checked [shl].  Each such check is rewritten so that
   the shift yields an arbitrary value of its type where the check fails:

     P: br i1 %ok, label %S, label %T      P: br label %S
     S: %r = shl iN %a, %b            ==>  S: %r = shl iN %a, %b
                                              %h = call iN @__VERIFIER_nondet_sN()
                                              %r2 = select i1 %ok, iN %r, iN %h

   every other use of [%r] reading [%r2], and the trap block deleted.  The
   shift itself is kept, so a shift by the width or more is still poison.
   Contract: run before every other pass, on clang's -O0 output; a trap of
   another check is left alone; a shift check whose shape is not this one
   (a trap block with more than one predecessor, a successor with another
   predecessor or not starting with [shl], a width other than 8, 16, 32 or
   64, a module that defines [__VERIFIER_nondet_sN] itself) makes the
   input [Unknown], never a silent stop. *)
let havoc_rejected_shifts ?(angelic = false) llmodule =
  let ctx = Llvm.module_context llmodule in
  let refuse fmt =
    Printf.ksprintf
      (fun m ->
        Outcome.stop (Unknown ("signed_overflow Arbitrary_value: " ^ m)))
      fmt
  in
  let nondet_function ty =
    let n = Llvm.integer_bitwidth ty in
    if not (List.mem n [ 8; 16; 32; 64 ]) then refuse "a left shift of i%d" n;
    let name = Printf.sprintf "%ss%d" Scope.nondet_prefix n in
    match Llvm.lookup_function name llmodule with
    | None -> Llvm.declare_function name (Llvm.function_type ty [||]) llmodule
    | Some fn
      when Llvm.is_declaration fn
           &&
           let rt = Llvm.return_type (Ir.global_value_type fn) in
           Llvm.classify_type rt = Llvm.TypeKind.Integer
           && Llvm.integer_bitwidth rt = n ->
        fn
    | Some _ -> refuse "the module defines %s itself" name
  in
  let rewrite trap_block =
    (* the value is drawn by a nondet call, which the translation reads as an
       input, covered for every value: under the angelic choice it would be
       the one value left demonic *)
    if angelic then
      refuse
        "a signed left shift clang's check rejects, under value_choice \
         Angelic (its value would be read as an input)";
    let trap_value = Llvm.value_of_block trap_block in
    match users trap_value with
    | [ br ] when Llvm.is_conditional br ->
        let cond = Llvm.condition br in
        let s0 = Llvm.successor br 0 and s1 = Llvm.successor br 1 in
        let ok_first, next =
          if s1 == trap_block then (true, s0) else (false, s1)
        in
        if (not ok_first) && not (s0 == trap_block) then
          refuse "a shift check not branching to its trap";
        (match users (Llvm.value_of_block next) with
        | [ only ] when only == br -> ()
        | _ -> refuse "the block after a shift check has another predecessor");
        let shl =
          match block_instrs next with
          | first :: _ when Llvm.instr_opcode first = Llvm.Opcode.Shl -> first
          | _ ->
              refuse
                "the block after a shift check does not start with the shift"
        in
        let ty = Llvm.type_of shl in
        let fn = nondet_function ty in
        let builder = Llvm.builder ctx in
        Llvm.position_builder (Llvm.instr_succ shl) builder;
        (match Llvm.metadata shl (Llvm.mdkind_id ctx "dbg") with
        | Some location -> Llvm.set_current_debug_location builder location
        | None -> ());
        let h =
          Llvm.build_call
            (Llvm.function_type ty [||])
            fn [||] "shift_havoc" builder
        in
        let chosen =
          if ok_first then Llvm.build_select cond shl h "shift_value" builder
          else Llvm.build_select cond h shl "shift_value" builder
        in
        Llvm.replace_all_uses_with shl chosen;
        Llvm.set_operand chosen (if ok_first then 1 else 2) shl;
        Llvm.position_builder (Llvm.instr_succ br) builder;
        (match Llvm.metadata br (Llvm.mdkind_id ctx "dbg") with
        | Some location -> Llvm.set_current_debug_location builder location
        | None -> Llvm.clear_current_debug_location builder);
        ignore (Llvm.build_br next builder);
        Llvm.delete_instruction br;
        Llvm.delete_block trap_block
    | _ -> refuse "a shift trap block not reached by one conditional branch"
  in
  Llvm.iter_functions
    (fun fn ->
      if not (Llvm.is_declaration fn) then
        let traps =
          Llvm.fold_left_blocks
            (fun acc block ->
              match block_instrs block with
              | [ call; unreachable ]
                when is_shift_trap call
                     && Llvm.instr_opcode unreachable = Llvm.Opcode.Unreachable
                ->
                  block :: acc
              | _ -> acc)
            [] fn
        in
        List.iter rewrite traps)
    llmodule;
  verify "the arbitrary value of a rejected left shift" llmodule

(* -- 3. Tail-call elimination ----------------------------------------- *)

let rec skip_debug_calls (pos : (Llvm.llbasicblock, Llvm.llvalue) Llvm.llpos) =
  match pos with
  | Before instr when is_debug_call instr ->
      skip_debug_calls (Llvm.instr_succ instr)
  | _ -> pos

let is_void_call call =
  match Llvm.classify_type (Llvm.type_of call) with Void -> true | _ -> false

(* Whether [ret] returns what [call] returned, the value having reached the
   returning block from [from] through the phi [value] if any. *)
let returns_result ~call ~from ret =
  if is_void_call call then Llvm.num_operands ret = 0
  else
    Llvm.num_operands ret = 1
    &&
    let value = Llvm.operand ret 0 in
    value == call
    (* the value may be a constant or an argument, which has no opcode *)
    || Llvm.classify_value value = Instruction PHI
       && List.exists
            (fun (v, block) -> v == call && block == from)
            (Llvm.incoming value)

(* A block that only merges values and returns: phis, debug calls, ret. *)
let rec return_of_merge_block
    (pos : (Llvm.llbasicblock, Llvm.llvalue) Llvm.llpos) =
  match skip_debug_calls pos with
  | Before instr when Llvm.instr_opcode instr = PHI ->
      return_of_merge_block (Llvm.instr_succ instr)
  | Before instr when Llvm.instr_opcode instr = Ret -> Some instr
  | _ -> None

(* The form tail-call elimination may convert under the policy: the call is
   followed, apart from debug calls, by a return of its result (`return
   f(x);`, or `f(x); return;`), possibly through an unconditional branch to
   the block clang merges every return into.  A call whose result is first
   combined with something (`return n + f(n - 1);`), or followed by other
   work, is not: converting it changes the order of operations. *)
let returned_as_is call =
  let from = Llvm.instr_parent call in
  match skip_debug_calls (Llvm.instr_succ call) with
  | Before term -> (
      match Llvm.instr_opcode term with
      | Ret -> returns_result ~call ~from term
      | Br when Llvm.num_operands term = 1 -> (
          let target = Llvm.block_of_value (Llvm.operand term 0) in
          match return_of_merge_block (Llvm.instr_begin target) with
          | Some ret -> returns_result ~call ~from ret
          | None -> false)
      | _ -> false)
  | At_end _ -> false

(* Marks notail every self call outside the policy's form, so that
   tailcallelim, which converts the self calls it may mark tail, leaves it. *)
let narrow_tail_calls llmodule =
  Llvm.iter_functions
    (fun fn ->
      if not (Llvm.is_declaration fn) then
        List.iter
          (fun call -> if not (returned_as_is call) then Ir.set_notail call)
          (fold_instrs
             (fun calls instr ->
               match called_function instr with
               | Some callee when callee == fn -> instr :: calls
               | _ -> calls)
             [] fn))
    llmodule

(* -- 4. No recursion left, then inlining ------------------------------ *)

(* The callees of [fn], a thread's start function counted as one: the
   recursion check covers the threads, and a start function creating itself
   would be a thread per creation. *)
let defined_callees ~floats fn =
  List.rev
    (Scope.fold_calls
       (fun acc call ->
         match Scope.classify_callee ~floats call with
         | Defined callee -> callee :: acc
         | Modelled (Thread_create, _) -> Scope.thread_start call :: acc
         | Modelled _ | Intrinsic _ -> acc)
       [] fn)

(* Brackets every defined [__VERIFIER_atomic_*] function with a call to
   [__VERIFIER_atomic_begin] at its entry and [__VERIFIER_atomic_end] before
   each return, the competition's definition of such a function as one
   atomic step; done before inlining, which would lose the name. *)
let bracket_atomic_functions llmodule =
  let ctx = Llvm.module_context llmodule in
  let void_fn name =
    match Llvm.lookup_function name llmodule with
    | Some fn -> fn
    | None ->
        Llvm.declare_function name
          (Llvm.function_type (Llvm.void_type ctx) [||])
          llmodule
  in
  let begin_fn = void_fn "__VERIFIER_atomic_begin"
  and end_fn = void_fn "__VERIFIER_atomic_end" in
  let call fn (pos : (Llvm.llbasicblock, Llvm.llvalue) Llvm.llpos) =
    let builder = Llvm.builder ctx in
    Llvm.position_builder pos builder;
    ignore
      (Llvm.build_call
         (Llvm.function_type (Llvm.void_type ctx) [||])
         fn [||] "" builder)
  in
  Llvm.iter_functions
    (fun fn ->
      if
        (not (Llvm.is_declaration fn))
        && String.starts_with ~prefix:Scope.atomic_function_prefix
             (Llvm.value_name fn)
        && Llvm.value_name fn <> "__VERIFIER_atomic_begin"
        && Llvm.value_name fn <> "__VERIFIER_atomic_end"
      then (
        call begin_fn (Llvm.instr_begin (Llvm.entry_block fn));
        List.iter
          (fun ret -> call end_fn (Llvm.Before ret))
          (fold_instrs
             (fun acc instr ->
               if Llvm.instr_opcode instr = Ret then instr :: acc else acc)
             [] fn)))
    llmodule

(* A cycle of calls among the functions reachable from main, as the list of
   its functions from the first repeated one, if there is one. *)
let find_cycle ~floats llmodule =
  let state = Hashtbl.create 16 in
  let rec visit path fn =
    match Hashtbl.find_opt state fn with
    | Some `Done -> None
    | Some `Open ->
        let rec upto acc = function
          | [] -> acc
          | f :: rest -> if f == fn then f :: acc else upto (f :: acc) rest
        in
        Some (upto [ fn ] path)
    | None ->
        Hashtbl.replace state fn `Open;
        let found =
          List.find_map (visit (fn :: path)) (defined_callees ~floats fn)
        in
        Hashtbl.replace state fn `Done;
        found
  in
  visit [] (Scope.main_function llmodule)

let check_no_recursion ~floats llmodule =
  match find_cycle ~floats llmodule with
  | None -> ()
  | Some cycle ->
      Outcome.stop
        (Unknown
           (Printf.sprintf "recursion other than `return f(x);`: %s"
              (String.concat " -> " (List.map Llvm.value_name cycle))))

(* The functions reachable from main that reach themselves by one or more
   calls to defined functions: those on a cycle of the call graph, after
   tail-call elimination has turned the self calls of the [return f(x);]
   form into loops. *)
let recursive_functions ~floats llmodule =
  let reaches_itself fn =
    let seen = Hashtbl.create 16 in
    let rec go = function
      | [] -> false
      | g :: rest ->
          if g == fn then true
          else if Hashtbl.mem seen g then go rest
          else (
            Hashtbl.replace seen g ();
            go (defined_callees ~floats g @ rest))
    in
    go (defined_callees ~floats fn)
  in
  List.filter reaches_itself (Scope.reachable ~floats llmodule)

(* The blocks of [fn] on a cycle of its control flow graph. *)
let blocks_on_cycles fn =
  let blocks = Ir.basic_blocks fn in
  let index = Hashtbl.create (Array.length blocks) in
  Array.iteri
    (fun i b -> Hashtbl.replace index (Llvm.value_of_block b) i)
    blocks;
  let succs b =
    match Llvm.block_terminator b with
    | None -> []
    | Some t ->
        List.init (Llvm.num_successors t) (fun k ->
            Hashtbl.find index (Llvm.value_of_block (Llvm.successor t k)))
  in
  let on = Ir.on_cycle (Array.map succs blocks) in
  fun b ->
    match Hashtbl.find_opt index (Llvm.value_of_block b) with
    | Some i -> on.(i)
    | None -> false

(* The functions reachable from main, [main] aside, that have a loop
   ([inline_keep_all_loops]) *)
let loop_functions ~floats llmodule =
  List.filter
    (fun fn ->
      Llvm.value_name fn <> "main"
      &&
      let on = blocks_on_cycles fn in
      Llvm.fold_left_blocks (fun found b -> found || on b) false fn)
    (Scope.reachable ~floats llmodule)

(* The functions reachable from main, [main] aside, that are never called
   inside a loop: no call to one sits on a cycle of its caller's blocks or in
   a function that is itself called inside a loop; with [~loops], only those
   that have a loop ([inline_keep_loops]), otherwise all of them but
   Ptr2Arr's helpers ([inline_keep_outside_loops]): what stays of those is
   [inline_keep]'s choice, and an allocation helper kept as a call
   summarised the allocation and hid the non-termination after it. *)
let functions_outside_loops ?(loops = false) ~floats llmodule =
  let fns = Scope.reachable ~floats llmodule in
  let cycles = List.map (fun fn -> (fn, blocks_on_cycles fn)) fns in
  let has_loop fn =
    let on = List.assq fn cycles in
    let found = ref false in
    Llvm.iter_blocks (fun b -> if on b then found := true) fn;
    !found
  in
  let sites =
    List.concat_map
      (fun caller ->
        let on = List.assq caller cycles in
        Llvm.fold_left_blocks
          (fun acc b ->
            Llvm.fold_left_instrs
              (fun acc i ->
                match Llvm.instr_opcode i with
                | Llvm.Opcode.Call ->
                    let callee = Llvm.operand i (Llvm.num_operands i - 1) in
                    if List.memq callee fns then (caller, callee, on b) :: acc else acc
                | _ -> acc)
              acc b)
          [] caller)
      fns
  in
  let in_loop = Hashtbl.create 16 in
  let rec close () =
    let grew =
      List.exists
        (fun (caller, callee, on_cycle) ->
          (on_cycle || Hashtbl.mem in_loop caller)
          && (not (Hashtbl.mem in_loop callee))
          && (Hashtbl.replace in_loop callee (); true))
        sites
    in
    if grew then close ()
  in
  close ();
  List.filter
    (fun fn ->
      Llvm.value_name fn <> "main"
      && (if loops then has_loop fn
          else not (String.starts_with ~prefix:"p2a_" (Llvm.value_name fn)))
      && not (Hashtbl.mem in_loop fn))
    fns

(* clang -O0 marks every function noinline; the inliner takes those marked
   alwaysinline.  [main] is never called, the modelled externals a module
   defines (reach_error) are kept as calls, and so are the functions [keep]
   holds (the recursive ones): inlining a call to a function on a cycle of
   calls would unroll the recursion without end, so such a call stays a call
   the translation gives a call summary, while every other call, a call
   inside a recursive function included, is inlined. *)
let mark_always_inline ?(keep = []) ~floats llmodule =
  let ctx = Llvm.module_context llmodule in
  let always = Llvm.create_enum_attr ctx "alwaysinline" 0L in
  List.iter
    (fun fn ->
      if Llvm.value_name fn <> "main" && not (List.memq fn keep) then (
        Llvm.remove_enum_function_attr fn (Llvm.enum_attr_kind "noinline") Function;
        Llvm.remove_enum_function_attr fn (Llvm.enum_attr_kind "optnone") Function;
        Llvm.add_function_attr fn always Function))
    (Scope.reachable ~floats llmodule)

(* The helper functions Ptr2Arr writes into the program -- [p2a_alloc<k>],
   [p2a_check<k>], [p2a_free<k>], the memcpy/memset/load helpers and the
   like, named [p2a_*] -- are called at nearly every memory access, and each
   call the translation keeps becomes, in the problem, the callee's
   termination (or safety) predicate conjoined with a universally quantified
   post-state over every global the callee may touch (the region arrays,
   their kind and length arrays, the free pointers).  On the alloca family
   of the termination tasks that multiplied a problem of 11 KB (the T2
   route, which inlines everything) into one of 2.6 MB, which the solver
   could not close within the budget, where the inlined problem is answered
   in a second.  Inlining these helpers alone removes that multiplier while
   every function of the program itself stays a call: the loops a witness
   must locate keep their own function's variables, and the recursion
   check, which full inlining needs and which refuses a recursive program,
   is not needed, since the helpers have no loop and call no function of
   the program.  A helper is inlined only when no cycle of calls among the
   helpers reaches it (none is expected; the check is cheap).  The names
   the translation reads specially ([__p2a_arbitrary_*], [__p2a_wrap_*],
   [__ptr2arr_assume]) begin with an underscore and are left alone. *)
let helper_prefix = "p2a_"

let mark_helpers_always_inline ~floats llmodule =
  let ctx = Llvm.module_context llmodule in
  let always = Llvm.create_enum_attr ctx "alwaysinline" 0L in
  let is_helper fn =
    (not (Llvm.is_declaration fn))
    && String.starts_with ~prefix:helper_prefix (Llvm.value_name fn)
  in
  (* does a path of calls through helpers lead from [fn] back to [fn]? *)
  let on_helper_cycle fn =
    let seen = Hashtbl.create 8 in
    let rec reaches g =
      List.exists
        (fun callee ->
          callee == fn
          || is_helper callee
             && (not (Hashtbl.mem seen callee))
             &&
             (Hashtbl.replace seen callee ();
              reaches callee))
        (defined_callees ~floats g)
    in
    reaches fn
  in
  Llvm.iter_functions
    (fun fn ->
      if is_helper fn && not (on_helper_cycle fn) then (
        Llvm.remove_enum_function_attr fn
          (Llvm.enum_attr_kind "noinline")
          Function;
        Llvm.remove_enum_function_attr fn
          (Llvm.enum_attr_kind "optnone")
          Function;
        Llvm.add_function_attr fn always Function))
    llmodule

(* After inlining, a global only [main] uses becomes a local of [main], so
   that the liveness of SSA values covers it as the T2 route's liveness
   covers a global once llvm2kittel has inlined everything: globalopt
   localizes a global with internal linkage used in one function that is
   marked norecurse (storing its initial value at the start of [main]),
   then mem2reg turns a scalar one into SSA values.  Not sroa: it turns a
   read of an element of a local array never written into [undef], which
   the marker pre-pass has not covered, and the translation would read it
   as a value of no range.
   Only an integer global is given internal linkage, which is what lets
   globalopt touch it: given an array, globalopt also deletes one that is
   written and never read together with its stores, and a store out of its
   bounds, which ends the execution, goes with them.  An integer global is
   written whole, so its stores are where its value comes from and nothing
   else.  The module is a whole program, so giving such a global and every
   function other than [main] internal linkage changes no execution, and
   [main] calls nothing that calls it back once inlining has passed the
   recursion check.  The globals [keep] names stay as they are (their names
   say how they are read), as do the globals a function names by its own
   name ([__p2a_arbitrary_<global>]) and the declarations.  The
   norecurse mark is taken off again afterwards, since the check of what is
   translated does not accept it. *)
let localize_globals ~keep ~named_by llmodule =
  let named =
    Llvm.fold_left_functions
      (fun acc fn ->
        Option.fold ~none:acc
          ~some:(fun g -> g :: acc)
          (named_by (Llvm.value_name fn)))
      [] llmodule
  in
  Llvm.iter_globals
    (fun g ->
      let name = Llvm.value_name g in
      let scalar = Ir.is_integer (Ir.global_value_type g) in
      if
        scalar && not (Llvm.is_declaration g || keep name || List.mem name named)
      then Llvm.set_linkage Llvm.Linkage.Internal g)
    llmodule;
  Llvm.iter_functions
    (fun fn ->
      if not (Llvm.is_declaration fn || Llvm.value_name fn = "main") then
        Llvm.set_linkage Llvm.Linkage.Internal fn)
    llmodule;
  (match Llvm.lookup_function "main" llmodule with
  | Some main ->
      let ctx = Llvm.module_context llmodule in
      Llvm.remove_enum_function_attr main
        (Llvm.enum_attr_kind "optnone")
        Function;
      Llvm.add_function_attr main
        (Llvm.create_enum_attr ctx "norecurse" 0L)
        Function
  | None -> ());
  run_llvm_passes llmodule "globalopt,globaldce,function(mem2reg)";
  Option.iter
    (fun main ->
      Llvm.remove_enum_function_attr main
        (Llvm.enum_attr_kind "norecurse")
        Function)
    (Llvm.lookup_function "main" llmodule)

(* [pipeline] (if not empty) with every instruction that may carry UB kept
   alive across it, as for simplifycfg and licm. *)
let run_extra pipeline llmodule =
  if pipeline <> "" then (
    insert_keeps llmodule;
    run_llvm_passes llmodule pipeline;
    delete_keeps llmodule;
    rematerialize_addresses llmodule;
    verify pipeline llmodule)

(* Atomic regions nested in one another, after inlining: an
   [__VERIFIER_atomic_*] function called inside a region (or inside another
   such function), or a region a rewriting of the program placed inside one.
   The competition's reading makes the outermost region one atomic step; the
   translation's regions are flat (an [end] releases the region whatever
   opened it), so the inner [begin] and [end] are deleted.  Which ones are
   inner is decided per thread function (main and each start function, which
   hold every call once inlined) by the depth of regions before each of
   them, a forward analysis over the control-flow graph with depths 0 to
   [cap - 1] and [cap] for "cap or more": a [begin] seen only at depth 0, or
   an [end] seen only at depth 0 or 1, is kept; one seen only deeper is
   deleted; one whose depth differs between paths (inner on some, outer on
   others) is refused, since no deletion keeps both readings.  A program
   without nested regions keeps every call. *)
let flatten_nested_atomic_regions ~floats llmodule =
  let cap = 4 in
  let named name instr =
    match called_function instr with
    | Some fn -> Llvm.value_name fn = name
    | None -> false
  in
  let is_begin = named "__VERIFIER_atomic_begin"
  and is_end = named "__VERIFIER_atomic_end" in
  let all = (1 lsl (cap + 1)) - 1 in
  (* a depth set as a bit mask over 0 .. cap *)
  let map f s =
    let r = ref 0 in
    for d = 0 to cap do
      if s land (1 lsl d) <> 0 then r := !r lor f d
    done;
    !r land all
  in
  let enter = map (fun d -> 1 lsl min cap (d + 1)) in
  let leave =
    map (fun d ->
        if d = 0 then 1
        else if d = cap then (1 lsl cap) lor (1 lsl (cap - 1))
        else 1 lsl (d - 1))
  in
  let flatten fn =
    let blocks = Ir.basic_blocks fn in
    let index = Hashtbl.create (Array.length blocks) in
    Array.iteri (fun i b -> Hashtbl.add index b i) blocks;
    let at_entry = Array.make (Array.length blocks) 0 in
    let seen = Hashtbl.create 8 in
    (* the depths after a block entered at [s], noting those before each call *)
    let through b s =
      Llvm.fold_left_instrs
        (fun s instr ->
          if is_begin instr || is_end instr then begin
            let before =
              Option.value ~default:0 (Hashtbl.find_opt seen instr)
            in
            Hashtbl.replace seen instr (before lor s);
            if is_begin instr then enter s else leave s
          end
          else s)
        s b
    in
    if Array.length blocks > 0 then begin
      at_entry.(0) <- 1;
      let work = Queue.create () in
      Queue.add 0 work;
      while not (Queue.is_empty work) do
        let i = Queue.pop work in
        let out = through blocks.(i) at_entry.(i) in
        match Llvm.block_terminator blocks.(i) with
        | None -> ()
        | Some t ->
            Array.iter
              (fun succ ->
                let j = Hashtbl.find index succ in
                let s = at_entry.(j) lor out in
                if s <> at_entry.(j) then begin
                  at_entry.(j) <- s;
                  Queue.add j work
                end)
              (Llvm.successors t)
      done
    end;
    let deleted = ref [] in
    Hashtbl.iter
      (fun instr s ->
        let shallow = if is_begin instr then 1 else 3 in
        if s land shallow = 0 then deleted := instr :: !deleted
        else if s land lnot shallow <> 0 then
          Outcome.stop
            (Unknown
               (Printf.sprintf
                  "%s: an atomic region nested in another on some paths only"
                  (Scope.location instr))))
      seen;
    List.iter Llvm.delete_instruction !deleted
  in
  List.iter flatten
    (Scope.main_function llmodule :: Scope.thread_starts ~floats llmodule)

(* The inliner turns a [noalias] parameter of the callee into [noalias] and
   [alias.scope] metadata on the accesses it inlines: a function returning a
   structure in memory does so through an [sret] parameter, which carries
   [noalias].  The translation accepts that attribute on the parameter (it
   reads no aliasing information, and the result slot is the caller's own
   fresh object, as the ABI promises), so it drops the metadata derived from
   it.  clang -O0 puts none of these kinds on its own, so after inlining
   every one of them comes from the inliner. *)
let drop_inlined_alias_scopes llmodule =
  let ctx = Llvm.module_context llmodule in
  let kinds = List.map (Llvm.mdkind_id ctx) [ "noalias"; "alias.scope" ] in
  Llvm.iter_functions
    (fun fn ->
      Llvm.iter_blocks
        (fun b ->
          Llvm.iter_instrs (fun i -> List.iter (Llvm.clear_metadata i) kinds) b)
        fn)
    llmodule

(* The functions to keep as calls, beyond [keep], so that inlining every
   other call of the reachable functions adds at most [budget] instructions
   to the program's own.  The estimate: a function's inlined size is its own
   instructions plus its inlined callees' inlined sizes, one per call site;
   its copies are the sum, over the sites calling it, of the copies of the
   site's function ([main] and the kept functions one each); the inlined
   program is the sum over [main] and the kept functions of their inlined
   sizes, and what inlining adds is that less the reachable functions' own
   instructions.  While that exceeds [budget], the inlined function with the
   largest (copies - 1) * inlined size is kept, which saves exactly that
   much.  Every function on a cycle of calls is in [keep] already (the
   recursive ones), so the calls among the others form a DAG.  A program
   that inlining does not grow is never touched, however large. *)
let over_budget ~floats ~budget ~keep llmodule =
  let fns = Scope.reachable ~floats llmodule in
  let own fn =
    Llvm.fold_left_blocks
      (fun n b -> Llvm.fold_left_instrs (fun n _ -> n + 1) n b)
      0 fn
  in
  let own = List.map (fun fn -> (fn, own fn)) fns in
  let callees =
    List.map
      (fun fn ->
        (fn, List.filter (fun g -> List.memq g fns) (defined_callees ~floats fn)))
      fns
  in
  let is_main fn = Llvm.value_name fn = "main" in
  let estimate kept =
    let is_root fn = is_main fn || List.memq fn kept in
    let size = Hashtbl.create 16 in
    let rec inlined fn =
      match Hashtbl.find_opt size fn with
      | Some n -> n
      | None ->
          let n =
            List.fold_left
              (fun n g -> if is_root g then n else n + inlined g)
              (List.assq fn own) (List.assq fn callees)
          in
          Hashtbl.replace size fn n;
          n
    in
    let copies = Hashtbl.create 16 in
    let rec occ fn =
      if is_root fn then 1
      else
        match Hashtbl.find_opt copies fn with
        | Some n -> n
        | None ->
            let n =
              List.fold_left
                (fun n (c, cs) ->
                  match List.length (List.filter (fun g -> g == fn) cs) with
                  | 0 -> n
                  | sites -> n + (occ c * sites))
                0 callees
            in
            Hashtbl.replace copies fn n;
            n
    in
    let total =
      List.fold_left
        (fun n fn -> if is_root fn then n + inlined fn else n)
        0 fns
    in
    (total, fun fn -> (occ fn - 1) * inlined fn)
  in
  let own_total = List.fold_left (fun n (_, k) -> n + k) 0 own in
  let rec go kept =
    let total, cost = estimate kept in
    if total - own_total <= budget then (kept, total)
    else
      let candidates =
        List.filter (fun fn -> not (is_main fn || List.memq fn kept)) fns
      in
      match
        List.fold_left
          (fun best fn ->
            let c = cost fn in
            match best with
            | Some (_, b) when b >= c -> best
            | _ -> if c > 0 then Some (fn, c) else best)
          None candidates
      with
      | Some (fn, _) -> go (fn :: kept)
      | None -> (kept, total)
  in
  let first, _ = estimate keep in
  let kept, total = go keep in
  let extra = List.filter (fun fn -> not (List.memq fn keep)) kept in
  if extra <> [] then
    Printf.eprintf
      "note: inlining every call would add about %d instructions to the \
       program's %d, over the budget of %d; %s stay calls (adding about %d)\n\
       %!"
      (first - own_total) own_total budget
      (String.concat ", " (List.map Llvm.value_name extra))
      (total - own_total);
  extra

(* Blocks no path from the entry reaches are removed: code after a [goto]
   or [return] that no label leads into (CIL leaves it, as in [goto
   return_label; a = a_t;]).  No execution runs them, so the program's
   meaning is unchanged, and mem2reg, which leaves a load in such a block
   reading its slot, then promotes every slot the reachable code uses.
   A function where a reachable [phi] names an unreachable block is left as
   it is. *)
let delete_unreachable_blocks llmodule =
  Llvm.iter_functions
    (fun fn ->
      if not (Llvm.is_declaration fn) then (
        let seen = Hashtbl.create 64 in
        let rec visit b =
          if not (Hashtbl.mem seen b) then (
            Hashtbl.replace seen b ();
            match Llvm.block_terminator b with
            | Some t ->
                for i = 0 to Llvm.num_successors t - 1 do
                  visit (Llvm.successor t i)
                done
            | None -> ())
        in
        visit (Llvm.entry_block fn);
        let dead =
          Llvm.fold_left_blocks
            (fun acc b -> if Hashtbl.mem seen b then acc else b :: acc)
            [] fn
        in
        let named_by_live_phi =
          List.exists
            (fun b ->
              List.exists
                (fun u ->
                  Llvm.instr_opcode u = Llvm.Opcode.PHI
                  && Hashtbl.mem seen (Llvm.instr_parent u))
                (users (Llvm.value_of_block b)))
            dead
        in
        if dead <> [] && not named_by_live_phi then (
          List.iter
            (fun b ->
              List.iter
                (fun i ->
                  if Llvm.classify_type (Llvm.type_of i) <> Llvm.TypeKind.Void
                  then
                    Llvm.replace_all_uses_with i (Llvm.poison (Llvm.type_of i)))
                (block_instrs b))
            dead;
          List.iter
            (fun b -> List.iter Llvm.delete_instruction (List.rev (block_instrs b)))
            dead;
          List.iter Llvm.delete_block dead)))
    llmodule

let run ?(concurrent = false) ~floats options llmodule =
  let options =
    if concurrent then { options with inline = true } else options
  in
  delete_unreachable_blocks llmodule;
  verify "deleting unreachable blocks" llmodule;
  insert_markers llmodule;
  verify "the marker pre-pass" llmodule;
  if options.simplifycfg then (
    insert_keeps llmodule;
    run_llvm_passes llmodule simplifycfg_pass;
    delete_keeps llmodule;
    verify "simplifycfg" llmodule);
  run_llvm_passes llmodule "mem2reg";
  if options.licm then (
    insert_keeps llmodule;
    run_llvm_passes llmodule licm_pass;
    delete_keeps llmodule;
    rematerialize_addresses llmodule;
    verify "licm" llmodule);
  delete_unused_markers llmodule;
  verify "deleting unused markers" llmodule;
  if options.tail_call_elimination then (
    narrow_tail_calls llmodule;
    run_llvm_passes llmodule "tailcallelim");
  if options.inline then (
    (* a thread's body must be one procedure, and [localize_globals] marks
       [main] norecurse: there recursion is still declined; otherwise only
       the recursive functions are left as calls *)
    let recursive = recursive_functions ~floats llmodule in
    if concurrent || List.exists (fun fn -> Llvm.value_name fn = "main") recursive then
      check_no_recursion ~floats llmodule;
    if concurrent then (
      bracket_atomic_functions llmodule;
      verify "bracketing the atomic functions" llmodule);
    let keep =
      if concurrent then recursive
      else
        recursive
        @ (if options.inline_keep_all_loops then loop_functions ~floats llmodule
           else if options.inline_keep_loops then functions_outside_loops ~loops:true ~floats llmodule
           else [])
        @ (if options.inline_keep_outside_loops then functions_outside_loops ~floats llmodule else [])
        @ List.filter
            (fun fn ->
              List.exists
                (fun prefix -> String.starts_with ~prefix (Llvm.value_name fn))
                options.inline_keep)
            (Scope.reachable ~floats llmodule)
    in
    let keep =
      match options.inline_budget with
      | Some budget when not concurrent ->
          keep @ over_budget ~floats ~budget ~keep llmodule
      | _ -> keep
    in
    mark_always_inline ~keep ~floats llmodule;
    verify "the alwaysinline rewrite" llmodule;
    run_llvm_passes llmodule "always-inline";
    drop_inlined_alias_scopes llmodule;
    if concurrent then (
      flatten_nested_atomic_regions ~floats llmodule;
      verify "flattening nested atomic regions" llmodule))
  else if options.inline_helpers then (
    mark_helpers_always_inline ~floats llmodule;
    verify "the helpers' alwaysinline rewrite" llmodule;
    run_llvm_passes llmodule "always-inline";
    drop_inlined_alias_scopes llmodule)

(* A thread-local global ([__thread], [_Thread_local]) of a program that
   creates no thread is an ordinary global: there is one thread, so one
   instance.  clang 19 reaches such a global through
   [llvm.threadlocal.address], whose result is the address of the calling
   thread's instance; here that is the global itself, so every call is
   replaced by its operand and the global loses the thread-local mark.
   Only for a program with one thread (the caller's condition). *)
let localize_thread_locals llmodule =
  let calls = ref [] in
  Llvm.iter_functions
    (fun fn ->
      Llvm.iter_blocks
        (Llvm.iter_instrs (fun instr ->
             match Llvm.instr_opcode instr with
             | Llvm.Opcode.Call
               when String.starts_with ~prefix:"llvm.threadlocal.address."
                      (Llvm.value_name (Ir.callee instr)) ->
                 calls := instr :: !calls
             | _ -> ()))
        fn)
    llmodule;
  List.iter
    (fun call ->
      Llvm.replace_all_uses_with call (Llvm.operand call 0);
      Llvm.delete_instruction call)
    !calls;
  Llvm.iter_globals
    (fun g -> if Llvm.is_thread_local g then Llvm.set_thread_local false g)
    llmodule

(* The integer value of an [x86_fp80] constant, when it is a nonnegative
   integer.  The bindings give a constant's value only as an OCaml float,
   which drops bits, so it is read from the printed form [0xK] followed by
   20 hex digits: sign and 15-bit exponent, then the 64-bit significand with
   its explicit integer bit. *)
let fp80_integer c =
  let s = Llvm.string_of_llvalue c in
  match String.index_opt s 'K' with
  | Some i
    when i >= 2
         && String.sub s (i - 2) 2 = "0x"
         && String.length s >= i + 21 -> (
      let hex = String.sub s (i + 1) 20 in
      match Z.of_string_base 16 hex with
      | exception Invalid_argument _ -> None
      | bits ->
          let sign_exp = Z.to_int (Z.shift_right bits 64) in
          let m = Z.extract bits 0 64 in
          let sign = sign_exp lsr 15 and e = sign_exp land 0x7fff in
          if sign <> 0 || e = 0x7fff then None
          else if Z.equal m Z.zero then Some Z.zero
          else
            let sh = e - 16383 - 63 in
            if sh >= 0 then Some (Z.shift_left m sh)
            else if Z.equal (Z.extract m 0 (-sh)) Z.zero then
              Some (Z.shift_right m (-sh))
            else None)
  | _ -> None

(* [sqrtl] of a constant compared with an integer converted to long double
   ([x86_fp80]): Juliet's overflow checks write
   [imaxabs((intmax_t)data) <= sqrtl(0x7fffffffffffffffLL)].  The
   translation reads no long double, so the comparison is replaced by the
   integer comparison it is equal to, and the call, then unused, removed.

   It is equal because: an integer of at most 64 bits converts to
   [x86_fp80] exactly (its significand has 64 bits); the constant [c] is a
   nonnegative integer below 2^64, so sqrt c lies below 2^32 and [sqrtl]
   returns the [x86_fp80] nearest to it, [R]; with [s] = isqrt c, either
   s^2 = c and [R] = s exactly, or the rounding is checked to keep [R]
   strictly between s and s + 1 (sqrt c farther than half an ulp from both),
   so that for an integer x, x <= R iff x <= s and x >= R iff x >= s + 1.
   No operand is a NaN, so the ordered and unordered predicates agree.  A
   call with any other use, a constant it cannot read, or a rounding it
   cannot place is left as it is (and refused later). *)
let fold_sqrtl_comparisons llmodule =
  let ctx = Llvm.module_context llmodule in
  let bound c =
    let s = Z.sqrt c in
    if Z.equal (Z.mul s s) c then Some (`Exact s)
    else
      (* sqrt c in [2^e, 2^(e+1)): the ulp of x86_fp80 there is 2^(e-63);
         with k = 64 - e, half an ulp scaled by 2^k is 1 *)
      let e = Z.numbits s - 1 in
      let k = 64 - e in
      let ck = Z.shift_left c (2 * k) in
      let lo = Z.add (Z.shift_left s k) Z.one
      and hi = Z.sub (Z.shift_left (Z.succ s) k) Z.one in
      if Z.lt (Z.mul lo lo) ck && Z.gt (Z.mul hi hi) ck then
        Some (`Between s)
      else None
  in
  let is_sqrtl v =
    Llvm.classify_value v = Llvm.ValueKind.Instruction Llvm.Opcode.Call
    && Llvm.value_name (Ir.callee v) = "sqrtl"
    && Llvm.num_arg_operands v = 1
  in
  let int_source v =
    match Llvm.classify_value v with
    | Llvm.ValueKind.Instruction ((Llvm.Opcode.SIToFP | Llvm.Opcode.UIToFP) as op)
      ->
        let x = Llvm.operand v 0 in
        let t = Llvm.type_of x in
        if
          Llvm.classify_type t = Llvm.TypeKind.Integer
          && Llvm.integer_bitwidth t <= 64
        then Some (x, op = Llvm.Opcode.SIToFP)
        else None
    | _ -> None
  in
  let calls = ref [] in
  Llvm.iter_functions
    (fun fn ->
      Llvm.iter_blocks
        (Llvm.iter_instrs (fun i -> if is_sqrtl i then calls := i :: !calls))
        fn)
    llmodule;
  List.iter
    (fun call ->
      let arg = Llvm.operand call 0 in
      let c =
        if Llvm.classify_type (Llvm.type_of arg) = Llvm.TypeKind.X86fp80 then
          fp80_integer arg
        else None
      in
      let b =
        match c with
        | Some c when Z.lt c (Z.shift_left Z.one 64) -> bound c
        | _ -> None
      in
      (* the comparisons may read the result back from a local slot it is
         stored in (Frama-C's temporaries): a slot whose only store is that
         of the result, read only by loads ([#dbg_declare] is a record, not
         a use) *)
      let slot =
        match users call with
        | [ st ]
          when Llvm.instr_opcode st = Llvm.Opcode.Store
               && Llvm.operand st 0 == call ->
            let a = Llvm.operand st 1 in
            if
              Llvm.classify_value a
              = Llvm.ValueKind.Instruction Llvm.Opcode.Alloca
              && List.for_all
                   (fun u ->
                     u == st || Llvm.instr_opcode u = Llvm.Opcode.Load)
                   (users a)
            then Some (st, a)
            else None
        | _ -> None
      in
      let loads =
        match slot with
        | Some (st, a) -> List.filter (fun u -> not (u == st)) (users a)
        | None -> []
      in
      let readers = match slot with Some _ -> loads | None -> [ call ] in
      let plan_of r u =
        match (Llvm.instr_opcode u, Llvm.fcmp_predicate u) with
        | Llvm.Opcode.FCmp, Some p ->
            let a = Llvm.operand u 0 and a1 = Llvm.operand u 1 in
            let other, swapped = if a1 == r then (a, false) else (a1, true) in
            Option.map (fun src -> (u, p, swapped, src)) (int_source other)
        | _ -> None
      in
      let plans =
        List.concat_map (fun r -> List.map (plan_of r) (users r)) readers
      in
      match b with
      | Some b when plans <> [] && List.for_all Option.is_some plans ->
          List.iter
            (fun pl ->
              let u, p, swapped, (x, signed) = Option.get pl in
              (* x OP R, OP read with x on the left *)
              let p =
                let open Llvm.Fcmp in
                if not swapped then p
                else
                  match p with
                  | Olt -> Ogt | Ogt -> Olt | Ole -> Oge | Oge -> Ole
                  | Ult -> Ugt | Ugt -> Ult | Ule -> Uge | Uge -> Ule
                  | q -> q
              in
              (* x OP R as x <= n or x >= n, or a constant *)
              let le n = `Le n and ge n = `Ge n in
              let form =
                let open Llvm.Fcmp in
                match (p, b) with
                | (Ole | Ule), `Exact s -> Some (le s)
                | (Olt | Ult), `Exact s -> Some (le (Z.pred s))
                | (Oge | Uge), `Exact s -> Some (ge s)
                | (Ogt | Ugt), `Exact s -> Some (ge (Z.succ s))
                | (Ole | Ule | Olt | Ult), `Between s -> Some (le s)
                | (Oge | Uge | Ogt | Ugt), `Between s -> Some (ge (Z.succ s))
                | _ -> None
              in
              match form with
              | None -> ()
              | Some form ->
                  let t = Llvm.type_of x in
                  let w = Llvm.integer_bitwidth t in
                  let lo, hi =
                    if signed then
                      (Z.neg (Z.shift_left Z.one (w - 1)),
                       Z.pred (Z.shift_left Z.one (w - 1)))
                    else (Z.zero, Z.pred (Z.shift_left Z.one w))
                  in
                  let builder = Llvm.builder_before ctx u in
                  let const n = Llvm.const_of_int64 t (Z.to_int64 (Z.signed_extract n 0 w)) signed in
                  let truth v = Llvm.const_int (Llvm.i1_type ctx) (if v then 1 else 0) in
                  let r =
                    match form with
                    | `Le n when Z.geq n hi -> truth true
                    | `Le n when Z.lt n lo -> truth false
                    | `Le n ->
                        Llvm.build_icmp
                          (if signed then Llvm.Icmp.Sle else Llvm.Icmp.Ule)
                          x (const n) "" builder
                    | `Ge n when Z.leq n lo -> truth true
                    | `Ge n when Z.gt n hi -> truth false
                    | `Ge n ->
                        Llvm.build_icmp
                          (if signed then Llvm.Icmp.Sge else Llvm.Icmp.Uge)
                          x (const n) "" builder
                  in
                  Llvm.replace_all_uses_with u r;
                  Llvm.delete_instruction u)
            plans;
          (match slot with
          | Some (st, a) when List.for_all (fun l -> users l = []) loads ->
              List.iter Llvm.delete_instruction loads;
              Llvm.delete_instruction st;
              (* the slot's debug record goes with it *)
              Llvm.delete_instruction a
          | _ -> ());
          if users call = [] then Llvm.delete_instruction call
      | _ -> ())
    !calls;
  (* conversions to long double left without a use *)
  Llvm.iter_functions
    (fun fn ->
      let dead = ref [] in
      Llvm.iter_blocks
        (Llvm.iter_instrs (fun i ->
             match Llvm.classify_value i with
             | Llvm.ValueKind.Instruction (Llvm.Opcode.SIToFP | Llvm.Opcode.UIToFP)
               when Llvm.classify_type (Llvm.type_of i) = Llvm.TypeKind.X86fp80
                    && users i = [] ->
                 dead := i :: !dead
             | _ -> ()))
        fn;
      List.iter Llvm.delete_instruction !dead)
    llmodule

(* [pthread_barrier_wait(b)] as two calls, each one step of the thread:
   [t = __coar_barrier_arrive(b)] registers the arrival and
   [__coar_barrier_await(b, t)] waits for the barrier to open, returning
   what [pthread_barrier_wait] returns.  POSIX lets other threads run
   between a thread's arrival and its release (a thread blocked at the
   barrier is waiting), which one step could not express: the arrival must
   be visible to the threads that arrive after it while this thread still
   waits.  A call to a defined [pthread_barrier_wait] (the program's own
   model) is left as it is. *)
let split_barrier_waits llmodule =
  let ctx = Llvm.module_context llmodule in
  let i32 = Llvm.i32_type ctx in
  match Llvm.lookup_function "pthread_barrier_wait" llmodule with
  | Some wait
    when Llvm.is_declaration wait && Array.length (Llvm.params wait) = 1 ->
      let ptr = Llvm.type_of (Llvm.param wait 0) in
      let declare name params =
        let ty = Llvm.function_type i32 params in
        match Llvm.lookup_function name llmodule with
        | Some fn -> (fn, ty)
        | None -> (Llvm.declare_function name ty llmodule, ty)
      in
      let arrive, arrive_ty = declare "__coar_barrier_arrive" [| ptr |]
      and await, await_ty = declare "__coar_barrier_await" [| ptr; i32 |] in
      let calls =
        List.filter
          (fun u ->
            Llvm.instr_opcode u = Llvm.Opcode.Call
            && Ir.callee u == wait
            && Llvm.num_arg_operands u = 1
            && Llvm.type_of u = i32)
          (users wait)
      in
      List.iter
        (fun call ->
          let builder = Llvm.builder_before ctx call in
          (match Llvm.metadata call (Llvm.mdkind_id ctx "dbg") with
          | Some location -> Llvm.set_current_debug_location builder location
          | None -> ());
          let b = Llvm.operand call 0 in
          let t =
            Llvm.build_call arrive_ty arrive [| b |] "barrier_ticket" builder
          in
          let r = Llvm.build_call await_ty await [| b; t |] "" builder in
          Llvm.replace_all_uses_with call r;
          Llvm.delete_instruction call)
        calls
  | _ -> ()

(* The condition variables, read through the mutex they are used with.
   [pthread_cond_wait(c, m)] and [pthread_cond_timedwait(c, m, t)] become
   [__coar_spurious_wakeup(); pthread_mutex_unlock(m); r = pthread_mutex_lock(m)]:
   POSIX lets a wait return without a signal (a spurious wakeup) and a timed
   wait return at any time, so releasing the mutex, letting the other threads
   run, and reacquiring it covers every execution, a signal waking a waiter
   being one of them; [pthread_cond_signal], [pthread_cond_broadcast],
   [pthread_cond_init] and [pthread_cond_destroy] then change nothing and
   return 0.  The reading has more executions than any implementation that
   wakes a waiter only on a signal, so the marker makes a violation found not
   kept.  Nothing is rewritten when the module defines one of these functions
   or the mutex functions (the program's own model). *)
let read_condition_variables llmodule =
  let ctx = Llvm.module_context llmodule in
  let i32 = Llvm.i32_type ctx in
  let defined name =
    match Llvm.lookup_function name llmodule with
    | Some fn -> not (Llvm.is_declaration fn)
    | None -> false
  in
  let calls_of name =
    match Llvm.lookup_function name llmodule with
    | Some fn ->
        List.filter
          (fun u ->
            Llvm.instr_opcode u = Llvm.Opcode.Call && Ir.callee u == fn)
          (users fn)
    | None -> []
  in
  let waits = calls_of "pthread_cond_wait" @ calls_of "pthread_cond_timedwait"
  and others =
    List.concat_map calls_of
      [
        "pthread_cond_signal";
        "pthread_cond_broadcast";
        "pthread_cond_init";
        "pthread_cond_destroy";
      ]
  in
  if
    (waits <> [] || others <> [])
    && not
         (List.exists defined
            [
              "pthread_cond_wait";
              "pthread_cond_timedwait";
              "pthread_cond_signal";
              "pthread_cond_broadcast";
              "pthread_cond_init";
              "pthread_cond_destroy";
              "pthread_mutex_lock";
              "pthread_mutex_unlock";
            ])
    && List.for_all (fun c -> Llvm.type_of c = i32) (waits @ others)
    && List.for_all (fun c -> Llvm.num_arg_operands c >= 2) waits
  then (
    List.iter
      (fun c ->
        Llvm.replace_all_uses_with c (Llvm.const_int i32 0);
        Llvm.delete_instruction c)
      others;
    match waits with
    | [] -> ()
    | first :: _ ->
        let ptr = Llvm.type_of (Llvm.operand first 1) in
        let declare name ty =
          match Llvm.lookup_function name llmodule with
          | Some fn -> fn
          | None -> Llvm.declare_function name ty llmodule
        in
        let marker_ty = Llvm.function_type (Llvm.void_type ctx) [||]
        and mutex_ty = Llvm.function_type i32 [| ptr |] in
        let marker = declare "__coar_spurious_wakeup" marker_ty
        and unlock = declare "pthread_mutex_unlock" mutex_ty
        and lock = declare "pthread_mutex_lock" mutex_ty in
        List.iter
          (fun call ->
            let builder = Llvm.builder_before ctx call in
            (match Llvm.metadata call (Llvm.mdkind_id ctx "dbg") with
            | Some location -> Llvm.set_current_debug_location builder location
            | None -> ());
            let m = Llvm.operand call 1 in
            ignore (Llvm.build_call marker_ty marker [||] "" builder);
            ignore (Llvm.build_call mutex_ty unlock [| m |] "" builder);
            let r = Llvm.build_call mutex_ty lock [| m |] "" builder in
            Llvm.replace_all_uses_with call r;
            Llvm.delete_instruction call)
          waits)

(* The rounding mode [fesetround] sets, read as taking effect: C leaves a
   change of mode without [#pragma STDC FENV_ACCESS ON] undefined, and
   LLVM's default environment assumes rounding to nearest, but programs
   that call [fesetround] expect the mode to apply.  A global
   [__coar_fe_round] holds the mode (an x86 [FE_*] value, FE_TONEAREST 0 at
   the start); [fesetround(x)] stores [x] and returns 0 when it is one of
   FE_TONEAREST, FE_DOWNWARD 0x400, FE_UPWARD 0x800, FE_TOWARDZERO 0xc00,
   and otherwise leaves the mode and returns nonzero; [fegetround()] reads
   it.  Each operation that rounds (the arithmetic, the conversions to a
   narrower float and from an integer, and [llvm.sqrt], [llvm.rint],
   [llvm.nearbyint], [llvm.fma], [llvm.fmuladd]) is preceded by
   [__coar_rounding(mode)], which hands the mode it reads to that
   operation.  Nothing changes in a program that calls neither function,
   or that defines one of them. *)
(* [lrint(x)], [llrint(x)] and their [f] variants (declared only) as
   [fptosi(llvm.rint(x))]: [rint] rounds to an integral value in the current
   mode, which the conversion then keeps exactly; a value out of the result's
   range, which C leaves unspecified, is poison and read as any value. *)
let lower_lrint llmodule =
  let ctx = Llvm.module_context llmodule in
  List.iter
    (fun name ->
      match Llvm.lookup_function name llmodule with
      | Some fn when Llvm.is_declaration fn -> (
          let fty = Ir.global_value_type fn in
          let ret = Llvm.return_type fty and params = Llvm.param_types fty in
          match params with
          | [| arg |]
            when Llvm.classify_type ret = Llvm.TypeKind.Integer
                 && (Llvm.classify_type arg = Llvm.TypeKind.Double
                    || Llvm.classify_type arg = Llvm.TypeKind.Float) ->
              let suffix =
                if Llvm.classify_type arg = Llvm.TypeKind.Double then "f64"
                else "f32"
              in
              let rint_ty = Llvm.function_type arg [| arg |] in
              let rint =
                match Llvm.lookup_function ("llvm.rint." ^ suffix) llmodule with
                | Some r -> r
                | None ->
                    Llvm.declare_function ("llvm.rint." ^ suffix) rint_ty
                      llmodule
              in
              List.iter
                (fun c ->
                  if
                    Llvm.instr_opcode c = Llvm.Opcode.Call
                    && Ir.callee c == fn
                  then (
                    let b = Llvm.builder_before ctx c in
                    (match Llvm.metadata c (Llvm.mdkind_id ctx "dbg") with
                    | Some location ->
                        Llvm.set_current_debug_location b location
                    | None -> ());
                    let r =
                      Llvm.build_call rint_ty rint [| Llvm.operand c 0 |] "" b
                    in
                    let v = Llvm.build_fptosi r ret "" b in
                    Llvm.replace_all_uses_with c v;
                    Llvm.delete_instruction c))
                (users fn)
          | _ -> ())
      | _ -> ())
    [ "lrint"; "lrintf"; "llrint"; "llrintf" ]

let read_rounding_mode llmodule =
  lower_lrint llmodule;
  let ctx = Llvm.module_context llmodule in
  let i32 = Llvm.i32_type ctx in
  let lookup name = Llvm.lookup_function name llmodule in
  let set = lookup "fesetround" and get = lookup "fegetround" in
  let declared_only = function
    | Some fn -> Llvm.is_declaration fn
    | None -> true
  in
  let calls = function
    | Some fn ->
        List.filter
          (fun u -> Llvm.instr_opcode u = Llvm.Opcode.Call && Ir.callee u == fn)
          (users fn)
    | None -> []
  in
  let sets = calls set and gets = calls get in
  if
    (sets <> [] || gets <> [])
    && declared_only set && declared_only get
    && List.for_all
         (fun c -> Llvm.type_of c = i32 && Llvm.num_arg_operands c = 1
                   && Llvm.type_of (Llvm.operand c 0) = i32)
         sets
    && List.for_all
         (fun c -> Llvm.type_of c = i32 && Llvm.num_arg_operands c = 0)
         gets
  then (
    let mode = Llvm.define_global "__coar_fe_round" (Llvm.const_int i32 0) llmodule in
    Llvm.set_linkage Llvm.Linkage.Internal mode;
    let marker_ty = Llvm.function_type (Llvm.void_type ctx) [| i32 |] in
    let marker =
      match lookup "__coar_rounding" with
      | Some fn -> fn
      | None -> Llvm.declare_function "__coar_rounding" marker_ty llmodule
    in
    let at_instr instr =
      let builder = Llvm.builder_before ctx instr in
      (match Llvm.metadata instr (Llvm.mdkind_id ctx "dbg") with
      | Some location -> Llvm.set_current_debug_location builder location
      | None -> ());
      builder
    in
    List.iter
      (fun c ->
        let b = at_instr c in
        let r = Llvm.build_load i32 mode "fe_round" b in
        Llvm.replace_all_uses_with c r;
        Llvm.delete_instruction c)
      gets;
    List.iter
      (fun c ->
        let b = at_instr c in
        let x = Llvm.operand c 0 in
        let ok =
          List.fold_left
            (fun acc v ->
              let e = Llvm.build_icmp Llvm.Icmp.Eq x (Llvm.const_int i32 v) "" b in
              match acc with None -> Some e | Some a -> Some (Llvm.build_or a e "" b))
            None [ 0; 0x400; 0x800; 0xc00 ]
          |> Option.get
        in
        let old = Llvm.build_load i32 mode "fe_round" b in
        ignore (Llvm.build_store (Llvm.build_select ok x old "" b) mode b);
        let r =
          Llvm.build_select ok (Llvm.const_int i32 0) (Llvm.const_int i32 1) "" b
        in
        Llvm.replace_all_uses_with c r;
        Llvm.delete_instruction c)
      sets;
    let rounds instr =
      match Llvm.instr_opcode instr with
      | FAdd | FSub | FMul | FDiv | FPTrunc | SIToFP | UIToFP -> true
      | Call -> (
          match Llvm.classify_value (Ir.callee instr) with
          | Function ->
              let callee = Ir.callee instr in
              let name = Llvm.value_name callee in
              List.exists
                (fun prefix -> String.starts_with ~prefix name)
                [ "llvm.sqrt."; "llvm.rint."; "llvm.nearbyint."; "llvm.fma.";
                  "llvm.fmuladd." ]
              (* the math library's functions that round, read as these
                 intrinsics or as a rounded subtraction (Scope.libm) *)
              || Llvm.is_declaration callee
                 && List.mem name
                      [ "sqrt"; "sqrtf"; "rint"; "rintf"; "nearbyint";
                        "nearbyintf"; "fdim"; "fdimf" ]
          | _ -> false)
      | _ -> false
    in
    Llvm.iter_functions
      (fun fn ->
        if not (Llvm.is_declaration fn) then
          Llvm.iter_blocks
            (fun blk ->
              List.iter
                (fun instr ->
                  if rounds instr then (
                    let b = at_instr instr in
                    let m = Llvm.build_load i32 mode "fe_round" b in
                    ignore (Llvm.build_call marker_ty marker [| m |] "" b)))
                (block_instrs blk))
            fn)
      llmodule)

(* [__VERIFIER_nondet_uint128] and [__VERIFIER_nondet_int128] as one 128-bit
   value.  clang 19 returns an [unsigned __int128] in two registers, as the
   x86-64 ABI does, so the call is [call { i64, i64 } @f()], and the -O0
   code stores the two halves into the slot of the 128-bit variable and then
   loads the slot whole:
     %r = call { i64, i64 } @__VERIFIER_nondet_uint128()
     %p0 = getelementptr inbounds { i64, i64 }, ptr %s, i32 0, i32 0
     %h0 = extractvalue { i64, i64 } %r, 0
     store i64 %h0, ptr %p0
     %p1 = getelementptr inbounds { i64, i64 }, ptr %s, i32 0, i32 1
     %h1 = extractvalue { i64, i64 } %r, 1
     store i64 %h1, ptr %p1
   The translation reads an integer variable as one value and refuses a store
   to part of one.  Where every call of the function has exactly this shape
   (in one block, each half extracted once and stored once, half [i] at field
   [i] of [{ i64, i64 }] at one slot, nothing else touching the slot in
   between), the halves and their stores become one store of
   [call i128 @f()] into the slot where the second half was stored.  The
   target is little-endian, so the store writes the same bytes, and any two
   halves make one 128-bit value, so the slot takes the same values.  A
   module with a call of any other shape is left as it is, and the
   function's type refuses it as before. *)
let read_nondet_int128 llmodule =
  let ctx = Llvm.module_context llmodule in
  let i64 = Llvm.i64_type ctx and i128 = Llvm.integer_type ctx 128 in
  let halves_ty = Llvm.struct_type ctx [| i64; i64 |] in
  let users v = Llvm.fold_left_uses (fun acc u -> Llvm.user u :: acc) [] v in
  (* the extraction of half [i] of [c], its store and the field address *)
  let half c u =
    match (Llvm.instr_opcode u, users u) with
    | Llvm.Opcode.ExtractValue, [ st ]
      when Llvm.operand u 0 == c
           && Array.length (Llvm.indices u) = 1
           && Llvm.instr_opcode st = Llvm.Opcode.Store
           && Llvm.operand st 0 == u -> (
        let i = (Llvm.indices u).(0) and p = Llvm.operand st 1 in
        match Llvm.classify_value p with
        | Llvm.ValueKind.Instruction Llvm.Opcode.GetElementPtr
          when Llvm.num_operands p = 3
               && Ir.gep_source_element_type p == halves_ty
               && Llvm.int64_of_const (Llvm.operand p 1) = Some 0L
               && Llvm.int64_of_const (Llvm.operand p 2)
                  = Some (Int64.of_int i) ->
            Some (i, u, st, p)
        | _ -> None)
    | _ -> None
  in
  (* the slot, the second store, and the instructions to delete, when [c]
     has the shape *)
  let shape c =
    match List.map (half c) (users c) with
    | [ Some a; Some b ] -> (
        let (i0, e0, s0, p0), (i1, e1, s1, p1) =
          if (fun (i, _, _, _) -> i) a = 0 then (a, b) else (b, a)
        in
        let slot = Llvm.operand p0 0 in
        let ours = [ c; e0; e1; s0; s1; p0; p1 ] in
        let blk = Llvm.instr_parent c in
        if
          not
            (i0 = 0 && i1 = 1
            && Llvm.operand p1 0 == slot
            && List.for_all (fun x -> Llvm.instr_parent x == blk) ours)
        then None
        else
          (* from [c] on, both stores come before any other use of the slot *)
          let rec walk pos seen =
            match pos with
            | Llvm.At_end _ -> None
            | Llvm.Before x ->
                let seen = if x == s0 || x == s1 then seen + 1 else seen in
                if seen = 2 then Some x
                else if
                  (not (List.memq x ours))
                  && Array.exists (fun k -> k == slot)
                       (Array.init (Llvm.num_operands x) (Llvm.operand x))
                then None
                else walk (Llvm.instr_succ x) seen
          in
          match walk (Llvm.Before c) 0 with
          | Some last -> Some (slot, last, ours)
          | None -> None)
    | _ -> None
  in
  List.iter
    (fun name ->
      match Llvm.lookup_function name llmodule with
      | Some f when Llvm.is_declaration f ->
          let calls = users f in
          let shaped =
            List.filter_map
              (fun c ->
                if
                  Llvm.classify_value c = Llvm.ValueKind.Instruction Llvm.Opcode.Call
                  && Ir.callee c == f
                  && Llvm.num_arg_operands c = 0
                then Option.map (fun s -> (c, s)) (shape c)
                else None)
              calls
          in
          if calls <> [] && List.length shaped = List.length calls then (
            Llvm.set_value_name (name ^ ".halves") f;
            let fty = Llvm.function_type i128 [||] in
            let whole = Llvm.declare_function name fty llmodule in
            List.iter
              (fun (_, (slot, last, ours)) ->
                let b = Llvm.builder_before ctx last in
                let v = Llvm.build_call fty whole [||] "" b in
                ignore (Llvm.build_store v slot b);
                (* users before what they use *)
                List.iter Llvm.delete_instruction
                  (match ours with
                  | [ c; e0; e1; s0; s1; p0; p1 ] -> [ s0; s1; e0; e1; p0; p1; c ]
                  | _ -> assert false))
              shaped;
            Llvm.delete_function f)
      | _ -> ())
    [ Scope.nondet_prefix ^ "uint128"; Scope.nondet_prefix ^ "int128" ]

(* [sqrt] and [sqrtf] of a constant whose result is only converted to an
   integer, as Juliet's overflow checks write [(long)sqrt((double)INT_MAX)]:
   each conversion becomes the integer constant it yields, so that no
   floating-point value is left for the reading to hold or refuse.  IEEE 754
   requires [sqrt] to be correctly rounded, and OCaml's [Float.sqrt] is the
   binary64 one; [sqrtf] is that of binary64 rounded to binary32, which is
   correctly rounded as well (53 >= 2 * 24 + 2).  Rounding is to nearest,
   so a module that sets the rounding mode ([fesetround], before
   [read_rounding_mode] replaces it) is left as it is, and so is a
   conversion whose truncated value is out of the integer type's range (the
   conversion is undefined there).  The result may be read back from a
   local slot it is stored in, as in [fold_sqrtl_comparisons].  A call with
   any other use is left as it is (and refused later). *)
let fold_constant_sqrt_conversions llmodule =
  if Llvm.lookup_function "fesetround" llmodule = None then begin
    let calls = ref [] in
    Llvm.iter_functions
      (fun fn ->
        Llvm.iter_blocks
          (Llvm.iter_instrs (fun i ->
               if
                 Llvm.classify_value i
                 = Llvm.ValueKind.Instruction Llvm.Opcode.Call
                 && List.mem (Llvm.value_name (Ir.callee i)) [ "sqrt"; "sqrtf" ]
                 && Llvm.num_arg_operands i = 1
               then calls := i :: !calls))
          fn)
      llmodule;
    List.iter
      (fun call ->
        let arg = Llvm.operand call 0 in
        let single =
          Llvm.classify_type (Llvm.type_of arg) = Llvm.TypeKind.Float
        in
        let value =
          match Llvm.classify_value arg with
          | Llvm.ValueKind.ConstantFP -> (
              match Llvm.float_of_const arg with
              | Some x when Float.is_finite x && x >= 0. ->
                  let r = Float.sqrt x in
                  Some (if single then Int32.float_of_bits (Int32.bits_of_float r) else r)
              | _ -> None)
          | _ -> None
        in
        let slot =
          match users call with
          | [ st ]
            when Llvm.instr_opcode st = Llvm.Opcode.Store
                 && Llvm.operand st 0 == call ->
              let a = Llvm.operand st 1 in
              if
                Llvm.classify_value a
                = Llvm.ValueKind.Instruction Llvm.Opcode.Alloca
                && List.for_all
                     (fun u -> u == st || Llvm.instr_opcode u = Llvm.Opcode.Load)
                     (users a)
              then Some (st, a)
              else None
          | _ -> None
        in
        let readers =
          match slot with
          | Some (st, a) -> List.filter (fun u -> not (u == st)) (users a)
          | None -> [ call ]
        in
        (* each conversion with the integer constant it yields *)
        let plan r u =
          match (Llvm.instr_opcode u, value) with
          | ((Llvm.Opcode.FPToSI | Llvm.Opcode.FPToUI) as op), Some x
            when Llvm.operand u 0 == r ->
              let t = Llvm.type_of u in
              let n = Llvm.integer_bitwidth t in
              let z = Z.of_float (Float.trunc x) in
              let lo, hi =
                if op = Llvm.Opcode.FPToSI then
                  (Z.neg (Z.shift_left Z.one (n - 1)), Z.pred (Z.shift_left Z.one (n - 1)))
                else (Z.zero, Z.pred (Z.shift_left Z.one n))
              in
              if Z.leq lo z && Z.leq z hi && n <= 64 then
                Some (u, Llvm.const_of_int64 t (Z.to_int64 (Z.signed_extract z 0 64)) false)
              else None
          | _ -> None
        in
        let plans =
          List.concat_map (fun r -> List.map (plan r) (users r)) readers
        in
        if plans <> [] && List.for_all Option.is_some plans then begin
          List.iter
            (fun p ->
              let u, k = Option.get p in
              Llvm.replace_all_uses_with u k;
              Llvm.delete_instruction u)
            plans;
          (match slot with
          | Some (st, a) ->
              List.iter Llvm.delete_instruction (List.filter (fun u -> not (u == st)) (users a));
              Llvm.delete_instruction st;
              if users a = [] then Llvm.delete_instruction a
          | None -> ());
          if users call = [] then Llvm.delete_instruction call
        end)
      !calls
  end

(* A call of [llvm.memcpy], [llvm.memmove] or [llvm.memset] whose length is
   the constant 0 is removed: LangRef 19 makes each "no-op modulo the
   behavior of attributes attached to the arguments".  Ptr2ArrFC writes one
   for the assignment of an empty struct (GNU C's [struct lock_class_key {}]
   in the Linux kernel), whose region holds elements of size 0 that the
   reading cannot place.  The attributes clang attaches here are alignments,
   which an access of no bytes cannot violate. *)
let delete_empty_copies llmodule =
  let dead = ref [] in
  Llvm.iter_functions
    (fun fn ->
      Llvm.iter_blocks
        (Llvm.iter_instrs (fun i ->
             if
               Llvm.classify_value i = Llvm.ValueKind.Instruction Llvm.Opcode.Call
             then
               let name = Llvm.value_name (Ir.callee i) in
               if
                 List.exists
                   (fun prefix -> String.starts_with ~prefix name)
                   [ "llvm.memcpy."; "llvm.memmove."; "llvm.memset." ]
                 && Llvm.num_arg_operands i >= 3
                 && Llvm.int64_of_const (Llvm.operand i 2) = Some 0L
               then dead := i :: !dead))
        fn)
    llmodule;
  List.iter Llvm.delete_instruction !dead

(* The Linux kernel's character classes: [_ctype], which [isdigit],
   [toupper] and the other macros of [include/linux/ctype.h] index, is
   defined in [lib/ctype.c] and so only declared in a driver
   ([extern unsigned char const _ctype[]], an [external constant [0 x i8]]
   with no elements the reading could place).  The declaration is replaced
   by a constant of the 256 entries of [lib/ctype.c], with the bits of
   [ctype.h] (_U 0x01, _L 0x02, _D 0x04, _C 0x08, _P 0x10, _S 0x20, _X 0x40,
   _SP 0x80); the table and the bits are the same in Linux 3.4, 3.8, 3.14,
   4.2 and 6.6.  Only a declaration of that name and type is replaced; the
   name is the kernel's own (C reserves names beginning with an underscore
   and a capital letter or another underscore, not this one, so a program
   could declare its own [_ctype], which is then read as the kernel's). *)
let kernel_ctype =
  [|
    0x08; 0x08; 0x08; 0x08; 0x08; 0x08; 0x08; 0x08; 0x08; 0x28; 0x28; 0x28; 0x28; 0x28; 0x08; 0x08;
    0x08; 0x08; 0x08; 0x08; 0x08; 0x08; 0x08; 0x08; 0x08; 0x08; 0x08; 0x08; 0x08; 0x08; 0x08; 0x08;
    0xa0; 0x10; 0x10; 0x10; 0x10; 0x10; 0x10; 0x10; 0x10; 0x10; 0x10; 0x10; 0x10; 0x10; 0x10; 0x10;
    0x04; 0x04; 0x04; 0x04; 0x04; 0x04; 0x04; 0x04; 0x04; 0x04; 0x10; 0x10; 0x10; 0x10; 0x10; 0x10;
    0x10; 0x41; 0x41; 0x41; 0x41; 0x41; 0x41; 0x01; 0x01; 0x01; 0x01; 0x01; 0x01; 0x01; 0x01; 0x01;
    0x01; 0x01; 0x01; 0x01; 0x01; 0x01; 0x01; 0x01; 0x01; 0x01; 0x01; 0x10; 0x10; 0x10; 0x10; 0x10;
    0x10; 0x42; 0x42; 0x42; 0x42; 0x42; 0x42; 0x02; 0x02; 0x02; 0x02; 0x02; 0x02; 0x02; 0x02; 0x02;
    0x02; 0x02; 0x02; 0x02; 0x02; 0x02; 0x02; 0x02; 0x02; 0x02; 0x02; 0x10; 0x10; 0x10; 0x10; 0x08;
    0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00;
    0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00;
    0xa0; 0x10; 0x10; 0x10; 0x10; 0x10; 0x10; 0x10; 0x10; 0x10; 0x10; 0x10; 0x10; 0x10; 0x10; 0x10;
    0x10; 0x10; 0x10; 0x10; 0x10; 0x10; 0x10; 0x10; 0x10; 0x10; 0x10; 0x10; 0x10; 0x10; 0x10; 0x10;
    0x01; 0x01; 0x01; 0x01; 0x01; 0x01; 0x01; 0x01; 0x01; 0x01; 0x01; 0x01; 0x01; 0x01; 0x01; 0x01;
    0x01; 0x01; 0x01; 0x01; 0x01; 0x01; 0x01; 0x10; 0x01; 0x01; 0x01; 0x01; 0x01; 0x01; 0x01; 0x02;
    0x02; 0x02; 0x02; 0x02; 0x02; 0x02; 0x02; 0x02; 0x02; 0x02; 0x02; 0x02; 0x02; 0x02; 0x02; 0x02;
    0x02; 0x02; 0x02; 0x02; 0x02; 0x02; 0x02; 0x10; 0x02; 0x02; 0x02; 0x02; 0x02; 0x02; 0x02; 0x02;
  |]

let define_kernel_ctype llmodule =
  match Llvm.lookup_global "_ctype" llmodule with
  | Some g
    when Llvm.is_declaration g
         && Llvm.is_global_constant g
         && (let ty = Ir.global_value_type g in
             Llvm.classify_type ty = Llvm.TypeKind.Array
             && Llvm.array_length ty = 0
             && Llvm.classify_type (Llvm.element_type ty) = Llvm.TypeKind.Integer
             && Llvm.integer_bitwidth (Llvm.element_type ty) = 8) ->
      let ctx = Llvm.module_context llmodule in
      let i8 = Llvm.i8_type ctx in
      let init =
        Llvm.const_array i8 (Array.map (fun v -> Llvm.const_int i8 v) kernel_ctype)
      in
      Llvm.set_value_name "_ctype.declared" g;
      let d = Llvm.define_global "_ctype" init llmodule in
      Llvm.set_global_constant true d;
      Llvm.set_linkage Llvm.Linkage.Internal d;
      Llvm.replace_all_uses_with g d;
      Llvm.delete_global g
  | _ -> ()
