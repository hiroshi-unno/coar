(* The direct translation of a program to a muCLP problem: the functions
   reachable from [main] with integer
   parameters, structs passed by pointer (byval, sret) and integer or struct
   results, calls and recursion without inlining, integer SSA values and
   struct values as tuples, global and local objects in memory split into
   leaf components, BV and Int mode under both integer readings, for
   unreach-call and termination.

   Each kept program point (a function's entry, the cut points, the heads of
   blocks reached by two or more edges) gets a predicate over the SSA
   values live there and the globals, and in a called function also a return
   summary.  A block reached by one edge is not kept: its
   body is built where that edge is taken.  A body is built forward, in
   continuation-passing style, so that an assumption ([nondet]'s range, a
   guard against UB, [__VERIFIER_assume]) encloses exactly what follows it
   and a condition split ([select] and the signedness conversions)
   copies exactly the rest of the segment.  Values are terms substituted
   into what follows; nothing is written with [let].

   A program that creates threads (the concurrent mode) is translated as the
   product of the threads' control under sequential consistency, for
   unreach-call: one predicate per reachable tuple of the threads' control
   positions and the owner of the atomic region, whose body runs each
   enabled thread to its next step (a shared-memory access, a
   synchronisation call, a loop head or join block, its return) and
   continues with the tuple reached.  Calls inside a thread are inlined by
   the passes, since a return summary would hide the states where the other
   threads must run.  The sequential rules build each such segment; the
   driver is [product_problem] at the end of this file.

   Under the havoc float reading a [float] or [double] value is a term of
   the integer sort of its width that is only copied (through SSA values,
   memory, calls and struct values); every floating-point operation's
   result, every [fcmp] and every conversion to an integer is an arbitrary
   value.  A problem in which such an arbitrary value, or a floating-point
   term read as an integer, can reach an integer or a Boolean records why
   ([inexact]): it over-approximates the program, so only its YES is sound.

   Under the exact float reading a [float] or [double] value is a term of
   the floating-point sort of its format (IEEE 754 binary32 or binary64, as
   SMT-LIB's FloatingPoint theory has it), and every operation, comparison
   and conversion is the theory's, rounding to nearest even.  Bits appear
   only where the program reinterprets them: a [bitcast], an integer access
   to a floating-point leaf or the converse, a [memset] of one.  From a
   float they are [forall b. of_bits b = x => ...], which names every
   pattern of a NaN (the theory has one NaN, with no sign or payload), so
   such a read makes the problem inexact as above; into a float they are
   [of_bits b], a function.

   Constructs outside this are refused with their reason, as UNKNOWN. *)

open Ast
open Ast.LogicOld

type mode = Bv | Int
type property = Unreach_call | Termination

let unknown = Scope.unknown
let stop_unknown fmt = Printf.ksprintf (fun r -> Outcome.stop (Unknown r)) fmt

module IntSet = Set.Make (Int)
module IntMap = Map.Make (Int)
module SMap = Map.Make (String)
module SSet = Set.Make (String)

(* -- Values and sorts --------------------------------------------------- *)

(* A component of an object in memory: one variable of the
   problem per leaf field, of the leaf's sort, or an array of it when the
   object is allocated more than once or the leaf lies inside an array.  A
   global's component is kept in the environment's globals under its name; a
   local's under its id, beside the SSA values. *)
type cvar = {
  cname : string;
  comp : Memory.comp;
  carray : bool;
  leaf : Sort.t;
  csort : Sort.t;
  key : int option;  (** a local component's id *)
}

type obj = {
  ovalue : Llvm.llvalue;
  elem : Llvm.lltype;
  count : int option;
      (** how many values of [elem] it holds; [None]: variable *)
  comps : cvar list;
  vlen : cvar option;
      (** a variable-length array's length, set at its [alloca] *)
  memoryk : bool;
      (** Ptr2Arr's [memoryK] or one of the tables indexed like a region
          ([is_region_table]): no bounds condition *)
}

type st = {
  mode : mode;
  property : property;
  config : Config.t;
  floats : Ir.floats;  (** the float reading of [config] *)
  index : (Llvm.llvalue, int) Hashtbl.t;  (** SSA value -> its number *)
  values : (int, Llvm.llvalue) Hashtbl.t;  (** its number -> SSA value *)
  mutable fresh : int;
  mutable named : int;
      (** the [Named] choices made so far: their variables [c1], [c2], ...
          are numbered apart from [fresh]'s *)
  mutable globals : (string * Sort.t) list;
      (** the components of the global objects the code accesses *)
  layout : Llvm_target.DataLayout.t;
  objects : (Llvm.llvalue, obj) Hashtbl.t;
  comp_ids : (int, cvar) Hashtbl.t;  (** a local component's id -> it *)
  aggs : (int, Term.t list) Hashtbl.t;
      (** the leaves of a struct value (an [*.with.overflow] result, a struct
          loaded, returned or received), read in the same block *)
  mutable loops : MuCLP.Pred.t list;  (** the predicates of the loop form *)
  mutable error_events : MuCLP.Pred.t list;
      (** one per label of a labelled error event reached, [error_event_pred] *)
  mutable loop_kind : Predicate.fixpoint;
      (** for a loop made while building a body *)
  mutable conc : conc option;  (** the thread whose segment is being built *)
  mutable inexact : string option;
      (** the first construct translated whose value the havoc float reading
          over-approximates where an integer or a Boolean can depend on it;
          [None]: the problem is exact *)
  mutable pending_rounding : Term.t option;
      (** the mode set by [__coar_rounding] for the immediately following
          operation; owned by this translation *)
  consts : (string, Term.t) Hashtbl.t;
      (** the components of a global the module declares [constant] and
          [constant_terms_max] admits, by name: its value, from the initialiser,
          which a load reads in place of a state variable (writing a constant is
          UB, so it never changes) *)
  mutable splits : int;
      (** the [Split] choices made so far in the body being built, in every
          copy of its rest ([choose]) *)
  mutable aux : aux option;
      (** while the body of a progress-rule predicate is built ([aux_kind]):
          which one; [None] for every other body *)
  mutable ub_site : string;
      (** the instruction being translated, as [Config.ub_events] labels a
          guard of it: its operation (an opcode, or a called intrinsic's
          name) and its source line and column *)
}

(* The progress rule's two predicate families (Config.progress_rule), one
   per program point inside a marked loop, over the point's state: from it,
   the unique silent run, inside the outermost marked loop with head [head],
   - [Non_divergent]: reaches an observable event or leaves the loop
     (a least fixpoint; asked beside reach-error safety under [Literal_c]);
   - [Divergent]: never does (a greatest fixpoint; a disjunct of
     termination under [Stop_path]: such a run is UB, and a run that stops at
     UB counts as ended). *)
and aux_kind = Non_divergent | Divergent
and aux = { kind : aux_kind; head : int }

(* A thread's control position in the product: not yet created, the head
   of a block (after its phis), just before the instruction [j] of block [b]
   (a step), finished. *)
and point = Not_started | Head of int | At of int * int | Done

(* The segment of one thread being built, in the concurrent mode. *)
and conc = {
  thread : int;
  start : Llvm.llvalue;
      (** the step at the head of the segment: no yield there *)
  children : (Llvm.llvalue * int) list;
      (** this thread's create sites and their threads *)
  yield : env -> point -> Formula.t;
      (** leave the segment at the thread's next position: the predicate of the
          state reached *)
  error : Formula.t;
      (** what reaching [reach_error] gives: [false] when the error is the
          property, [true] otherwise, since it ends the process *)
  mover : env -> Llvm.llvalue -> bool;
      (** a step that commutes with every step the other threads may take before
          it, at the control the environment holds: it joins the segment instead
          of ending it (reduction; [movers]) *)
  mutable steps : Llvm.llvalue list;
      (** the steps the segment has taken so far (its head and the movers
          joined), on any of its paths *)
  mutable may_stop : bool;
      (** some path of the segment may stop without reaching a position
          (undefined behaviour read as [Stop_path], [unreachable], a trap): the
          segment is not known to complete from every state *)
}

(* The part of the tuple an environment carries while a segment is built:
   every thread's position, the owner of the atomic region ([-1]: nobody),
   and the entry values of the threads created in the segment. *)
and tuple = {
  pcs : point array;
  owner : int;
  entries : Term.t IntMap.t IntMap.t;
}

(* The control as terms of sort [Int]: every thread's position number and
   the owner of the atomic region ([-1]: nobody), and the entry values of the
   threads created in the segment. *)
and sym = {
  spcs : Term.t array;
  sowner : Term.t;
  sentries : Term.t IntMap.t IntMap.t;
}

(* The control split between the two readings: each thread's position is a
   known value ([Static], as in the tuple) or a term ([Dynamic], as under the
   symbolic control), and so is the owner of the atomic region.  [pstat],
   when not empty, says for each thread held as a term whether it is not
   yet created (0), finished (1) or running (2), a fact the predicate's name
   carries ([-1] for a thread whose position is a value). *)
and part = {
  ppcs : ppos array;
  powner : powner;
  pentries : Term.t IntMap.t IntMap.t;
  pstat : int array;
}

and ppos = Static of point | Dynamic of Term.t
and powner = Owner of int | Owner_term of Term.t

(* The threads' control as an environment carries it.  [Explicit]: every
   thread's position and the owner of the atomic region are values known
   while the segment is built, so a segment ends in the predicate of one
   tuple.  [Symbolic]: they are terms, so a segment ends in one predicate
   applied to the position reached.  [Partial]: each is one or the other,
   fixed per thread for the whole problem, so a segment ends in the
   predicate of the known part applied to the terms of the rest.  Apart
   from the drivers, the rules read and change the control only through the
   functions below. *)
and ctl = Explicit of tuple | Symbolic of sym | Partial of part
and env = { vals : Term.t IntMap.t; globs : Term.t SMap.t; ctl : ctl }

let no_ctl = Explicit { pcs = [||]; owner = -1; entries = IntMap.empty }

(* The position numbers every thread has under [Symbolic]: not yet created,
   finished, and the head of its start function's entry block.  The driver
   numbers the other positions from [code_entry + 1]. *)
let code_not_started = 0
let code_done = 1
let code_entry = 2
let int_code c = T_int.mk_int (Z.of_int c)

(* Whether a term of the control is the constant [k]. *)
let owner_term_is t k =
  match t with
  | Term.FunApp (T_int.Int n, [], _) -> Z.equal n (Z.of_int k)
  | _ -> false

(* Whether thread [k] is known to hold the atomic region, so that no other
   thread runs before its next step and the step needs no position of its
   own.  Under [Symbolic] the owner is a term: it is known exactly when it
   is the constant [k], which [set_owner] writes once [k] has entered the
   region earlier in the same segment; at a segment's head it is the owner
   variable, and the answer is [false] (a position there is exact all the
   same, since the owner's guard keeps the other threads from running).
   Answering [true] only drops a yield, and a yield inside the region adds
   nothing: the guard of every other thread's segments is that the owner is
   [-1] or that thread, so from the state the yield would reach only [k]
   can move, and it moves on with the same values -- the conjunct of [k] at
   that position is the rest of this segment. *)
let holds_region env k =
  match env.ctl with
  | Explicit t -> t.owner = k
  | Symbolic s -> owner_term_is s.sowner k
  | Partial q -> (
      match q.powner with Owner o -> o = k | Owner_term t -> owner_term_is t k)

(* The owner of the atomic region set to thread [k] ([-1]: released). *)
let set_owner env k =
  match env.ctl with
  | Explicit t -> { env with ctl = Explicit { t with owner = k } }
  | Symbolic s -> { env with ctl = Symbolic { s with sowner = int_code k } }
  | Partial q ->
      let powner =
        match q.powner with
        | Owner _ -> Owner k
        | Owner_term _ -> Owner_term (int_code k)
      in
      { env with ctl = Partial { q with powner } }

(* Thread [j] created: at the head of its start function's entry block, with
   [entry] the values of its parameters. *)
let start_thread env j entry =
  match env.ctl with
  | Explicit t ->
      let pcs = Array.copy t.pcs in
      pcs.(j) <- Head 0;
      {
        env with
        ctl = Explicit { t with pcs; entries = IntMap.add j entry t.entries };
      }
  | Symbolic s ->
      let spcs = Array.copy s.spcs in
      spcs.(j) <- int_code code_entry;
      {
        env with
        ctl = Symbolic { s with spcs; sentries = IntMap.add j entry s.sentries };
      }
  | Partial q ->
      let ppcs = Array.copy q.ppcs in
      ppcs.(j) <-
        (match ppcs.(j) with
        | Static _ -> Static (Head 0)
        | Dynamic _ -> Dynamic (int_code code_entry));
      let pstat = Array.copy q.pstat in
      if Array.length pstat > 0 && pstat.(j) >= 0 then pstat.(j) <- 2;
      {
        env with
        ctl =
          Partial
            { q with ppcs; pstat; pentries = IntMap.add j entry q.pentries };
      }

(* The conditions under which a join returns, one per thread it can return
   from: [is_j j] (the handle names thread [j]) for each thread already
   finished, a condition on the position's term under [Symbolic] (and for a
   thread whose position is a term under [Partial]).  A join on a thread not
   finished does not proceed. *)
let join_cases env is_j =
  let finished_code t = Formula.mk_atom (T_bool.mk_eq t (int_code code_done)) in
  match env.ctl with
  | Explicit t ->
      List.filter_map
        (fun j -> if t.pcs.(j) = Done then Some (is_j j) else None)
        (List.init (Array.length t.pcs) Fun.id)
  | Symbolic s ->
      List.init (Array.length s.spcs) (fun j ->
          Formula.mk_and (is_j j) (finished_code s.spcs.(j)))
  | Partial q ->
      List.filter_map
        (fun j ->
          match q.ppcs.(j) with
          | Static Done -> Some (is_j j)
          | Static _ -> None
          | Dynamic t -> (
              match if Array.length q.pstat > 0 then q.pstat.(j) else -1 with
              | 1 -> Some (is_j j)
              | 0 | 2 -> None
              | _ -> Some (Formula.mk_and (is_j j) (finished_code t))))
        (List.init (Array.length q.ppcs) Fun.id)

(* The tuple of the product, which knows every position. *)
let explicit env =
  match env.ctl with
  | Explicit t -> t
  | Symbolic _ | Partial _ ->
      Outcome.stop
        (Internal_error "the product's tuple asked of a symbolic control")

(* Records that the problem over-approximates the program at [at]. *)
let inexact st at what =
  if st.inexact = None then
    st.inexact <- Some (Printf.sprintf "%s: %s" (Scope.location at) what)

let width st v = Ir.bit_width ~floats:st.floats (Llvm.type_of v)
let is_int_type ty = Llvm.classify_type ty = Llvm.TypeKind.Integer

let sort_of_width st n =
  if n = 1 then T_bool.SBool
  else match st.mode with Int -> T_int.SInt | Bv -> T_bv.SBV (Some n)

(* Whether floats are read exactly (Config.Exact). *)
let exact_floats st = st.floats.Ir.exact

(* The IEEE 754 format of a held float of [n] bits. *)
let fmt_of_width = function
  | 32 -> IeeeFloat.binary32
  | 64 -> IeeeFloat.binary64
  (* [x86_fp80]: SMT-LIB's FloatingPoint 15 64 has its values; its 80 bits
     in memory are not that format's 79-bit pattern (see [fp_const]) *)
  | 80 -> IeeeFloat.x87_extended
  | n -> invalid_arg (Printf.sprintf "Translate.fmt_of_width %d" n)

let fmt_of_type st ty = fmt_of_width (Ir.bit_width ~floats:st.floats ty)

(* The sort of a leaf or a value of [n] bits that holds a float when
   [float]: the floating-point sort of its format under the exact reading,
   the integer sort of its width otherwise. *)
let sort_of_leaf st ~float n =
  if float && exact_floats st then T_fp.SFP (fmt_of_width n)
  else sort_of_width st n

let sort_of_type st ty =
  sort_of_leaf st
    ~float:(Ir.is_held_float ~floats:st.floats ty)
    (Ir.bit_width ~floats:st.floats ty)

let sort_of_value st v = sort_of_type st (Llvm.type_of v)

(* An SSA value the translation tracks: an integer-typed (or held
   floating-point) instruction result or argument. *)
let is_tracked st v =
  Ir.is_scalar ~floats:st.floats (Llvm.type_of v)
  &&
  match Llvm.classify_value v with
  | Instruction _ | Argument -> true
  | _ -> false

let number st v =
  match Hashtbl.find_opt st.index v with
  | Some i -> i
  | None ->
      let i = Hashtbl.length st.index in
      Hashtbl.add st.index v i;
      Hashtbl.add st.values i v;
      i

let var_name i = Printf.sprintf "x%d" i

(* The ids of local components lie above every SSA value's number. *)
let comp_base = 1 lsl 40

let global_name name =
  "g_"
  ^ String.map
      (fun c ->
        match c with
        | 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' -> c
        | _ -> '_')
      name

(* The variable name and sort of an id: an SSA value's or a component's. *)
let id_var st x =
  match Hashtbl.find_opt st.comp_ids x with
  | Some cv -> (Ident.Tvar cv.cname, cv.csort)
  | None ->
      (Ident.Tvar (var_name x), sort_of_value st (Hashtbl.find st.values x))

let fresh_var st sort =
  st.fresh <- st.fresh + 1;
  (Ident.Tvar (Printf.sprintf "n%d" st.fresh), sort)

(* -- Integer constants and helpers -------------------------------------- *)

let pow2 n = Z.shift_left Z.one n

(* The signed value of an integer constant.  The bindings read one of at
   most 64 bits; a wider one ([__int128]) is read from its printed form
   [iN <decimal>], which LLVM writes signed. *)
let constant_z at c =
  match Llvm.int64_of_const c with
  | Some x -> Z.of_int64 x
  | None -> (
      let text = Llvm.string_of_llvalue c in
      match String.split_on_char ' ' (String.trim text) with
      | [ ty; n ]
        when String.length ty > 1
             && ty.[0] = 'i'
             && int_of_string_opt (String.sub ty 1 (String.length ty - 1))
                <> None -> (
          try Z.of_string n
          with Invalid_argument _ ->
            unknown at "an integer constant it cannot read (%s)" text)
      | _ -> unknown at "an integer constant it cannot read (%s)" text)

let int_num z = T_int.mk_int z

(* A bit-vector numeral of width [n] for the pattern of [z] (taken modulo 2^n). *)
let bv_num n z = T_bv.mk_bvnum ~size:(Some n) (Z.erem z (pow2 n))
let fmla_true = Formula.mk_true ()
let fmla_false = Formula.mk_false ()
let atom a = Formula.mk_atom a
let bool_of_fmla f = T_bool.of_formula f

(* A predicate a labelled error event [label] is reached through, one per
   occurrence: nullary, of either fixpoint ([MuOrNu]: it is no cut point),
   with the body [false], so applying it is the error exactly as [false] in
   place of the application would be, and a violation path ends in a step
   of it, whose name says which error was reached
   ([LLVMWitness.Certificate.error_event_of_pred]).  One per occurrence
   because MuVal's optimizer inlines a predicate applied once and keeps one
   applied several times as an unknown to solve, which made a problem that
   [false] decides in seconds go unanswered for minutes.  Its name is
   [Certificate.error_event_pred_prefix], the label (every character other
   than a letter, a digit or an underscore written as an underscore), [__]
   and the occurrence's number. *)
let error_event_pred st label =
  let clean =
    String.map
      (fun c ->
        match c with
        | 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' -> c
        | _ -> '_')
      label
  in
  let name =
    Ident.Pvar
      (Printf.sprintf "%s%s__%d" LLVMWitness.Certificate.error_event_pred_prefix
         clean
         (List.length st.error_events))
  in
  st.error_events <-
    MuCLP.Pred.make Predicate.MuOrNu name [] fmla_false :: st.error_events;
  name

(* [a ⇔ b] written with [∧], [∨] and [¬]: MuVal's check of a problem's
   quantifier shape (MuCLP.Problem.has_only_forall) fails with "not
   implemented" on an [⇔] in a body. *)
let iff a b =
  Formula.mk_or (Formula.mk_and a b)
    (Formula.mk_and (Formula.mk_neg a) (Formula.mk_neg b))

let fmla_of_bool t = Formula.of_bool_term t

let forall_vars vars body =
  if vars = [] then body else Formula.mk_forall vars body

(* -- Static ranges ------------------------------------------------- *)

(* Whether a value's holder is known to lie in the signed range, in the
   unsigned range of its width.  Only used in Int mode, to omit a
   conversion. *)
type range = { signed : bool; unsigned : bool }

let no_range = { signed = false; unsigned = false }
let nondet_signedness = Scope.nondet_signedness

(* The constant operand of a binary instruction, as its unsigned value. *)
let constant_operand st v =
  let n = width st v in
  let un c =
    match (Llvm.classify_value c, Llvm.int64_of_const c) with
    | ConstantInt, Some x -> Some (Z.erem (Z.of_int64 x) (pow2 n))
    | _ -> None
  in
  match (un (Llvm.operand v 0), un (Llvm.operand v 1)) with
  | _, Some c -> Some (Llvm.operand v 0, c)
  | Some c, None -> Some (Llvm.operand v 1, c)
  | None, None -> None

let is_pow2 z = Z.gt z Z.zero && Z.equal (Z.logand z (Z.pred z)) Z.zero

(* [and a, 2^k - 1] with 0 < k < width: [Some (a, 2^k)]. *)
let low_mask st v =
  match constant_operand st v with
  | Some (a, c) when Z.lt (Z.succ c) (pow2 (width st v)) && is_pow2 (Z.succ c)
    ->
      Some (a, Z.succ c)
  | _ -> None

(* [xor a, -1] (C's [~]): [Some a]. *)
let not_operand st v =
  match constant_operand st v with
  | Some (a, c) when Z.equal c (Z.pred (pow2 (width st v))) -> Some a
  | _ -> None

(* Whether [wrap_reduction = Unguarded_only] holds values as the
   non-wrapping readings do: in [Wrap_unsigned], which reads both [nsw] and
   [nuw] as guards (in [Wrap_all] it acts as [One_period_all]). *)
let unguarded_only st =
  st.config.Config.wrap_reduction = Config.Unguarded_only
  && st.config.Config.int_reading = Config.Wrap_unsigned

(* Under [unguarded_only], whether the [add], [sub] or [mul] [v] is reduced
   into the unsigned range: it has neither flag, so no guard keeps its
   result in range (C's unsigned arithmetic).  The other results keep the
   holders of the non-wrapping readings. *)
let unguarded_reduced st v =
  unguarded_only st && not (Ir.has_nsw v || Ir.has_nuw v)

(* [~wrap]: the reading is a wrapping one, which reduces every [add], [sub]
   and [mul] result into the unsigned range whatever its flags. *)
let rec range_of st ?(wrap = false) seen v =
  match Llvm.classify_value v with
  | ConstantInt -> (
      match Llvm.int64_of_const v with
      | Some x ->
          let n = width st v in
          let z = Z.of_int64 x in
          {
            signed = true;
            unsigned = Z.geq z Z.zero && (n >= 64 || Z.lt z (pow2 (n - 1)));
          }
      | None -> no_range)
  | Instruction op -> (
      if
        (* Only [phi] and [select], which copy one of their operands, recurse,
         so a value met again lies on a cycle of copies: every value on it
         is a copy of one entering it from outside, whose ranges the meet
         already takes.  It is the neutral element of the meet, not
         [no_range], which would lose the range of every loop counter. *)
        List.memq v seen
      then { signed = true; unsigned = true }
      else
        let seen = v :: seen in
        match op with
        | (Add | Sub | Mul | Load) when wrap ->
            { signed = false; unsigned = true }
        | (Add | Sub | Mul) when unguarded_reduced st v ->
            { signed = false; unsigned = true }
        | Add | Sub | Mul -> { signed = Ir.has_nsw v; unsigned = Ir.has_nuw v }
        | SDiv | SRem | SExt | AShr -> { signed = true; unsigned = false }
        | UDiv | URem | ZExt | LShr -> { signed = false; unsigned = true }
        | And when low_mask st v <> None -> { signed = false; unsigned = true }
        | Xor when width st v > 1 && not_operand st v <> None ->
            { signed = true; unsigned = false }
        | PHI ->
            List.fold_left
              (fun acc (x, _) ->
                let r = range_of st ~wrap seen x in
                {
                  signed = acc.signed && r.signed;
                  unsigned = acc.unsigned && r.unsigned;
                })
              { signed = true; unsigned = true }
              (Llvm.incoming v)
        | Select ->
            let a = range_of st ~wrap seen (Llvm.operand v 1)
            and b = range_of st ~wrap seen (Llvm.operand v 2) in
            {
              signed = a.signed && b.signed;
              unsigned = a.unsigned && b.unsigned;
            }
        | Call -> (
            match Llvm.classify_value (Ir.callee v) with
            | Function -> (
                let name = Llvm.value_name (Ir.callee v) in
                (* a nondet the module defines returns what its body does *)
                if
                  String.starts_with ~prefix:"__VERIFIER_nondet_" name
                  && Llvm.is_declaration (Ir.callee v)
                then
                  match nondet_signedness name with
                  | Some true -> { signed = true; unsigned = false }
                  | Some false -> { signed = false; unsigned = true }
                  | None -> no_range
                else if
                  String.starts_with ~prefix:Scope.uninit_marker_prefix name
                then { signed = true; unsigned = false }
                else
                  match Scope.modelled_of_name ~defined:false name with
                  | Some (Scope.Wrap (signed, _)) ->
                      { signed; unsigned = not signed }
                  | Some (Scope.Low_half _) -> { signed = true; unsigned = true }
                  | _ -> no_range)
            | _ -> no_range)
        | _ -> no_range)
  | _ -> no_range

(* An interval known to contain the holder of a value (Int mode), for the
   modulo reading's omission of a reduction.  The
   holder of [sext] is the operand's signed value and of [zext] its unsigned
   one whatever the operand's holder; [add]/[sub] add the holders, which an
   [nsw] ([nuw]) operation reads through [to_S] ([to_U]), so it is used only
   when the operands' intervals lie in that range.  A [phi] met again gives
   no interval.  [~havoc]: an [nsw] result that leaves the signed range is
   an arbitrary signed value (the [Arbitrary_value] reading), so an [nsw]
   interval that is not inside the signed range is widened to contain it.
   Contract: the interval contains every holder the reading gives [v]. *)
let rec interval_of st ?(wrap = false) ?(havoc = false) seen v =
  let signed_range n = (Z.neg (pow2 (n - 1)), Z.pred (pow2 (n - 1))) in
  let unsigned_range n = (Z.zero, Z.pred (pow2 n)) in
  let within (lo, hi) (a, b) = Z.geq a lo && Z.leq b hi in
  let join a b =
    match (a, b) with
    | Some (a, b), Some (c, d) -> Some (Z.min a c, Z.max b d)
    | _ -> None
  in
  match Llvm.classify_value v with
  | ConstantInt -> (
      match Llvm.int64_of_const v with
      | Some x -> Some (Z.of_int64 x, Z.of_int64 x)
      | None -> None)
  | Instruction op -> (
      if List.memq v seen then None
      else
        let seen = v :: seen in
        let n = width st v in
        match op with
        | SExt ->
            Some
              (if width st (Llvm.operand v 0) = 1 then (Z.minus_one, Z.zero)
               else signed_range (width st (Llvm.operand v 0)))
        | ZExt -> Some (unsigned_range (width st (Llvm.operand v 0)))
        | (Add | Sub | Mul | Load) when wrap -> Some (unsigned_range n)
        | (Add | Sub | Mul) when unguarded_reduced st v ->
            Some (unsigned_range n)
        | Add | Sub -> (
            match
              ( interval_of st ~wrap ~havoc seen (Llvm.operand v 0),
                interval_of st ~wrap ~havoc seen (Llvm.operand v 1) )
            with
            | Some x, Some y
              when ((not (Ir.has_nsw v))
                   || (within (signed_range n) x && within (signed_range n) y))
                   && (Ir.has_nsw v
                      || (not (Ir.has_nuw v))
                      || within (unsigned_range n) x
                         && within (unsigned_range n) y) ->
                let (a, b), (c, d) = (x, y) in
                let iv =
                  if op = Add then (Z.add a c, Z.add b d)
                  else (Z.sub a d, Z.sub b c)
                in
                if havoc && Ir.has_nsw v && not (within (signed_range n) iv)
                then join (Some iv) (Some (signed_range n))
                else Some iv
            | _ -> None)
        | PHI -> (
            match Llvm.incoming v with
            | [] -> None
            | (x, _) :: rest ->
                List.fold_left
                  (fun acc (y, _) ->
                    join acc (interval_of st ~wrap ~havoc seen y))
                  (interval_of st ~wrap ~havoc seen x)
                  rest)
        | Select ->
            join
              (interval_of st ~wrap ~havoc seen (Llvm.operand v 1))
              (interval_of st ~wrap ~havoc seen (Llvm.operand v 2))
        | And when low_mask st v <> None ->
            Option.map (fun (_, m) -> (Z.zero, Z.pred m)) (low_mask st v)
        | Call -> (
            match Llvm.classify_value (Ir.callee v) with
            | Function -> (
                let name = Llvm.value_name (Ir.callee v) in
                if
                  (not (Llvm.is_declaration (Ir.callee v)))
                  && String.starts_with ~prefix:"__VERIFIER_nondet_" name
                then None
                else if
                  name = "__VERIFIER_nondet_bool"
                  || name = "__VERIFIER_nondet__Bool"
                then Some (Z.zero, Z.one)
                else if String.starts_with ~prefix:"__VERIFIER_nondet_" name
                then
                  match nondet_signedness name with
                  | Some true -> Some (signed_range n)
                  | Some false -> Some (unsigned_range n)
                  | None -> None
                else
                  match Scope.modelled_of_name ~defined:false name with
                  | Some (Scope.Wrap (true, _)) -> Some (signed_range n)
                  | Some (Scope.Wrap (false, _)) -> Some (unsigned_range n)
                  | Some (Scope.Low_half _) -> Some (Z.zero, Z.pred (pow2 (n - 1)))
                  | _ -> None)
            | _ -> None)
        | _ -> None)
  | _ -> None

(* Whether a holder in [iv] already lies in the dual range of width [n]. *)
let in_dual_range n iv =
  match iv with
  | Some (lo, hi) -> Z.geq lo (Z.neg (pow2 (n - 1))) && Z.lt hi (pow2 n)
  | None -> false

(* -- Choices ---------------------------------------------------- *)

(* The rest [k] for the value [ite(c, a, b)]: a conditional term, the
   condition split, or a fresh variable bound to the value (the rest once).
   A split builds [k] twice, so [split_limit] bounds the splits made in one
   body; past it the value is bound by a fresh universal guarded by the
   case split [(c /\ x = a) \/ (not c /\ x = b)]. *)
let choose st encoding c a b k =
  match (encoding : Config.choice_encoding) with
  | Ite -> k (T_bool.ifte c a b)
  | Split -> (
      match st.config.Config.split_limit with
      | Some limit when st.splits >= limit ->
          let ((x, sort) as v) = fresh_var st (Term.sort_of a) in
          let vt = Term.mk_var x sort in
          let is t = atom (T_bool.mk_eq vt t) in
          Formula.mk_forall [ v ]
            (Formula.mk_imply
               (Formula.mk_or
                  (Formula.mk_and c (is a))
                  (Formula.mk_and (Formula.mk_neg c) (is b)))
               (k vt))
      | _ ->
          st.splits <- st.splits + 1;
          Formula.mk_and
            (Formula.mk_imply c (k a))
            (Formula.mk_imply (Formula.mk_neg c) (k b)))
  | Named ->
      (* The guard is the defining equation [x = ite(c, a, b)], so that
         substituting the definition back (MuVal's
         [definitional_binders_subst]) gives exactly the term [Ite] writes,
         whatever a simplifier did to the guard's spelling in between: a
         guard written as the case split [(c /\ x = a) \/ (not c /\ x = b)]
         reached the substitution simplified, and was read back as
         [ite(not c, b, a)] with [not c] respelt, an equivalent but different
         problem.  The
         variable is numbered apart from [fresh_var]'s, so that every other
         variable keeps the name it has under [Ite]: the solver's choices
         follow variable names, so with the names shifted an otherwise
         identical problem was solved along a different path, at a different
         cost. *)
      st.named <- st.named + 1;
      let x, s = (Ident.Tvar (Printf.sprintf "c%d" st.named), Term.sort_of a) in
      let xt = Term.mk_var x s in
      Formula.mk_forall
        [ (x, s) ]
        (Formula.mk_imply (atom (T_bool.mk_eq xt (T_bool.ifte c a b))) (k xt))

(* to_S / to_U of the holder [a] of width [n] (Int mode), constants folded
   and conversions omitted where [range] says so; in termCOMP's reading to_S
   is the identity, a signed value having no range to be brought into, and
   so is to_U of anything but a constant (see [to_u]). *)
let half n = int_num (pow2 (n - 1))
let full n = int_num (pow2 n)

(* Whether the reading reduces a result that may leave its type's range:
   the modulo reading at [trunc], [shl] and the overflow builtins, the
   wrapping readings at every arithmetic result too. *)
let reduces st =
  match st.config.Config.int_reading with
  | Modulo | Wrap_unsigned | Wrap_all -> true
  | Mathematical | Termcomp -> false

(* Whether every [add], [sub], [mul] result and every load is held reduced
   into the unsigned range: the wrapping readings, unless [Unguarded_only]
   reduces only the results [unguarded_reduced] names. *)
let wraps st =
  match st.config.Config.int_reading with
  | Wrap_unsigned -> not (unguarded_only st)
  | Wrap_all -> true
  | _ -> false

let to_s st ~range n a k =
  if range.signed || st.config.Config.int_reading = Config.Termcomp then k a
  else
    match a with
    | Term.FunApp (T_int.Int z, [], _) ->
        k (int_num (if Z.geq z (pow2 (n - 1)) then Z.sub z (pow2 n) else z))
    | _ ->
        choose st st.config.Config.signedness_conversion
          (atom (T_int.mk_geq a (half n)))
          (T_int.mk_sub a (full n))
          a k

(* In termCOMP's reading only a constant is converted: the IR spells an
   unsigned constant such as [UINT_MAX] by its signed pattern ([-1]), while
   a computed value is its holder, a member of Z with no range to be brought
   into. *)
let to_u st ~range n a k =
  if range.unsigned then k a
  else
    match a with
    | Term.FunApp (T_int.Int z, [], _) ->
        k (int_num (if Z.lt z Z.zero then Z.add z (pow2 n) else z))
    | _ when st.config.Config.int_reading = Config.Termcomp -> k a
    | _ ->
        choose st st.config.Config.signedness_conversion
          (atom (T_int.mk_lt a (T_int.zero ())))
          (T_int.mk_add a (full n))
          a k

(* -- Environments -------------------------------------------------------- *)

(* A floating-point constant of a held type as a literal: LLVM's value of a
   [float] or [double] constant is exactly an OCaml (binary64) float.  A NaN
   constant becomes the theory's one NaN; its sign and payload are lost,
   which matters only where its bits are read (see [float_bits]). *)
let fp_const st at c =
  let fmt = fmt_of_type st (Llvm.type_of c) in
  if Llvm.classify_type (Llvm.type_of c) = X86fp80 then
    (* the 80 bits (sign, exponent, explicit integer bit, 63 fraction
       bits) as the 79-bit pattern of FloatingPoint 15 64, which leaves the
       integer bit implicit.  An encoding whose integer bit disagrees with its
       exponent (an unnormal, a pseudo-infinity or pseudo-NaN) is a NaN, as
       LLVM's APFloat reads it; a pseudo-denormal (exponent 0, integer bit 1)
       has the value of exponent 1 *)
    match Ir.x86_fp80_bits c with
    | Some b ->
        let sign = Z.testbit b 79
        and e = Z.to_int (Z.extract b 64 15)
        and j = Z.testbit b 63
        and frac = Z.extract b 0 63 in
        let pattern e = IeeeFloat.compose fmt ~neg:sign ~bexp:e ~frac in
        T_fp.mk_fpnum fmt
          (if e = 0 then if j then pattern 1 else pattern 0
           else if j then pattern e
           else IeeeFloat.canonical_nan fmt)
    | None ->
        unknown at "the floating-point constant %s" (Llvm.string_of_llvalue c)
  else
  match Option.bind (Llvm.float_of_const c) (IeeeFloat.bits_of_float fmt) with
  | Some bits -> T_fp.mk_fpnum fmt bits
  | None ->
      unknown at "the floating-point constant %s" (Llvm.string_of_llvalue c)

(* [rest] under the premise that [t], a value of [width] bits, is held in the
   dual range [-2^(width-1), 2^width) (Int mode).  to_S and to_U are
   conditionals that are right only on that range, and every value the
   translation computes or stores lies in it; a value drawn arbitrarily (an
   undef operand, a region made arbitrary, a global only declared) is a
   variable of the leaf's sort, any integer, which a read through a
   conversion and a read through a reduction would take for two different
   values (an unsigned char cell holding -512 was 0 to one and non-zero to
   the other), so a violation path could pass through a value no execution
   has.  The premise is an assumption in every reading: it holds on every
   execution, so a path it stops is not one.  Not needed in BV mode (the
   sort is the range) nor in termCOMP's reading (a holder is the value, with
   no range), nor for an i1 or a floating-point leaf -- except, in termCOMP's
   reading, for a value just drawn ([drawn]: an undef operand), which is one
   of a C type of [width] bits and so lies in the dual range too (the C type
   itself is not known there); a stored value may not, so a read is not
   given the premise. *)
let holder_premise ?(drawn = false) st ~width ~float t rest =
  match (st.mode, st.config.Config.int_reading) with
  | Bv, _ -> rest
  | Int, Config.Termcomp
    when not (drawn && st.config.Config.nondet_range = Config.Type_range) ->
      rest
  | Int, _ when width = 1 || float -> rest
  | Int, _ -> (
      let lo = Z.neg (pow2 (width - 1)) and hi = pow2 width in
      match T_int.let_int t with
      | z when Z.geq z lo && Z.lt z hi -> rest
      | _ | (exception Assert_failure _ (* not a numeral *)) ->
          (* no [may_stop]: the premise holds on every execution, so no
             thread stops here *)
          Formula.mk_imply
            (Formula.mk_and
               (atom (T_int.mk_geq t (int_num lo)))
               (atom (T_int.mk_lt t (int_num hi))))
            rest)

(* The term of an operand, through [k] (a [poison] constant is an arbitrary
   value). *)
let operand st env at v k =
  match Llvm.classify_value v with
  | ConstantInt -> (
      let n = width st v in
      if n = 1 then
        k
          (if Llvm.int64_of_const v = Some 0L then T_bool.mk_false ()
           else T_bool.mk_true ())
      else
        let z = constant_z at v in
        match st.mode with Int -> k (int_num z) | Bv -> k (bv_num n z))
  (* a poison constant (never used in an execution) and an undef
     operand (a fresh value at each use) are arbitrary values *)
  | ConstantFP
    when exact_floats st && Ir.is_held_float ~floats:st.floats (Llvm.type_of v)
    ->
      k (fp_const st at v)
  (* a floating-point constant too, under the havoc reading: its term is
     only copied, and where it is read as an integer the problem is already
     inexact *)
  | PoisonValue | UndefValue | ConstantFP ->
      if not (Ir.is_scalar ~floats:st.floats (Llvm.type_of v)) then
        unknown at "an undef or poison value that is not an integer";
      let x = fresh_var st (sort_of_value st v) in
      let t = Term.mk_var (fst x) (snd x) in
      Formula.mk_forall [ x ]
        (match Llvm.classify_type (Llvm.type_of v) with
        | Llvm.TypeKind.Integer when Llvm.classify_value v <> ConstantFP ->
            holder_premise ~drawn:true st
              ~width:(Llvm.integer_bitwidth (Llvm.type_of v))
              ~float:false t (k t)
        | _ -> k t)
  | (Instruction _ | Argument) when is_tracked st v -> (
      match IntMap.find_opt (number st v) env.vals with
      | Some t -> k t
      | None ->
          Outcome.stop
            (Internal_error
               (Printf.sprintf "%s: an operand with no value on this path"
                  (Scope.location at))))
  | ConstantExpr -> unknown at "a constant expression operand"
  | _ -> unknown at "an operand %s" (Llvm.string_of_llvalue v)

let operands st env at vs k =
  let rec go acc = function
    | [] -> k (List.rev acc)
    | v :: vs -> operand st env at v (fun t -> go (t :: acc) vs)
  in
  go [] vs

(* An operand [v] that becomes the value held in the C object [dest] (a phi it
   flows into, a select's result, the address a store writes).  In termCOMP's
   reading a holder is the C value itself, a member of Z, and a computed value
   is never converted (see [to_u]), so an iN constant must enter its object
   with the value C gives it there: its unsigned value when clang's debug
   information says the object is unsigned of the constant's width, the
   signed pattern the IR spells it by otherwise.  Without this, [x =
   0xffffffff] on an unsigned x held -1, which a later [x < bound] compared
   as -1 against a bound of at most 4294967295: [while (x < bound) { if (x >=
   0x80000000) x = 0xffffffff; else x *= 2; }] read as looping for ever
   (-1, -2, -4, ...) although every execution ends.  The other readings
   convert where a value is used, so they read the constant there and are
   left as they are. *)
let held_operand st env at ~dest v k =
  let unsigned_const n =
    n > 1
    &&
    match Ir.held_int_kind dest with
    | Some (1, b) -> b = n
    | Some _ | None -> false
  in
  match (st.mode, st.config.Config.int_reading, Llvm.classify_value v) with
  | Int, Config.Termcomp, ConstantInt when unsigned_const (width st v) ->
      let n = width st v and z = constant_z at v in
      if Z.lt z Z.zero then
        Common.PhaseTime.event_here "termcomp-held-unsigned-constant";
      k (int_num (if Z.lt z Z.zero then Z.add z (pow2 n) else z))
  | _ -> operand st env at v k

let held_operands st env at pairs k =
  let rec go acc = function
    | [] -> k (List.rev acc)
    | (dest, v) :: rest ->
        held_operand st env at ~dest v (fun t -> go (t :: acc) rest)
  in
  go [] pairs

let bind st env v t = { env with vals = IntMap.add (number st v) t env.vals }

(* A guard against UB: the path stops where it fails, or, under the
   literal C reading, the property fails there. *)
let note_stop st =
  match st.conc with Some c -> c.may_stop <- true | None -> ()

(* [ub_event_guard st g rest]: [g /\ rest] with the failure written as the
   labelled error event of the instruction being translated ([st.ub_site],
   [Config.ub_events]): [(not g => E) /\ (g => rest)], equivalent to
   [g /\ rest] because [E]'s body is [false] ([error_event_pred]).  A [g]
   that is [false] (an [unreachable], a sanitizer trap) gives [E] alone. *)
let ub_event_guard st g rest =
  let event = atom (Atom.mk_pvar_app (error_event_pred st ("ub_" ^ st.ub_site)) [] []) in
  if Formula.is_false g then event
  else Formula.mk_and (Formula.mk_imply (Formula.mk_neg g) event) (Formula.mk_imply g rest)

(* [ub_site_of instr]: [instr] as [Config.ub_events] labels a guard of it:
   its opcode as the IR writes it (a call: the called function's name), its
   outermost source line and column ([0_0] when it has none) *)
let ub_site_of instr =
  let op =
    match Llvm.instr_opcode instr with
    | Llvm.Opcode.Call -> Llvm.value_name (Ir.callee instr)
    | op -> Ir.opcode_name op
  in
  let line, col = Option.value (Ir.outer_debug_loc instr) ~default:(0, 0) in
  Printf.sprintf "%s_%d_%d" op line col

let guarded st g rest =
  if Formula.is_true g then rest
  else
    match st.aux with
    (* inside a progress-rule predicate: a run that reaches UB is not a
       silent divergence; the property predicate it is asked beside follows
       the same run to the same guard and reads the UB itself *)
    | Some { kind = Non_divergent; _ } -> Formula.mk_imply g rest
    | Some { kind = Divergent; _ } -> Formula.mk_and g rest
    | None -> (
    match st.config.Config.ub_reading with
    | Stop_path ->
        note_stop st;
        Formula.mk_imply g rest
    | Literal_c when st.config.Config.ub_events && Option.is_none st.conc ->
        ub_event_guard st g rest
    | Literal_c -> Formula.mk_and g rest)

(* Dropping the guard atoms that an enclosing branch test implies (switch
   [drop_implied_guards], off by default).

   Contract: for every formula [phi], [drop_implied_guards_in phi] is
   equivalent to [phi].  Only the conjuncts of an implication's premise are
   dropped, and only when the conjunction of the enclosing implications'
   premises implies them; (A => (g /\ h => B)) and (A => (h => B)) agree
   whenever A implies g.  The implication is decided on single-variable
   bounds alone: an atom counts when it compares an integer term of the form
   [x + c] or [-x + c] with a numeral (after moving everything to one side),
   possibly negated.  The traversal enters conjunctions and implications only,
   never a binder, so every variable it reads a bound of is the same variable
   wherever it occurs.

   Why: an overflow guard such as [n + 11 < 2^31] written beside the branch
   [n <= 100] adds nothing to the path condition, yet MuVal's template
   synthesis takes its constant into the candidates' pieces and was seen to
   lose a ranking function it found without the guard (a McCarthy-91 loop:
   0 of 5 runs with the guards, 4 of 5 without the implied ones). *)
module Implied_guards = struct
  (* [Some (x, a, c)] for the term [a * x + c] with [x] an integer variable
     (or [None] for a numeral, [a = 0]) *)
  let rec affine (t : Term.t) : (Ident.tvar option * Z.t * Z.t) option =
    let combine f (x, a, c) (y, b, d) =
      match (x, y) with
      | None, _ -> Some (y, f Z.zero b, f c d)
      | _, None -> Some (x, a, f c d)
      | Some x', Some y' when Ident.tvar_equal x' y' -> Some (x, f a b, f c d)
      | _ -> None
    in
    match t with
    | Term.Var (x, T_int.SInt, _) -> Some (Some x, Z.one, Z.zero)
    | Term.FunApp (T_int.Int z, [], _) -> Some (None, Z.zero, z)
    | Term.FunApp (T_int.Neg, [ u ], _) ->
        Option.map (fun (x, a, c) -> (x, Z.neg a, Z.neg c)) (affine u)
    | Term.FunApp (T_int.Add, [ u; v ], _) -> (
        match (affine u, affine v) with
        | Some p, Some q -> combine Z.add p q
        | _ -> None)
    | Term.FunApp (T_int.Sub, [ u; v ], _) -> (
        match (affine u, affine v) with
        | Some p, Some q -> combine Z.sub p q
        | _ -> None)
    | _ -> None

  (* the bound [x >= lo] ([`Lo lo]) or [x <= hi] ([`Hi hi]) an atom states,
     when it states one on a single variable with coefficient 1 or -1 *)
  let bound (phi : Formula.t) =
    let of_atom neg = function
      | Atom.App (Predicate.Psym op, [ t1; t2 ], _) -> (
          (* t1 op t2  <=>  d op' 0 with d = t1 - t2; under [neg] the strict
             complement *)
          let op =
            match (op, neg) with
            | T_int.Leq, false | T_int.Gt, true -> Some `Le
            | T_int.Lt, false | T_int.Geq, true -> Some `Lt
            | T_int.Geq, false | T_int.Lt, true -> Some `Ge
            | T_int.Gt, false | T_int.Leq, true -> Some `Gt
            | _ -> None
          in
          match (op, affine t1, affine t2) with
          | Some op, Some p, Some q -> (
              let d =
                match (p, q) with
                | (x, a, c), (None, _, d) -> Some (x, a, Z.sub c d)
                | (None, _, c), (y, b, d) -> Some (y, Z.neg b, Z.sub c d)
                | (Some x, a, c), (Some y, b, d) when Ident.tvar_equal x y ->
                    Some (Some x, Z.sub a b, Z.sub c d)
                | _ -> None
              in
              match d with
              | Some (Some x, a, c)
                when Z.equal a Z.one || Z.equal a Z.minus_one -> (
                  (* a*x + c op 0, i.e. a*x op -c *)
                  let k = Z.neg c in
                  (* strict to non-strict on integers *)
                  let le, ge =
                    match op with
                    | `Le -> (Some k, None)
                    | `Lt -> (Some (Z.pred k), None)
                    | `Ge -> (None, Some k)
                    | `Gt -> (None, Some (Z.succ k))
                  in
                  (* a = -1 flips: -x <= k is x >= -k *)
                  match (Z.equal a Z.one, le, ge) with
                  | true, Some h, _ -> Some (x, `Hi h)
                  | true, _, Some l -> Some (x, `Lo l)
                  | false, Some h, _ -> Some (x, `Lo (Z.neg h))
                  | false, _, Some l -> Some (x, `Hi (Z.neg l))
                  | _ -> None)
              | _ -> None)
          | _ -> None)
      | _ -> None
    in
    match phi with
    | Formula.Atom (a, _) -> of_atom false a
    | Formula.UnaryOp (Formula.Not, Formula.Atom (a, _), _) -> of_atom true a
    | _ -> None

  let rec conjuncts = function
    | Formula.BinaryOp (Formula.And, a, b, _) -> conjuncts a @ conjuncts b
    | phi -> [ phi ]

  (* the context: per variable, the greatest lower and least upper bound known *)
  let add ctx phi =
    match bound phi with
    | Some (x, `Lo l) ->
        let lo, hi =
          Option.value (List.assoc_opt x ctx) ~default:(None, None)
        in
        (x, ((match lo with Some l' when Z.geq l' l -> lo | _ -> Some l), hi))
        :: List.remove_assoc x ctx
    | Some (x, `Hi h) ->
        let lo, hi =
          Option.value (List.assoc_opt x ctx) ~default:(None, None)
        in
        (x, (lo, match hi with Some h' when Z.leq h' h -> hi | _ -> Some h))
        :: List.remove_assoc x ctx
    | None -> ctx

  let implied ctx phi =
    match bound phi with
    | Some (x, `Lo l) -> (
        match List.assoc_opt x ctx with
        | Some (Some l', _) -> Z.geq l' l
        | _ -> false)
    | Some (x, `Hi h) -> (
        match List.assoc_opt x ctx with
        | Some (_, Some h') -> Z.leq h' h
        | _ -> false)
    | None -> false

  let rec drop ctx (phi : Formula.t) =
    match phi with
    | Formula.BinaryOp (Formula.Imply, p, q, info) -> (
        let ps = conjuncts p in
        let ctx' = List.fold_left add ctx ps in
        let q' = drop ctx' q in
        match List.filter (fun a -> not (implied ctx a)) ps with
        | [] -> q'
        | kept when List.length kept = List.length ps ->
            Formula.mk_imply ~info p q'
        | kept -> Formula.mk_imply ~info (Formula.and_of kept) q')
    | Formula.BinaryOp (Formula.And, a, b, info) ->
        Formula.mk_and ~info (drop ctx a) (drop ctx b)
    | _ -> phi
end

let drop_implied_guards_in st phi =
  if st.config.Config.drop_implied_guards then Implied_guards.drop [] phi
  else phi

(* -- Bit-vector overflow conditions (BV mode) --------------------------- *)

let bv_eq a b = atom (T_bool.mk_eq a b)
let sz n = Some n

(* The add and sub conditions stay at width [n], with no wider or narrower
   vector beside the operands: an overflow test through an (n+1)-bit sum
   compared on its top two bits made MuVal hand Z3 an equality between a
   32-bit and a 2-bit vector on a recursive input (a solver defect; these
   forms avoid it).  Signed: the operands' signs agree (add) or differ (sub)
   and the result's sign differs from [a]'s.  Unsigned: the sum is below an
   operand, or [a] is below [b]. *)
let bv_negative n x =
  atom (T_bv.mk_bvlt ~size:(sz n) ~signed:(Some true) x (bv_num n Z.zero))

let bv_no_signed_overflow n ~sub a b =
  let size = sz n in
  let r = if sub then T_bv.mk_bvsub ~size a b else T_bv.mk_bvadd ~size a b in
  let same_sign = iff (bv_negative n a) (bv_negative n b) in
  let operands = if sub then Formula.mk_neg same_sign else same_sign in
  Formula.mk_neg
    (Formula.mk_and operands
       (Formula.mk_neg (iff (bv_negative n r) (bv_negative n a))))

let bv_no_unsigned_overflow n ~sub a b =
  let size = sz n and u = Some false in
  if sub then Formula.mk_neg (atom (T_bv.mk_bvlt ~size ~signed:u a b))
  else
    Formula.mk_neg
      (atom (T_bv.mk_bvlt ~size ~signed:u (T_bv.mk_bvadd ~size a b) a))

let bv_no_signed_mul_overflow n a b =
  let ext x = T_bv.mk_bvsext ~size:(sz n) n x in
  let wide = T_bv.mk_bvmul ~size:(sz (2 * n)) (ext a) (ext b) in
  let top = T_bv.mk_bvextract ~size:(sz (2 * n)) ((2 * n) - 1) (n - 1) wide in
  Formula.mk_or
    (bv_eq top (bv_num (n + 1) Z.zero))
    (bv_eq top (bv_num (n + 1) Z.minus_one))

let bv_no_unsigned_mul_overflow n a b =
  let ext x = T_bv.mk_bvzext ~size:(sz n) n x in
  let wide = T_bv.mk_bvmul ~size:(sz (2 * n)) (ext a) (ext b) in
  bv_eq
    (T_bv.mk_bvextract ~size:(sz (2 * n)) ((2 * n) - 1) n wide)
    (bv_num n Z.zero)

(* -- Instructions ------------------------------------------------------- *)

let bool_binop instr a b =
  let fa = fmla_of_bool a and fb = fmla_of_bool b in
  match Llvm.instr_opcode instr with
  | And -> Formula.mk_and fa fb
  | Or -> Formula.mk_or fa fb
  | Xor -> Formula.mk_neg (iff fa fb)
  | _ ->
      unknown instr "the instruction %s on i1"
        (Ir.opcode_name (Llvm.instr_opcode instr))

(* A bitwise operation or shift in Int mode: the forms with an exact
   linear value; any other is refused.  [a] and [b] are the operands'
   holders. *)
let erem a m = T_int.mk_rem Value.Euclidean a (int_num m)
let ediv a m = T_int.mk_div Value.Euclidean a (int_num m)

(* [a & c] for a constant [c] read as N-bit unsigned: for each run of 1 bits
   [lo, hi) of [c], [erem(a, 2^hi) - erem(a, 2^lo)], summed.  The low N bits of a holder do not depend on which
   of its two holders a value has, so this is exact in the dual range, and
   the result lies in [0, 2^N). *)
let and_const a c n =
  let rec runs i acc =
    if i >= n then List.rev acc
    else if not (Z.testbit c i) then runs (i + 1) acc
    else
      let rec top j = if j < n && Z.testbit c j then top (j + 1) else j in
      let j = top i in
      runs j ((i, j) :: acc)
  in
  let low k = if k = 0 then None else Some (erem a (pow2 k)) in
  let run (i, j) =
    match low i with
    | None -> erem a (pow2 j)
    | Some l -> T_int.mk_sub (erem a (pow2 j)) l
  in
  match runs 0 [] with
  | [] -> T_int.zero ()
  | r :: rs -> List.fold_left (fun acc r -> T_int.mk_add acc (run r)) (run r) rs

(* In termCOMP's reading a holder is the value itself, of any size, and a
   bitwise operation with a constant is the one on integers in infinite
   two's complement, the constant read as signed: [x & c] for [c >= 0] by
   its runs of 1 bits, [x - (x & ~c)] for [c < 0]; [x | c = x + c - (x & c)]
   and [x ^ c = x + c - 2 (x & c)], identities of every integer. *)
let bitwise_const_termcomp op a c n =
  let c = if Z.geq c (pow2 (n - 1)) then Z.sub c (pow2 n) else c in
  let and_c =
    if Z.geq c Z.zero then and_const a c n
    else T_int.mk_sub a (and_const a (Z.lognot c) n)
  in
  match (op : Llvm.Opcode.t) with
  | And -> and_c
  | Or -> T_int.mk_sub (T_int.mk_add a (int_num c)) and_c
  | _ ->
      T_int.mk_sub
        (T_int.mk_add a (int_num c))
        (T_int.mk_mul (int_num (Z.of_int 2)) and_c)

(* The UB conditions of an instruction's [nsw] and [nuw] flags, through [k]:
   with [nsw] the result computed on the operands read as signed ([signed])
   lies in the signed range, with [nuw] the one on them read as unsigned
   ([unsigned]) in the unsigned range.  A breach makes the result poison, and
   these readings take it as UB, stopping the path under the stop-path
   reading:
   - Wrap_unsigned reads both flags, Wrap_all [nuw] only (gcc's -fwrapv);
   - Mathematical and Modulo read both.  They rely on them: neither writes
     a wrap-around for signed arithmetic (the modulo route's C-to-C stage
     makes only unsigned wrap-around explicit, so a signed operation keeps
     C's semantics, where overflow is undefined), so the result of an [nsw]
     operation that leaves the signed range is held as the out-of-range
     integer, while the static ranges take an [nsw] result to lie in the
     signed range and an [nuw] one in the unsigned range and omit its
     conversion.  Without the condition one execution read that value in two
     ways: [-INT_MIN] held as 2^31 was positive where the static range
     omitted [to_S] (a loop test on the negated variable) and negative where
     it did not (the same test on a recursive call's parameter, whose range
     is unknown), so a terminating recursion through [f(-m)] was answered
     non-terminating.  With it every [nsw]/[nuw] result lies in its range,
     so the omission is exact;
   - Termcomp reads neither: it has no range.
   Under the [Arbitrary_value] reading of signed overflow an [nsw] breach
   is not UB but yields an arbitrary value of the type ([on_signed_overflow]);
   a [nuw] breach stays UB. *)
let reads_nsw st =
  match st.config.Config.int_reading with
  | Wrap_unsigned | Mathematical | Modulo -> true
  | Wrap_all | Termcomp -> false

let reads_nuw st =
  match st.config.Config.int_reading with
  | Wrap_unsigned | Wrap_all | Mathematical | Modulo -> true
  | Termcomp -> false

(* [lo <= r < hi], folded when [r] is a numeral. *)
let in_range lo hi r =
  match T_int.let_int r with
  | z -> if Z.geq z lo && Z.lt z hi then fmla_true else Formula.mk_false ()
  | exception Assert_failure _ (* [let_int] of a non-numeral *) ->
      Formula.mk_and
        (atom (T_int.mk_geq r (int_num lo)))
        (atom (T_int.mk_lt r (int_num hi)))

(* Under [drop_implied_guards], the interval of an [nsw] [add]/[sub] result
   computed on its operands read as signed, when each operand is a constant
   or a value the static ranges place in the signed range (the operands
   already read without [to_S]); [None] otherwise.  A side of the guard that
   this interval implies is not written: [n + 11 >= INT_MIN] for a signed [n]
   says nothing.  Only the non-wrapping readings, where the operand term is
   the holder itself. *)
let nsw_result_interval st instr =
  if not (st.config.Config.drop_implied_guards && not (wraps st)) then None
  else
    let n = width st instr in
    let iv v =
      match interval_of st [] v with
      | Some iv -> Some iv
      | None ->
          if (range_of st [] v).signed then
            Some (Z.neg (pow2 (n - 1)), Z.pred (pow2 (n - 1)))
          else None
    in
    match
      ( Llvm.instr_opcode instr,
        iv (Llvm.operand instr 0),
        iv (Llvm.operand instr 1) )
    with
    | Llvm.Opcode.Add, Some (a, b), Some (c, d) -> Some (Z.add a c, Z.add b d)
    | Llvm.Opcode.Sub, Some (a, b), Some (c, d) -> Some (Z.sub a d, Z.sub b c)
    | _ -> None

(* [lo <= r < hi] less the sides the interval [iv] of [r] implies *)
let in_range_given iv lo hi r =
  match iv with
  | None -> in_range lo hi r
  | Some (a, b) ->
      let low =
        if Z.geq a lo then fmla_true else atom (T_int.mk_geq r (int_num lo))
      in
      let high =
        if Z.lt b hi then fmla_true else atom (T_int.mk_lt r (int_num hi))
      in
      if Formula.is_true low then high
      else if Formula.is_true high then low
      else Formula.mk_and low high

(* [k gs gu]: [gs] the [nsw] condition (true when the flag is absent or the
   reading does not read it), [gu] the [nuw] one, each folded to a constant
   when its result is a numeral. *)
let wrap_flags st instr ~signed ~unsigned k =
  let n = width st instr in
  let nsw k =
    if reads_nsw st && Ir.has_nsw instr then
      let iv = nsw_result_interval st instr in
      signed (fun r ->
          k (in_range_given iv (Z.neg (pow2 (n - 1))) (pow2 (n - 1)) r))
    else k fmla_true
  in
  let nuw k =
    if reads_nuw st && Ir.has_nuw instr then
      unsigned (fun r -> k (in_range Z.zero (pow2 n) r))
    else k fmla_true
  in
  nsw (fun gs -> nuw (fun gu -> k gs gu))

(* The two flags' conditions as one guard, as the stop-path and literal C
   readings check them. *)
let both_flags gs gu =
  if Formula.is_true gs then gu
  else if Formula.is_true gu then gs
  else Formula.mk_and gs gu

(* Whether an overflowing signed operation yields an arbitrary value of its
   type (the [Arbitrary_value] reading) rather than undefined behaviour. *)
let havocs st = st.config.Config.signed_overflow = Config.Arbitrary_value

(* BV mode reads [nsw] unless signed arithmetic wraps ([Wrap_all], gcc's
   -fwrapv); [nuw] always. *)
let bv_reads_nsw st = st.config.Config.int_reading <> Config.Wrap_all

(* The holders an arbitrary value of an [n]-bit signed result is drawn from
   (Int mode): the signed range, or in the wrapping readings, whose ring
   results are held reduced, the unsigned range. *)
let signed_holder n v = in_range (Z.neg (pow2 (n - 1))) (pow2 (n - 1)) v
let wrapped_holder n v = in_range Z.zero (pow2 n) v

(* [(ok => normal ()) /\ (not ok => forall v. holder v => rest v)], [v]
   fresh of [sort]: where [ok] fails, the operation yields any value
   [holder] admits, each choice covered; under [value_choice] [Angelic]
   [exists v. holder v /\ rest v] instead, some value chosen, so that the
   dual the solver forms keeps every value covered.  [ok] is not [true];
   [holder] admits at least one value (a type's range), so the existential
   choice is never vacuous. *)
let overflow_choice st ~ok ~holder ~sort normal rest =
  let x = fresh_var st sort in
  let v = Term.mk_var (fst x) (snd x) in
  let h = holder v in
  let chosen =
    match st.config.Config.value_choice with
    | Demonic ->
        Formula.mk_forall [ x ]
          (if Formula.is_true h then rest v else Formula.mk_imply h (rest v))
    | Angelic ->
        Formula.mk_exists [ x ]
          (if Formula.is_true h then rest v else Formula.mk_and h (rest v))
  in
  if Formula.is_false ok then chosen
  else
    Formula.mk_and
      (Formula.mk_imply ok (normal ()))
      (Formula.mk_imply (Formula.mk_neg ok) chosen)

(* The rest [k] of an operation with the value [r] when [ok] holds, [ok]
   being "no signed overflow".  Under [Undefined], [k guard r]: [guard] is
   the operation's whole UB guard (which includes [ok]), read as
   [ub_reading] says.  Under [Arbitrary_value],
     (ok => k rest r) /\ (not ok => forall v. holder v => k rest v)
   with [v] fresh of [sort] and [rest] the operation's other UB guards: an
   overflow yields any value [holder] admits, each choice covered.
   Contract: [guard] is equivalent to [ok /\ rest]; [holder] admits exactly
   the holders of the type's values, so a value chosen is one the static
   ranges allow for the result. *)
let on_signed_overflow st ~ok ~rest ~guard ~holder ~sort k r =
  if Formula.is_true ok || not (havocs st) then k guard r
  else overflow_choice st ~ok ~holder ~sort (fun () -> k rest r) (k rest)

(* The dual range [-2^(n-1), 2^n - 1], as a closed interval: every holder
   the translation computes or stores lies in it ([holder_premise]), the
   premise on which to_S and to_U are already exact. *)
let dual_interval n = (Z.neg (pow2 (n - 1)), Z.pred (pow2 n))

(* An interval containing the holder of [v] (Int mode): [interval_of]'s, or
   the dual range where it gives none. *)
let holder_interval st n v =
  match interval_of st ~wrap:(wraps st) ~havoc:(havocs st) [] v with
  | Some iv -> iv
  | None -> dual_interval n

(* [t] reduced into the unsigned range [0, 2^n), the holder the wrapping
   readings give every result of an [n]-bit [add], [sub], [mul] and [load],
   through [k].  [iv]: a closed interval known to contain [t], or [None].
   [site] names the operation for the census line.
   Under [wrap_reduction] [Remainder] or [One_period] it is always
   [erem t 2^n].  Under [One_period_all], with P = 2^n, the value is the
   same function of [t] on
   [iv], written without a remainder where [iv] allows (elementary: the
   value given lies in [0, P) and differs from [t] by a multiple of P, and
   [0, P) holds one member of each residue class):
   - [iv] inside [0, P): [t] itself;
   - inside [0, 2P): [t - P] when [t >= P], else [t];
   - inside [-P, P): [t + P] when [t < 0], else [t];
   - inside [-P, 2P): the second choice applied to the first's value, which
     lies in [-P, P);
   each choice written as [signedness_conversion] says.  Elsewhere the
   remainder.  So the problem's meaning is unchanged, and an invariant over
   linear terms that keeps a counter inside its range excludes the reducing
   side. *)
let split3 st neg high t p k =
  (* the three cases of a value in [-P, 2P) as one split into three bodies,
     counted as the two choices it stands for: [t + P] below 0, [t - P]
     from P on, [t] between *)
  st.splits <- st.splits + 2;
  Formula.and_of
    [
      Formula.mk_imply neg (k (T_int.mk_add t (int_num p)));
      Formula.mk_imply
        (Formula.mk_and (Formula.mk_neg neg) (Formula.mk_neg high))
        (k t);
      Formula.mk_imply high (k (T_int.mk_sub t (int_num p)));
    ]

let wrap_reduced st ~site n iv t k =
  let p = pow2 n in
  let one_period =
    match st.config.Config.wrap_reduction with
    | Config.One_period_all | Config.Unguarded_only -> true
    | Config.Remainder | Config.One_period -> false
  in
  let note kind =
    if Sys.getenv_opt "LLVMFRONT_STATS" <> None then
      Printf.eprintf "wrap reduction: %s i%d %s\n%!" site n kind
  in
  let above t k =
    choose st st.config.Config.signedness_conversion
      (atom (T_int.mk_geq t (int_num p)))
      (T_int.mk_sub t (int_num p))
      t k
  in
  let below t k =
    choose st st.config.Config.signedness_conversion
      (atom (T_int.mk_lt t (T_int.zero ())))
      (T_int.mk_add t (int_num p))
      t k
  in
  match iv with
  | Some (l, h) when one_period && Z.geq l Z.zero && Z.lt h p ->
      note "none";
      k t
  | Some (l, h) when one_period && Z.geq l Z.zero && Z.lt h (Z.add p p) ->
      note "above";
      above t k
  | Some (l, h) when one_period && Z.geq l (Z.neg p) && Z.lt h p ->
      note "below";
      below t k
  | Some (l, h) when one_period && Z.geq l (Z.neg p) && Z.lt h (Z.add p p) -> (
      note "both";
      let neg = atom (T_int.mk_lt t (T_int.zero ()))
      and high = atom (T_int.mk_geq t (int_num p)) in
      match
        (st.config.Config.signedness_conversion, st.config.Config.split_limit)
      with
      | Config.Split, None -> split3 st neg high t p k
      | Config.Split, Some limit when st.splits + 2 <= limit ->
          split3 st neg high t p k
      | _ -> above t (fun u -> below u k))
  | _ ->
      note "erem";
      k (erem t p)

let bitwise_int st instr a b (k : Formula.t -> Term.t -> Formula.t) =
  let at = instr in
  let n = width st instr in
  let op = Llvm.instr_opcode instr in
  let x = Llvm.operand instr 0 and y = Llvm.operand instr 1 in
  let holder_of v = if v == x then a else b in
  let shift_amount () =
    match (Llvm.classify_value y, Llvm.int64_of_const y) with
    | ConstantInt, Some c -> Int64.to_int c
    | _ -> unknown at "a shift by a variable amount in Int mode"
  in
  let exact_guard a' c =
    if Ir.is_exact instr then
      atom (T_bool.mk_eq (erem a' (pow2 c)) (T_int.zero ()))
    else fmla_true
  in
  match op with
  | (And | Or | Xor)
    when st.config.Config.int_reading = Config.Termcomp
         && constant_operand st instr <> None ->
      let v, c = Option.get (constant_operand st instr) in
      k fmla_true (bitwise_const_termcomp op (holder_of v) c n)
  | Xor -> (
      match not_operand st instr with
      | Some v ->
          to_s st
            ~range:(range_of st ~wrap:(wraps st) [] v)
            n (holder_of v)
            (fun a' ->
              k fmla_true (T_int.mk_sub (T_int.mk_neg a') (T_int.one ())))
      | None -> (
          (* a ^ c = (a & ~c) + (c - (a & c)), in [0, 2^N) *)
          match constant_operand st instr with
          | Some (v, c) ->
              let t = holder_of v in
              let not_c = Z.logxor c (Z.pred (pow2 n)) in
              k fmla_true
                (T_int.mk_add (and_const t not_c n)
                   (T_int.mk_sub (int_num c) (and_const t c n)))
          | None -> unknown at "an xor of two variables in Int mode"))
  | And -> (
      match (low_mask st instr, constant_operand st instr) with
      | Some (v, m), _ -> k fmla_true (erem (holder_of v) m)
      | None, Some (v, c) when Z.equal c (Z.pred (pow2 n)) ->
          k fmla_true (holder_of v)
      | None, Some (_, c) when Z.equal c Z.zero -> k fmla_true (T_int.zero ())
      | None, Some (v, c) when is_pow2 (Z.sub (pow2 n) c) ->
          let t = holder_of v in
          k fmla_true (T_int.mk_sub t (erem t (Z.sub (pow2 n) c)))
      | None, Some (v, c) -> k fmla_true (and_const (holder_of v) c n)
      | None, None -> unknown at "an and of two variables in Int mode")
  | Or -> (
      match constant_operand st instr with
      | Some (v, c) when Z.equal c Z.zero -> k fmla_true (holder_of v)
      | Some (v, c) ->
          (* a | c = (a & ~c) + c, in [0, 2^N) *)
          let not_c = Z.logxor c (Z.pred (pow2 n)) in
          k fmla_true
            (T_int.mk_add (and_const (holder_of v) not_c n) (int_num c))
      | None -> unknown at "an or of two variables in Int mode")
  | Shl | LShr | AShr -> (
      let c = shift_amount () in
      (* a shift by the width or more is poison, which stops the path *)
      if c < 0 || c >= n then k fmla_false a
      else
        match op with
        | Shl ->
            let t = T_int.mk_mul a (int_num (pow2 c)) in
            let times v = T_int.mk_mul v (int_num (pow2 c)) in
            (* an [nsw] breach: under [Arbitrary_value] any value of the
               type, held as the reading holds a ring result *)
            let overflow gs gu r =
              on_signed_overflow st ~ok:gs ~rest:gu ~guard:(both_flags gs gu)
                ~holder:(if wraps st then wrapped_holder n else signed_holder n)
                ~sort:(sort_of_width st n) k r
            in
            if not (reduces st) then
              (* the flags' conditions, as for [mul] (none under Termcomp) *)
              wrap_flags st instr
                ~signed:(fun k ->
                  to_s st ~range:(range_of st [] x) n a (fun a' -> k (times a')))
                ~unsigned:(fun k ->
                  to_u st ~range:(range_of st [] x) n a (fun a' -> k (times a')))
                (fun gs gu -> overflow gs gu t)
            else
              let iv =
                Option.map
                  (fun (lo, hi) -> (Z.mul lo (pow2 c), Z.mul hi (pow2 c)))
                  (interval_of st ~wrap:(wraps st) ~havoc:(havocs st) [] x)
              in
              wrap_flags st instr
                ~signed:(fun k ->
                  to_s st
                    ~range:(range_of st ~wrap:(wraps st) [] x)
                    n a
                    (fun a' -> k (times a')))
                ~unsigned:(fun k ->
                  to_u st
                    ~range:(range_of st ~wrap:(wraps st) [] x)
                    n a
                    (fun a' -> k (times a')))
                (fun gs gu ->
                  overflow gs gu
                    (if in_dual_range n iv && not (wraps st) then t
                     else erem t (pow2 n)))
        | LShr ->
            to_u st
              ~range:(range_of st ~wrap:(wraps st) [] x)
              n a
              (fun a' -> k (exact_guard a' c) (ediv a' (pow2 c)))
        | _ ->
            to_s st
              ~range:(range_of st ~wrap:(wraps st) [] x)
              n a
              (fun a' -> k (exact_guard a' c) (ediv a' (pow2 c))))
  | _ -> assert false

(* The value of an arithmetic instruction, through [k] with its UB guard. *)
let arith st env instr (k : Formula.t -> Term.t -> Formula.t) =
  let at = instr in
  let n = width st instr in
  let op = Llvm.instr_opcode instr in
  let x = Llvm.operand instr 0 and y = Llvm.operand instr 1 in
  operands st env at [ x; y ] @@ function
  | [ a; b ] when n = 1 -> k fmla_true (bool_of_fmla (bool_binop instr a b))
  | [ a; b ] -> (
      match st.mode with
      | Bv -> (
          let size = sz n in
          (* [nsw] is not read when signed arithmetic wraps (Wrap_all) *)
          let nsw = Ir.has_nsw instr && bv_reads_nsw st
          and nuw = Ir.has_nuw instr in
          let nonzero = Formula.mk_neg (bv_eq b (bv_num n Z.zero)) in
          let conj = List.fold_left Formula.mk_and fmla_true in
          (* the rest after a result [r] with the signed condition [gs] and
             the other guards [gu]: under [Arbitrary_value] a signed
             overflow yields any vector of the width *)
          let flagged gs gu r =
            on_signed_overflow st ~ok:gs ~rest:(conj [ gu ])
              ~guard:(conj [ gs; gu ])
              ~holder:(fun _ -> fmla_true)
              ~sort:(sort_of_width st n) k r
          in
          match op with
          | Add ->
              flagged
                (if nsw then bv_no_signed_overflow n ~sub:false a b
                 else fmla_true)
                (if nuw then bv_no_unsigned_overflow n ~sub:false a b
                 else fmla_true)
                (T_bv.mk_bvadd ~size a b)
          | Sub ->
              flagged
                (if nsw then bv_no_signed_overflow n ~sub:true a b
                 else fmla_true)
                (if nuw then bv_no_unsigned_overflow n ~sub:true a b
                 else fmla_true)
                (T_bv.mk_bvsub ~size a b)
          | Mul ->
              flagged
                (if nsw then bv_no_signed_mul_overflow n a b else fmla_true)
                (if nuw then bv_no_unsigned_mul_overflow n a b else fmla_true)
                (T_bv.mk_bvmul ~size a b)
          | UDiv | SDiv | URem | SRem ->
              let signed = Some (op = SDiv || op = SRem) in
              let min = bv_num n (Z.neg (pow2 (n - 1))) in
              let no_min_by_minus_one =
                if op = SDiv || op = SRem then
                  Formula.mk_neg
                    (Formula.mk_and (bv_eq a min)
                       (bv_eq b (bv_num n Z.minus_one)))
                else fmla_true
              in
              let value =
                if op = UDiv || op = SDiv then T_bv.mk_bvdiv ~size ~signed a b
                else T_bv.mk_bvrem ~size ~signed a b
              in
              let exact =
                if Ir.is_exact instr then
                  bv_eq (T_bv.mk_bvrem ~size ~signed a b) (bv_num n Z.zero)
                else fmla_true
              in
              on_signed_overflow st ~ok:no_min_by_minus_one
                ~rest:(conj [ nonzero; exact ])
                ~guard:(conj [ nonzero; no_min_by_minus_one; exact ])
                ~holder:(fun _ -> fmla_true)
                ~sort:(sort_of_width st n) k value
          | Shl | LShr | AShr -> (
              let in_range =
                atom
                  (T_bv.mk_bvlt ~size ~signed:(Some false) b
                     (bv_num n (Z.of_int n)))
              in
              let r =
                match op with
                | Shl -> T_bv.mk_bvshl ~size a b
                | LShr -> T_bv.mk_bvlshr ~size a b
                | _ -> T_bv.mk_bvashr ~size a b
              in
              match op with
              | Shl ->
                  let gs =
                    if nsw then bv_eq (T_bv.mk_bvashr ~size r b) a
                    else fmla_true
                  in
                  let gu =
                    if nuw then bv_eq (T_bv.mk_bvlshr ~size r b) a
                    else fmla_true
                  in
                  on_signed_overflow st ~ok:gs
                    ~rest:(Formula.mk_and in_range (conj [ gu ]))
                    ~guard:(Formula.mk_and in_range (conj [ gs; gu ]))
                    ~holder:(fun _ -> fmla_true)
                    ~sort:(sort_of_width st n) k r
              | _ ->
                  let back =
                    if Ir.is_exact instr then bv_eq (T_bv.mk_bvshl ~size r b) a
                    else fmla_true
                  in
                  k (Formula.mk_and in_range back) r)
          | And -> k fmla_true (T_bv.mk_bvand ~size a b)
          | Or -> k fmla_true (T_bv.mk_bvor ~size a b)
          | Xor -> k fmla_true (T_bv.mk_bvxor ~size a b)
          | op -> unknown at "the instruction %s" (Ir.opcode_name op))
      | Int -> (
          let rx = range_of st ~wrap:(wraps st) [] x
          and ry = range_of st ~wrap:(wraps st) [] y in
          let signed_pair k' =
            to_s st ~range:rx n a (fun a' ->
                to_s st ~range:ry n b (fun b' -> k' a' b'))
          in
          let unsigned_pair k' =
            to_u st ~range:rx n a (fun a' ->
                to_u st ~range:ry n b (fun b' -> k' a' b'))
          in
          (* an [nsw] breach: under [Arbitrary_value] any value of the
             type, held as the reading holds the result *)
          let overflow ~holder gs gu r =
            on_signed_overflow st ~ok:gs ~rest:gu ~guard:(both_flags gs gu)
              ~holder ~sort:(sort_of_width st n) k r
          in
          let ring mk =
            if wraps st then
              (* the holders' result is congruent to C's modulo 2^N, and is
                 always reduced, so that the result's range is known to be
                 the unsigned one; [iv] contains the holders' result, from
                 the operands' holder intervals *)
              let t = mk a b in
              let iv =
                let l1, h1 = holder_interval st n x
                and l2, h2 = holder_interval st n y in
                match op with
                | Add -> Some (Z.add l1 l2, Z.add h1 h2)
                | Sub -> Some (Z.sub l1 h2, Z.sub h1 l2)
                | Mul ->
                    let c = [ Z.mul l1 l2; Z.mul l1 h2; Z.mul h1 l2; Z.mul h1 h2 ] in
                    Some
                      ( List.fold_left Z.min (List.hd c) c,
                        List.fold_left Z.max (List.hd c) c )
                | _ -> None
              in
              let site =
                match op with Add -> "add" | Sub -> "sub" | _ -> "mul"
              in
              wrap_flags st instr
                ~signed:(fun k' -> signed_pair (fun a b -> k' (mk a b)))
                ~unsigned:(fun k' -> unsigned_pair (fun a b -> k' (mk a b)))
                (fun gs gu ->
                  wrap_reduced st ~site n iv t (fun v ->
                      overflow ~holder:(wrapped_holder n) gs gu v))
            else if unguarded_reduced st instr then
              (* C's wrapping arithmetic, from the holders: congruent to
                 C's result modulo 2^N, reduced into the unsigned range *)
              let t = mk a b in
              let iv =
                let l1, h1 = holder_interval st n x
                and l2, h2 = holder_interval st n y in
                match op with
                | Add -> Some (Z.add l1 l2, Z.add h1 h2)
                | Sub -> Some (Z.sub l1 h2, Z.sub h1 l2)
                | Mul ->
                    let c = [ Z.mul l1 l2; Z.mul l1 h2; Z.mul h1 l2; Z.mul h1 h2 ] in
                    Some
                      ( List.fold_left Z.min (List.hd c) c,
                        List.fold_left Z.max (List.hd c) c )
                | _ -> None
              in
              let site =
                match op with Add -> "add" | Sub -> "sub" | _ -> "mul"
              in
              wrap_reduced st ~site n iv t (k fmla_true)
            else if Ir.has_nsw instr then
              signed_pair (fun a' b' ->
                  let r = mk a' b' in
                  wrap_flags st instr
                    ~signed:(fun k' -> k' r)
                    ~unsigned:(fun k' -> unsigned_pair (fun a b -> k' (mk a b)))
                    (fun gs gu -> overflow ~holder:(signed_holder n) gs gu r))
            else if Ir.has_nuw instr then
              unsigned_pair (fun a' b' ->
                  let r = mk a' b' in
                  wrap_flags st instr
                    ~signed:(fun k' -> k' r)
                    ~unsigned:(fun k' -> k' r)
                    (fun gs gu -> k (both_flags gs gu) r))
            else k fmla_true (mk a b)
          in
          let division pair mk =
            pair (fun a b ->
                let nonzero =
                  Formula.mk_neg (atom (T_bool.mk_eq b (T_int.zero ())))
                in
                let exact =
                  if Ir.is_exact instr then
                    atom
                      (T_bool.mk_eq
                         (T_int.mk_rem Value.Truncated a b)
                         (T_int.zero ()))
                  else fmla_true
                in
                (* INT_MIN / -1 overflows, UB that the wrapping readings
                   write as BV mode does, and the mathematical and modulo
                   readings too, whose static range takes an [sdiv] result
                   to be signed *)
                let no_min_by_minus_one =
                  if
                    st.config.Config.int_reading <> Config.Termcomp
                    && (op = SDiv || op = SRem)
                  then
                    Formula.mk_neg
                      (Formula.mk_and
                         (atom
                            (T_bool.mk_eq a (int_num (Z.neg (pow2 (n - 1))))))
                         (atom (T_bool.mk_eq b (T_int.minus_one ()))))
                  else fmla_true
                in
                let g = Formula.mk_and nonzero exact in
                (* the quotient and remainder are signed values, whatever
                   the reading holds a ring result as *)
                on_signed_overflow st ~ok:no_min_by_minus_one ~rest:g
                  ~guard:
                    (if Formula.is_true no_min_by_minus_one then g
                     else Formula.mk_and g no_min_by_minus_one)
                  ~holder:(signed_holder n) ~sort:(sort_of_width st n) k
                  (mk a b))
          in
          match op with
          | Add -> ring T_int.mk_add
          | Sub -> ring T_int.mk_sub
          | Mul -> ring T_int.mk_mul
          | SDiv -> division signed_pair (T_int.mk_div Value.Truncated)
          | SRem -> division signed_pair (T_int.mk_rem Value.Truncated)
          | UDiv -> division unsigned_pair (T_int.mk_div Value.Truncated)
          | URem -> division unsigned_pair (T_int.mk_rem Value.Truncated)
          | Shl | LShr | AShr | And | Or | Xor -> bitwise_int st instr a b k
          | op -> unknown at "the instruction %s" (Ir.opcode_name op)))
  | _ -> assert false

(* The conversion [icmp eq]/[ne] and a [switch] case compare under, given the
   operands' ranges.  In the dual range a bit pattern has two holders, which
   to_U makes one.  In termCOMP's reading a holder outside the dual range
   is a value of its own, and to_U would make 2^N - 1 equal to -1; the
   holders are compared as they are, unless an operand is known to hold an
   unsigned value, against which the other (an unsigned constant spelled by
   its signed pattern, such as [UINT_MAX] as -1) is read unsigned. *)
let eq_conv st rx ry =
  if rx.signed && ry.signed then to_s
  else if st.config.Config.int_reading <> Config.Termcomp then to_u
  else if (rx.unsigned && not rx.signed) || (ry.unsigned && not ry.signed) then
    to_u
  else to_s

let icmp st env instr k =
  let at = instr in
  let x = Llvm.operand instr 0 and y = Llvm.operand instr 1 in
  let n = width st x in
  let pred =
    match Llvm.icmp_predicate instr with
    | Some p -> p
    | None -> unknown at "a comparison without a predicate"
  in
  operands st env at [ x; y ] @@ function
  | [ a; b ] when n = 1 -> (
      let fa = fmla_of_bool a and fb = fmla_of_bool b in
      match pred with
      | Eq -> k (iff fa fb)
      | Ne -> k (Formula.mk_neg (iff fa fb))
      | _ -> unknown at "an ordered comparison of i1 values")
  | [ a; b ] -> (
      match st.mode with
      | Bv -> (
          let size = sz n in
          let s = Some true and u = Some false in
          match pred with
          | Eq -> k (bv_eq a b)
          | Ne -> k (Formula.mk_neg (bv_eq a b))
          | Slt -> k (atom (T_bv.mk_bvlt ~size ~signed:s a b))
          | Sle -> k (atom (T_bv.mk_bvleq ~size ~signed:s a b))
          | Sgt -> k (atom (T_bv.mk_bvgt ~size ~signed:s a b))
          | Sge -> k (atom (T_bv.mk_bvgeq ~size ~signed:s a b))
          | Ult -> k (atom (T_bv.mk_bvlt ~size ~signed:u a b))
          | Ule -> k (atom (T_bv.mk_bvleq ~size ~signed:u a b))
          | Ugt -> k (atom (T_bv.mk_bvgt ~size ~signed:u a b))
          | Uge -> k (atom (T_bv.mk_bvgeq ~size ~signed:u a b)))
      | Int -> (
          let rx = range_of st ~wrap:(wraps st) [] x
          and ry = range_of st ~wrap:(wraps st) [] y in
          let cmp conv mk =
            conv st ~range:rx n a (fun a' ->
                conv st ~range:ry n b (fun b' -> k (mk a' b')))
          in
          let eq_conv = eq_conv st rx ry in
          match pred with
          | Eq -> cmp eq_conv (fun a b -> atom (T_bool.mk_eq a b))
          | Ne ->
              cmp eq_conv (fun a b -> Formula.mk_neg (atom (T_bool.mk_eq a b)))
          | Slt -> cmp to_s (fun a b -> atom (T_int.mk_lt a b))
          | Sle -> cmp to_s (fun a b -> atom (T_int.mk_leq a b))
          | Sgt -> cmp to_s (fun a b -> atom (T_int.mk_gt a b))
          | Sge -> cmp to_s (fun a b -> atom (T_int.mk_geq a b))
          | Ult -> cmp to_u (fun a b -> atom (T_int.mk_lt a b))
          | Ule -> cmp to_u (fun a b -> atom (T_int.mk_leq a b))
          | Ugt -> cmp to_u (fun a b -> atom (T_int.mk_gt a b))
          | Uge -> cmp to_u (fun a b -> atom (T_int.mk_geq a b))))
  | _ -> assert false

let cast st env instr k =
  let at = instr in
  let x = Llvm.operand instr 0 in
  let m = width st x and n = width st instr in
  operand st env at x @@ fun a ->
  match (Llvm.instr_opcode instr, st.mode) with
  | Trunc, _ when n = 1 -> (
      match st.mode with
      | Bv ->
          k
            (bool_of_fmla
               (bv_eq (T_bv.mk_bvextract ~size:(sz m) 0 0 a) (bv_num 1 Z.one)))
      | Int -> (
          match interval_of st ~wrap:(wraps st) ~havoc:(havocs st) [] x with
          | Some (lo, hi) when Z.geq lo Z.minus_one && Z.leq hi Z.one ->
              k
                (bool_of_fmla
                   (Formula.mk_neg (atom (T_bool.mk_eq a (T_int.zero ())))))
          | _ ->
              k
                (bool_of_fmla
                   (atom (T_bool.mk_eq (erem a (Z.of_int 2)) (T_int.one ()))))))
  | (ZExt | SExt), _ when m = 1 ->
      let one, ones =
        match st.mode with
        | Int -> (T_int.one (), T_int.minus_one ())
        | Bv -> (bv_num n Z.one, bv_num n Z.minus_one)
      in
      let zero =
        match st.mode with Int -> T_int.zero () | Bv -> bv_num n Z.zero
      in
      choose st st.config.Config.conditional_value (fmla_of_bool a)
        (if Llvm.instr_opcode instr = ZExt then one else ones)
        zero k
  | Trunc, Bv -> k (T_bv.mk_bvextract ~size:(sz m) (n - 1) 0 a)
  | ZExt, Bv -> k (T_bv.mk_bvzext ~size:(sz m) (n - m) a)
  | SExt, Bv -> k (T_bv.mk_bvsext ~size:(sz m) (n - m) a)
  | Trunc, Int ->
      if not (reduces st) then k a
      else if
        in_dual_range n
          (interval_of st ~wrap:(wraps st) ~havoc:(havocs st) [] x)
      then k a
      else k (erem a (pow2 n))
  | ZExt, Int -> to_u st ~range:(range_of st ~wrap:(wraps st) [] x) m a k
  | SExt, Int -> to_s st ~range:(range_of st ~wrap:(wraps st) [] x) m a k
  | op, _ -> unknown at "the cast %s" (Ir.opcode_name op)

(* A floating-point instruction under the havoc reading, through [k]: its
   result is an arbitrary value of its type, whatever the operands, so they
   are not read.  An [fcmp] and a conversion to an integer give a value an
   integer or a Boolean depends on, which makes the problem inexact; a
   conversion to an integer is UB (poison, in LLVM) when the value does not
   fit, so its result is in the type's range as a nondet's is. *)
let float_havoc st _env instr (k : Term.t -> Formula.t) =
  let at = instr in
  let n = width st instr in
  let x = fresh_var st (sort_of_width st n) in
  let xt = Term.mk_var (fst x) (snd x) in
  match Llvm.instr_opcode instr with
  | FCmp ->
      inexact st at "a floating-point comparison";
      Formula.mk_forall [ x ] (k xt)
  | (FPToSI | FPToUI) as op ->
      inexact st at "a conversion of a floating-point value to an integer";
      let range =
        if n = 1 then fmla_true
        else
          match st.mode with
          | Bv -> fmla_true
          | Int ->
              let lo, hi =
                if op = FPToSI && not (wraps st) then
                  (Z.neg (pow2 (n - 1)), Z.pred (pow2 (n - 1)))
                else (Z.zero, Z.pred (pow2 n))
              in
              Formula.mk_and
                (atom (T_int.mk_geq xt (int_num lo)))
                (atom (T_int.mk_leq xt (int_num hi)))
      in
      Formula.mk_forall [ x ] (Formula.mk_imply range (k xt))
  | _ -> Formula.mk_forall [ x ] (k xt)

(* -- Floating point under the exact reading ------------------------------ *)

let fp_num fmt bits = T_fp.mk_fpnum fmt bits
let fp_zero fmt = fp_num fmt (IeeeFloat.zero fmt ~neg:false)
let fp_nan fmt = fp_num fmt (IeeeFloat.canonical_nan fmt)

(* [2^e] or [-2^e], exactly when the format holds it *)
let fp_pow2 fmt ~neg e =
  let q = Q.of_bigint (pow2 e) in
  T_fp.mk_fp_of_rational fmt IeeeFloat.RNE (if neg then Q.neg q else q)

let fp_class c fmt t = atom (T_fp.mk_fpclass c fmt t)
let fp_cmp c fmt a b = atom (T_fp.mk_fpcmp c fmt a b)
let fp_op op fmt args = T_fp.mk_fpop op fmt args

(* The bit pattern of the float [t] of [n] bits as an integer of the mode's
   sort (in Int mode signed, or unsigned under a wrapping reading), through
   [k]: [forall b. of_bits b = t => k b].  A value other than NaN has
   exactly one pattern, so this is exact for it; the theory's one NaN keeps
   no sign or payload while a program's NaN has one pattern, so the
   quantifier also takes patterns the program does not produce, and a NO
   may rest on one of them: the problem is inexact. *)
let float_bits st at n t k =
  (* an [x86_fp80]'s 80 bits are not the 79-bit pattern of its format *)
  if n = 80 then unknown at "the bit pattern of an x86_fp80 value";
  inexact st at
    "the bit pattern of a floating-point value (a NaN's sign and payload are \
     not kept)";
  let fmt = fmt_of_width n in
  let b = fresh_var st (T_bv.SBV (Some n)) in
  let bt = Term.mk_var (fst b) (snd b) in
  let v =
    match st.mode with
    | Bv -> bt
    | Int ->
        T_irb.mk_bv_to_int ~size:(Some n) ~signed:(Some (not (wraps st))) bt
  in
  Formula.mk_forall [ b ]
    (Formula.mk_imply
       (Formula.eq (T_fp.mk_fpconv (IeeeFloat.OfBits fmt) bt) t)
       (k v))

(* The float whose bit pattern is the [n]-bit integer [t]; in Int mode [t]
   is any holder of the pattern, taken modulo 2^n.  A function: every
   pattern denotes one value. *)
let float_of_bits st n t =
  if n = 80 then stop_unknown "an x86_fp80 value read from its bits";
  let b =
    match st.mode with Bv -> t | Int -> T_irb.mk_int_to_bv ~size:(Some n) t
  in
  T_fp.mk_fpconv (IeeeFloat.OfBits (fmt_of_width n)) b

(* An [fcmp] predicate as a formula over IEEE comparisons, which are false
   at NaN: the ordered predicates are the comparisons themselves, an
   unordered one also holds when an operand is NaN (LangRef, fcmp). *)
let fcmp_formula fmt (pred : Llvm.Fcmp.t) a b =
  let nan =
    Formula.mk_or
      (fp_class IeeeFloat.IsNaN fmt a)
      (fp_class IeeeFloat.IsNaN fmt b)
  in
  let c op = fp_cmp op fmt a b in
  let unordered f = Formula.mk_or nan f in
  match pred with
  | False -> fmla_false
  | True -> fmla_true
  | Oeq -> c Eq
  | Ogt -> c Gt
  | Oge -> c Geq
  | Olt -> c Lt
  | Ole -> c Leq
  | One -> Formula.mk_or (c Lt) (c Gt)
  | Ord -> Formula.mk_neg nan
  | Uno -> nan
  | Ueq -> unordered (c Eq)
  | Ugt -> unordered (c Gt)
  | Uge -> unordered (c Geq)
  | Ult -> unordered (c Lt)
  | Ule -> unordered (c Leq)
  | Une -> Formula.mk_neg (c Eq)

(* C's [fmod], which LLVM's [frem] is (the remainder of the quotient
   truncated toward zero, exact, with the dividend's sign), from IEEE
   754's remainder [r = fp.rem a b] (the quotient rounded to nearest even):
   the two differ only where [r] is nonzero and of the other sign than [a],
   and then by [|b|] with [a]'s sign.  That sum is exact: [|r| <= |b|/2]
   and the result lies below [|b|] in magnitude, a multiple of the spacing
   of the smaller of [a] and [b].  NaN, infinite [a] and zero [b] give NaN
   in both, and an infinite [b] gives [a] in both. *)
let fp_fmod fmt a b =
  let r = fp_op IeeeFloat.Rem fmt [ a; b ] in
  let neg t = fp_class IeeeFloat.IsNegative fmt t in
  let same_sign =
    Formula.mk_or
      (Formula.mk_and (neg r) (neg a))
      (Formula.mk_and (Formula.mk_neg (neg r)) (Formula.mk_neg (neg a)))
  in
  let abs_b = fp_op IeeeFloat.Abs fmt [ b ] in
  let toward_a =
    T_bool.ifte (neg a) (fp_op IeeeFloat.Neg fmt [ abs_b ]) abs_b
  in
  T_bool.ifte
    (Formula.or_of
       [
         fp_class IeeeFloat.IsNaN fmt r;
         fp_class IeeeFloat.IsZero fmt r;
         same_sign;
       ])
    r
    (fp_op (IeeeFloat.Add IeeeFloat.RNE) fmt [ r; toward_a ])

(* The rounding mode the program set with [fesetround], for the operation
   that comes next: the call [__coar_rounding(m)] the frontend puts right
   before each operation that rounds, in a program that calls [fesetround],
   leaves [m] here, and the operation takes it.  [m] is one of the x86
   [FE_*] values, the only ones [fesetround] stores.  Without one the
   operation rounds to nearest even, LLVM's default environment. *)
(* [f] at the pending rounding mode: one term per mode, chosen by its value. *)
let rounded st f =
  match st.pending_rounding with
  | None -> f IeeeFloat.RNE
  | Some m ->
      st.pending_rounding <- None;
      let is z =
        match st.mode with
        | Int -> atom (T_bool.mk_eq m (int_num (Z.of_int z)))
        | Bv -> bv_eq m (bv_num 32 (Z.of_int z))
      in
      (* FE_DOWNWARD 0x400, FE_UPWARD 0x800, FE_TOWARDZERO 0xc00, otherwise
         FE_TONEAREST 0 *)
      T_bool.ifte (is 0x400) (f IeeeFloat.RTN)
        (T_bool.ifte (is 0x800) (f IeeeFloat.RTP)
           (T_bool.ifte (is 0xc00) (f IeeeFloat.RTZ) (f IeeeFloat.RNE)))

(* A floating-point instruction under the exact reading, through [k].
   Arithmetic rounds to nearest even (the default environment; no
   translated program changes it).  A conversion to an integer is poison
   (LangRef) where the value truncated toward zero does not fit the result
   type, NaN and the infinities included; its result is then any value in
   the type's range, as under the havoc reading, and otherwise the
   truncated value, written through [fp.to_real] of a finite integral float
   so that no symbol the theory leaves open appears. *)
let float_exact st env instr (k : Term.t -> Formula.t) =
  let at = instr in
  let arg i = Llvm.operand instr i in
  let fmt_of v = fmt_of_type st (Llvm.type_of v) in
  match Llvm.instr_opcode instr with
  | (FAdd | FSub | FMul | FDiv | FRem) as op ->
      let fmt = fmt_of instr in
      operands st env at
        [ arg 0; arg 1 ]
        (function
          | [ a; b ] -> (
              let r f = k (rounded st (fun rm -> fp_op (f rm) fmt [ a; b ])) in
              match op with
              | FAdd -> r (fun rm -> Add rm)
              | FSub -> r (fun rm -> Sub rm)
              | FMul -> r (fun rm -> Mul rm)
              | FDiv -> r (fun rm -> Div rm)
              | _ -> k (fp_fmod fmt a b))
          | _ -> assert false)
  | FNeg ->
      operand st env at (arg 0) (fun a -> k (fp_op Neg (fmt_of instr) [ a ]))
  | FCmp -> (
      let fmt = fmt_of (arg 0) in
      match Llvm.fcmp_predicate instr with
      | None -> unknown at "an fcmp without a predicate"
      | Some pred ->
          operands st env at
            [ arg 0; arg 1 ]
            (function
              | [ a; b ] -> k (bool_of_fmla (fcmp_formula fmt pred a b))
              | _ -> assert false))
  | FPExt | FPTrunc ->
      operand st env at (arg 0) (fun a ->
          k
            (rounded st (fun rm ->
                 T_fp.mk_fpconv (ToFP (fmt_of (arg 0), fmt_of instr, rm)) a)))
  | (SIToFP | UIToFP) as op -> (
      let x = arg 0 in
      let m = width st x in
      let fmt = fmt_of instr in
      operand st env at x @@ fun a ->
      if m = 1 then
        (* an i1 is 0 or 1 unsigned and 0 or -1 signed *)
        k
          (T_bool.ifte (fmla_of_bool a)
             (fp_pow2 fmt ~neg:(op = SIToFP) 0)
             (fp_zero fmt))
      else
        match st.mode with
        | Bv ->
            k
              (rounded st (fun rm ->
                   T_fp.mk_fpconv
                     (if op = SIToFP then OfSBV (m, fmt, rm)
                      else OfUBV (m, fmt, rm))
                     a))
        | Int when st.config.Config.int_reading = Config.Termcomp ->
            (* termCOMP's reading holds a computed value as a member of Z with
               no range, so the conversion rounds that integer itself *)
            let range = range_of st ~wrap:(wraps st) [] x in
            (if op = SIToFP then to_s else to_u) st ~range m a (fun i ->
                k
                  (rounded st (fun rm ->
                       T_fp.mk_fpconv (OfReal (fmt, rm))
                         (T_irb.mk_int_to_real i))))
        | Int ->
            (* The residue modulo 2^m of the holder [a] of an [m]-bit value is
               the value's bit pattern wherever [a] lies in the dual range
               [-2^(m-1), 2^m), which [to_s] and [to_u] assume too, so the
               conversion is the theory's conversion of that pattern, read
               signed or unsigned; an unsigned holder the mathematical reading
               left at or past 2^m is reduced as C reduces the value.  Written
               through [int2bv]
               rather than as [fp.of_real] of [int_to_real] of the integer:
               Z3 5.1.0 answers sat, with a model that does not satisfy them,
               to unsatisfiable formulas that compare a [to_fp] of a
               non-constant integer with [fp.lt] and [fp.gt] under a negation
               (an integer variable x with [not (fp.lt y 2.5 \/ fp.gt y 2.5)]
               for y the float of x), where cvc5 answers unsat; through a
               bit-vector Z3 answers those correctly.  The answer it gave
               turned a safe program's assertion into a reachable one. *)
            k
              (rounded st (fun rm ->
                   T_fp.mk_fpconv
                     (if op = SIToFP then OfSBV (m, fmt, rm)
                      else OfUBV (m, fmt, rm))
                     (T_irb.mk_int_to_bv ~size:(Some m) a))))
  | (FPToSI | FPToUI) as op ->
      let n = width st instr in
      if n = 1 then unknown at "a conversion of a floating-point value to i1";
      let fmt = fmt_of (arg 0) in
      let signed = op = FPToSI in
      operand st env at (arg 0) @@ fun a ->
      let t = fp_op (RoundToIntegral RTZ) fmt [ a ] in
      let fits =
        if signed then
          Formula.mk_and
            (fp_cmp Geq fmt t (fp_pow2 fmt ~neg:true (n - 1)))
            (fp_cmp Lt fmt t (fp_pow2 fmt ~neg:false (n - 1)))
        else
          Formula.mk_and
            (fp_cmp Geq fmt t (fp_zero fmt))
            (fp_cmp Lt fmt t (fp_pow2 fmt ~neg:false n))
      in
      let z = T_irb.mk_real_to_int (T_fp.mk_fpconv (ToRealOrZero fmt) t) in
      let value =
        match st.mode with
        | Bv -> T_irb.mk_int_to_bv ~size:(Some n) z
        | Int -> if signed && wraps st then erem z (pow2 n) else z
      in
      let x = fresh_var st (sort_of_width st n) in
      let xt = Term.mk_var (fst x) (snd x) in
      let range =
        match st.mode with
        | Bv -> fmla_true
        | Int ->
            let lo, hi =
              if signed && not (wraps st) then
                (Z.neg (pow2 (n - 1)), Z.pred (pow2 (n - 1)))
              else (Z.zero, Z.pred (pow2 n))
            in
            Formula.mk_and
              (atom (T_int.mk_geq xt (int_num lo)))
              (atom (T_int.mk_leq xt (int_num hi)))
      in
      Formula.mk_forall [ x ]
        (Formula.mk_imply
           (Formula.mk_and range (Formula.mk_imply fits (Formula.eq xt value)))
           (k xt))
  | BitCast ->
      let n = width st instr in
      operand st env at (arg 0) @@ fun a ->
      if Ir.is_held_float ~floats:st.floats (Llvm.type_of instr) then
        k (float_of_bits st n a)
      else float_bits st at n a k
  | op ->
      unknown at "the instruction %s under the exact float reading"
        (Ir.opcode_name op)

(* The negation of an IEEE literal as a positive formula, or [None] for an
   atom that is not one.  The theory's comparisons are false at NaN, so the
   negation of one is not another comparison and the term language has no
   negated symbol for it; MuVal's backends take only atoms under [and],
   [or] and the quantifiers.  [not (a < b)] is [a >= b] or either operand
   NaN, and [not (fp.eq a b)] is [a < b], [a > b] or a NaN; every float is in
   exactly one of the classes NaN, infinite, zero, normal and subnormal, and
   every float but NaN is either negative or positive ([-0] negative). *)
let fp_negation (a : Atom.t) =
  match a with
  | Atom.App (Predicate.Psym (T_fp.FPCmp (c, fmt)), [ x; y ], _) ->
      let opposite : IeeeFloat.cmp list =
        match c with
        | Lt -> [ Geq ]
        | Leq -> [ Gt ]
        | Gt -> [ Leq ]
        | Geq -> [ Lt ]
        | Eq -> [ Lt; Gt ]
      in
      Some
        (Formula.or_of
           (fp_class IsNaN fmt x :: fp_class IsNaN fmt y
           :: List.map (fun c -> fp_cmp c fmt x y) opposite))
  | Atom.App (Predicate.Psym (T_fp.FPClass (c, fmt)), [ x ], _) ->
      let others : IeeeFloat.cls list =
        match c with
        | IsNegative -> [ IsNaN; IsPositive ]
        | IsPositive -> [ IsNaN; IsNegative ]
        | c ->
            List.filter
              (fun d -> not (IeeeFloat.equal_cls c d))
              [ IsNaN; IsInfinite; IsZero; IsNormal; IsSubnormal ]
      in
      Some (Formula.or_of (List.map (fun d -> fp_class d fmt x) others))
  | _ -> None

(* [phi] in negation normal form with every negated IEEE literal written
   positively ([fp_negation]); equivalent to [phi].  Other negated atoms are
   left as [Formula.nnf_of] leaves them. *)
let positive_fp_literals phi =
  let rec go phi =
    match (phi : Formula.t) with
    | UnaryOp (Not, Atom (a, _), _) -> (
        match fp_negation a with Some f -> f | None -> phi)
    | BinaryOp (And, a, b, _) -> Formula.mk_and (go a) (go b)
    | BinaryOp (Or, a, b, _) -> Formula.mk_or (go a) (go b)
    | Bind (b, ps, f, _) -> Formula.mk_bind b ps (go f)
    | LetFormula (v, srt, d, body, _) ->
        Formula.mk_let_formula v srt d (go body)
    | _ -> phi
  in
  go (Formula.nnf_of phi)

(* A floating-point intrinsic under the exact reading, through [k]: each as
   IEEE 754 defines it, rounding to nearest even where the C function it
   comes from rounds in the current mode ([rint], [nearbyint]).
   [llvm.fmuladd] may fuse or not (LangRef); it is read unfused, as C
   evaluates [a * b + c] without contraction.  [llvm.minnum]/[maxnum] are
   [fp.min]/[fp.max], which return the other operand of a NaN as LangRef
   does and are open on [+0] against [-0] where LangRef lets either be
   returned.  [llvm.minimum]/[maximum] propagate NaN and order [-0] below
   [+0].  [llvm.copysign] reads the sign of its second operand, which the
   theory's NaN does not have, and [llvm.is.fpclass] with exactly one of
   the two NaN classes asks for a distinction the theory's NaN does not
   make: both make the problem inexact, the first taking the sign of a NaN
   as positive and the second any answer at NaN. *)
let float_intrinsic st env instr name (k : Term.t -> Formula.t) =
  let at = instr in
  let has prefix = String.starts_with ~prefix name in
  let nargs = Llvm.num_operands instr - 1 in
  let fmt = fmt_of_type st (Llvm.type_of (Llvm.operand instr 0)) in
  let args = List.init nargs (Llvm.operand instr) in
  if has "llvm.is.fpclass." then
    let mask =
      match Llvm.int64_of_const (Llvm.operand instr 1) with
      | Some m -> Int64.to_int m
      | None -> unknown at "llvm.is.fpclass with a mask that is not a constant"
    in
    let bit i = mask land (1 lsl i) <> 0 in
    operand st env at (Llvm.operand instr 0) @@ fun a ->
    let cls c = fp_class c fmt a in
    let neg = cls IsNegative and pos = cls IsPositive in
    let sel i f = if bit i then [ f ] else [] in
    let nan_part, choice =
      match (bit 0, bit 1) with
      | false, false -> ([], [])
      | true, true -> ([ cls IsNaN ], [])
      | _ ->
          inexact st at
            "llvm.is.fpclass telling a signalling NaN from a quiet one";
          let c = fresh_var st T_bool.SBool in
          ( [
              Formula.mk_and (cls IsNaN)
                (fmla_of_bool (Term.mk_var (fst c) (snd c)));
            ],
            [ c ] )
    in
    let classes =
      nan_part
      @ sel 2 (Formula.mk_and (cls IsInfinite) neg)
      @ sel 3 (Formula.mk_and (cls IsNormal) neg)
      @ sel 4 (Formula.mk_and (cls IsSubnormal) neg)
      @ sel 5 (Formula.mk_and (cls IsZero) neg)
      @ sel 6 (Formula.mk_and (cls IsZero) pos)
      @ sel 7 (Formula.mk_and (cls IsSubnormal) pos)
      @ sel 8 (Formula.mk_and (cls IsNormal) pos)
      @ sel 9 (Formula.mk_and (cls IsInfinite) pos)
    in
    forall_vars choice (k (bool_of_fmla (Formula.or_of classes)))
  else
    operands st env at args @@ fun ts ->
    let unary op =
      match ts with
      | [ a ] -> k (fp_op op fmt [ a ])
      | _ -> unknown at "%s with %d operands" name nargs
    in
    let unary_rounded op =
      match ts with
      | [ a ] -> k (rounded st (fun rm -> fp_op (op rm) fmt [ a ]))
      | _ -> unknown at "%s with %d operands" name nargs
    in
    let binary f =
      match ts with
      | [ a; b ] -> k (f a b)
      | _ -> unknown at "%s with %d operands" name nargs
    in
    if has "llvm.fabs." then unary Abs
    else if has "llvm.sqrt." then unary_rounded (fun rm -> Sqrt rm)
    else if has "llvm.floor." then unary (RoundToIntegral RTN)
    else if has "llvm.ceil." then unary (RoundToIntegral RTP)
    else if has "llvm.trunc." then unary (RoundToIntegral RTZ)
    else if has "llvm.roundeven." then unary (RoundToIntegral RNE)
    else if has "llvm.round." then unary (RoundToIntegral RNA)
    else if has "llvm.rint." || has "llvm.nearbyint." then
      unary_rounded (fun rm -> RoundToIntegral rm)
    else if has "llvm.fma." then
      match ts with
      | [ a; b; c ] ->
          k (rounded st (fun rm -> fp_op (Fma rm) fmt [ a; b; c ]))
      | _ -> unknown at "%s with %d operands" name nargs
    else if has "llvm.fmuladd." then
      match ts with
      | [ a; b; c ] ->
          k
            (rounded st (fun rm ->
                 fp_op (Add rm) fmt [ fp_op (Mul rm) fmt [ a; b ]; c ]))
      | _ -> unknown at "%s with %d operands" name nargs
    else if has "llvm.minnum." then binary (fun a b -> fp_op Min fmt [ a; b ])
    else if has "llvm.maxnum." then binary (fun a b -> fp_op Max fmt [ a; b ])
    else if has "llvm.minimum." || has "llvm.maximum." then
      let lower = has "llvm.minimum." in
      binary (fun a b ->
          let nan t = fp_class IsNaN fmt t in
          let first, second =
            if lower then (fp_cmp Lt fmt a b, fp_cmp Lt fmt b a)
            else (fp_cmp Gt fmt a b, fp_cmp Gt fmt b a)
          in
          (* equal operands: the same value, or zeros of either sign *)
          let tie =
            if lower then T_bool.ifte (fp_class IsNegative fmt a) a b
            else T_bool.ifte (fp_class IsNegative fmt a) b a
          in
          T_bool.ifte
            (Formula.mk_or (nan a) (nan b))
            (fp_nan fmt)
            (T_bool.ifte first a (T_bool.ifte second b tie)))
    else if has "llvm.copysign." then (
      inexact st at "llvm.copysign (the sign of a NaN is not kept)";
      binary (fun a b ->
          let mag = fp_op Abs fmt [ a ] in
          T_bool.ifte (fp_class IsNegative fmt b) (fp_op Neg fmt [ mag ]) mag))
    else unknown at "the intrinsic %s under the exact float reading" name

(* A call of a function of C's math library (Scope.libm), through [k] with
   its result.  Under the havoc reading the result is an arbitrary value of
   its sort, as a floating-point intrinsic's is, and a classification an
   arbitrary int, which makes the problem inexact.  Under the exact reading
   an exact function is its IEEE 754 operation; an approximate one is any
   value of the type within the function's bounds, which makes the problem
   inexact (a NO may rest on a value the library never returns); a
   classification is the int glibc returns, except that [__signbit] of a
   NaN reads a sign the theory's NaN does not have, which makes the problem
   inexact as [llvm.copysign] does. *)
let libm_call st env instr name (reading : Scope.libm) (k : Term.t -> Formula.t) =
  let at = instr in
  let fresh sort f =
    let x = fresh_var st sort in
    let xt = Term.mk_var (fst x) (snd x) in
    Formula.mk_forall [ x ] (f xt)
  in
  let classify = match reading with Libm_classify _ -> true | _ -> false in
  (* an int result: in Int mode its holder must lie in the type's range (a
     later wrap would otherwise turn a nonzero holder such as 2^32 into 0),
     signed or, under a wrapping reading, unsigned *)
  let int_result n f =
    fresh (sort_of_width st n) @@ fun r ->
    match st.mode with
    | Bv -> f r
    | Int ->
        let lo, hi =
          if wraps st then (Z.zero, Z.pred (pow2 n))
          else (Z.neg (pow2 (n - 1)), Z.pred (pow2 (n - 1)))
        in
        Formula.mk_imply
          (Formula.mk_and
             (atom (T_int.mk_geq r (int_num lo)))
             (atom (T_int.mk_leq r (int_num hi))))
          (f r)
  in
  if not (exact_floats st) then
    if classify then begin
      inexact st at (Printf.sprintf "%s of a floating-point value" name);
      int_result (width st instr) k
    end
    else fresh (sort_of_width st (width st instr)) k
  else
    match reading with
    | Libm_exact intrinsic -> float_intrinsic st env instr intrinsic k
    | Libm_fmod | Libm_remainder | Libm_fdim -> (
        let fmt = fmt_of_type st (Llvm.type_of instr) in
        operands st env at [ Llvm.operand instr 0; Llvm.operand instr 1 ] @@ function
        | [ a; b ] -> (
            match reading with
            | Libm_fmod -> k (fp_fmod fmt a b)
            | Libm_remainder -> k (fp_op IeeeFloat.Rem fmt [ a; b ])
            | _ ->
                let nan t = fp_class IeeeFloat.IsNaN fmt t in
                k
                  (T_bool.ifte
                     (Formula.mk_or (nan a) (nan b))
                     (fp_nan fmt)
                     (T_bool.ifte (fp_cmp Gt fmt a b)
                        (rounded st (fun rm ->
                             fp_op (IeeeFloat.Sub rm) fmt [ a; b ]))
                        (fp_zero fmt))))
        | _ -> unknown at "%s with other than two operands" name)
    | Libm_approximate { arity; lo; hi; finite_only } ->
        inexact st at
          (Printf.sprintf "%s (its result is any value within its bounds)" name);
        let fmt = fmt_of_type st (Llvm.type_of instr) in
        operands st env at (List.init arity (Llvm.operand instr)) @@ fun args ->
        fresh (sort_of_value st instr) @@ fun r ->
        let bound c z =
          fp_cmp c fmt r (T_fp.mk_fp_of_rational fmt IeeeFloat.RNE (Q.of_int z))
        in
        let within =
          Formula.and_of
            (Option.to_list (Option.map (bound IeeeFloat.Geq) lo)
            @ Option.to_list (Option.map (bound IeeeFloat.Leq) hi))
        in
        let unbounded =
          List.concat_map
            (fun a ->
              fp_class IeeeFloat.IsNaN fmt a
              :: (if finite_only then [ fp_class IeeeFloat.IsInfinite fmt a ] else []))
            args
        in
        let range =
          if lo = None && hi = None then fmla_true
          else Formula.or_of (unbounded @ [ within ])
        in
        Formula.mk_imply range (k r)
    | Libm_classify c ->
        let n = width st instr in
        let num z =
          match st.mode with
          | Int -> int_num (if wraps st then Z.erem z (pow2 n) else z)
          | Bv -> bv_num n z
        in
        let fmt = fmt_of_type st (Llvm.type_of (Llvm.operand instr 0)) in
        operand st env at (Llvm.operand instr 0) @@ fun a ->
        let is cls = fp_class cls fmt a in
        let ite f x y = T_bool.ifte f x y in
        let num_i i = num (Z.of_int i) in
        (match c with
        | Is_nan -> k (ite (is IsNaN) (num_i 1) (num_i 0))
        | Is_inf -> k (ite (is IsInfinite) (ite (is IsNegative) (num_i (-1)) (num_i 1)) (num_i 0))
        | Is_finite -> k (ite (Formula.mk_or (is IsNaN) (is IsInfinite)) (num_i 0) (num_i 1))
        | Fp_classify ->
            k
              (ite (is IsNaN) (num_i 0)
                 (ite (is IsInfinite) (num_i 1)
                    (ite (is IsZero) (num_i 2) (ite (is IsSubnormal) (num_i 3) (num_i 4)))))
        | Sign_bit ->
            inexact st at (Printf.sprintf "%s (the sign of a NaN is not kept)" name);
            int_result n @@ fun r ->
            let zero = atom (T_bool.mk_eq r (num_i 0)) in
            Formula.mk_imply
              (Formula.mk_and
                 (Formula.mk_imply (is IsNegative) (Formula.mk_neg zero))
                 (Formula.mk_imply (Formula.mk_neg (is IsNegative)) zero))
              (k r))

(* -- Calls and memory --------------------------------------------------- *)

let nondet_range st at name n x =
  match st.mode with
  | Bv -> (
      (* As in Int mode, the range is the C type's, which the name gives,
         where the IR result is wider than that type (a [char] nondet
         declared as returning [int], or a [_Bool] one as returning [i8]):
         read at the IR width st alone, the value could leave the type's range,
         and a check of that range would be reached by an execution the
         program does not have. *)
      let pointer_bits = 8 * Llvm_target.DataLayout.pointer_size st.layout in
      let size = sz n in
      let c_type =
        if String.starts_with ~prefix:Scope.nondet_prefix name then
          (Scope.nondet_signedness name, Scope.nondet_bits ~pointer_bits name)
        else (None, None)
      in
      match c_type with
      | _, Some 1 when n > 1 ->
          atom (T_bv.mk_bvleq ~size ~signed:(Some false) x (bv_num n Z.one))
      | Some true, Some b when b > 1 && b < n ->
          Formula.mk_and
            (atom
               (T_bv.mk_bvgeq ~size ~signed:(Some true) x
                  (bv_num n (Z.neg (pow2 (b - 1))))))
            (atom
               (T_bv.mk_bvleq ~size ~signed:(Some true) x
                  (bv_num n (Z.pred (pow2 (b - 1))))))
      | Some false, Some b when b > 1 && b < n ->
          atom
            (T_bv.mk_bvleq ~size ~signed:(Some false) x
               (bv_num n (Z.pred (pow2 b))))
      | _ -> fmla_true)
  | Int -> (
      let signed =
        if String.starts_with ~prefix:Scope.uninit_marker_prefix name then
          (* an uninitialised variable: a value of its C type.  The readings
             with conversions hold it as a signed representative, which the
             conversion at its use reads as the C value; termCOMP's reading
             has none, so an unsigned variable is drawn from the unsigned
             range *)
          Some
            (not
               (st.config.Config.int_reading = Config.Termcomp
               && Ir.unsigned_marker ~prefix:Scope.uninit_marker_prefix name))
        else nondet_signedness name
      in
      match signed with
      (* termCOMP's reading: a value whose type the name does not give is
         any integer *)
      | None when st.config.Config.int_reading = Config.Termcomp -> fmla_true
      | None -> unknown at "%s: its range is not known in Int mode" name
      | Some s ->
          (* The range is the C type's, which the name gives: the result may
             be wider in the IR than that type (SemanticAugmentor declares
             __VERIFIER_nondet_int as returning long long), and a range from
             the IR type would let it leave int's. *)
          let pointer_bits =
            8 * Llvm_target.DataLayout.pointer_size st.layout
          in
          let bits =
            if not (String.starts_with ~prefix:Scope.nondet_prefix name) then n
            else
              match Scope.nondet_bits ~pointer_bits name with
              | Some b when b < n || b = 1 -> b
              | _ -> n
          in
          let lo, hi =
            if bits = 1 then (Z.zero, Z.one)
            else if s then (Z.neg (pow2 (bits - 1)), Z.pred (pow2 (bits - 1)))
            else (Z.zero, Z.pred (pow2 bits))
          in
          let geq_lo = atom (T_int.mk_geq x (int_num lo))
          and leq_hi = atom (T_int.mk_leq x (int_num hi)) in
          (* termCOMP's reading too: its rules keep arithmetic on
             mathematical integers but give an undeclared function "a
             non-deterministic value according to the function's return
             type", with a size per type, so the value is in its type's
             range -- unless the configuration reads such a value as any
             integer ([Unconstrained]); a [_Bool] stays 0 or 1 *)
          if
            st.config.Config.int_reading = Config.Termcomp
            && st.config.Config.nondet_range = Config.Unconstrained
            && bits > 1
          then fmla_true
          else Formula.mk_and geq_lo leq_hi)

(* -- Memory ---------------------------------------------------- *)

(* Indices into a component: [Int] in Int mode, 64-bit vectors in BV mode
   (getelementptr's indices are sign-extended to the index width). *)
let index_width = 64

let index_sort st =
  match st.mode with Int -> T_int.SInt | Bv -> T_bv.SBV (Some index_width)

let idx_num st z =
  match st.mode with Int -> int_num z | Bv -> bv_num index_width z

let idx_add st a b =
  match st.mode with
  | Int -> T_int.mk_add a b
  | Bv -> T_bv.mk_bvadd ~size:(sz index_width) a b

let idx_sub st a b =
  match st.mode with
  | Int -> T_int.mk_sub a b
  | Bv -> T_bv.mk_bvsub ~size:(sz index_width) a b

let idx_scale st a k =
  if Z.equal k Z.one then a
  else
    match st.mode with
    | Int -> T_int.mk_mul a (int_num k)
    | Bv -> T_bv.mk_bvmul ~size:(sz index_width) a (bv_num index_width k)

let idx_lt st a b =
  match st.mode with
  | Int -> atom (T_int.mk_lt a b)
  | Bv -> atom (T_bv.mk_bvlt ~size:(sz index_width) ~signed:(Some true) a b)

let idx_le st a b = Formula.mk_neg (idx_lt st b a)

(* A position along one array dimension, in elements: a constant plus a
   sum of index terms. *)
type index = { off : Z.t; terms : Term.t list }

let const_index z = { off = z; terms = [] }
let is_zero_index i = Z.equal i.off Z.zero && i.terms = []
let add_index a b = { off = Z.add a.off b.off; terms = a.terms @ b.terms }

let scale_index st i k =
  if Z.equal k Z.one then i
  else
    {
      off = Z.mul i.off k;
      terms = List.map (fun t -> idx_scale st t k) i.terms;
    }

let index_term st i =
  match i.terms with
  | [] -> idx_num st i.off
  | t :: rest ->
      let sum = List.fold_left (idx_add st) t rest in
      if Z.equal i.off Z.zero then sum else idx_add st sum (idx_num st i.off)

(* The arrays a Ptr2Arr keeps the heap and address-taken objects in, whose
   declared length only gives the C program room: the old Ptr2Arr's
   [memoryK] (or [memory<N>]) and the new one's region arrays [p2a_mem<N>],
   possibly followed by [_<M>] where the input already used the name.  They
   are read as unbounded arrays, with no bounds condition: the bounds of a
   block inside them are the C level's to check, which the new Ptr2Arr does
   in its safety modes. *)
let is_memoryk name =
  let digits s = s <> "" && String.for_all (fun c -> c >= '0' && c <= '9') s in
  let after prefix =
    String.sub name (String.length prefix)
      (String.length name - String.length prefix)
  in
  (String.starts_with ~prefix:"memory" name
  &&
  let rest = after "memory" in
  rest = "K" || digits rest)
  || String.starts_with ~prefix:"p2a_mem" name
     &&
     match String.split_on_char '_' (after "p2a_mem") with
     | [ k ] -> digits k
     | [ k; m ] -> digits k && digits m
     | _ -> false

(* The tables the new Ptr2Arr keeps beside region array [p2a_mem<N>] and
   indexes by the same cell index: [p2a_mem<N>__<what>] (the block table
   [__kind], [__blen], [__freed], the shadow [__base], [__len], the flags),
   possibly followed by [_<M>]. Their declared length is the region's, so
   when the region is read as unbounded they must be too: with a bounds
   condition on them, the allocator's write of a block's entry past the
   declared length stops the execution, and a program that allocates without
   bound (a non-terminating recursion that mallocs) looks terminating. They
   get no bounds condition but are otherwise ordinary globals (not kept
   global by localisation, not seen by the hoisting as memory). *)
let is_region_table name =
  let digits s = s <> "" && String.for_all (fun c -> c >= '0' && c <= '9') s in
  String.starts_with ~prefix:"p2a_mem" name
  &&
  let rest = String.sub name 7 (String.length name - 7) in
  let i = ref 0 in
  while !i < String.length rest && rest.[!i] >= '0' && rest.[!i] <= '9' do
    incr i
  done;
  digits (String.sub rest 0 !i)
  && String.length rest > !i + 2
  && String.sub rest !i 2 = "__"

let describe_type ty =
  match (Llvm.classify_type ty, Llvm.struct_name ty) with
  | Struct, Some name when Ir.is_union ty -> Printf.sprintf "the union %s" name
  | Struct, Some name -> Printf.sprintf "the struct %s" name
  | _ -> Printf.sprintf "a value of type %s" (Llvm.string_of_lltype ty)

(* The object a pointer is rooted at: an [alloca] or a global, through
   getelementptr chains. *)
let rec root_of p =
  match Llvm.classify_value p with
  | Instruction Alloca | GlobalVariable -> Some p
  | Argument when Ir.struct_param_of_arg p <> None -> Some p
  | Instruction GetElementPtr -> root_of (Llvm.operand p 0)
  | ConstantExpr when Llvm.constexpr_opcode p = GetElementPtr ->
      root_of (Llvm.operand p 0)
  | _ -> None

(* clang writes a large array whose initialiser is mostly zeros as a
   global of a struct type, its explicit elements as fields of the element
   type followed by an array of the zeros ([static char a[1048576] = {1}]
   is [<{ i8, [1048575 x i8] }>]), while the code indexes it as the array
   it is in C.  Such a struct, every field the integer type [t] or an array
   of it with no byte between them, is read as [n] elements of [t];
   [array_image ty] is [Some (t, starts)], [starts] each field's first
   element, and [None] for any other type. *)
let array_image st ty =
  if Llvm.classify_type ty <> Llvm.TypeKind.Struct || Ir.is_union ty
     || Llvm.is_opaque ty
  then None
  else
    let fields = Array.to_list (Ir.struct_element_types ty) in
    let base f =
      match Llvm.classify_type f with
      | Llvm.TypeKind.Array -> (Llvm.element_type f, Llvm.array_length f)
      | _ -> (f, 1)
    in
    match fields with
    | [] | [ _ ] -> None
    | f0 :: _ ->
        let t, _ = base f0 in
        let size = Memory.size st.layout t in
        if Llvm.classify_type t <> Llvm.TypeKind.Integer then None
        else
          let rec go i n starts = function
            | [] -> Some (List.rev starts, n)
            | f :: rest ->
                let tf, k = base f in
                if
                  tf != t
                  || Memory.field_offset st.layout ty i
                     <> Int64.mul (Int64.of_int n) size
                then None
                else go (i + 1) (n + k) (n :: starts) rest
          in
          match go 0 0 [] fields with
          | Some (starts, n)
            when Memory.size st.layout ty = Int64.mul (Int64.of_int n) size ->
              Some (t, n, starts)
          | _ -> None

let object_of st at p =
  match Hashtbl.find_opt st.objects p with
  | Some o -> o
  | None ->
      let local = Llvm.classify_value p <> GlobalVariable in
      let name = Printf.sprintf "m%d" (Hashtbl.length st.objects) in
      let elem, count, name =
        match Llvm.classify_value p with
        | GlobalVariable ->
            let ty = Ir.global_value_type p in
            let ty =
              match array_image st ty with
              | Some (t, n, _) -> Llvm.array_type t n
              | None -> ty
            in
            (ty, Some 1, global_name (Llvm.value_name p))
        | Argument -> (
            (* a struct passed by value or a result slot: the
               callee's own object, started from the caller's values *)
            match Ir.struct_param_of_arg p with
            | Some (Byval ty | Sret ty) -> (ty, Some 1, name)
            | None -> unknown at "a pointer parameter")
        | _ -> (
            match Llvm.int64_of_const (Llvm.operand p 0) with
            | Some n -> (Ir.allocated_type p, Some (Int64.to_int n), name)
            | None -> (Ir.allocated_type p, None, name))
      in
      let comps =
        match Memory.components ~floats:st.floats elem with
        | comps -> comps
        | exception Memory.Unsupported ty ->
            unknown at "%s in memory" (describe_type ty)
      in
      let comps =
        List.map
          (fun (c : Memory.comp) ->
            let cname =
              String.concat "_" (name :: List.map string_of_int c.path)
            in
            let carray = count <> Some 1 || c.dims <> [] in
            let leaf = sort_of_leaf st ~float:c.float c.width in
            let csort =
              if carray then T_array.mk_array_sort (index_sort st) leaf
              else leaf
            in
            let key =
              if local then
                let id = comp_base + Hashtbl.length st.comp_ids in
                Some id
              else None
            in
            let cv = { cname; comp = c; carray; leaf; csort; key } in
            Option.iter (fun id -> Hashtbl.add st.comp_ids id cv) key;
            cv)
          comps
      in
      let vlen =
        if count <> None then None
        else
          let id = comp_base + Hashtbl.length st.comp_ids in
          let cv =
            {
              cname = name ^ "_len";
              comp =
                {
                  Memory.path = [];
                  width = index_width;
                  dims = [];
                  float = false;
                };
              carray = false;
              leaf = index_sort st;
              csort = index_sort st;
              key = Some id;
            }
          in
          Hashtbl.add st.comp_ids id cv;
          Some cv
      in
      let o =
        {
          ovalue = p;
          elem;
          count;
          comps;
          vlen;
          memoryk =
            ((not local)
            &&
            let name = Llvm.value_name p in
            is_memoryk name || is_region_table name);
        }
      in
      Hashtbl.add st.objects p o;
      o

let comp_ids o =
  List.filter_map (fun cv -> cv.key) (o.comps @ Option.to_list o.vlen)

let comp_get env cv =
  match cv.key with
  | Some id -> (
      match IntMap.find_opt id env.vals with
      | Some t -> t
      | None ->
          Outcome.stop
            (Internal_error
               (Printf.sprintf "the component %s has no value on this path"
                  cv.cname)))
  | None -> (
      match SMap.find_opt cv.cname env.globs with
      | Some t -> t
      | None ->
          Outcome.stop
            (Internal_error
               (Printf.sprintf
                  "the global component %s is not passed to this point" cv.cname))
      )

let comp_set env cv t =
  match cv.key with
  | Some id -> { env with vals = IntMap.add id t env.vals }
  | None -> { env with globs = SMap.add cv.cname t env.globs }

let component at o path =
  match List.find_opt (fun cv -> cv.comp.path = path) o.comps with
  | Some cv -> cv
  | None -> unknown at "an access to part of a value"

(* The position of a leaf in its component: the outer index (which of the
   [count] values), then one index per array on its path, missing inner
   ones being 0, combined row-major. *)
let linear st cv levels =
  let dims = cv.comp.dims in
  let missing = 1 + List.length dims - List.length levels in
  match levels @ List.init missing (fun _ -> const_index Z.zero) with
  | outer :: inner ->
      List.fold_left2
        (fun acc d i -> add_index (scale_index st acc (Z.of_int d)) i)
        outer dims inner
  | [] -> assert false

(* The number of leaves of a component in the whole object. *)
let total o cv = Option.map (fun n -> n * Memory.count cv.comp) o.count

(* The bounds condition of an access to leaves [lo, lo + n) of a component
   (over the whole object, on arrays other than memoryK). *)
let bounds st env o cv lo n =
  if (not cv.carray) || o.memoryk || not st.config.Config.bounds_conditions then
    fmla_true
  else
    let t =
      match (total o cv, o.vlen) with
      | Some k, _ -> idx_num st (Z.of_int k)
      | None, Some len ->
          idx_scale st (comp_get env len) (Z.of_int (Memory.count cv.comp))
      | None, None -> assert false
    in
    Formula.mk_and
      (idx_le st (idx_num st Z.zero) lo)
      (idx_le st (idx_add st lo n) t)

(* Whether an object can hold a value drawn arbitrarily.  Not a defined
   integer variable that is global, starts as a value (no [undef]) and is
   never made arbitrary (no [__p2a_arbitrary_<name>] in the module): every
   value it holds is then one the program computed and stored, a holder.
   Everything else may: a local (arbitrary until written), a region array, a
   global only declared, an aggregate (a copy moves cells as they are). *)
let may_hold_drawn o =
  let v = o.ovalue in
  not
    (Llvm.classify_value v = GlobalVariable
    && (not (Llvm.is_declaration v))
    && Ir.is_integer o.elem && o.count = Some 1
    && (match Llvm.global_initializer v with
      | Some c -> Llvm.classify_value c <> UndefValue
      | None -> false)
    && Llvm.lookup_function
         ("__p2a_arbitrary_" ^ Llvm.value_name v)
         (Llvm.global_parent v)
       = None)

(* [rest] under the premise that each leaf read from [o], [(cv, t)], is a
   holder of its width ([holder_premise]), where [o] may hold a value drawn
   arbitrarily ([may_hold_drawn]). *)
let read_holders st o leaves rest =
  if not (may_hold_drawn o) then rest
  else
    List.fold_right
      (fun ((cv : cvar), t) rest ->
        holder_premise st ~width:cv.comp.Memory.width
          ~float:cv.comp.Memory.float t rest)
      leaves rest

(* A component's value: a constant global's from its initialiser, any
   other's from the state. *)
let comp_value st env cv =
  match Hashtbl.find_opt st.consts cv.cname with
  | Some t -> t
  | None -> comp_get env cv

let read st env at o cv idx =
  let get = comp_value st in
  if cv.carray then
    let i = index_term st idx in
    ( T_array.mk_select (index_sort st) cv.leaf (get env cv) i,
      bounds st env o cv i (idx_num st Z.one) )
  else (
    if not (is_zero_index idx) then
      unknown at "an access beyond the variable %s" cv.cname;
    (get env cv, fmla_true))

let write st env at o cv idx value =
  if Hashtbl.mem st.consts cv.cname then
    unknown at "a write into the constant %s" cv.cname;
  if cv.carray then
    let i = index_term st idx in
    ( comp_set env cv
        (T_array.mk_store (index_sort st) cv.leaf (comp_get env cv) i value),
      bounds st env o cv i (idx_num st Z.one) )
  else (
    if not (is_zero_index idx) then
      unknown at "an access beyond the variable %s" cv.cname;
    (comp_set env cv value, fmla_true))

(* Whether the term [t] has more than [limit] nodes, counting it as a tree
   but stopping once past [limit]: a term is shared in memory, so its tree
   can be far larger than the value built. *)
let exceeds limit t =
  let n = ref 0 in
  let exception Past in
  let rec go = function
    | Term.Var _ -> tick ()
    | Term.FunApp (_, args, _) ->
        tick ();
        List.iter go args
    | Term.LetTerm (_, _, def, body, _) ->
        go def;
        go body
  and tick () =
    incr n;
    if !n > limit then raise Past
  in
  match go t with () -> false | exception Past -> true

(* The rest [k] of a store into the components [cvs], each array component
   whose value is a term of more than [name_limit] nodes first named: [forall
   m. m = t => k(env with m for t)].  A load of [w] bytes reads the array [w]
   times, so the term of a value loaded and stored back holds [w] copies of
   the array's; named, each copy is the variable [m]. *)
let name_large st cvs k env =
  match st.config.Config.name_limit with
  | None -> k env
  | Some limit ->
      let rec go env seen = function
        | [] -> k env
        | (cv : cvar) :: rest when (not cv.carray) || List.memq cv seen ->
            go env seen rest
        | cv :: rest ->
            let t = comp_get env cv in
            if exceeds limit t then
              let ((x, sort) as m) = fresh_var st (Term.sort_of t) in
              let mt = Term.mk_var x sort in
              Formula.mk_forall [ m ]
                (Formula.mk_imply
                   (atom (T_bool.mk_eq mt t))
                   (go (comp_set env cv mt) (cv :: seen) rest))
            else go env (cv :: seen) rest
      in
      go env [] cvs

(* -- Addresses as byte offsets -- *)

(* A byte offset into an object: a constant plus terms, each an index
   times its stride in bytes. *)
type bytes = { bc : int64; bterms : (Term.t * int64) list }

let as_index st env at v k =
  operand st env at v @@ fun t ->
  let n = width st v in
  match st.mode with
  | Int -> to_s st ~range:(range_of st ~wrap:(wraps st) [] v) n t k
  | Bv when n < index_width ->
      k (T_bv.mk_bvsext ~size:(sz n) (index_width - n) t)
  | Bv when n = index_width -> k t
  | Bv -> unknown at "an index wider than %d bits" index_width

let add_stride st env at b v stride k =
  match (Llvm.classify_value v, Llvm.int64_of_const v) with
  | ConstantInt, Some c -> k { b with bc = Int64.add b.bc (Int64.mul c stride) }
  | _ ->
      as_index st env at v (fun t ->
          k { b with bterms = b.bterms @ [ (t, stride) ] })

let gep_bytes st env at gep b k =
  let n = Llvm.num_operands gep in
  let rec go i ty b =
    if i >= n then k b
    else
      let v = Llvm.operand gep i in
      match Llvm.classify_type ty with
      | Struct -> (
          match Llvm.int64_of_const v with
          | Some f ->
              let f = Int64.to_int f in
              go (i + 1)
                (Ir.struct_element_types ty).(f)
                {
                  b with
                  bc = Int64.add b.bc (Memory.field_offset st.layout ty f);
                }
          | None -> unknown at "a variable struct field")
      | Array ->
          let e = Llvm.element_type ty in
          add_stride st env at b v (Memory.size st.layout e) (go (i + 1) e)
      | _ -> unknown at "a getelementptr into %s" (describe_type ty)
  in
  let source = Ir.gep_source_element_type gep in
  add_stride st env at b (Llvm.operand gep 1)
    (Memory.size st.layout source)
    (go 2 source)

(* The object an address points into, and the byte offset. *)
let rec address st env at p k =
  let through_gep () =
    address st env at (Llvm.operand p 0) (fun (o, b) ->
        gep_bytes st env at p b (fun b -> k (o, b)))
  in
  match Llvm.classify_value p with
  | Instruction Alloca | GlobalVariable ->
      k (object_of st at p, { bc = 0L; bterms = [] })
  | Argument when Ir.struct_param_of_arg p <> None ->
      k (object_of st at p, { bc = 0L; bterms = [] })
  | Instruction GetElementPtr -> through_gep ()
  | ConstantExpr when Llvm.constexpr_opcode p = GetElementPtr -> through_gep ()
  | _ -> unknown at "an access through a pointer whose target is not tracked"

(* -- From byte offsets back to leaves -- *)

type cursor = {
  ty : Llvm.lltype;
  path : int list;
  levels : index list;
  cbc : int64;
  cterms : (Term.t * int64) list;
}

let floor_div a b =
  let q = Int64.div a b in
  if Int64.rem a b < 0L then Int64.pred q else q

(* Selects an element of an array of [elem]: the terms whose stride is the
   element size or a multiple of it choose it, the others are left for the
   arrays inside (an index stays within its array: out of bounds is UB). *)
let enter_element st at cur elem =
  let s = Memory.size st.layout elem in
  if s = 0L then unknown at "an access into a value of size 0";
  let mine, rest = List.partition (fun (_, k) -> k >= s) cur.cterms in
  let q = floor_div cur.cbc s in
  let idx =
    List.fold_left
      (fun acc (e, k) ->
        if Int64.rem k s <> 0L then
          unknown at "an index whose stride is not a whole number of elements";
        add_index acc
          (scale_index st
             { off = Z.zero; terms = [ e ] }
             (Z.of_int64 (Int64.div k s))))
      (const_index (Z.of_int64 q))
      mine
  in
  {
    ty = elem;
    path = cur.path;
    levels = cur.levels @ [ idx ];
    cbc = Int64.sub cur.cbc (Int64.mul q s);
    cterms = rest;
  }

let enter_field st cur =
  let fields = Ir.struct_element_types cur.ty in
  let rec find i =
    if i >= Array.length fields then None
    else
      let off = Memory.field_offset st.layout cur.ty i in
      if
        off <= cur.cbc
        && cur.cbc < Int64.add off (Memory.size st.layout fields.(i))
      then
        Some
          {
            cur with
            ty = fields.(i);
            path = cur.path @ [ i ];
            cbc = Int64.sub cur.cbc off;
          }
      else find (i + 1)
  in
  find 0

let outer_cursor st at o (b : bytes) =
  enter_element st at
    { ty = o.elem; path = []; levels = []; cbc = b.bc; cterms = b.bterms }
    o.elem

(* The leaves an access of [w] bytes covers: component, index, bit position
   in the accessed value, width. *)
let pieces st at o (b : bytes) ~w =
  let fits c = Int64.add c.cbc w <= Memory.size st.layout c.ty in
  let rec descend cur =
    match Llvm.classify_type cur.ty with
    | Array ->
        let c = enter_element st at cur (Llvm.element_type cur.ty) in
        if fits c then descend c else (c, true)
    | Struct when Ir.is_sync_union cur.ty -> (cur, false)
    | Struct -> (
        match enter_field st cur with
        | Some c when fits c -> descend c
        | _ -> (cur, false))
    | _ -> (cur, false)
  in
  let start = outer_cursor st at o b in
  let cur, span = if fits start then descend start else (start, true) in
  if cur.cterms <> [] then
    unknown at "an access at a position that is not a field";
  let s = Memory.size st.layout cur.ty in
  let lo = cur.cbc and hi = Int64.add cur.cbc w in
  let leaves j =
    let shift = Int64.mul (Int64.of_int j) s in
    match
      Memory.leaves_in ~floats:st.floats st.layout cur.ty
        ~lo:(Int64.sub lo shift) ~hi:(Int64.sub hi shift)
    with
    | leaves -> List.map (fun l -> (j, l)) leaves
    | exception Memory.Partial -> unknown at "an access to part of an integer"
    | exception Memory.Unsupported ty ->
        unknown at "%s in memory" (describe_type ty)
  in
  let elements =
    if span then Int64.to_int (floor_div (Int64.pred hi) s) + 1 else 1
  in
  List.concat_map
    (fun (j, (suffix, inner, off, bits)) ->
      let cv = component at o (cur.path @ suffix) in
      let levels =
        match List.rev cur.levels with
        | last :: before when span ->
            List.rev before @ [ add_index last (const_index (Z.of_int j)) ]
        | _ -> cur.levels
      in
      let idx =
        linear st cv
          (levels @ List.map (fun i -> const_index (Z.of_int64 i)) inner)
      in
      let pos = Int64.sub (Int64.add off (Int64.mul (Int64.of_int j) s)) lo in
      [ (cv, idx, 8 * Int64.to_int pos, bits) ])
    (List.concat (List.init elements leaves))

(* The unsigned values of terms, through [k]. *)
let to_u_all st parts k =
  let rec go acc = function
    | [] -> k (List.rev acc)
    | (n, t) :: rest ->
        to_u st ~range:no_range n t (fun t' -> go (t' :: acc) rest)
  in
  go [] parts

(* A value of [n] bits made of the leaves [parts] (bit position, width,
   term).  Bits no part covers (padding) are arbitrary: each gap is
   a fresh value.  Int mode writes the value arithmetically, exact in the
   dual range. *)
let compose st at n parts k =
  if List.exists (fun (_, w, _) -> w = 1) parts then
    unknown at "an i1 inside a wider access";
  let parts = List.sort (fun (a, _, _) (b, _, _) -> compare a b) parts in
  let gaps =
    let rec go pos acc = function
      | [] -> List.rev (if pos < n then (pos, n - pos) :: acc else acc)
      | (p, w, _) :: rest ->
          go (p + w) (if p > pos then (pos, p - pos) :: acc else acc) rest
    in
    go 0 [] parts
  in
  let fresh =
    List.map (fun (pos, w) -> (pos, w, fresh_var st (sort_of_width st w))) gaps
  in
  let in_range =
    match st.mode with
    | Bv -> fmla_true
    | Int ->
        Formula.and_of
          (List.map
             (fun (_, w, (x, s)) ->
               let t = Term.mk_var x s in
               Formula.mk_and
                 (atom (T_int.mk_geq t (T_int.zero ())))
                 (atom (T_int.mk_lt t (int_num (pow2 w)))))
             fresh)
  in
  let unsigned_gaps =
    List.map (fun (pos, w, (x, s)) -> (pos, w, Term.mk_var x s, true)) fresh
  in
  let all =
    List.sort
      (fun (a, _, _, _) (b, _, _, _) -> compare a b)
      (List.map (fun (p, w, t) -> (p, w, t, false)) parts @ unsigned_gaps)
  in
  let value =
    match st.mode with
    | Int ->
        let rec go acc = function
          | [] -> k acc
          | (pos, w, t, known_unsigned) :: rest ->
              let add u =
                go
                  (T_int.mk_add acc
                     (if pos = 0 then u else T_int.mk_mul u (int_num (pow2 pos))))
                  rest
              in
              if known_unsigned then add t else to_u st ~range:no_range w t add
        in
        go (T_int.zero ()) all
    | Bv ->
        k
          (List.fold_left
             (fun acc (pos, w, t, _) ->
               let t =
                 if w = n then t else T_bv.mk_bvzext ~size:(sz w) (n - w) t
               in
               let t =
                 if pos = 0 then t
                 else T_bv.mk_bvshl ~size:(sz n) t (bv_num n (Z.of_int pos))
               in
               T_bv.mk_bvor ~size:(sz n) acc t)
             (bv_num n Z.zero) all)
  in
  forall_vars
    (List.map (fun (_, _, v) -> v) fresh)
    (Formula.mk_imply in_range value)

(* The bits [pos, pos + w) of an [n]-bit value. *)
let bits_of st n x ~pos ~w k =
  match st.mode with
  | Int ->
      to_u st ~range:no_range n x (fun u ->
          k (erem (if pos = 0 then u else ediv u (pow2 pos)) (pow2 w)))
  | Bv -> k (T_bv.mk_bvextract ~size:(sz n) (pos + w - 1) pos x)

(* [float_access]: the access reads or writes a floating-point value.  Under
   the havoc reading, reading a floating-point leaf as an integer reads a
   term that need not be the value's bit pattern, and writing a
   floating-point term over an integer leaf makes a later integer read of
   it read such a term: both make the problem inexact.  Under the exact
   reading a floating-point leaf holds a float and an integer leaf an
   integer, and an access that reads or writes one as the other goes
   through the bit pattern ([float_bits], [float_of_bits]). *)
let rec load ?(float_access = false) st env at ptr n k =
  address st env at ptr @@ fun (o, b) -> load_at ~float_access st env at o b n k

and load_at ?(float_access = false) st env at o b n k =
  let ps = pieces st at o b ~w:(Int64.of_int ((n + 7) / 8)) in
  if exact_floats st then load_exact ~float_access st env at o ps n k
  else (
    if
      (not float_access)
      && List.exists (fun (cv, _, _, _) -> cv.comp.Memory.float) ps
    then inexact st at "an integer read of a floating-point value";
    match ps with
    | [ (cv, idx, 0, bits) ] when bits = n ->
        let t, g = read st env at o cv idx in
        guarded st g (read_holders st o [ (cv, t) ] (k t))
    | ps ->
        let reads =
          List.map
            (fun (cv, idx, pos, bits) ->
              (cv, pos, bits, read st env at o cv idx))
            ps
        in
        let g = Formula.and_of (List.map (fun (_, _, _, (_, g)) -> g) reads) in
        guarded st g
          (read_holders st o
             (List.map (fun (cv, _, _, (t, _)) -> (cv, t)) reads)
             (compose st at n
                (List.map (fun (_, pos, bits, (t, _)) -> (pos, bits, t)) reads)
                k)))

(* [load_at] under the exact reading: a leaf read as what it holds is its
   term; otherwise each floating-point leaf is read as its bit pattern, the
   pieces are composed, and a floating-point access reads the float of the
   result's pattern. *)
and load_exact ~float_access st env at o ps n k =
  match ps with
  | [ (cv, idx, 0, bits) ] when bits = n ->
      let t, g = read st env at o cv idx in
      guarded st g
        (read_holders st o
           [ (cv, t) ]
           (if cv.comp.Memory.float = float_access then k t
            else if float_access then k (float_of_bits st n t)
            else float_bits st at n t k))
  | ps ->
      let reads =
        List.map
          (fun (cv, idx, pos, bits) -> (cv, pos, bits, read st env at o cv idx))
          ps
      in
      let g = Formula.and_of (List.map (fun (_, _, _, (_, g)) -> g) reads) in
      let rec as_bits acc = function
        | [] ->
            compose st at n (List.rev acc) (fun v ->
                if float_access then k (float_of_bits st n v) else k v)
        | (cv, pos, bits, (t, _)) :: rest ->
            if cv.comp.Memory.float then
              float_bits st at bits t (fun u ->
                  as_bits ((pos, bits, u) :: acc) rest)
            else as_bits ((pos, bits, t) :: acc) rest
      in
      guarded st g
        (read_holders st o
           (List.map (fun (cv, _, _, (t, _)) -> (cv, t)) reads)
           (as_bits [] reads))

let rec store ?(float_access = false) st env at ptr n value k =
  address st env at ptr @@ fun (o, b) ->
  store_at ~float_access st env at o b n value k

(* Under the exact reading, a value written into a leaf that holds the
   other kind goes through its bit pattern (see [load]). *)
and store_at ?(float_access = false) st env at o b n value k =
  let ps = pieces st at o b ~w:(Int64.of_int ((n + 7) / 8)) in
  let k = name_large st (List.map (fun (cv, _, _, _) -> cv) ps) k in
  let exact = exact_floats st in
  if
    (not exact) && float_access
    && List.exists (fun (cv, _, _, _) -> not cv.comp.Memory.float) ps
  then inexact st at "a floating-point value written over an integer";
  let as_leaf (cv : cvar) bits part =
    if exact && cv.comp.Memory.float then float_of_bits st bits part else part
  in
  match ps with
  | [ (cv, idx, 0, bits) ]
    when exact && bits = n && cv.comp.Memory.float <> float_access ->
      let put v =
        let env, g = write st env at o cv idx v in
        guarded st g (k env)
      in
      if float_access then float_bits st at n value put
      else put (as_leaf cv n value)
  | [ (cv, idx, 0, bits) ] when bits = n ->
      let env, g = write st env at o cv idx value in
      guarded st g (k env)
  | ps ->
      if List.exists (fun (_, _, pos, bits) -> pos + bits > n) ps then
        unknown at "a store that covers part of a field";
      let rec go value env gs = function
        | [] -> guarded st (Formula.and_of gs) (k env)
        | (cv, idx, pos, bits) :: rest ->
            bits_of st n value ~pos ~w:bits (fun part ->
                let env, g = write st env at o cv idx (as_leaf cv bits part) in
                go value env (g :: gs) rest)
      in
      if exact && float_access then
        float_bits st at n value (fun v -> go v env [] ps)
      else go value env [] ps

(* The leaves of a struct type: path, array indices, byte offset, width. *)
let struct_leaves st ty =
  match
    Memory.leaves_in ~floats:st.floats st.layout ty ~lo:0L
      ~hi:(Memory.size st.layout ty)
  with
  | leaves -> leaves
  | exception Memory.Unsupported t ->
      stop_unknown "%s in a struct value" (describe_type t)

(* Whether each leaf of [ty] is a floating-point one, in the order of
   [struct_leaves]. *)
let rec leaf_floats st ty =
  match Llvm.classify_type ty with
  | Array ->
      List.concat
        (List.init (Llvm.array_length ty) (fun _ ->
             leaf_floats st (Llvm.element_type ty)))
  | Struct ->
      List.concat_map (leaf_floats st)
        (Array.to_list (Ir.struct_element_types ty))
  | _ -> [ Ir.is_held_float ~floats:st.floats ty ]

let leaf_sorts st ty =
  List.map2
    (fun (_, _, _, w) float -> sort_of_leaf st ~float w)
    (struct_leaves st ty) (leaf_floats st ty)

(* The index path of each leaf of an aggregate type as [extractvalue] and
   [insertvalue] write it: a struct field's number and an array element's
   index, interleaved from the outside in, one list per leaf in the order of
   [struct_leaves].  [struct_leaves] keeps the field numbers and the array
   indices in two lists, so a prefix test on the field numbers alone takes
   element [j] of an array of structs for field [j] of the struct around it,
   and finds no leaf at all under an index into an array of integers, where
   an [insertvalue] would then change nothing. *)
let leaf_index_paths st at ty =
  let rec go ty =
    match Llvm.classify_type ty with
    | (Integer | Float | Double | X86fp80) when Ir.is_scalar ~floats:st.floats ty
      ->
        [ [] ]
    | Array ->
        let inner = go (Llvm.element_type ty) in
        List.concat
          (List.init (Llvm.array_length ty) (fun j ->
               List.map (fun p -> j :: p) inner))
    | Struct ->
        List.concat
          (List.mapi
             (fun i f -> List.map (fun p -> i :: p) (go f))
             (Array.to_list (Ir.struct_element_types ty)))
    | _ -> unknown at "%s in a struct value" (describe_type ty)
  in
  let paths = go ty in
  if List.length paths <> List.length (struct_leaves st ty) then
    unknown at "%s with a leaf of size 0" (describe_type ty);
  paths

(* Whether the index path [path] leads to the leaf at [p] or to a part
   containing it. *)
let under path p =
  List.length p >= List.length path
  && List.filteri (fun i _ -> i < List.length path) p = path

(* A struct value is the tuple of its leaves, loaded and stored
   leaf by leaf. *)
let load_struct st env at ptr ty k =
  address st env at ptr @@ fun (o, b) ->
  let rec go acc = function
    | [] -> k (List.rev acc)
    | ((_, _, off, w), float_access) :: rest ->
        load_at ~float_access st env at o
          { b with bc = Int64.add b.bc off }
          w
          (fun t -> go (t :: acc) rest)
  in
  go [] (List.combine (struct_leaves st ty) (leaf_floats st ty))

let store_struct st env at ptr ty terms k =
  address st env at ptr @@ fun (o, b) ->
  let rec go env = function
    | [] -> k env
    | (((_, _, off, w), float_access), t) :: rest ->
        store_at ~float_access st env at o
          { b with bc = Int64.add b.bc off }
          w t
          (fun env -> go env rest)
  in
  go env
    (List.combine
       (List.combine (struct_leaves st ty) (leaf_floats st ty))
       terms)

(* The leaves of a struct value made in the same block. *)
let agg_of st at v =
  (match Llvm.classify_value v with
  | Instruction (Call | Load | InsertValue | ExtractValue) -> ()
  | _ -> unknown at "a struct value other than one loaded, returned or built");
  if Llvm.instr_parent v != Llvm.instr_parent at then
    unknown at "a struct value used in another block";
  match Hashtbl.find_opt st.aggs (number st v) with
  | Some ts -> ts
  | None ->
      Outcome.stop (Internal_error "a struct value with no leaves on this path")

(* The range of a value drawn for the leaf [cv] of [o] (indeterminate
   contents: a heap or local object before it is written, a region the
   rewriting makes arbitrary, a declared-only global) under termCOMP's
   reading, as [lo, hi): the leaf's C type's range, which termCOMP's rules
   keep ("read access to allocated, but uninitialized memory is assumed to
   just return a non-deterministic value", of the cell's type: an [unsigned
   char] cell holds a value in [0, 255]).  The C type comes from the debug
   information ([Ir.leaf_int_type]); where it does not say, the union of the
   signed and the unsigned range of the width, in which every C value of that
   width lies.  The range is put on the draw ([into_range]), not on a later
   read: a value the program stored may lie outside its type's range under
   this reading (no conversion reduces it), and a premise at the read would
   stop that execution.  [None] in the other readings, which hold a drawn
   value as any holder and read it through a conversion ([read_holders]), in
   BV mode, for a 1-bit or floating-point leaf, and under the [Unconstrained]
   reading of drawn values. *)
let drawn_range st o (cv : cvar) =
  let w = cv.comp.Memory.width in
  match (st.mode, st.config.Config.int_reading, st.config.Config.nondet_range) with
  | Int, Config.Termcomp, Config.Type_range when w > 1 && not cv.comp.Memory.float -> (
      match
        Ir.leaf_int_type st.layout ~obj:o.ovalue ~elem:o.elem
          ~path:cv.comp.Memory.path ~width:w
      with
      | Some (true, _) -> Some (Z.neg (pow2 (w - 1)), pow2 (w - 1))
      | Some (false, _) -> Some (Z.zero, pow2 w)
      | None -> Some (Z.neg (pow2 (w - 1)), pow2 w))
  | _ -> None

(* [t], any integer, mapped onto [lo, hi) as lo + erem(t - lo, hi - lo):
   every value of the range is the image of some integer, so drawing [t] and
   mapping it draws exactly a value of the range. *)
let into_range (lo, hi) t =
  T_int.mk_add (int_num lo) (erem (T_int.mk_sub t (int_num lo)) (Z.sub hi lo))

(* New, arbitrary contents for an object.  Only the components the rest
   reads are quantified ([forall x. phi] is [phi] when [x] is not free in
   it): with global liveness the rest may read none of a global's
   components, and MuVal's violation path search gives no value to a
   universally quantified array that nothing reads, so a vacuous binder of
   that sort cost every violation path through it (a memory-safety NO
   whose main havocs a dead region came without a path). *)
let havoc st env o k =
  let xs = List.map (fun cv -> (cv, fresh_var st cv.csort)) o.comps in
  let body =
    k
      (List.fold_left
         (fun env (cv, (x, s)) ->
           let t = Term.mk_var x s in
           comp_set env cv
             (match drawn_range st o cv with
             | None -> t
             | Some r when cv.carray ->
                 let j, si = fresh_var st (index_sort st) in
                 T_array.mk_lambda (j, si) cv.leaf
                   (into_range r
                      (T_array.mk_select si cv.leaf t (Term.mk_var j si)))
             | Some r -> into_range r t))
         env xs)
  in
  let free = Formula.tvs_of body in
  forall_vars
    (List.filter (fun (x, _) -> Core.Set.mem free x) (List.map snd xs))
    body

(* New, arbitrary contents for every global object the code accesses but a
   constant one (whose value a load reads from its initialiser): what a
   library function read as [External_havoc] may write.  After the
   rewriting, every object a pointer can reach is a global (a region array or
   a scalar cell), so this covers whatever the call can reach through its
   arguments as well as the program's global variables.  In the order the
   objects were met, so the problem does not depend on the table's. *)
let havoc_globals st env k =
  let globals =
    Hashtbl.fold
      (fun v o acc ->
        if
          Llvm.classify_value v = Llvm.ValueKind.GlobalVariable
          && not (Llvm.is_global_constant v)
        then o :: acc
        else acc)
      st.objects []
    |> List.sort (fun a b ->
        match (a.comps, b.comps) with
        | ca :: _, cb :: _ -> String.compare ca.cname cb.cname
        | [], _ :: _ -> -1
        | _ :: _, [] -> 1
        | [], [] -> 0)
  in
  List.fold_right (fun o k env -> havoc st env o k) globals k env

(* Whether the passes give this object its arbitrary contents: an integer
   local variable gets them from the marker stored into it. *)
let marked o = Ir.is_integer o.elem && o.count = Some 1

(* -- Whole regions: memset, memcpy, memmove -- *)

type count = Known of int | Variable of Term.t

(* A length of [k * unit_bytes] bytes, [k] read unsigned. *)
let length st env at len k =
  let const v =
    match (Llvm.classify_value v, Llvm.int64_of_const v) with
    | ConstantInt, Some c -> Some c
    | _ -> None
  in
  let as_count v k =
    operand st env at v @@ fun t ->
    match st.mode with
    | Int -> to_u st ~range:(range_of st ~wrap:(wraps st) [] v) (width st v) t k
    | Bv when width st v < index_width ->
        k (T_bv.mk_bvzext ~size:(sz (width st v)) (index_width - width st v) t)
    | Bv -> k t
  in
  match const len with
  | Some n -> k (None, n)
  | None -> (
      match Llvm.classify_value len with
      | Instruction Mul when const (Llvm.operand len 1) <> None ->
          as_count (Llvm.operand len 0) (fun t ->
              k (Some t, Option.get (const (Llvm.operand len 1))))
      | Instruction Mul when const (Llvm.operand len 0) <> None ->
          as_count (Llvm.operand len 1) (fun t ->
              k (Some t, Option.get (const (Llvm.operand len 0))))
      | Instruction Shl when const (Llvm.operand len 1) <> None ->
          as_count (Llvm.operand len 0) (fun t ->
              k
                ( Some t,
                  Int64.shift_left 1L
                    (Int64.to_int (Option.get (const (Llvm.operand len 1)))) ))
      | _ -> as_count len (fun t -> k (Some t, 1L)))

(* The values of type [ty] a region covers: [m] consecutive elements of the
   array whose element the cursor is at, or one value. *)
let region st at o (b : bytes) (k_len, unit_bytes) =
  let size = Memory.size st.layout in
  let count_of factor =
    match k_len with
    | None -> Known (Int64.to_int factor)
    | Some e -> Variable (idx_scale st e (Z.of_int64 factor))
  in
  let starts c = c.cterms = [] && c.cbc = 0L in
  let rec element cur =
    let s = size cur.ty in
    if starts cur && Int64.rem unit_bytes s = 0L then
      Some (cur, count_of (Int64.div unit_bytes s))
    else inside cur
  and inside cur =
    match Llvm.classify_type cur.ty with
    | Array -> element (enter_element st at cur (Llvm.element_type cur.ty))
    | Struct -> (
        match enter_field st cur with
        | Some c when starts c && k_len = None && unit_bytes = size c.ty ->
            Some (c, Known 1)
        | Some c -> inside c
        | None -> None)
    | _ -> None
  in
  element (outer_cursor st at o b)

(* Per component of the region's type: the component, its first leaf and
   the number of leaves. *)
let region_components st at o (cur, m) =
  List.map
    (fun (c : Memory.comp) ->
      let cv = component at o (cur.path @ c.path) in
      let n = Memory.count c in
      let cnt =
        match m with
        | Known k -> Known (k * n)
        | Variable e -> Variable (idx_scale st e (Z.of_int n))
      in
      (cv, linear st cv cur.levels, cnt))
    (Memory.components ~floats:st.floats cur.ty)

let covers_whole o cv start cnt =
  (not cv.carray)
  || is_zero_index start
     && match (cnt, total o cv) with Known k, Some n -> k = n | _ -> false

let unrolled_limit = 16

(* [a := λj. ite(lo ≤ j < hi, value j, a[j])], the default form of a
   variable-length region. *)
let lambda_region st cv old lo cnt value =
  let j, si = fresh_var st (index_sort st) in
  let jt = Term.mk_var j si in
  let hi = idx_add st lo cnt in
  let inside = Formula.mk_and (idx_le st lo jt) (idx_lt st jt hi) in
  T_array.mk_lambda (j, si) cv.leaf
    (T_bool.ifte inside (value jt) (T_array.mk_select si cv.leaf old jt))

let count_term st = function
  | Known k -> idx_num st (Z.of_int k)
  | Variable e -> e

(* Writes [value j] (j the offset from the region's start) into the leaves
   of a region. *)
let fill st env at o cv start cnt value (k : env -> Formula.t -> Formula.t) =
  match cnt with
  | Known n when n <= unrolled_limit || not cv.carray ->
      let rec go env gs j =
        if j >= n then k env (Formula.and_of gs)
        else
          let env, g =
            write st env at o cv
              (add_index start (const_index (Z.of_int j)))
              (value (Some j) (idx_num st (Z.of_int j)))
          in
          go env (g :: gs) (j + 1)
      in
      go env [] 0
  | _ when st.config.Config.variable_length_copy = Loop ->
      (* the loop form: L(j, a, v̄) = (j < n ⇒ L(j + 1, a[lo + j := value j], v̄)) ∧ (j ≥ n ⇒ rest(a)),
         with v̄ the free variables of the rest and of the step, entered at
         L(0, a, v̄); a predicate of its own, a cut point of the body's kind *)
      if not cv.carray then
        unknown at "a region of variable length over a variable";
      let lo = index_term st start in
      let n = count_term st cnt in
      let old = comp_get env cv in
      let name = Ident.Pvar (Printf.sprintf "L%d" (List.length st.loops)) in
      st.loops <- MuCLP.Pred.make st.loop_kind name [] fmla_true :: st.loops;
      let j, si = fresh_var st (index_sort st) in
      let a, sa = fresh_var st cv.csort in
      let jt = Term.mk_var j si and av = Term.mk_var a sa in
      let step =
        T_array.mk_store si cv.leaf av (idx_add st lo jt) (value None jt)
      in
      let rest = k (comp_set env cv av) fmla_true in
      let free =
        Core.Set.to_list
          (Core.Set.union
             (Formula.term_sort_env_of rest)
             (Core.Set.union
                (Term.term_sort_env_of step)
                (Term.term_sort_env_of n)))
        |> List.filter (fun (x, _) ->
            not (Stdlib.( = ) x j || Stdlib.( = ) x a))
      in
      let params = (j, si) :: (a, sa) :: free in
      let app j' a' =
        atom
          (Atom.mk_pvar_app name (List.map snd params)
             (j' :: a' :: List.map (fun (x, s) -> Term.mk_var x s) free))
      in
      let more = idx_lt st jt n in
      let body =
        Formula.mk_and
          (Formula.mk_imply more (app (idx_add st jt (idx_num st Z.one)) step))
          (Formula.mk_imply (Formula.mk_neg more) rest)
      in
      st.loops <-
        List.map
          (fun (pred : MuCLP.Pred.t) ->
            if Stdlib.( = ) pred.name name then
              MuCLP.Pred.make st.loop_kind name params body
            else pred)
          st.loops;
      guarded st (bounds st env o cv lo n) (app (idx_num st Z.zero) old)
  | _ ->
      if not cv.carray then
        unknown at "a region of variable length over a variable";
      let lo = index_term st start in
      let n = count_term st cnt in
      let old = comp_get env cv in
      k
        (comp_set env cv
           (lambda_region st cv old lo n (fun j -> value None (idx_sub st j lo))))
        (bounds st env o cv lo n)

(* [__p2a_nondet_range_<global>(lo, n)]: the elements [lo, lo + n) of the
   global array [o] (a Ptr2Arr region array) get arbitrary values, the
   others keep theirs.  Each component's leaves in that range become those of
   a fresh universally quantified array [v]:
     a := λj. ite(lo ≤ j < lo + n, v[j] erem 2^w, a[j])
   ([lambda_region], memset's form of a variable-length range), so no loop is
   left for the solver to summarise and the range's contents are chosen at
   once.  [erem 2^w] puts each leaf among the holders of a [w]-bit value (the
   unsigned one, a holder in every reading but termCOMP's, where a holder is
   the value itself and the leaf is left as drawn, as [havoc] leaves a whole
   object); in BV mode the drawn bit-vector is the value.  No range
   condition is needed beside the arrays' own bounds condition, and an empty
   range ([n ≤ 0]) leaves the array as it was.  [lo] and [n] are counts of
   elements, read signed.  Only the components the rest reads are
   quantified, as in [havoc].  Refused: a floating-point leaf (an arbitrary
   bit pattern is not a held float in every reading) and a region the
   element type does not split into whole leaves. *)
let arbitrary_range st env at o lo n k =
  let ety =
    match Llvm.classify_type o.elem with
    | Array -> Llvm.element_type o.elem
    | _ -> o.elem
  in
  let unit_bytes = Memory.size st.layout ety in
  match region st at o { bc = 0L; bterms = [ (lo, unit_bytes) ] } (Some n, unit_bytes) with
  | None -> unknown at "an arbitrary range that does not cover whole values"
  | Some r ->
      let comps = region_components st at o r in
      let vars = List.map (fun (cv, _, _) -> fresh_var st cv.csort) comps in
      let env, gs =
        List.fold_left2
          (fun (env, gs) (cv, start, cnt) (x, s) ->
            if not cv.carray then
              unknown at "an arbitrary range over a variable";
            if cv.comp.Memory.float then
              unknown at "an arbitrary range of floating-point values";
            let lo = index_term st start and cnt = count_term st cnt in
            let v = Term.mk_var x s in
            let value j =
              let drawn = T_array.mk_select (index_sort st) cv.leaf v j in
              match (st.mode, st.config.Config.int_reading) with
              | Int, Config.Termcomp -> (
                  match drawn_range st o cv with
                  | Some r -> into_range r drawn
                  | None -> drawn)
              | Bv, _ -> drawn
              | Int, _ -> erem drawn (pow2 cv.comp.width)
            in
            ( comp_set env cv (lambda_region st cv (comp_get env cv) lo cnt value),
              bounds st env o cv lo cnt :: gs ))
          (env, []) comps vars
      in
      let body = guarded st (Formula.and_of gs) (k env) in
      let free = Formula.tvs_of body in
      forall_vars (List.filter (fun (x, _) -> Core.Set.mem free x) vars) body

(* The value a memset writes into a leaf of [w] bits. *)
let memset_value st env at byte w k =
  if w = 1 then unknown at "a memset of i1 values";
  if w = 8 then operand st env at byte k
  else (
    if w mod 8 <> 0 || w > 64 then unknown at "a memset of i%d values" w;
    let ones =
      List.fold_left
        (fun acc _ -> Z.add (Z.shift_left acc 8) Z.one)
        Z.zero
        (List.init (w / 8) Fun.id)
    in
    match (Llvm.classify_value byte, Llvm.int64_of_const byte) with
    | ConstantInt, Some v ->
        let pattern = Z.mul (Z.of_int64 (Int64.logand v 0xFFL)) ones in
        k (match st.mode with Int -> int_num pattern | Bv -> bv_num w pattern)
    | _ -> (
        operand st env at byte @@ fun c ->
        match st.mode with
        | Int ->
            to_u st
              ~range:(range_of st ~wrap:(wraps st) [] byte)
              8 c
              (fun u -> k (T_int.mk_mul u (int_num ones)))
        | Bv ->
            k
              (T_bv.mk_bvmul ~size:(sz w)
                 (T_bv.mk_bvzext ~size:(sz 8) (w - 8) c)
                 (bv_num w ones))))

let memset st env at instr k =
  address st env at (Llvm.operand instr 0) @@ fun (o, b) ->
  length st env at (Llvm.operand instr 2) @@ fun len ->
  match region st at o b len with
  | None -> unknown at "a memset that does not cover whole values"
  | Some r ->
      let rec go env gs = function
        | [] -> guarded st (Formula.and_of gs) (k env)
        | (cv, start, cnt) :: rest ->
            memset_value st env at (Llvm.operand instr 1) cv.comp.width
            @@ fun v ->
            let v =
              if exact_floats st && cv.comp.Memory.float then
                float_of_bits st cv.comp.width v
              else v
            in
            if covers_whole o cv start cnt then
              go
                (comp_set env cv
                   (if cv.carray then
                      T_array.mk_const_array (index_sort st) cv.leaf v
                    else v))
                gs rest
            else
              fill st env at o cv start cnt
                (fun _ _ -> v)
                (fun env g -> go env (g :: gs) rest)
      in
      go env [] (region_components st at o r)

let shape st ty =
  ( Memory.size st.layout ty,
    List.map
      (fun (c : Memory.comp) -> (c.width, c.float, Memory.count c))
      (Memory.components ~floats:st.floats ty) )

(* memcpy and memmove: component by component between values of one shape;
   the source is read from the contents before the copy, which is
   memmove's result.  For memcpy the overlap of a copy within one component
   is UB (LangRef 19.1.7), whose condition is written. *)
let memcpy st env at instr ~overlap_ub k =
  address st env at (Llvm.operand instr 0) @@ fun (od, bd) ->
  address st env at (Llvm.operand instr 1) @@ fun (os, bs) ->
  length st env at (Llvm.operand instr 2) @@ fun len ->
  match (region st at od bd len, region st at os bs len) with
  | Some ((cd, md) as rd), Some ((cs, ms) as rs)
    when shape st cd.ty = shape st cs.ty
         &&
         match (md, ms) with
         | Known a, Known b -> a = b
         | Variable _, Variable _ -> true
         | _ -> false ->
      let pairs =
        List.combine
          (region_components st at od rd)
          (region_components st at os rs)
      in
      let rec go env gs = function
        | [] -> guarded st (Formula.and_of gs) (k env)
        | ((dv, dstart, cnt), (sv, sstart, _)) :: rest ->
            if
              covers_whole od dv dstart cnt
              && covers_whole os sv sstart cnt
              && dv.carray = sv.carray
            then go (comp_set env dv (comp_value st env sv)) gs rest
            else
              let src = comp_value st env sv in
              let source = { env with vals = env.vals } in
              let value j jt =
                match j with
                | Some j ->
                    fst
                      (read st source at os sv
                         (add_index sstart (const_index (Z.of_int j))))
                | None ->
                    T_array.mk_select (index_sort st) sv.leaf src
                      (idx_add st (index_term st sstart) jt)
              in
              let src_bounds =
                if sv.carray then
                  bounds st env os sv (index_term st sstart) (count_term st cnt)
                else fmla_true
              in
              let overlap =
                if overlap_ub && dv.cname = sv.cname && dv.carray then
                  let d = index_term st dstart
                  and s = index_term st sstart
                  and n = count_term st cnt in
                  Formula.or_of
                    [
                      atom (T_bool.mk_eq d s);
                      idx_le st (idx_add st d n) s;
                      idx_le st (idx_add st s n) d;
                    ]
                else fmla_true
              in
              fill st env at od dv dstart cnt value (fun env g ->
                  go env (g :: src_bounds :: overlap :: gs) rest)
      in
      go env [] pairs
  | _ -> (
      (* between values of different shapes (a 12-byte struct and the
         { i64, i32 } clang returns it in): leaf by leaf, each destination
         leaf assembled from the source bits it covers *)
      match len with
      | Some _, _ ->
          unknown at
            "a copy of a variable length between values of different shapes"
      | None, w ->
          let src = pieces st at os bs ~w and dst = pieces st at od bd ~w in
          let exact = exact_floats st in
          if
            (not exact)
            && List.exists
                 (fun (cv, _, _, _) -> cv.comp.Memory.float)
                 (src @ dst)
          then
            inexact st at
              "a copy that reads a floating-point value's bytes under another \
               type";
          let reads =
            List.map
              (fun (cv, idx, pos, bits) ->
                (cv, pos, bits, read st env at os cv idx))
              src
          in
          let g =
            Formula.and_of (List.map (fun (_, _, _, (_, g)) -> g) reads)
          in
          (* under the exact reading a floating-point leaf is copied as its
             bit pattern, and a floating-point destination leaf receives the
             float of the pattern assembled for it *)
          let rec as_bits acc = function
            | [] -> copy_parts (List.rev acc)
            | (cv, pos, bits, (t, _)) :: rest ->
                if exact && cv.comp.Memory.float then
                  float_bits st at bits t (fun u ->
                      as_bits ((pos, bits, u) :: acc) rest)
                else as_bits ((pos, bits, t) :: acc) rest
          and copy_parts parts =
            let rec go env gs = function
              | [] -> guarded st (Formula.and_of (g :: gs)) (k env)
              | (cv, idx, lo, width) :: rest ->
                  let overlapping =
                    List.filter_map
                      (fun (bp, bw, t) ->
                        let a = max lo bp and z = min (lo + width) (bp + bw) in
                        if a >= z then None
                        else Some (a - lo, z - a, bw, a - bp, t))
                      parts
                  in
                  let rec slices acc = function
                    | [] ->
                        compose st at width (List.rev acc) (fun v ->
                            let v =
                              if exact && cv.comp.Memory.float then
                                float_of_bits st width v
                              else v
                            in
                            let env, g = write st env at od cv idx v in
                            go env (g :: gs) rest)
                    | (pos, n, bw, from, t) :: more ->
                        if n = bw then slices ((pos, n, t) :: acc) more
                        else
                          bits_of st bw t ~pos:from ~w:n (fun piece ->
                              slices ((pos, n, piece) :: acc) more)
                  in
                  slices [] overlapping
            in
            go env [] dst
          in
          as_bits [] reads)

(* llvm.lifetime.start/end on a whole local variable of constant size. *)
let alloca_bytes st a =
  match Llvm.int64_of_const (Llvm.operand a 0) with
  | Some n -> Some (Int64.mul n (Memory.size st.layout (Ir.allocated_type a)))
  | None -> None

(* -- Blocks and functions ------------------------------------------------ *)

type cfg = {
  blocks : Llvm.llbasicblock array;
  block_index : (Llvm.llbasicblock, int) Hashtbl.t;
  succs : int list array;  (** with repetition: one per edge *)
  incoming : int array;  (** number of incoming edges from reachable blocks *)
  on_cycle : bool array;  (** the block reaches itself by one or more edges *)
  loop_head : bool array;
      (** a branch carrying [llvm.loop] goes back to the block: where a witness
          places the loop's invariants *)
  live : IntSet.t array;  (** live at the block head, after its phis *)
  out : IntSet.t array;  (** live at the block's end *)
  phis : Llvm.llvalue list array;
  instr_pos : (Llvm.llvalue, int) Hashtbl.t;
      (** an instruction's position in its block *)
}

let successors_of block =
  match Llvm.block_terminator block with
  | None -> []
  | Some t -> Array.to_list (Llvm.successors t)

let tracked_set st vs =
  List.fold_left
    (fun s v -> if is_tracked st v then IntSet.add (number st v) s else s)
    IntSet.empty vs

(* The ids an instruction of [fn] uses and defines: its tracked operands
   (through the getelementptrs of the addresses it uses) and result, and
   the local objects it touches.  A local object's
   components are treated as one variable: an access to it uses all of
   them, and only a point that gives it arbitrary contents defines them
   (coarser than per component, which only keeps more arguments). *)
let instr_effect st fn instr =
  let local_ids p =
    match root_of p with
    | Some r when Llvm.classify_value r <> GlobalVariable ->
        IntSet.of_list (comp_ids (object_of st instr r))
    | _ -> IntSet.empty
  in
  (* the function's parameters are read only at a return (the [sret] slot
     is read there); [Llvm.params] allocates, and this runs per instruction *)
  let sret_param () =
    List.find_opt
      (fun p ->
        match Ir.struct_param_of_arg p with Some (Sret _) -> true | _ -> false)
      (Array.to_list (Ir.params fn))
  in
  let obj_uses, obj_defs =
    match Llvm.instr_opcode instr with
    | Ret ->
        ( (match sret_param () with
          | Some p -> local_ids p
          | None -> IntSet.empty),
          IntSet.empty )
    | Load -> (local_ids (Llvm.operand instr 0), IntSet.empty)
    | Store -> (local_ids (Llvm.operand instr 1), IntSet.empty)
    | Alloca when Llvm.use_begin instr <> None -> (IntSet.empty, local_ids instr)
    | Call when Llvm.classify_value (Ir.callee instr) = Function ->
        let name = Llvm.value_name (Ir.callee instr) in
        let has prefix = String.starts_with ~prefix name in
        if has "llvm.memset." then
          (local_ids (Llvm.operand instr 0), IntSet.empty)
        else if has "llvm.memcpy." || has "llvm.memmove." then
          ( IntSet.union
              (local_ids (Llvm.operand instr 0))
              (local_ids (Llvm.operand instr 1)),
            IntSet.empty )
        else if has "llvm.lifetime.start." then
          (IntSet.empty, local_ids (Llvm.operand instr 1))
        else if has "llvm.dbg.declare" then
          match Ir.declared_slot instr with
          | Some slot when Ir.declared_arg instr = 0 ->
              (IntSet.empty, local_ids slot)
          | _ -> (IntSet.empty, IntSet.empty)
        else if Llvm.is_declaration (Ir.callee instr) && not (has "pthread_")
        then (IntSet.empty, IntSet.empty)
        else
          (* a struct passed by pointer: the caller's object is read (and an
             [sret] slot written, which is also a use when partial); a
             thread's handle or a mutex in a local is read and written *)
          let args =
            List.init (Llvm.num_arg_operands instr) (Llvm.operand instr)
          in
          ( List.fold_left
              (fun acc a ->
                if Ir.is_pointer (Llvm.type_of a) then
                  IntSet.union acc (local_ids a)
                else acc)
              IntSet.empty args,
            IntSet.empty )
    | _ -> (IntSet.empty, IntSet.empty)
  in
  (* a debug intrinsic's operands are metadata, which may be an argument list
     the bindings cannot classify (licm and simplifycfg leave one where they
     salvage a deleted value); its effect on a local object is above *)
  let ops =
    if Passes.is_debug_call instr then []
    else List.init (Llvm.num_operands instr) (Llvm.operand instr)
  in
  let ops =
    List.filter
      (fun v ->
        match Llvm.classify_value v with
        | BasicBlock | Function -> false
        | _ -> true)
      ops
  in
  (* An address a getelementptr computes is not tracked: it is evaluated
     where it is used, from the indices the getelementptr was given
     ([gep_bytes]).  So a use of the address is a use of those indices,
     wherever the getelementptr stands; counting them only at the
     getelementptr loses them at a point between the two, which a product
     segment boundary before a load or a store is (the step reads them after
     the yield, where only the live values are passed on). *)
  let rec address_uses v =
    match Llvm.classify_value v with
    | Instruction GetElementPtr when not (is_tracked st v) ->
        List.concat_map address_uses
          (List.init (Llvm.num_operands v) (Llvm.operand v))
    | _ -> [ v ]
  in
  let ops = List.concat_map address_uses ops in
  let defs =
    if is_tracked st instr then IntSet.add (number st instr) obj_defs
    else obj_defs
  in
  (IntSet.union (tracked_set st ops) obj_uses, defs)

let build_cfg st fn =
  let blocks = Ir.basic_blocks fn in
  let nb = Array.length blocks in
  let block_index = Hashtbl.create nb in
  Array.iteri (fun i b -> Hashtbl.add block_index b i) blocks;
  let succs =
    Array.map
      (fun b -> List.map (Hashtbl.find block_index) (successors_of b))
      blocks
  in
  let reachable = Array.make nb false in
  let rec visit i =
    if not reachable.(i) then (
      reachable.(i) <- true;
      List.iter visit succs.(i))
  in
  if nb > 0 then visit 0;
  let on_cycle = Ir.on_cycle succs in
  let incoming = Array.make nb 0 in
  Array.iteri
    (fun i ss ->
      if reachable.(i) then
        List.iter (fun j -> incoming.(j) <- incoming.(j) + 1) ss)
    succs;
  let phis =
    Array.map
      (fun b ->
        Llvm.fold_right_instrs
          (fun i acc -> if Llvm.instr_opcode i = PHI then i :: acc else acc)
          b [])
      blocks
  in
  (* liveness of tracked SSA values *)
  let uses = Array.make nb IntSet.empty and defs = Array.make nb IntSet.empty in
  Array.iteri
    (fun i b ->
      Llvm.iter_instrs
        (fun instr ->
          if Llvm.instr_opcode instr <> PHI then (
            let u, d = instr_effect st fn instr in
            uses.(i) <- IntSet.union uses.(i) (IntSet.diff u defs.(i));
            defs.(i) <- IntSet.union defs.(i) d))
        b)
    blocks;
  let live = Array.make nb IntSet.empty and out = Array.make nb IntSet.empty in
  let changed = ref true in
  while !changed do
    changed := false;
    for i = nb - 1 downto 0 do
      let o =
        List.fold_left
          (fun acc j ->
            let phi_results = tracked_set st phis.(j) in
            let from_edge =
              List.fold_left
                (fun s phi ->
                  match
                    List.find_opt
                      (fun (_, b) -> b == blocks.(i))
                      (Llvm.incoming phi)
                  with
                  | Some (v, _) when is_tracked st v ->
                      IntSet.add (number st v) s
                  | _ -> s)
                IntSet.empty phis.(j)
            in
            IntSet.union acc
              (IntSet.union (IntSet.diff live.(j) phi_results) from_edge))
          IntSet.empty succs.(i)
      in
      out.(i) <- o;
      let l = IntSet.diff (IntSet.union uses.(i) o) defs.(i) in
      if not (IntSet.equal l live.(i)) then (
        live.(i) <- l;
        changed := true)
    done
  done;
  let instr_pos = (* global-ok: local to one call *) Hashtbl.create 64 in
  Array.iter
    (fun b ->
      ignore
        (Llvm.fold_left_instrs
           (fun n instr ->
             Hashtbl.add instr_pos instr n;
             n + 1)
           0 b))
    blocks;
  let loop_head = Array.make nb false in
  Array.iteri
    (fun j blk ->
      match Option.bind (Llvm.block_terminator blk) Ir.loop_start with
      | Some _ -> List.iter (fun i -> loop_head.(i) <- true) succs.(j)
      | None -> ())
    blocks;
  {
    blocks;
    block_index;
    succs;
    incoming;
    on_cycle;
    loop_head;
    live;
    out;
    phis;
    instr_pos;
  }

(* The tracked SSA values live just before the instruction at position
   [idx] of block [i]: the block's live-out set walked backwards through the
   block's suffix (a phi's assignment belongs to the edge, so a phi is
   skipped). *)
let live_at st fn (cfg : cfg) i idx =
  let instrs =
    Llvm.fold_right_instrs (fun x acc -> x :: acc) cfg.blocks.(i) []
  in
  let suffix = List.filteri (fun n _ -> n >= idx) instrs in
  List.fold_right
    (fun instr live ->
      if Llvm.instr_opcode instr = PHI then live
      else
        let u, d = instr_effect st fn instr in
        IntSet.union (IntSet.diff live d) u)
    suffix cfg.out.(i)

(* The two kinds of predicates: the property's ([W] for
   termination, [S] for unreach-call), and the return summary [T¬], which
   also takes the return value and the globals at the return.  [Ret] carries
   the terms that stand for those in the body being built. *)
type role = Prop | Ret of { re : Term.t list; ge : Term.t SMap.t }
type role_kind = P | R

let kind_of_role = function Prop -> P | Ret _ -> R

type fn = {
  llfn : Llvm.llvalue;
  fname : string;
  cfg : cfg;
  rets : Sort.t list;
      (** what a return gives the caller: the [sret] slot's components, then the
          value's leaves (none for [void]) *)
  sret : Llvm.llvalue option;  (** the [sret] parameter *)
  cut : (role_kind * int, unit) Hashtbl.t;
  visited : (role_kind * int, unit) Hashtbl.t;
  gat : (role_kind * int, SSet.t) Hashtbl.t;
      (** the globals a point's predicate takes; a point not in it takes all *)
  mutable gacc : SSet.t option;
      (** the globals the return summary takes before and after; [None]: all *)
  region : int option array;
      (** with [Config.progress_rule]: for each block, the head of the
          outermost loop marked [llvm.loop.mustprogress] that contains it
          (Progress.regions); [None] everywhere without the rule *)
}

let fn_of st_fns at llfn =
  match Hashtbl.find_opt st_fns llfn with
  | Some f -> f
  | None ->
      Outcome.stop
        (Internal_error
           (Printf.sprintf "%s: a callee outside the scope" (Scope.location at)))

(* The program points that get a predicate.  A join (a block reached by two
   or more edges) that lies on no cycle may instead be built at each edge
   into it, as a block reached by one edge is: every cycle passes a cut
   point, so the building stops, and the predicate it replaces is a
   non-recursive definition, so substituting its body changes no fixpoint.
   The part from the join to the next kept point is then copied once per
   edge into it.  The same holds of a join on a cycle that is not a cut
   point, since the cycle passes another one.  With a witness, every loop
   head of the property's predicates is kept, since a witness places a
   loop's invariant through the head's predicate; a kept point that is not
   a cut point is a non-recursive definition, so keeping it changes no
   fixpoint either. *)
let kept st f rk i =
  let inlined_join =
    if f.cfg.on_cycle.(i) then st.config.Config.inline_cyclic_joins
    else st.config.Config.inline_acyclic_joins
  in
  Hashtbl.mem f.visited (rk, i)
  && (i = 0
     || Hashtbl.mem f.cut (rk, i)
     || (f.cfg.incoming.(i) >= 2 && not inlined_join)
     || st.config.Config.every_point
     || st.config.Config.witness
        && (match rk with P -> true | R -> false)
        && f.cfg.loop_head.(i))

let pred_name st f rk i =
  let prefix =
    match (rk, st.property) with
    | R, _ -> "T"
    | P, Unreach_call -> "S"
    | P, Termination -> "W"
  in
  Ident.Pvar (Printf.sprintf "%s_%s_%d" prefix f.fname i)

let re_var i = Printf.sprintf "r_e%d" i
let ge_var name = "e_" ^ name

let globals_at st f rk i =
  match Hashtbl.find_opt f.gat (rk, i) with
  | Some s -> List.filter (fun (name, _) -> SSet.mem name s) st.globals
  | None -> st.globals

let summary_globals st f =
  match f.gacc with
  | Some s -> List.filter (fun (name, _) -> SSet.mem name s) st.globals
  | None -> st.globals

let pred_args st f rk i =
  let locals = List.map (id_var st) (IntSet.elements f.cfg.live.(i)) in
  let globs =
    List.map
      (fun (name, sort) -> (Ident.Tvar name, sort))
      (globals_at st f rk i)
  in
  let ret =
    match rk with
    | P -> []
    | R ->
        List.mapi (fun i s -> (Ident.Tvar (re_var i), s)) f.rets
        @ List.map
            (fun (name, sort) -> (Ident.Tvar (ge_var name), sort))
            (summary_globals st f)
  in
  locals @ globs @ ret

let pred_app ?name st f role i env =
  let locals =
    List.map
      (fun x ->
        match IntMap.find_opt x env.vals with
        | Some t -> t
        | None ->
            Outcome.stop
              (Internal_error
                 (Printf.sprintf "%s: no value for x%d at block %d" f.fname x i)))
      (IntSet.elements f.cfg.live.(i))
  in
  let rk = kind_of_role role in
  let globs =
    List.map (fun (name, _) -> SMap.find name env.globs) (globals_at st f rk i)
  in
  let ret =
    match role with
    | Prop -> []
    | Ret { re; ge } ->
        re
        @ List.map (fun (name, _) -> SMap.find name ge) (summary_globals st f)
  in
  let args = pred_args st f rk i in
  atom
    (Atom.mk_pvar_app
       (match name with Some n -> n | None -> pred_name st f rk i)
       (List.map snd args) (locals @ globs @ ret))

(* A progress-rule predicate's name ([aux]), and its application at block
   [i]: it takes the arguments of the property predicate [S]/[W] at [i]. *)
let aux_name f (a : aux) i =
  Ident.Pvar
    (Printf.sprintf "%s_%s_%d"
       (match a.kind with Non_divergent -> "ND" | Divergent -> "DV")
       f.fname i)

let aux_app st f a i env = pred_app ~name:(aux_name f a i) st f Prop i env

(* The value of a progress-rule predicate where its run reaches an
   observable event or leaves its loop: such a run does not diverge
   silently. *)
let aux_exit (a : aux) =
  match a.kind with Non_divergent -> fmla_true | Divergent -> fmla_false

(* Equality of two values of one sort ([i1] values are Boolean terms). *)
let eq_value sort a b =
  if Stdlib.( = ) sort T_bool.SBool then iff (fmla_of_bool a) (fmla_of_bool b)
  else atom (T_bool.mk_eq a b)

let forall = forall_vars

(* The absolute value of a call's first argument ([llvm.abs], [imaxabs]),
   bound to the call.  With [poison_at_min] its result at the minimum is
   poison (C's [abs(INT_MIN)] is undefined, C11 7.22.6.1): undefined
   behaviour guarded by [g] under [Undefined], an arbitrary value of the type
   (signed in Int mode, any vector in BV mode) under [Arbitrary_value].
   Every Int reading but termCOMP's writes the guard, as each writes one for
   an [nsw] overflow and for [INT_MIN / -1]: without it the mathematical and
   modulo readings took the result 2^(n-1) as signed at its next use, so
   [abs(x) < 0] held at the minimum and a path no execution has reached the
   error (a wrong FALSE on SV-COMP's route).  termCOMP's reading has no
   overflow, so the result there is the mathematical 2^(n-1). *)
let absolute st env instr ~poison_at_min continue =
  let at = instr in
  let x = Llvm.operand instr 0 in
  let n = width st x in
  let rest v = continue (bind st env instr v) in
  operand st env at x @@ fun a ->
  match st.mode with
  | Int ->
      to_s st
        ~range:(range_of st ~wrap:(wraps st) [] x)
        n a
        (fun a' ->
          (* the minimum's UB, as BV mode writes it *)
          let g =
            if
              poison_at_min
              && st.config.Config.int_reading <> Config.Termcomp
            then
              Formula.mk_neg
                (atom (T_bool.mk_eq a' (int_num (Z.neg (pow2 (n - 1))))))
            else fmla_true
          in
          let normal () =
            choose st st.config.Config.conditional_value
              (atom (T_int.mk_lt a' (T_int.zero ())))
              (T_int.mk_neg a') a' rest
          in
          if Formula.is_true g || not (havocs st) then guarded st g (normal ())
          else
            overflow_choice st ~ok:g ~holder:(signed_holder n)
              ~sort:(sort_of_width st n) normal rest)
  | Bv ->
      let size = sz n in
      let g =
        if poison_at_min then
          Formula.mk_neg (bv_eq a (bv_num n (Z.neg (pow2 (n - 1)))))
        else fmla_true
      in
      let normal () =
        choose st st.config.Config.conditional_value (bv_negative n a)
          (T_bv.mk_bvneg ~size a) a rest
      in
      if Formula.is_true g || not (havocs st) then guarded st g (normal ())
      else
        overflow_choice st ~ok:g
          ~holder:(fun _ -> fmla_true)
          ~sort:(sort_of_width st n) normal rest

(* The n-bit value [a] with its bytes reversed, read as unsigned: byte k of
   the unsigned value moves to byte n/8 - 1 - k.  In Int mode the unsigned
   value is [erem(a, 2^n)], which depends only on the bit pattern, so every
   reading gives the same result, in [0, 2^n). *)
let byte_swap st n a =
  let bytes = n / 8 in
  match st.mode with
  | Int ->
      let u = erem a (pow2 n) in
      let byte k =
        let shifted = if k = 0 then u else ediv u (pow2 (8 * k)) in
        let b = if k = bytes - 1 then shifted else erem shifted (pow2 8) in
        let target = bytes - 1 - k in
        if target = 0 then b else T_int.mk_mul b (int_num (pow2 (8 * target)))
      in
      List.fold_left T_int.mk_add (byte 0)
        (List.init (bytes - 1) (fun k -> byte (k + 1)))
  | Bv ->
      let size = sz n in
      let byte k =
        let b =
          T_bv.mk_bvzext ~size:(sz 8) (n - 8)
            (T_bv.mk_bvextract ~size ((8 * k) + 7) (8 * k) a)
        in
        let target = bytes - 1 - k in
        if target = 0 then b
        else T_bv.mk_bvshl ~size b (bv_num n (Z.of_int (8 * target)))
      in
      List.fold_left (T_bv.mk_bvor ~size) (byte 0)
        (List.init (bytes - 1) (fun k -> byte (k + 1)))

(* A step of the concurrent mode: an access to a global (a shared object;
   after Ptr2Arr every shared object is one), an atomic read-modify-write, a
   synchronisation call, [__VERIFIER_assume] (whose [assume(0)] loops in
   place, a transition of its own), and what ends the process (main's
   return, [exit], [abort], [__assert_fail], [reach_error]), which the other
   threads observe by being stopped.  A segment ends before one: the other
   instructions touch only the thread's own state, so they commute with the
   other threads' steps and can be grouped with the step before them. *)
let is_global_root p =
  match root_of p with
  | Some r -> Llvm.classify_value r = GlobalVariable
  | None -> false

let is_step st instr =
  match Llvm.instr_opcode instr with
  | Load -> is_global_root (Llvm.operand instr 0)
  | Store -> is_global_root (Llvm.operand instr 1)
  | AtomicRMW | AtomicCmpXchg -> true
  | Ret ->
      (* main's return ends the process, and with it every thread, so the
         other threads must be able to run right before it: folded into
         the segment of an earlier step, a thread created just before it
         would never run *)
      String.equal
        (Llvm.value_name (Llvm.block_parent (Llvm.instr_parent instr)))
        "main"
  | Call -> (
      match Llvm.classify_value (Ir.callee instr) with
      | Function -> (
          let name = Llvm.value_name (Ir.callee instr) in
          if
            List.exists
              (fun prefix -> String.starts_with ~prefix name)
              [ "llvm.memset."; "llvm.memcpy."; "llvm.memmove." ]
          then
            is_global_root (Llvm.operand instr 0)
            || (not (String.starts_with ~prefix:"llvm.memset." name))
               && is_global_root (Llvm.operand instr 1)
          else
            match Scope.classify_callee ~floats:st.floats instr with
            | Modelled ((Assume | Program_end | Reach_error _), _) -> true
            | Modelled (k, _) -> Scope.is_thread_kind k
            | _ -> false)
      | _ -> false)
  | _ -> false

(* The values the synchronisation rules compare: a lock word (an [i32]: 0
   unlocked, [k + 1] held by thread [k]) and a thread handle of width [hw]
   naming thread [j]. *)
let lock_value st z = match st.mode with Int -> int_num z | Bv -> bv_num 32 z

let lock_is st w z =
  match st.mode with
  | Int -> atom (T_bool.mk_eq w (int_num z))
  | Bv -> bv_eq w (bv_num 32 z)

let names_thread st h hw j =
  match st.mode with
  | Int -> atom (T_bool.mk_eq h (int_num (Z.of_int j)))
  | Bv -> bv_eq h (bv_num hw (Z.of_int j))

(* The [i32] word at byte [off] of the object the call's first argument
   points to.  A barrier's words: at byte 0 the count it opens at, at 4 the
   arrivals of the current round, at 8 the round's number.  A read-write
   lock's: at byte 0 the writer ([k + 1] for thread [k], 0 for none), at 4
   the number of readers.  Both lie within the pthread type on both data
   models.  The words are read and written by the memory rules, so an
   object out of bounds is UB, read as the rules read it. *)
let sync_address st env at off k =
  address st env at (Llvm.operand at 0) (fun (o, b) ->
      k (o, { b with bc = Int64.add b.bc (Int64.of_int off) }))

let sync_word st env at off k =
  sync_address st env at off (fun (o, b) -> load_at st env at o b 32 k)

let set_sync_word st env at off value k =
  sync_address st env at off (fun (o, b) ->
      store_at st env at o b 32 value k)

let word_add st w d =
  match st.mode with
  | Int -> T_int.mk_add w (int_num (Z.of_int d))
  | Bv -> T_bv.mk_bvadd ~size:(sz 32) w (bv_num 32 (Z.of_int d))

let same_word st a b =
  match st.mode with
  | Int -> atom (T_bool.mk_eq a b)
  | Bv -> bv_eq a b

(* The condition under which the step [at], at the head of a segment of
   thread [k], can be taken: a lock needs its mutex free, an unlock needs it
   held by [k], a join needs the thread it names finished; anything else can
   always be taken.  The lock word is read by the memory rules, so an access
   out of bounds is UB, read as the rules read it. *)
let blocking st env k at =
  if Llvm.instr_opcode at <> Call then fmla_true
  else
    match Scope.classify_callee ~floats:st.floats at with
    | Modelled (Mutex_lock, _) ->
        load st env at (Llvm.operand at 0) 32 (fun w -> lock_is st w Z.zero)
    | Modelled (Mutex_unlock, _) ->
        load st env at (Llvm.operand at 0) 32 (fun w ->
            lock_is st w (Z.of_int (k + 1)))
    | Modelled (Rwlock_rdlock, _) ->
        sync_word st env at 0 (fun w -> lock_is st w Z.zero)
    | Modelled (Rwlock_wrlock, _) ->
        sync_word st env at 0 @@ fun w ->
        sync_word st env at 4 @@ fun r ->
        Formula.mk_and (lock_is st w Z.zero) (lock_is st r Z.zero)
    | Modelled (Rwlock_unlock, _) ->
        sync_word st env at 0 @@ fun w ->
        sync_word st env at 4 @@ fun r ->
        Formula.mk_or
          (lock_is st w (Z.of_int (k + 1)))
          (Formula.mk_neg (lock_is st r Z.zero))
    | Modelled (Barrier_await, _) ->
        operand st env at (Llvm.operand at 1) @@ fun t ->
        sync_word st env at 8 (fun round ->
            Formula.mk_or (lock_is st t Z.minus_one)
              (Formula.mk_neg (same_word st round t)))
    | Modelled (Thread_join, _) ->
        operand st env at (Llvm.operand at 0) @@ fun h ->
        Formula.or_of
          (join_cases env (names_thread st h (width st (Llvm.operand at 0))))
    | _ -> fmla_true

(* For a call inside a loop the progress rule reads: [true] when the callee
   performs no observable event and the translation follows it as written
   (pure arithmetic, the float library, [free], a fresh value with no input:
   [rand], an uninitialised or inexact value); [false] when the call is an
   observable event: input ([__VERIFIER_nondet_*], [__VERIFIER_assume] and
   the other environment functions SV-COMP's conventions give, which W1 of
   the three-valued theory reads as input, so that a loop branching on the
   environment is not assumable), output, an error or exit, synchronisation.
   Refused: a function the program defines (left after inlining, so recursive
   or kept by the inlining budget), whose body may or may not perform an
   event, and an external function read as [External_no_effect], whose
   library body is unknown.  Exactness of the rule's predicates rests on
   this table: an event read as silent makes the robust answers unsound, a
   silent call read as an event the UB-dependent one. *)
let progress_silent at (callee : Scope.callee) =
  match callee with
  | Intrinsic fn -> Llvm.value_name fn <> "llvm.trap" (* an abort *)
  | Defined _ ->
      unknown at
        "a call of a function the program defines inside a loop the progress \
         rule reads (left after inlining: recursive, or kept by the inlining \
         budget)"
  | Modelled (kind, fn) -> (
      match kind with
      | _ when Scope.is_thread_kind kind -> false
      | Nondet | Reach_error _ | Program_end | Assume | Cut | Output
      | Region_arbitrary _ | Region_range _ | Time | Descriptor | Status
      | Spurious_wakeup ->
          false
      | No_effect -> Llvm.value_name fn = "srand"
      | External ->
          unknown at
            "the external function %s inside a loop the progress rule reads \
             (whether it performs an observable event is not known)"
            (Llvm.value_name fn)
      | Uninit_marker | Wrap _ | Low_half _ | Rand | Rounding_mode | Byte_swap _
      | Inet_addr | Imaxabs | Free | Inexact_float | Libm _ | Float_bits _ ->
          true
      | Thread_create | Thread_join | Thread_exit | Thread_detach | Mutex_lock
      | Mutex_unlock | Mutex_trylock | Mutex_init | Mutex_destroy
      | Barrier_init | Barrier_arrive | Barrier_await | Barrier_destroy
      | Rwlock_init | Rwlock_rdlock | Rwlock_wrlock | Rwlock_unlock
      | Rwlock_destroy | Atomic_begin | Atomic_end ->
          false)

let rec edge st fns f role env ~from j =
  match st.aux with
  | Some a when f.region.(j) <> Some a.head ->
      (* the edge leaves the outermost marked loop: an observable event *)
      aux_exit a
  | _ ->
  let cfg = f.cfg in
  let source = cfg.blocks.(from) in
  let incoming phi =
    match List.find_opt (fun (_, b) -> b == source) (Llvm.incoming phi) with
    | Some (v, _) -> v
    | None -> unknown phi "a phi without a value for this edge"
  in
  let tracked_phis = List.filter (is_tracked st) cfg.phis.(j) in
  (* the phis of the target are assigned simultaneously: every incoming
     value is read in [env] *)
  held_operands st env
    (List.hd (cfg.phis.(j) @ [ Option.get (Llvm.block_terminator source) ]))
    (List.map (fun phi -> (phi, incoming phi)) tracked_phis)
  @@ fun ts ->
  let env' =
    List.fold_left2 (fun e phi t -> bind st e phi t) env tracked_phis ts
  in
  if kept st f (kind_of_role role) j then
    match (st.conc, st.aux) with
    | Some c, _ -> c.yield env' (Head j)
    | None, Some a -> aux_app st f a j env'
    | None, None -> pred_app st f role j env'
  else block_body st fns f role env' j

and block_body st fns f role env i =
  let instrs =
    Llvm.fold_right_instrs (fun x acc -> x :: acc) f.cfg.blocks.(i) []
  in
  instructions st fns f role env i instrs

(* [instructions st fns f role env i instrs]: the translation of [instrs],
   the rest of block [i] ([instructions_at]); with [Config.ub_events],
   [st.ub_site] names the first of [instrs] while it is translated and is
   restored on return.  Why the restoring: a guard is written after the rest
   of its block, which its continuation translates first ([guarded st g
   (continue ...)] evaluates [continue] before [guarded]), so without it a
   guard read the site of the block's last instruction (an overflowing
   [add] was labelled by the branch after it) *)
and instructions st fns f role env i instrs =
  if not st.config.Config.ub_events then
    instructions_at st fns f role env i instrs
  else begin
    let saved = st.ub_site in
    (match instrs with
    | instr :: _ -> st.ub_site <- ub_site_of instr
    | [] -> ());
    let result = instructions_at st fns f role env i instrs in
    st.ub_site <- saved;
    result
  end

and instructions_at st fns f role env i = function
  | [] -> Outcome.stop (Internal_error "a block without a terminator")
  | instr :: _
    when match st.conc with
         | Some c ->
             instr != c.start
             && (not (holds_region env c.thread))
             && is_step st instr
             && not (c.mover env instr)
         | None -> false ->
      (* the segment ends before its next step: the other threads may run.
         While this thread holds the atomic region no other thread is
         enabled, so a step there needs no position of its own; nor does a
         step that commutes with whatever the others may do first. *)
      (Option.get st.conc).yield env
        (At (i, Hashtbl.find f.cfg.instr_pos instr))
  | instr :: rest -> (
      (match st.conc with
      | Some c when is_step st instr -> c.steps <- instr :: c.steps
      | _ -> ());
      let continue env = instructions st fns f role env i rest in
      let edge_to target =
        edge st fns f role env ~from:i (Hashtbl.find f.cfg.block_index target)
      in
      let at = instr in
      match Llvm.instr_opcode instr with
      | PHI -> continue env
      | Fence -> continue env
      (* An unused result of an instruction that has no UB of its own adds
         nothing, and a choice ([zext] of an [i1], [select]) would copy the
         rest of the segment for it; clang leaves such values at -O0 (the
         [i64] [zext] of a condition it does not use). *)
      | (ICmp | Select | Trunc | ZExt | SExt) when Llvm.use_begin instr = None
        ->
          continue env
      | Add | Sub | Mul | UDiv | SDiv | URem | SRem | Shl | LShr | AShr | And
      | Or | Xor ->
          arith st env instr (fun g v ->
              guarded st g (continue (bind st env instr v)))
      | ICmp ->
          icmp st env instr (fun c ->
              continue (bind st env instr (bool_of_fmla c)))
      | Trunc | ZExt | SExt ->
          cast st env instr (fun v -> continue (bind st env instr v))
      | FAdd | FSub | FMul | FDiv | FRem | FNeg | FCmp | FPExt | FPTrunc
      | SIToFP | UIToFP | FPToSI | FPToUI
        when st.floats.Ir.held ->
          (if exact_floats st then float_exact else float_havoc) st env instr
            (fun v -> continue (bind st env instr v))
      | BitCast
        when exact_floats st
             && Ir.is_scalar ~floats:st.floats (Llvm.type_of instr) ->
          float_exact st env instr (fun v -> continue (bind st env instr v))
      | Select -> (
          held_operands st env at
            [
              (instr, Llvm.operand instr 0);
              (instr, Llvm.operand instr 1);
              (instr, Llvm.operand instr 2);
            ]
          @@ function
          | [ c; a; b ] ->
              if width st instr = 1 then
                continue
                  (bind st env instr
                     (bool_of_fmla
                        (Formula.mk_or
                           (Formula.mk_and (fmla_of_bool c) (fmla_of_bool a))
                           (Formula.mk_and
                              (Formula.mk_neg (fmla_of_bool c))
                              (fmla_of_bool b)))))
              else
                choose st st.config.Config.conditional_value (fmla_of_bool c) a
                  b (fun v -> continue (bind st env instr v))
          | _ -> assert false)
      | (Load | Store) when Option.is_some st.aux && Llvm.is_volatile instr ->
          (* a volatile access is an observable event (C11 5.1.2.3p6) *)
          aux_exit (Option.get st.aux)
      | Load ->
          let ty = Llvm.type_of instr in
          if Llvm.classify_type ty = Struct then
            load_struct st env at (Llvm.operand instr 0) ty (fun ts ->
                Hashtbl.replace st.aggs (number st instr) ts;
                continue env)
          else if Ir.is_held_float ~floats:st.floats ty then
            load ~float_access:true st env at (Llvm.operand instr 0)
              (width st instr) (fun t -> continue (bind st env instr t))
          else (
            if not (is_int_type ty) then unknown at "a load of a non-integer";
            (* the wrapping readings hold every value of a type as one in its
               unsigned range, an object's arbitrary contents included *)
            let n = width st instr in
            (* the value read is a holder, in the dual range
               ([holder_premise]) *)
            load st env at (Llvm.operand instr 0) n (fun t ->
                if st.mode = Int && wraps st && n > 1 then
                  wrap_reduced st ~site:"load" n (Some (dual_interval n)) t
                    (fun v -> continue (bind st env instr v))
                else continue (bind st env instr t)))
      | Store ->
          let value = Llvm.operand instr 0 in
          let ty = Llvm.type_of value in
          if Llvm.classify_type ty = Struct then
            store_struct st env at (Llvm.operand instr 1) ty
              (agg_of st at value) continue
          else
            held_operand st env at ~dest:(Llvm.operand instr 1) value
            @@ fun t ->
            store
              ~float_access:(Ir.is_held_float ~floats:st.floats ty)
              st env at (Llvm.operand instr 1) (width st value) t continue
      | Alloca -> (
          if
            (* arbitrary contents where the object is allocated, for paths
             that bypass its declaration *)
            Llvm.use_begin instr = None
          then continue env
          else
            let o = object_of st at instr in
            if marked o then continue env
            else
              match o.vlen with
              | None -> havoc st env o continue
              | Some len ->
                  (* a variable-length array: its length, read unsigned, is
                     kept for the bounds condition; fresh contents each time *)
                  length st env at (Llvm.operand instr 0) @@ fun (k, unit) ->
                  let t =
                    match k with
                    | Some t -> idx_scale st t (Z.of_int64 unit)
                    | None -> idx_num st (Z.of_int64 unit)
                  in
                  havoc st (comp_set env len t) o continue)
      | Ret when Option.is_some st.aux ->
          (* a return leaves every loop of the function *)
          aux_exit (Option.get st.aux)
      | Unreachable when Option.is_some st.aux ->
          (* UB: not a silent divergence (see [guarded]) *)
          guarded st fmla_false fmla_true
      | GetElementPtr -> continue env
      (* a block's index converted for [free], which uses it only there
         (Allowlist) and does nothing *)
      | IntToPtr -> continue env
      | Call -> call st fns f role env i instr rest
      | Ret when Ir.is_noreturn f.llfn ->
          (* a return from a function declared noreturn is UB *)
          guarded st fmla_false fmla_true
      | Ret -> (
          (* a return ends [W] and [S] (the caller continues); [T¬] says
             that this return is not the one with [r_e], [ḡ_e]; a thread's
             return finishes it, main's ends the process *)
          match role with
          | Prop -> (
              match st.conc with
              | Some c when c.thread > 0 -> c.yield env Done
              | _ -> fmla_true)
          | Ret { re; ge } ->
              let globals_equal =
                List.map
                  (fun (name, sort) ->
                    eq_value sort (SMap.find name ge) (SMap.find name env.globs))
                  (summary_globals st f)
              in
              let finish values =
                if List.length values <> List.length re then
                  Outcome.stop
                    (Internal_error "a return that does not match its function");
                Formula.mk_neg
                  (Formula.and_of
                     (List.map2
                        (fun (r, v) sort -> eq_value sort r v)
                        (List.combine re values) f.rets
                     @ globals_equal))
              in
              let slot =
                match f.sret with
                | Some p -> List.map (comp_get env) (object_of st at p).comps
                | None -> []
              in
              if Llvm.num_operands instr = 0 then finish slot
              else
                let v = Llvm.operand instr 0 in
                if Llvm.classify_type (Llvm.type_of v) = Struct then
                  finish (slot @ agg_of st at v)
                else operand st env at v @@ fun t -> finish (slot @ [ t ]))
      | Unreachable -> (
          match st.config.Config.ub_reading with
          | Stop_path ->
              note_stop st;
              fmla_true
          | Literal_c
            when st.config.Config.ub_events && Option.is_none st.conc ->
              ub_event_guard st fmla_false fmla_true
          | Literal_c -> fmla_false)
      | Br -> (
          match Llvm.get_branch instr with
          | Some (`Unconditional target) -> edge_to target
          | Some (`Conditional (c, _, _))
            when match Llvm.classify_value c with
                 | UndefValue | PoisonValue -> true
                 | _ -> false ->
              (* a branch on undef or poison is UB *)
              guarded st fmla_false fmla_true
          | Some (`Conditional (c, t, e)) ->
              operand st env at c @@ fun c ->
              let c = fmla_of_bool c in
              Formula.mk_and
                (Formula.mk_imply c (edge_to t))
                (Formula.mk_imply (Formula.mk_neg c) (edge_to e))
          | None -> unknown at "a branch")
      | Switch ->
          let cond = Llvm.operand instr 0 in
          let n = width st cond in
          let cases =
            List.init
              ((Llvm.num_operands instr - 2) / 2)
              (fun k ->
                ( Llvm.operand instr (2 + (2 * k)),
                  Llvm.block_of_value (Llvm.operand instr (3 + (2 * k))) ))
          in
          let default = Llvm.block_of_value (Llvm.operand instr 1) in
          operand st env at cond @@ fun x ->
          let eq_case k_val k =
            operand st env at k_val @@ fun kt ->
            (* an [i1] condition and its cases are Boolean terms in both
               modes, which no integer conversion applies to *)
            if n = 1 then k (iff (fmla_of_bool x) (fmla_of_bool kt))
            else
              match st.mode with
              | Bv -> k (bv_eq x kt)
              | Int ->
                  let r = range_of st ~wrap:(wraps st) [] cond in
                  let conv, rk =
                    if st.config.Config.int_reading = Config.Termcomp then
                      let rk = range_of st ~wrap:(wraps st) [] k_val in
                      (eq_conv st r rk, rk)
                    else (to_u, no_range)
                  in
                  conv st ~range:r n x (fun x' ->
                      conv st ~range:rk n kt (fun k' ->
                          k (atom (T_bool.mk_eq x' k'))))
          in
          let rec go acc_not = function
            | [] -> Formula.mk_imply (Formula.and_of acc_not) (edge_to default)
            | (kv, target) :: cs ->
                eq_case kv (fun e ->
                    Formula.mk_and
                      (Formula.mk_imply e (edge_to target))
                      (go (Formula.mk_neg e :: acc_not) cs))
          in
          go [] cases
      | ExtractValue -> (
          (* the element's leaves of the struct value *)
          let agg = Llvm.operand instr 0 in
          let terms = agg_of st at agg in
          let path = Array.to_list (Ir.indices instr) in
          let paths = leaf_index_paths st at (Llvm.type_of agg) in
          if List.length paths <> List.length terms then
            Outcome.stop
              (Internal_error "a struct value with a wrong number of leaves");
          let mine =
            List.filter_map
              (fun (p, t) -> if under path p then Some t else None)
              (List.combine paths terms)
          in
          match mine with
          | [ t ] when Ir.is_scalar ~floats:st.floats (Llvm.type_of instr) ->
              continue (bind st env instr t)
          | ts when Llvm.classify_type (Llvm.type_of instr) = Struct ->
              Hashtbl.replace st.aggs (number st instr) ts;
              continue env
          | _ -> unknown at "an extractvalue of an element that is not a field")
      | Freeze ->
          (* the value itself; on a poison or undef constant one arbitrary
             value, the same at every use *)
          if not (Ir.is_scalar ~floats:st.floats (Llvm.type_of instr)) then
            unknown at "a freeze of a value that is not an integer";
          operand st env at (Llvm.operand instr 0) (fun t ->
              continue (bind st env instr t))
      | InsertValue ->
          let agg = Llvm.operand instr 0 and elem = Llvm.operand instr 1 in
          let ty = Llvm.type_of instr in
          let base k =
            match Llvm.classify_value agg with
            | UndefValue | PoisonValue ->
                let xs =
                  List.map (fun sort -> fresh_var st sort) (leaf_sorts st ty)
                in
                forall_vars xs (k (List.map (fun (x, s) -> Term.mk_var x s) xs))
            | _ -> k (agg_of st at agg)
          in
          let path = Array.to_list (Ir.indices instr) in
          let paths = leaf_index_paths st at ty in
          base @@ fun old ->
          (* the leaves under [path], in order, are replaced by the element's,
             one for one *)
          let put news =
            if List.length (List.filter (under path) paths) <> List.length news
            then
              unknown at
                "an insertvalue whose element does not match the leaves it \
                 replaces";
            let rec go olds news acc = function
              | [] -> List.rev acc
              | p :: rest ->
                  if under path p then
                    go (List.tl olds) (List.tl news) (List.hd news :: acc) rest
                  else go (List.tl olds) news (List.hd olds :: acc) rest
            in
            Hashtbl.replace st.aggs (number st instr) (go old news [] paths);
            continue env
          in
          if Llvm.classify_type (Llvm.type_of elem) = Struct then
            put (agg_of st at elem)
          else operand st env at elem (fun t -> put [ t ])
      | op -> unknown at "the instruction %s" (Ir.opcode_name op))

and call st fns f role env i instr rest =
  let at = instr in
  let continue env = instructions st fns f role env i rest in
  match Scope.classify_callee ~floats:st.floats instr with
  | callee when Option.is_some st.aux && not (progress_silent at callee) ->
      (* an observable event inside the marked loop *)
      aux_exit (Option.get st.aux)
  | Intrinsic fn -> intrinsic st env instr (Llvm.value_name fn) continue
  | Defined _ when Option.is_some st.conc ->
      unknown at "a call left after inlining"
  | Defined callee -> defined_call st fns f role env at callee continue
  | Modelled (kind, _) when Scope.is_thread_kind kind ->
      thread_call st env at kind continue
  | Modelled (kind, fn) -> (
      let name = Llvm.value_name fn in
      match kind with
      | Libm reading ->
          libm_call st env instr name reading (fun v -> continue (bind st env instr v))
      | Nondet | Uninit_marker | Inexact_float ->
          (* an inexact value, any float, is not an input of the program:
             under the exact reading a NO resting on it is not sound (under
             the havoc reading every floating-point value is arbitrary, and
             reading one makes the problem inexact already) *)
          if (match kind with Inexact_float -> true | _ -> false) && exact_floats st then
            inexact st at (Printf.sprintf "%s (a value the model does not compute)" name);
          let n = width st instr in
          let x = fresh_var st (sort_of_value st instr) in
          let xt = Term.mk_var (fst x) (snd x) in
          (* a floating-point nondet is any value of its type, NaN and the
             infinities included *)
          let range =
            if n = 1 || Ir.is_held_float ~floats:st.floats (Llvm.type_of instr)
            then fmla_true
            else nondet_range st at name n xt
          in
          Formula.mk_forall [ x ]
            (Formula.mk_imply range (continue (bind st env instr xt)))
      | Assume -> (
          operand st env at (Llvm.operand instr 0) @@ fun c ->
          let holds =
            if width st (Llvm.operand instr 0) = 1 then fmla_of_bool c
            else
              match st.mode with
              | Int -> Formula.mk_neg (atom (T_bool.mk_eq c (T_int.zero ())))
              | Bv ->
                  Formula.mk_neg
                    (bv_eq c (bv_num (width st (Llvm.operand instr 0)) Z.zero))
          in
          (* assume(0) loops forever: it never returns, and it
             does not terminate.  In the concurrent mode it is a step whose
             failing branch goes back to the same position, so the other
             threads can run beside the loop and every property reads it
             as the infinite execution it is *)
          (* Under [Assume_exits] (a declared-only [__VERIFIER_assume] read
             as termCOMP defines it) assume(0) ends the execution instead: it
             terminates and is safe *)
          match (st.conc, role, st.property, st.config.Config.assume_reading) with
          | Some _, _, _, Config.Assume_exits ->
              unknown at
                "__VERIFIER_assume read as ending the execution in a \
                 concurrent program"
          | Some c, _, _, Config.Assume_loops ->
              Formula.mk_and
                (Formula.mk_imply holds (continue env))
                (Formula.mk_imply (Formula.mk_neg holds)
                   (c.yield env (At (i, Hashtbl.find f.cfg.instr_pos instr))))
          | None, Prop, Termination, Config.Assume_loops ->
              Formula.mk_and holds (continue env)
          | None, _, _, Config.Assume_exits ->
              note_stop st;
              Formula.mk_imply holds (continue env)
          | None, _, _, Config.Assume_loops -> Formula.mk_imply holds (continue env))
      | Cut ->
          (* an execution where the argument is 0 ends there: it terminates,
             is safe, and does not return *)
          operand st env at (Llvm.operand instr 0) @@ fun c ->
          let holds =
            match st.mode with
            | Int -> Formula.mk_neg (atom (T_bool.mk_eq c (T_int.zero ())))
            | Bv ->
                Formula.mk_neg
                  (bv_eq c (bv_num (width st (Llvm.operand instr 0)) Z.zero))
          in
          note_stop st;
          Formula.mk_imply holds (continue env)
      | Low_half _ ->
          (* the identity in C and in every reading: the call only states a
             range ([range_of], [interval_of]) *)
          operand st env at (Llvm.operand instr 0) @@ fun a ->
          continue (bind st env instr a)
      | Wrap (signed, n) ->
          (* In C the call converts its argument to the N-bit type, which the
             BV mode's value already is.  In Int mode no reading reduces the
             result of an arithmetic operation, so the value is reduced here
             into the type's range modulo 2^N, unless its holder is known to
             lie there already; the name is the only place the signedness is
             written.  Under [wrap_reduction = One_period] a holder known to
             lie within one period of the range is reduced by one choice
             between two linear terms instead of the remainder: the same
             value on that interval (for [a] in [lo, hi + 2^N), [a mod 2^N]
             taken into [lo, hi) is [a] or [a - 2^N]), so the problem's
             meaning is unchanged, and an invariant over linear terms that
             keeps the counter below the bound excludes the reducing side. *)
          let x = Llvm.operand instr 0 in
          operand st env at x @@ fun a ->
          let k value = continue (bind st env instr value) in
          begin match st.mode with
          | Bv -> k a
          | Int -> (
              (* the range [lo, hi) and its period 2^N *)
              let lo, hi =
                if signed then (Z.neg (pow2 (n - 1)), pow2 (n - 1))
                else (Z.zero, pow2 n)
              in
              let period = pow2 n in
              let one_period =
                match st.config.Config.wrap_reduction with
                | Config.One_period | Config.One_period_all
                | Config.Unguarded_only ->
                    true
                | Config.Remainder -> false
              in
              (* the census of [One_period]: one line per reduction it
                 writes, under LLVMFRONT_STATS *)
              let note_one_period dir =
                if Sys.getenv_opt "LLVMFRONT_STATS" <> None then
                  Printf.eprintf "wrap one-period: %s%d %s\n%!"
                    (if signed then "s" else "u")
                    n dir
              in
              match
                interval_of st ~wrap:(wraps st) ~havoc:(havocs st) [] x
              with
              | Some (l, h) when Z.geq l lo && Z.lt h hi -> k a
              (* [a] in [lo, hi + 2^N): its residue in the range is [a] below
                 [hi] and [a - 2^N] from [hi] on (the holder of an unsigned
                 counter plus one) *)
              | Some (l, h)
                when one_period && Z.geq l lo && Z.lt h (Z.add hi period) ->
                  note_one_period "above";
                  choose st st.config.Config.signedness_conversion
                    (atom (T_int.mk_geq a (int_num hi)))
                    (T_int.mk_sub a (int_num period))
                    a k
              (* [a] in [lo - 2^N, hi): [a + 2^N] below [lo], else [a] (the
                 holder of an unsigned counter minus one) *)
              | Some (l, h)
                when one_period && Z.geq l (Z.sub lo period) && Z.lt h hi ->
                  note_one_period "below";
                  choose st st.config.Config.signedness_conversion
                    (atom (T_int.mk_lt a (int_num lo)))
                    (T_int.mk_add a (int_num period))
                    a k
              | _ ->
                  k
                    (if signed then
                       T_int.mk_sub
                         (erem (T_int.mk_add a (half n)) (pow2 n))
                         (half n)
                     else erem a (pow2 n)))
          end
      | Float_bits (false, n) ->
          operand st env at (Llvm.operand instr 0) @@ fun a ->
          (* under the exact reading the float of that pattern; otherwise
             the float is held as its bits *)
          continue
            (bind st env instr
               (if exact_floats st then float_of_bits st n a else a))
      | Float_bits (true, n) ->
          operand st env at (Llvm.operand instr 0) @@ fun a ->
          if exact_floats st then
            float_bits st at n a (fun v -> continue (bind st env instr v))
          else begin
            inexact st at
              "the bits of a floating-point value read as an integer";
            let value = match st.mode with Bv -> a | Int -> erem a (pow2 n) in
            continue (bind st env instr value)
          end
      | Reach_error _ when st.config.Config.ub_only_errors && Option.is_none st.conc ->
          (* only the guarded undefined operations are violations *)
          fmla_true
      | Reach_error label -> (
          match (st.conc, role, st.property, label) with
          | Some c, _, _, _ -> c.error
          | None, Prop, Unreach_call, None -> fmla_false
          | None, Prop, Unreach_call, Some label ->
              atom (Atom.mk_pvar_app (error_event_pred st label) [] [])
          | None, _, _, _ -> fmla_true)
      | Program_end -> fmla_true
      | Free -> continue env
      | Region_arbitrary global -> (
          (* The new Ptr2Arr's region arrays (and the scalars it keeps a
             region's one cell in) are C globals, which start at 0, but they
             stand for heap and local objects whose contents are
             indeterminate; Ptr2Arr calls this at the head of main, before it
             writes the static objects, and where a scalar cell's block is
             allocated.  A global the translated code never accesses has no
             components, and its contents do not matter. *)
          match Llvm.lookup_global global (Llvm.global_parent fn) with
          | Some g -> (
              match Hashtbl.find_opt st.objects g with
              | Some o -> havoc st env o continue
              | None -> continue env)
          | None -> unknown at "%s names no global variable" name)
      | Region_range global -> (
          (* Ptr2Arr's model of __VERIFIER_nondet_memory over a range of a
             region array; a global the translated code never accesses has
             no components, and its contents do not matter *)
          match Llvm.lookup_global global (Llvm.global_parent fn) with
          | Some g -> (
              match Hashtbl.find_opt st.objects g with
              | Some o ->
                  as_index st env at (Llvm.operand instr 0) @@ fun lo ->
                  as_index st env at (Llvm.operand instr 1) @@ fun n ->
                  arbitrary_range st env at o lo n continue
              | None -> continue env)
          | None -> unknown at "%s names no global variable" name)
      | No_effect -> continue env
      | Rounding_mode ->
          operand st env at (Llvm.operand at 0) @@ fun m ->
          st.pending_rounding <- Some m;
          continue env
      | Spurious_wakeup ->
          inexact st at
            "pthread_cond_wait (read as returning without a signal too)";
          continue env
      | Rand | Time | Descriptor | Status | External ->
          (* a fresh value: rand's in [0, RAND_MAX], time's and an external
             function's of its type,
             a descriptor >= -1 and a status 0 or -1, both read as signed *)
          let draw env =
          if Llvm.use_begin instr = None then continue env
          else
            let n = width st instr in
            let x = fresh_var st (sort_of_width st n) in
            let xt = Term.mk_var (fst x) (snd x) in
            let int_num_of z =
              match st.mode with Int -> int_num z | Bv -> bv_num n z
            in
            let geq lo =
              match st.mode with
              | Int -> atom (T_int.mk_geq xt (int_num lo))
              | Bv ->
                  atom
                    (T_bv.mk_bvgeq ~size:(sz n) ~signed:(Some true) xt
                       (bv_num n lo))
            in
            let eq z = atom (T_bool.mk_eq xt (int_num_of z)) in
            let range =
              match kind with
              | Rand -> (
                  let max = Z.pred (pow2 31) in
                  match st.mode with
                  | Int ->
                      Formula.mk_and (geq Z.zero)
                        (atom (T_int.mk_leq xt (int_num max)))
                  | Bv ->
                      atom
                        (T_bv.mk_bvleq ~size:(sz n) ~signed:(Some false) xt
                           (bv_num n max)))
              | Descriptor ->
                  (* in Int mode a value of int also lies below 2^31 *)
                  Formula.mk_and (geq Z.minus_one)
                    (match st.mode with
                    | Int -> atom (T_int.mk_lt xt (int_num (pow2 31)))
                    | Bv -> fmla_true)
              | Status -> Formula.mk_or (eq Z.zero) (eq Z.minus_one)
              | Time -> (
                  (* time_t is signed; under termCOMP's reading a value is its
                     holder, so the bound is the type's too, but for
                     [Unconstrained] *)
                  match st.mode with
                  | Int
                    when st.config.Config.int_reading <> Config.Termcomp
                         || st.config.Config.nondet_range = Config.Type_range ->
                      Formula.mk_and
                        (geq (Z.neg (pow2 (n - 1))))
                        (atom (T_int.mk_lt xt (half n)))
                  | _ -> fmla_true)
              | _ -> (
                  (* an external function's result: every reading but
                     termCOMP's holds an integer by its signed representative,
                     whatever the C type's signedness, so the signed range of
                     the width is exact; under termCOMP's a value is its
                     holder, and the IR does not give the C type's signedness:
                     where a companion compile's debug information names the
                     result's C type as an integer of this width, that type's
                     range is exact; otherwise the bound is the union of both
                     ranges of the width, an over-approximation: a NO resting
                     on it is answered MAYBE *)
                  match st.mode with
                  | Int when st.config.Config.int_reading <> Config.Termcomp ->
                      Formula.mk_and
                        (geq (Z.neg (pow2 (n - 1))))
                        (atom (T_int.mk_lt xt (half n)))
                  | Int
                    when st.config.Config.nondet_range = Config.Type_range
                         && Scope.declared_result name = Some (true, n) ->
                      Formula.mk_and
                        (geq (Z.neg (pow2 (n - 1))))
                        (atom (T_int.mk_lt xt (half n)))
                  | Int
                    when st.config.Config.nondet_range = Config.Type_range
                         && Scope.declared_result name = Some (false, n) ->
                      Formula.mk_and (geq Z.zero)
                        (atom (T_int.mk_lt xt (int_num (pow2 n))))
                  | Int when st.config.Config.nondet_range = Config.Type_range ->
                      inexact st at
                        (Printf.sprintf
                           "the result of %s (its C type's signedness is not \
                            known: read in the union of the signed and the \
                            unsigned range)"
                           name);
                      Formula.mk_and
                        (geq (Z.neg (pow2 (n - 1))))
                        (atom (T_int.mk_lt xt (int_num (pow2 n))))
                  | _ -> fmla_true)
            in
            Formula.mk_forall [ x ]
              (Formula.mk_imply range (continue (bind st env instr xt)))
          in
          (match kind with
          | Rand | Time | Descriptor | Status -> draw env
          | _ ->
            (* [External_havoc]: the call may first write every global object
               (the rewriting's region arrays included), each of which gets
               new, arbitrary contents *)
            let returning =
              if st.config.Config.external_calls = Config.External_havoc then (
                if Option.is_some st.conc then
                  unknown at
                    "%s read as External_havoc in a concurrent program (a \
                     write the other threads would observe)"
                    name;
                havoc_globals st env draw)
              else draw env
            in
            (* [May_not_return]: the call may also never return.  Termination
               then fails wherever the call is reached, as one of its
               executions does not end; for a safety question an execution
               that ends there is safe, so the returning ones alone decide *)
            if st.config.Config.external_return = Config.May_not_return then (
              note_stop st;
              match (role, st.property) with
              | Prop, Termination -> fmla_false
              | _ -> returning)
            else returning)
      | Byte_swap n ->
          operand st env at (Llvm.operand instr 0) @@ fun a ->
          continue (bind st env instr (byte_swap st n a))
      | Inet_addr -> (
          match Scope.inet_addr_value instr with
          | Some v ->
              let z = Z.of_int64 v in
              continue
                (bind st env instr
                   (match st.mode with Int -> int_num z | Bv -> bv_num 32 z))
          | None ->
              unknown at "%s of anything but a constant decimal dotted quad"
                name)
      | Imaxabs -> absolute st env instr ~poison_at_min:true continue
      | Output ->
          (* no effect on the state; any int, also negative on error *)
          if Llvm.use_begin instr = None then continue env
          else
            let x = fresh_var st (sort_of_width st 32) in
            Formula.mk_forall [ x ]
              (continue (bind st env instr (Term.mk_var (fst x) (snd x))))
      | Thread_create | Thread_join | Thread_exit | Thread_detach | Mutex_lock
      | Mutex_unlock | Mutex_trylock | Mutex_init | Mutex_destroy | Barrier_init
      | Barrier_arrive | Barrier_await | Barrier_destroy | Rwlock_init
      | Rwlock_rdlock | Rwlock_wrlock | Rwlock_unlock | Rwlock_destroy
      | Atomic_begin | Atomic_end ->
          assert false)

(* The synchronisation calls, as one step each (the yield before them is
   the segment's).  Outside the concurrent mode (a single-threaded program
   that uses a mutex) the thread is 0 and the region has no effect.

   A mutex is its lock word: 0 unlocked, [k + 1] held by thread [k].  A
   lock or an unlock that cannot proceed makes the conjunct true, so the
   thread waits and the other threads' conjuncts carry the state on.  The
   handle receives the created thread's index, read back by a join, which
   proceeds only for a thread the control shows finished. *)
and thread_call st env at kind continue =
  let k, children =
    match st.conc with Some c -> (c.thread, c.children) | None -> (0, [])
  in
  let num = lock_value st in
  let result v env =
    if is_tracked st at && Llvm.use_begin at <> None then bind st env at v
    else env
  in
  let lock_word kk = load st env at (Llvm.operand at 0) 32 kk in
  let set_word value env kk = store st env at (Llvm.operand at 0) 32 value kk in
  let is_num = lock_is st in
  match kind with
  | Mutex_lock ->
      lock_word @@ fun w ->
      Formula.mk_imply (is_num w Z.zero)
        (set_word
           (num (Z.of_int (k + 1)))
           env
           (fun env -> continue (result (num Z.zero) env)))
  | Mutex_unlock ->
      lock_word @@ fun w ->
      Formula.mk_imply
        (is_num w (Z.of_int (k + 1)))
        (set_word (num Z.zero) env (fun env ->
             continue (result (num Z.zero) env)))
  | Mutex_trylock ->
      lock_word @@ fun w ->
      let free = is_num w Z.zero in
      Formula.mk_and
        (Formula.mk_imply free
           (set_word
              (num (Z.of_int (k + 1)))
              env
              (fun env -> continue (result (num Z.zero) env))))
        (Formula.mk_imply (Formula.mk_neg free)
           (continue (result (num (Z.of_int 16)) env)))
  | Mutex_init ->
      set_word (num Z.zero) env (fun env -> continue (result (num Z.zero) env))
  | Mutex_destroy | Barrier_destroy | Rwlock_destroy | Thread_detach ->
      continue (result (num Z.zero) env)
  | Rwlock_init ->
      set_sync_word st env at 0 (num Z.zero) (fun env ->
          set_sync_word st env at 4 (num Z.zero) (fun env ->
              continue (result (num Z.zero) env)))
  | Rwlock_rdlock ->
      (* any number of readers while no writer holds it (glibc's default
         prefers readers: a waiting writer does not hold them back) *)
      sync_word st env at 0 @@ fun w ->
      sync_word st env at 4 @@ fun r ->
      Formula.mk_imply (is_num w Z.zero)
        (set_sync_word st env at 4 (word_add st r 1) (fun env ->
             continue (result (num Z.zero) env)))
  | Rwlock_wrlock ->
      sync_word st env at 0 @@ fun w ->
      sync_word st env at 4 @@ fun r ->
      Formula.mk_imply
        (Formula.mk_and (is_num w Z.zero) (is_num r Z.zero))
        (set_sync_word st env at 0
           (num (Z.of_int (k + 1)))
           (fun env -> continue (result (num Z.zero) env)))
  | Rwlock_unlock ->
      (* the writer releases it; otherwise one reader leaves.  An unlock by
         a thread that holds it neither way is UB, read as waiting forever
         when nobody holds it *)
      sync_word st env at 0 @@ fun w ->
      sync_word st env at 4 @@ fun r ->
      let writer = is_num w (Z.of_int (k + 1)) in
      Formula.mk_and
        (Formula.mk_imply writer
           (set_sync_word st env at 0 (num Z.zero) (fun env ->
                continue (result (num Z.zero) env))))
        (Formula.mk_imply
           (Formula.mk_and (Formula.mk_neg writer)
              (Formula.mk_neg (is_num r Z.zero)))
           (set_sync_word st env at 4 (word_add st r (-1)) (fun env ->
                continue (result (num Z.zero) env))))
  | Barrier_init ->
      (* a count of 0 is [EINVAL] and leaves the barrier as it was *)
      operand st env at (Llvm.operand at 2) @@ fun count ->
      let zero = is_num count Z.zero in
      Formula.mk_and
        (Formula.mk_imply zero (continue (result (num (Z.of_int 22)) env)))
        (Formula.mk_imply (Formula.mk_neg zero)
           (set_sync_word st env at 0 count (fun env ->
                set_sync_word st env at 4 (num Z.zero) (fun env ->
                    set_sync_word st env at 8 (num Z.zero) (fun env ->
                        continue (result (num Z.zero) env))))))
  | Barrier_arrive ->
      sync_word st env at 0 @@ fun count ->
      sync_word st env at 4 @@ fun arrived ->
      sync_word st env at 8 @@ fun round ->
      let arrived' = word_add st arrived 1 in
      (* the next round's number; under bit-vectors it stays below 2^31, so
         it is never -1, the ticket of the last arrival (it cannot come back
         to the number a waiter holds before the waiter arrives again) *)
      let round' =
        match st.mode with
        | Int -> T_int.mk_add round (int_num Z.one)
        | Bv ->
            T_bool.ifte
              (lock_is st round (Z.of_int 0x7fffffff))
              (bv_num 32 Z.zero)
              (T_bv.mk_bvadd ~size:(sz 32) round (bv_num 32 Z.one))
      in
      let last = same_word st arrived' count in
      Formula.mk_and
        (Formula.mk_imply last
           (set_sync_word st env at 4 (num Z.zero) (fun env ->
                set_sync_word st env at 8 round' (fun env ->
                    continue (result (num Z.minus_one) env)))))
        (Formula.mk_imply (Formula.mk_neg last)
           (set_sync_word st env at 4 arrived' (fun env ->
                continue (result round env))))
  | Barrier_await ->
      (* the last arrival goes on at once; the others once the round they
         arrived in has ended *)
      operand st env at (Llvm.operand at 1) @@ fun t ->
      sync_word st env at 8 @@ fun round ->
      let serial = is_num t Z.minus_one in
      Formula.mk_and
        (Formula.mk_imply serial (continue (result (num Z.minus_one) env)))
        (Formula.mk_imply
           (Formula.mk_and (Formula.mk_neg serial)
              (Formula.mk_neg (same_word st round t)))
           (continue (result (num Z.zero) env)))
  | Atomic_begin ->
      continue (set_owner env (if Option.is_none st.conc then -1 else k))
  | Atomic_end -> continue (set_owner env (-1))
  | Thread_exit -> (
      (* in main too: POSIX ends main's thread and lets the process run on
         until the last thread finishes *)
      match st.conc with
      | Some c -> c.yield env Done
      | None -> unknown at "pthread_exit in a program that creates no thread")
  | Thread_create -> (
      match List.assq_opt at children with
      | None ->
          unknown at "pthread_create at a site that is not a thread of its own"
      | Some j ->
          let start = Scope.thread_start at in
          let with_arg kk =
            match Llvm.params start with
            | [| param |]
              when is_tracked st param && Llvm.use_begin param <> None ->
                operand st env at (Llvm.operand at 3) (fun a ->
                    kk (IntMap.singleton (number st param) a))
            | _ -> kk IntMap.empty
          in
          with_arg @@ fun entry ->
          let env = start_thread env j entry in
          let hw = 8 * Llvm_target.DataLayout.pointer_size st.layout in
          let handle =
            match st.mode with
            | Int -> int_num (Z.of_int j)
            | Bv -> bv_num hw (Z.of_int j)
          in
          store st env at (Llvm.operand at 0) hw handle (fun env ->
              continue (result (num Z.zero) env)))
  | Thread_join ->
      operand st env at (Llvm.operand at 0) @@ fun h ->
      let is_j = names_thread st h (width st (Llvm.operand at 0)) in
      Formula.and_of
        (List.map
           (fun g -> Formula.mk_imply g (continue (result (num Z.zero) env)))
           (join_cases env is_j))
  | Nondet | Reach_error _ | Program_end | Assume | Uninit_marker | Output | Cut
  | Rand | Time | No_effect | External | Descriptor | Status | Inet_addr | Imaxabs | Free
  | Region_arbitrary _ | Region_range _ | Wrap _ | Low_half _ | Byte_swap _ | Inexact_float | Float_bits _
  | Libm _
  | Spurious_wakeup
  | Rounding_mode ->
      (* only the synchronisation calls come here (Scope.is_thread_kind) *)
      assert false

(* The intrinsics.  [llvm.abs] and the overflow builtins are read
   in both modes; an [*.with.overflow] result is a pair kept for the
   [extractvalue]s that follow it in its block. *)
and intrinsic st env instr name continue =
  let at = instr in
  let has prefix = String.starts_with ~prefix name in
  if has "llvm.dbg.declare" then
    (* a local array or struct gets arbitrary contents where it is declared,
       so one declared in a loop is fresh on every iteration; a parameter's
       declaration (a struct passed by value) changes nothing *)
    match Ir.declared_slot instr with
    | Some slot
      when Llvm.classify_value slot = Instruction Alloca
           && Llvm.use_begin slot <> None
           && Ir.declared_arg instr = 0 ->
        let o = object_of st at slot in
        if marked o then continue env else havoc st env o continue
    | _ -> continue env
  else if
    has "llvm.dbg." || has "llvm.stacksave" || has "llvm.stackrestore"
    || has "llvm.lifetime.end."
    (* a scope of noalias metadata, which the translation does not read *)
    || has "llvm.experimental.noalias.scope.decl"
  then continue env
  else if has "llvm.lifetime.start." then
    let size = Llvm.int64_of_const (Llvm.operand instr 0) in
    let p = Llvm.operand instr 1 in
    match Llvm.classify_value p with
    | Instruction Alloca when size <> None && size = alloca_bytes st p ->
        if Llvm.use_begin p = None then continue env
        else havoc st env (object_of st at p) continue
    | _ -> unknown at "a lifetime marker other than on a whole local variable"
  else if Ir.held_float_intrinsic ~floats:st.floats name && exact_floats st then
    float_intrinsic st env instr name (fun v -> continue (bind st env instr v))
  else if Ir.held_float_intrinsic ~floats:st.floats name then (
    (* an arbitrary result; [llvm.is.fpclass] gives a Boolean *)
    if not (Ir.is_held_float ~floats:st.floats (Llvm.type_of instr)) then
      inexact st at "a floating-point classification";
    let x = fresh_var st (sort_of_width st (width st instr)) in
    Formula.mk_forall [ x ]
      (continue (bind st env instr (Term.mk_var (fst x) (snd x)))))
  else if has "llvm.memset." then memset st env at instr continue
  else if has "llvm.memcpy." then
    memcpy st env at instr ~overlap_ub:true continue
  else if has "llvm.memmove." then
    memcpy st env at instr ~overlap_ub:false continue
  else if name = "llvm.trap" then (
    note_stop st;
    fmla_true)
  else if name = "llvm.ubsantrap" then
    (* a check clang inserted found UB (-fsanitize-trap): the path stops by
       default, a violation under the literal C reading *)
    guarded st fmla_false fmla_true
  else if name = "llvm.assume" then
    operand st env at (Llvm.operand instr 0) @@ fun c ->
    guarded st (fmla_of_bool c) (continue env)
  else if has "llvm.abs." then
    absolute st env instr
      ~poison_at_min:(Llvm.int64_of_const (Llvm.operand instr 1) <> Some 0L)
      continue
  else if
    has "llvm.ctpop." || has "llvm.ctlz." || has "llvm.cttz."
    || has "llvm.bswap."
  then
    let x = Llvm.operand instr 0 in
    let n = width st instr in
    match st.mode with
    | Int -> unknown at "the intrinsic %s in Int mode" name
    | Bv when n = 1 -> unknown at "the intrinsic %s on i1" name
    | Bv when has "llvm.bswap." && n mod 16 <> 0 ->
        unknown at "the intrinsic %s on i%d" name n
    | Bv ->
        let size = sz n in
        operand st env at x @@ fun a ->
        (* a step's value is named by a variable, so that no term repeats a
           growing one: the smearing doubles its operand at every step *)
        let named e k =
          let t, sort = fresh_var st (T_bv.SBV size) in
          let tt = Term.mk_var t sort in
          Formula.mk_forall [ (t, sort) ] (Formula.mk_imply (bv_eq tt e) (k tt))
        in
        let bit_count e =
          let bits =
            List.init n (fun i ->
                T_bv.mk_bvzext ~size:(sz 1) (n - 1)
                  (T_bv.mk_bvextract ~size i i e))
          in
          List.fold_left (T_bv.mk_bvadd ~size) (List.hd bits) (List.tl bits)
        in
        (* every bit below the highest set bit (lshr), or above the lowest
           (shl), set too *)
        let smear shift e k =
          let rec go step e =
            if step >= n then k e
            else
              named
                (T_bv.mk_bvor ~size e
                   (shift ~size e (bv_num n (Z.of_int step))))
                (go (2 * step))
          in
          go 1 e
        in
        let finish v = continue (bind st env instr v) in
        if has "llvm.ctpop." then finish (bit_count a)
        else if has "llvm.bswap." then finish (byte_swap st n a)
        else
          (* with the flag true, a zero argument gives poison, which stops
             the path *)
          let zero_is_poison =
            Llvm.int64_of_const (Llvm.operand instr 1) <> Some 0L
          in
          let g =
            if zero_is_poison then Formula.mk_neg (bv_eq a (bv_num n Z.zero))
            else fmla_true
          in
          guarded st g
            (smear
               (fun ~size e k ->
                 if has "llvm.ctlz." then T_bv.mk_bvlshr ~size e k
                 else T_bv.mk_bvshl ~size e k)
               a
               (fun s ->
                 finish
                   (T_bv.mk_bvsub ~size (bv_num n (Z.of_int n)) (bit_count s))))
  else
    let overflow =
      List.find_opt
        (fun op -> has ("llvm." ^ op ^ ".with.overflow."))
        [ "sadd"; "uadd"; "ssub"; "usub"; "smul"; "umul" ]
    in
    match overflow with
    | None -> unknown at "the intrinsic %s" name
    | Some op -> (
        let signed = op.[0] = 's' in
        let kind = String.sub op 1 3 in
        let x = Llvm.operand instr 0 and y = Llvm.operand instr 1 in
        let n = width st x in
        operands st env at [ x; y ] @@ function
        | [ a; b ] -> (
            let finish value flag =
              Hashtbl.replace st.aggs (number st instr)
                [ value; bool_of_fmla flag ];
              continue env
            in
            match st.mode with
            | Bv ->
                let size = sz n in
                let value, no_overflow =
                  match kind with
                  | "add" ->
                      ( T_bv.mk_bvadd ~size a b,
                        (if signed then bv_no_signed_overflow
                         else bv_no_unsigned_overflow)
                          n ~sub:false a b )
                  | "sub" ->
                      ( T_bv.mk_bvsub ~size a b,
                        (if signed then bv_no_signed_overflow
                         else bv_no_unsigned_overflow)
                          n ~sub:true a b )
                  | _ ->
                      ( T_bv.mk_bvmul ~size a b,
                        (if signed then bv_no_signed_mul_overflow
                         else bv_no_unsigned_mul_overflow)
                          n a b )
                in
                finish value (Formula.mk_neg no_overflow)
            | Int ->
                let conv = if signed then to_s else to_u in
                conv st ~range:(range_of st ~wrap:(wraps st) [] x) n a
                @@ fun a' ->
                conv st ~range:(range_of st ~wrap:(wraps st) [] y) n b
                @@ fun b' ->
                let r =
                  match kind with
                  | "add" -> T_int.mk_add a' b'
                  | "sub" -> T_int.mk_sub a' b'
                  | _ -> T_int.mk_mul a' b'
                in
                let lo, hi =
                  if signed then (Z.neg (pow2 (n - 1)), Z.pred (pow2 (n - 1)))
                  else (Z.zero, Z.pred (pow2 n))
                in
                (* the flag is whether the mathematical result leaves the
                   type's range, in both readings; only the modulo reading
                   reduces the value *)
                let flag =
                  Formula.mk_or
                    (atom (T_int.mk_lt r (int_num lo)))
                    (atom (T_int.mk_gt r (int_num hi)))
                in
                let value = if reduces st then erem r (pow2 n) else r in
                finish value flag)
        | _ -> assert false)

(* A call to a defined function:
     W:   W_g_entry(ā, ḡ) ∧ ∀r, ḡ'. ( T¬_g_entry(ā, ḡ, r, ḡ') ∨ rest[r/%r, ḡ'/ḡ] )
     T¬:  ∀r, ḡ'. ( T¬_g_entry(ā, ḡ, r, ḡ') ∨ rest[r/%r, ḡ'/ḡ] )
   [S] is written as [W].  The point after the call is referred to once, so
   its body is the rest itself. *)
and defined_call st fns f role env at callee continue =
  let g = fn_of fns at callee in
  ignore f;
  let indexed =
    List.mapi (fun i p -> (i, p)) (Array.to_list (Ir.params callee))
  in
  let int_params = List.filter (fun (_, p) -> is_tracked st p) indexed in
  let struct_params =
    List.filter_map
      (fun (i, p) ->
        Option.map (fun sp -> (i, p, sp)) (Ir.struct_param callee i))
      indexed
  in
  List.iter
    (fun (i, p) ->
      if not (is_tracked st p || Ir.struct_param callee i <> None) then
        unknown at
          "a call with an argument that is neither an integer nor a struct \
           passed by pointer")
    indexed;
  operands st env at (List.map (fun (i, _) -> Llvm.operand at i) int_params)
  @@ fun ts ->
  let vals =
    List.fold_left2
      (fun m (_, p) t -> IntMap.add (number st p) t m)
      IntMap.empty int_params ts
  in
  (* a struct parameter starts from the components of the caller's object
     when the argument is a whole object of the parameter's type; the
     [sret] slot also receives the callee's at the return.  A [byval]
     argument elsewhere (a struct inside an array or another struct, at a
     constant or variable offset) is copied leaf by leaf: each leaf of the
     parameter is loaded from the argument's address plus the leaf's offset,
     as a load of that leaf there would read it.  This needs every leaf of
     the parameter to be outside any array, so that each is one component;
     an [sret] slot elsewhere would need the callee's leaves stored back,
     and is not read. *)
  let rec pass vals dest = function
    | [] -> after_call vals dest
    | (i, p, sp) :: rest -> (
        address st env at (Llvm.operand at i) @@ fun (o, b) ->
        let ty = match sp with Ir.Byval t | Ir.Sret t -> t in
        let po = object_of st at p in
        if b.bc = 0L && b.bterms = [] && o.count = Some 1 && o.elem == ty then
          let vals =
            List.fold_left2
              (fun m pc oc ->
                IntMap.add (Option.get pc.key) (comp_get env oc) m)
              vals po.comps o.comps
          in
          pass vals
            (match sp with Ir.Sret _ -> Some o | Ir.Byval _ -> dest)
            rest
        else
          match sp with
          | Ir.Byval _
            when List.for_all (fun pc -> pc.comp.Memory.dims = []) po.comps ->
              let rec copy vals = function
                | [] -> pass vals dest rest
                | pc :: pcs ->
                    let off =
                      Memory.leaf_offset st.layout ty pc.comp.Memory.path
                    in
                    load_at ~float_access:pc.comp.Memory.float st env at o
                      { b with bc = Int64.add b.bc off }
                      pc.comp.Memory.width
                    @@ fun t -> copy (IntMap.add (Option.get pc.key) t vals) pcs
              in
              copy vals po.comps
          | _ ->
              unknown at
                "a struct passed from a place other than a whole object of its \
                 type")
  and after_call vals dest =
    let callee_env = { vals; globs = env.globs; ctl = env.ctl } in
    let rs = List.map (fresh_var st) g.rets in
    let rts = List.map (fun (x, s) -> Term.mk_var x s) rs in
    let g' =
      List.map
        (fun (name, sort) -> (name, fresh_var st sort))
        (summary_globals st g)
    in
    let ge =
      List.fold_left
        (fun m (name, (x, s)) -> SMap.add name (Term.mk_var x s) m)
        env.globs g'
    in
    let summary = pred_app st g (Ret { re = rts; ge }) 0 callee_env in
    let env' =
      let env = { env with globs = ge } in
      let slot_n =
        match dest with Some o -> List.length o.comps | None -> 0
      in
      let slot = List.filteri (fun i _ -> i < slot_n) rts
      and value = List.filteri (fun i _ -> i >= slot_n) rts in
      let env =
        match dest with
        | Some o -> List.fold_left2 comp_set env o.comps slot
        | None -> env
      in
      match value with
      | [] -> env
      | [ t ] when is_tracked st at -> bind st env at t
      | ts ->
          Hashtbl.replace st.aggs (number st at) ts;
          env
    in
    let after =
      forall (rs @ List.map snd g') (Formula.mk_or summary (continue env'))
    in
    match role with
    | Prop -> Formula.mk_and (pred_app st g Prop 0 callee_env) after
    | Ret _ -> after
  in
  pass vals None struct_params

(* -- Cut points -------------------------------------------------- *)

(* A depth-first search over the predicate reference graph, at the
   granularity of blocks: a block refers to its successors and, for each call
   to a defined function in it, to that function's entry.  A point after a
   call has one incoming reference, so it is never the target of a back edge
   and merging it into its block changes no cut point.  [P] is searched from
   [main]'s entry, [R] from the entry of every called function; the targets
   of back edges are the cut points. *)
let callees_of st fns f i =
  Llvm.fold_right_instrs
    (fun instr acc ->
      if Llvm.instr_opcode instr = Call then
        match Scope.classify_callee ~floats:st.floats instr with
        | Defined callee -> fn_of fns instr callee :: acc
        | _ -> acc
      else acc)
    f.cfg.blocks.(i) []

let search st fns rk roots =
  let colour = Hashtbl.create 64 in
  let rec dfs f i =
    Hashtbl.replace colour (f.fname, i) 1;
    Hashtbl.replace f.visited (rk, i) ();
    let callees = callees_of st fns f i in
    let step g j =
      match Hashtbl.find_opt colour (g.fname, j) with
      | None -> dfs g j
      | Some 1 -> Hashtbl.replace g.cut (rk, j) ()
      | Some _ -> ()
    in
    List.iter (fun g -> step g 0) callees;
    List.iter (fun j -> step f j) f.cfg.succs.(i);
    Hashtbl.replace colour (f.fname, i) 2
  in
  List.iter
    (fun f -> if not (Hashtbl.mem colour (f.fname, 0)) then dfs f 0)
    roots

module PointSet = Set.Make (struct
  type t = string * int

  let compare = compare
end)

(* The cut points of [rk] as a feedback vertex set of the reference graph
   [search] walks, over the points it visited, chosen greedily (see
   [Config.Feedback_set]); replaces [search]'s back-edge targets.  The result
   cuts every cycle: a point is dropped only when no cycle passes it, a
   point taken is removed with its cycles, and bypassing a point [s] with
   one predecessor [p] and one successor [q] (by an edge from [p] to [q])
   turns each cycle through [s] into one through [p] and [q], which stay.
   Ties go to the least function name, then block index.  The greedy choice
   can take more than a cycle needs (a block of the highest degree inside a
   loop's body, then the loop's head as well), so a point taken is given
   back, latest first, when the points kept without it still cut every
   cycle of the original graph; the result is minimal, not minimum.

   A witness can place only a loop head's predicate (a loop head is a point
   a branch carrying [llvm.loop] goes back to), so with [Config.witness]:
   - for termination, the loop heads replace the other points as far as
     the set stays a cut: ties go to a loop head, the other points are given
     back before the heads, a kept point that is not a head is swapped for
     one, and then every head is kept and the other points only where a
     cycle passes no head.  A loop's transition invariant is the relation
     between consecutive visits of its head's predicate, which exists only
     when every cycle through the head returns to it without passing
     another cut point;
   - for the other properties, the set is the one chosen above, and [kept]
     keeps every loop head as a point of its own instead: a loop invariant
     needs only the head's predicate, which need not be a cut point.  Making
     the head a loop's only cut point puts the loop's update and the checks
     before it into one clause, and even adding it as a cut point beside the
     set's own changes the problem (its fixpoint kind and the order of the
     definitions); on nonlinear loops (a geometric series under a bounded
     counter) the solver then stopped returning where the set's own choice
     answered in about a second.
   Without a witness the set is the one chosen above. *)
let feedback_cuts st fns rk fs =
  let succ = (* global-ok: local to one call *) Hashtbl.create 64
  and pred = Hashtbl.create 64
  and fn = Hashtbl.create 16 in
  let get tbl k =
    Option.value (Hashtbl.find_opt tbl k) ~default:PointSet.empty
  in
  let add_edge a b =
    Hashtbl.replace succ a (PointSet.add b (get succ a));
    Hashtbl.replace pred b (PointSet.add a (get pred b))
  in
  let nodes = (* global-ok: local to one call *) ref [] in
  List.iter
    (fun f ->
      Hashtbl.replace fn f.fname f;
      Array.iteri
        (fun i _ ->
          if Hashtbl.mem f.visited (rk, i) then (
            nodes := (f.fname, i) :: !nodes;
            Hashtbl.remove f.cut (rk, i);
            List.iter
              (fun j -> add_edge (f.fname, i) (f.fname, j))
              f.cfg.succs.(i);
            List.iter
              (fun g -> add_edge (f.fname, i) (g.fname, 0))
              (callees_of st fns f i)))
        f.cfg.blocks)
    fs;
  let original = Hashtbl.copy succ in
  (* the loop heads: points a branch carrying [llvm.loop] goes back to, where
     a witness places a loop's invariant ([witness_map]) *)
  let head =
    let heads = (* global-ok: local to one call *) Hashtbl.create 16 in
    List.iter
      (fun f ->
        Array.iteri
          (fun j blk ->
            match Option.bind (Llvm.block_terminator blk) Ir.loop_start with
            | Some _ ->
                List.iter
                  (fun i -> Hashtbl.replace heads (f.fname, i) ())
                  f.cfg.succs.(j)
            | None -> ())
          f.cfg.blocks)
      fs;
    Hashtbl.mem heads
  in
  (* the loop heads replace the other points (termination with a witness) *)
  let to_heads =
    st.config.Config.witness
    && match st.property with Termination -> true | Unreach_call -> false
  in
  let taken = (* global-ok: local to one call *) ref [] in
  let alive =
    (* global-ok: local to one call *) ref (PointSet.of_list !nodes)
  in
  let remove v =
    alive := PointSet.remove v !alive;
    PointSet.iter
      (fun w -> Hashtbl.replace pred w (PointSet.remove v (get pred w)))
      (get succ v);
    PointSet.iter
      (fun w -> Hashtbl.replace succ w (PointSet.remove v (get succ w)))
      (get pred v);
    Hashtbl.remove succ v;
    Hashtbl.remove pred v
  in
  (* The rules below are tried in order, each on the least point it applies
     to: a point with an edge to itself is taken; a point with no successor
     or no predecessor is removed; a point with one predecessor and one
     successor is bypassed; otherwise the point of highest degree is taken
     (among those, a loop head when [to_heads], then the least).  The points
     each rule applies to are kept in a set of their own and updated only at
     the points whose edges change, so a step costs the size of what it
     changes rather than a scan of every point left, which took the square
     of the number of blocks on a function of tens of thousands of them. *)
  let selfs = (* global-ok: local to one call *) ref PointSet.empty
  and ends = (* global-ok: local to one call *) ref PointSet.empty
  and passes = (* global-ok: local to one call *) ref PointSet.empty in
  let module ByDegree = Set.Make (struct
    type t = int * int * (string * int)

    let compare = compare
  end) in
  let by_degree = (* global-ok: local to one call *) ref ByDegree.empty
  and key = (* global-ok: local to one call *) Hashtbl.create 64 in
  let set r v b = r := if b then PointSet.add v !r else PointSet.remove v !r in
  let forget v =
    List.iter (fun r -> set r v false) [ selfs; ends; passes ];
    match Hashtbl.find_opt key v with
    | Some k ->
        by_degree := ByDegree.remove k !by_degree;
        Hashtbl.remove key v
    | None -> ()
  in
  let refresh v =
    if PointSet.mem v !alive then (
      forget v;
      let s = get succ v and p = get pred v in
      let ns = PointSet.cardinal s and np = PointSet.cardinal p in
      set selfs v (PointSet.mem v s);
      set ends v (ns = 0 || np = 0);
      set passes v (ns = 1 && np = 1);
      let k = (-(ns + np), (if to_heads && head v then 0 else 1), v) in
      Hashtbl.replace key v k;
      by_degree := ByDegree.add k !by_degree)
  in
  PointSet.iter refresh !alive;
  let remove v =
    let around = PointSet.remove v (PointSet.union (get succ v) (get pred v)) in
    forget v;
    remove v;
    PointSet.iter refresh around
  in
  let take v =
    taken := v :: !taken;
    remove v
  in
  let rec reduce () =
    match PointSet.min_elt_opt !selfs with
    | Some v ->
        take v;
        reduce ()
    | None -> (
        match PointSet.min_elt_opt !ends with
        | Some v ->
            remove v;
            reduce ()
        | None -> (
            match PointSet.min_elt_opt !passes with
            | Some v ->
                let p = PointSet.choose (get pred v)
                and q = PointSet.choose (get succ v) in
                remove v;
                add_edge p q;
                refresh p;
                refresh q;
                reduce ()
            | None -> (
                match ByDegree.min_elt_opt !by_degree with
                | Some (_, _, best) ->
                    take best;
                    reduce ()
                | None -> ())))
  in
  reduce ();
  let acyclic cuts =
    let colour = Hashtbl.create 64 in
    let rec visit v =
      Hashtbl.replace colour v 1;
      let ok =
        PointSet.for_all
          (fun w ->
            PointSet.mem w cuts
            ||
            match Hashtbl.find_opt colour w with
            | None -> visit w
            | Some 1 -> false
            | Some _ -> true)
          (get original v)
      in
      Hashtbl.replace colour v 2;
      ok
    in
    List.for_all
      (fun v -> PointSet.mem v cuts || Hashtbl.mem colour v || visit v)
      !nodes
  in
  let others, heads = List.partition (fun v -> not (head v)) !taken in
  let cuts =
    List.fold_left
      (fun cuts v ->
        if acyclic (PointSet.remove v cuts) then PointSet.remove v cuts
        else cuts)
      (PointSet.of_list !taken)
      (if to_heads then others @ heads else !taken)
  in
  (* a kept point that is not a loop head is traded for one that is, when
     the cut stays one: the same number of points, more of them located *)
  let cuts =
    PointSet.fold
      (fun v cuts ->
        if (not to_heads) || head v || not (PointSet.mem v cuts) then cuts
        else
          let rest = PointSet.remove v cuts in
          match
            List.find_opt
              (fun h ->
                head h
                && (not (PointSet.mem h rest))
                && acyclic (PointSet.add h rest))
              (List.rev !nodes)
          with
          | Some h -> PointSet.add h rest
          | None -> cuts)
      cuts cuts
  in
  (* with a witness, every loop head is kept, since a witness needs each
     loop's predicate at its loop statement (an inner loop's head can cut
     its outer loop's cycles too); for termination the other points are
     then given back when the set still cuts every cycle *)
  let cuts =
    if not to_heads then cuts
    else
      let with_heads =
        List.fold_left
          (fun cuts v -> if head v then PointSet.add v cuts else cuts)
          cuts !nodes
      in
      if not to_heads then cuts
      else
        PointSet.fold
          (fun v cuts ->
            if head v || not (acyclic (PointSet.remove v cuts)) then cuts
            else PointSet.remove v cuts)
          with_heads with_heads
  in
  PointSet.iter
    (fun (fname, i) -> Hashtbl.replace (Hashtbl.find fn fname).cut (rk, i) ())
    cuts

(* The object a synchronisation call reads or writes in memory through its
   first argument: the handle [pthread_create] writes, the mutex, the
   barrier. *)
let sync_object st instr =
  match Scope.classify_callee ~floats:st.floats instr with
  | Modelled
      ( ( Thread_create | Mutex_lock | Mutex_unlock | Mutex_trylock | Mutex_init
        | Mutex_destroy | Barrier_init | Barrier_arrive | Barrier_await
        | Barrier_destroy | Rwlock_init | Rwlock_rdlock | Rwlock_wrlock
        | Rwlock_unlock | Rwlock_destroy ),
        _ ) ->
      Some (Llvm.operand instr 0)
  | _ -> None

(* The globals each point's predicate takes and each function's return
   summary takes (see [Config.global_liveness]), into [f.gat] and [f.gacc].
   A block accesses the components of every global object a load, a store,
   a [memset]/[memcpy]/[memmove] or a synchronisation call ([sync_object])
   in it addresses or a [__p2a_nondet_range_<global>] call in it names (it
   keeps the elements outside its range, so it reads the array), and every
   global when
   one of those has an address whose object is not known by its form; a
   function accesses what its blocks and its callees access, as a least
   fixpoint over the call graph.  A point takes what the blocks reachable
   from it (its own included) access, which is everything its predicate's
   body can read: a body is built forward from the point and stops at kept
   points, and a call in it passes on only what the callee accesses.  A
   global no access reaches is not read, so dropping it changes no
   predicate's meaning.  A write counts as an access (no global is ever
   taken as dead after a write), and a return summary takes the same set
   before and after, since a global a callee may write is also one it may
   leave as it was. *)
(* The arguments a call to a defined function passes as structs by
   pointer ([byval] or [sret]): the call reads (and for [sret] writes) the
   object each points into, as a load or store there would. *)
let struct_args instr =
  let callee = Ir.callee instr in
  if Llvm.is_declaration callee then []
  else
    List.filter_map
      (fun i ->
        if Ir.struct_param callee i <> None then Some (Llvm.operand instr i)
        else None)
      (List.init (Llvm.num_arg_operands instr) Fun.id)

let global_sets st fns fs =
  let all = SSet.of_list (List.map fst st.globals) in
  let comps_of p =
    match root_of p with
    | Some g when Llvm.classify_value g = GlobalVariable -> (
        match Hashtbl.find_opt st.objects g with
        | Some o ->
            SSet.of_list
              (List.filter_map
                 (fun cv ->
                   if Hashtbl.mem st.consts cv.cname then None
                   else Some cv.cname)
                 o.comps)
        | None -> SSet.empty)
    | Some _ -> SSet.empty
    | None -> all
  in
  let block_acc f i =
    Llvm.fold_left_instrs
      (fun acc instr ->
        match Llvm.instr_opcode instr with
        | Load -> SSet.union acc (comps_of (Llvm.operand instr 0))
        | Store -> SSet.union acc (comps_of (Llvm.operand instr 1))
        | Call when Llvm.classify_value (Ir.callee instr) = Function ->
            let name = Llvm.value_name (Ir.callee instr) in
            if
              List.exists
                (fun prefix -> String.starts_with ~prefix name)
                [ "llvm.memset."; "llvm.memcpy."; "llvm.memmove." ]
            then
              let acc = SSet.union acc (comps_of (Llvm.operand instr 0)) in
              if String.starts_with ~prefix:"llvm.memset." name then acc
              else SSet.union acc (comps_of (Llvm.operand instr 1))
            else if
              (* a library function read as [External_havoc] may write every
                 global *)
              st.config.Config.external_calls = Config.External_havoc
              && Llvm.is_declaration (Ir.callee instr)
              && (not (Llvm.is_intrinsic (Ir.callee instr)))
              && Scope.modelled_of_name ~defined:false name = None
            then all
            else if String.starts_with ~prefix:Scope.region_range_prefix name
            then
              match
                Llvm.lookup_global
                  (Scope.suffix ~prefix:Scope.region_range_prefix name)
                  (Llvm.global_parent (Ir.callee instr))
              with
              | Some g -> (
                  match Hashtbl.find_opt st.objects g with
                  | Some o ->
                      SSet.union acc
                        (SSet.of_list (List.map (fun cv -> cv.cname) o.comps))
                  | None -> acc)
              | None -> all
            else
              (match sync_object st instr with
              | Some p -> SSet.union acc (comps_of p)
              | None -> acc)
              |> fun acc ->
              List.fold_left
                (fun acc a -> SSet.union acc (comps_of a))
                acc (struct_args instr)
        | _ -> acc)
      SSet.empty f.cfg.blocks.(i)
  in
  let own = (* global-ok: local to one call *) Hashtbl.create 16 in
  List.iter
    (fun f ->
      Hashtbl.replace own f.fname
        (Array.init (Array.length f.cfg.blocks) (block_acc f)))
    fs;
  let callees = (* global-ok: local to one call *) Hashtbl.create 16 in
  List.iter
    (fun f ->
      Hashtbl.replace callees f.fname
        (Array.init (Array.length f.cfg.blocks) (callees_of st fns f)))
    fs;
  let total = (* global-ok: local to one call *) Hashtbl.create 16 in
  List.iter (fun f -> Hashtbl.replace total f.fname SSet.empty) fs;
  let acc_of g = Option.value (Hashtbl.find_opt total g.fname) ~default:all in
  let block_total f i =
    List.fold_left
      (fun acc g -> SSet.union acc (acc_of g))
      (Hashtbl.find own f.fname).(i)
      (Hashtbl.find callees f.fname).(i)
  in
  let rec fix () =
    let changed =
      List.fold_left
        (fun changed f ->
          let s = ref (Hashtbl.find total f.fname) in
          Array.iteri
            (fun i _ -> s := SSet.union !s (block_total f i))
            f.cfg.blocks;
          if SSet.equal !s (Hashtbl.find total f.fname) then changed
          else (
            Hashtbl.replace total f.fname !s;
            true))
        false fs
    in
    if changed then fix ()
  in
  fix ();
  List.iter
    (fun f ->
      let n = Array.length f.cfg.blocks in
      let bt = Array.init n (block_total f) in
      let summary = Hashtbl.find total f.fname in
      f.gacc <- Some summary;
      (* the blocks a block reaches are those of its strongly connected
         component and of the components that one reaches, which come
         before it in [Ir.components]' numbering: one pass in that order
         unions each component's own accesses with its successors' *)
      let comp, count = Ir.components f.cfg.succs in
      let reach = Array.make count SSet.empty in
      let members = Array.make count [] in
      Array.iteri (fun j c -> members.(c) <- j :: members.(c)) comp;
      for c = 0 to count - 1 do
        reach.(c) <-
          List.fold_left
            (fun acc j ->
              List.fold_left
                (fun acc k ->
                  if comp.(k) = c then acc else SSet.union acc reach.(comp.(k)))
                (SSet.union acc bt.(j))
                f.cfg.succs.(j))
            SSet.empty members.(c)
      done;
      for i = 0 to n - 1 do
        Hashtbl.replace f.gat (P, i) reach.(comp.(i));
        Hashtbl.replace f.gat (R, i) summary
      done)
    fs

(* -- Merging the occurrences of a predicate ------------------------------ *)

(* The number of occurrences of each predicate variable in [phi]. *)
let pvar_counts phi =
  let counts = (* global-ok: local to one call *) Hashtbl.create 16 in
  let rec count = function
    | Formula.Atom (Atom.App (Predicate.Var (q, _), _, _), _) ->
        Hashtbl.replace counts q
          (1 + Option.value (Hashtbl.find_opt counts q) ~default:0)
    | Formula.UnaryOp (_, a, _) -> count a
    | Formula.BinaryOp (_, a, b, _) ->
        count a;
        count b
    | Formula.Bind (_, _, a, _) -> count a
    | _ -> ()
  in
  count phi;
  counts

(* An occurrence of a predicate in a body: the conditions on the way to it,
   the variables bound by the universal quantifiers above it, and its
   arguments. *)
type occurrence = {
  conds : Formula.t list;
  bound : sort_env_list;
  oargs : Term.t list;
}

let mentions p phi = Core.Set.mem (Formula.pvs_of phi) p

let is_app_of p = function
  | Formula.Atom (Atom.App (Predicate.Var (q, _), _, _), _) -> Stdlib.( = ) q p
  | _ -> false

(* The occurrences of [p] in [phi], or [None] when one of them is not in a
   position [merge_occurrences] rewrites: a body is built from conjunctions,
   implications (a condition on the left), disjunctions [s \/ k] of a call's
   return summary [s], an atom other than [p], and what follows the call
   (the summary's negation a condition), and universal quantifiers, and an
   occurrence below only those is one of the clauses [forall x. c => p(a)]
   the body is the conjunction of.  A predicate in a condition keeps its
   polarity there: it occurs under two negations, the summary's and the
   implication's.  The summary itself is not an occurrence that can be
   merged: taking the continuation as its condition would put the
   continuation's predicates on the left of an implication, where they could
   no longer be merged in turn. *)
let rec occurrences p conds bound phi =
  let ( @? ) a b =
    match (a, b) with Some a, Some b -> Some (a @ b) | _ -> None
  in
  (* descends without asking [mentions] of the formula descended into, which
     would read the whole subformula at each level: a part with no [p]
     yields no occurrence either way *)
  match phi with
  | Formula.Atom (Atom.App (_, args, _), _) when is_app_of p phi ->
      Some [ { conds; bound; oargs = args } ]
  | Formula.BinaryOp (And, a, b, _) ->
      occurrences p conds bound a @? occurrences p conds bound b
  | Formula.BinaryOp (Imply, a, b, _) when not (mentions p a) ->
      occurrences p (a :: conds) bound b
  | Formula.BinaryOp (Or, (Formula.Atom _ as a), b, _) when not (mentions p a)
    ->
      occurrences p (Formula.mk_neg a :: conds) bound b
  | Formula.Bind (Forall, xs, b, _) -> occurrences p conds (xs @ bound) b
  | _ -> if mentions p phi then None else Some []

(* Whether the conditions of any two of [occs] exclude each other: one holds
   a condition whose negation the other holds, as the two arms of a branch
   do.  A variable such a condition mentions is free or bound by a
   quantifier above both occurrences (a quantified variable's name is unique
   to its quantifier), so it has one value at a point where both are
   asked.  A condition that holds a predicate (a call's return summary)
   cannot become the condition of a conditional term, which is a term and
   holds none, so such occurrences are not taken as exclusive. *)
let exclusive occs =
  let negates a b =
    match (a, b) with
    | Formula.UnaryOp (Not, a, _), b | b, Formula.UnaryOp (Not, a, _) ->
        Stdlib.( = ) a b
    | _ -> false
  in
  let rec pairs = function
    | [] -> true
    | o :: rest ->
        List.for_all
          (fun o' ->
            List.exists (fun c -> List.exists (negates c) o'.conds) o.conds)
          rest
        && pairs rest
  in
  List.for_all
    (fun o ->
      List.for_all (fun c -> Core.Set.is_empty (Formula.pvs_of c)) o.conds)
    occs
  && pairs occs

(* [phi] with every occurrence of [p] (all in the positions above) made
   true. *)
let drop p phi =
  (* [Some phi'] where the part held an occurrence and became [phi'], [None]
     where it is left as it was: a part with no [p] is returned itself, as
     asking [mentions] at each level did, without reading it once per level *)
  let rec go phi =
    match phi with
    | _ when is_app_of p phi -> Some fmla_true
    | Formula.BinaryOp (((And | Or | Imply) as op), a, b, _) -> (
        match (go a, go b) with
        | None, None -> None
        | a', b' ->
            let a = Option.value a' ~default:a
            and b = Option.value b' ~default:b in
            Some
              (match op with
              | And -> Formula.mk_and a b
              | Or -> Formula.mk_or a b
              | _ -> Formula.mk_imply a b))
    | Formula.Bind (Forall, xs, b, _) ->
        Option.map (Formula.mk_forall xs) (go b)
    | _ -> None
  in
  Option.value (go phi) ~default:phi

(* [phi] with the occurrences of each predicate that occurs more than once
   merged into one: the conjunction of the clauses [forall x_k. c_k =>
   p(a_k)] is [forall v x_1 ... x_n. (\/_k c_k /\ v = a_k) => p(v)] (a
   quantified variable's name is unique to its quantifier, so the union of
   the binders captures nothing), and the clauses are made true where they
   stood.  An argument that is the same term in every occurrence and
   mentions no quantified variable is passed as it is.  When the conditions
   of any two occurrences exclude each other (see [exclusive]), the
   arguments are chosen by conditional terms instead, [forall x_1 ... x_n.
   (\/_k c_k) => p(ite(c_1, a_1, ite(c_2, a_2, ... a_n)))], with no
   variable for them: at a point where [c_k] holds every other condition
   fails, so [p] is asked of [a_k] alone, as before.  Here an argument the
   same in every occurrence is passed as it is even when it mentions a
   quantified variable, which is bound over the merged clause too.  A quantified argument
   variable becomes an existential one in the dual problem, which proving
   non-termination needs to instantiate, so the conditional form is
   preferred.  [sorts] gives a predicate's parameter sorts; a predicate it
   does not know is left, and so is one for which [select q n] (its name
   and its number of occurrences) is false. *)
let merge_occurrences st sorts ~select phi =
  let counts = pvar_counts phi in
  Hashtbl.fold
    (fun q n acc ->
      if n >= 2 && Hashtbl.mem sorts q && select q n then q :: acc else acc)
    counts []
  |> List.sort compare
  |> List.fold_left
       (fun phi p ->
         match occurrences p [] [] phi with
         | None | Some ([] | [ _ ]) -> phi
         (* [merge_skip_lifted]: an occurrence under a quantifier stays *)
         | Some occs when st.config.Config.merge_skip_lifted && List.exists (fun o -> o.bound <> []) occs -> phi
         (* [merge_cfg_exclusive] with conditional terms: an occurrence whose
            conditions hold a predicate cannot be chosen by a term, and is
            left rather than given the quantified form *)
         | Some occs
           when st.config.Config.merge_cfg_exclusive && st.config.Config.merge_conditional
                && not (List.for_all (fun o -> List.for_all (fun c -> Core.Set.is_empty (Formula.pvs_of c)) o.conds) occs) ->
             phi
         | Some (o :: _ as occs) ->
             let bound =
               List.sort_uniq compare (List.concat_map (fun o -> o.bound) occs)
             in
             let bound_names = List.map fst bound in
             let quantified t =
               List.exists (fun x -> Core.Set.mem (Term.tvs_of t) x) bound_names
             in
             let shared i t =
               (not (quantified t))
               && List.for_all
                    (fun o -> Stdlib.( = ) (List.nth o.oargs i) t)
                    occs
             in
             let params =
               List.mapi
                 (fun i (t, sort) ->
                   if shared i t then `Shared t
                   else `Chosen (fresh_var st sort, i))
                 (List.combine o.oargs (Hashtbl.find sorts p))
             in
             let vs =
               List.filter_map
                 (function `Chosen (v, _) -> Some v | `Shared _ -> None)
                 params
             in
             let args =
               List.map
                 (function
                   | `Shared t -> t | `Chosen ((x, s), _) -> Term.mk_var x s)
                 params
             in
             let reach o =
               Formula.and_of
                 (List.rev o.conds
                 @ List.filter_map
                     (function
                       | `Chosen ((x, s), i) ->
                           Some
                             (eq_value s (Term.mk_var x s) (List.nth o.oargs i))
                       | `Shared _ -> None)
                     params)
             in
             let clause =
               if st.config.Config.merge_conditional && (st.config.Config.merge_cfg_exclusive || exclusive occs) then
                 let rec pick i = function
                   | [] -> assert false
                   | [ o ] -> List.nth o.oargs i
                   | o :: rest ->
                       let a = List.nth o.oargs i in
                       if
                         List.for_all
                           (fun o' -> Stdlib.( = ) (List.nth o'.oargs i) a)
                           rest
                       then a
                       else
                         T_bool.ifte
                           (Formula.and_of (List.rev o.conds))
                           a (pick i rest)
                 in
                 let args =
                   List.map
                     (function `Shared t -> t | `Chosen (_, i) -> pick i occs)
                     params
                 in
                 forall bound
                   (Formula.mk_imply
                      (Formula.or_of
                         (List.map
                            (fun o -> Formula.and_of (List.rev o.conds))
                            occs))
                      (atom (Atom.mk_pvar_app p (Hashtbl.find sorts p) args)))
               else
                 forall (vs @ bound)
                   (Formula.mk_imply
                      (Formula.or_of (List.map reach occs))
                      (atom (Atom.mk_pvar_app p (Hashtbl.find sorts p) args)))
             in
             Formula.mk_and (drop p phi) clause)
       phi

(* -- The problem -------------------------------------------------------- *)

(* The global objects the translated code reads or writes, each once. *)
let accessed_globals st fns =
  let seen = Hashtbl.create 16 and order = ref [] in
  let note p =
    match root_of p with
    | Some g
      when Llvm.classify_value g = GlobalVariable && not (Hashtbl.mem seen g) ->
        Hashtbl.add seen g ();
        order := g :: !order
    | _ -> ()
  in
  List.iter
    (fun llfn ->
      Llvm.iter_blocks
        (Llvm.iter_instrs (fun instr ->
             match Llvm.instr_opcode instr with
             | Load -> note (Llvm.operand instr 0)
             | Store -> note (Llvm.operand instr 1)
             | Call when Llvm.classify_value (Ir.callee instr) = Function -> (
                 let name = Llvm.value_name (Ir.callee instr) in
                 if
                   List.exists
                     (fun prefix -> String.starts_with ~prefix name)
                     [ "llvm.memset."; "llvm.memcpy."; "llvm.memmove." ]
                 then (
                   note (Llvm.operand instr 0);
                   if not (String.starts_with ~prefix:"llvm.memset." name) then
                     note (Llvm.operand instr 1))
                 else
                   (* a handle, a mutex or a barrier the synchronisation
                      calls access *)
                   match sync_object st instr with
                   | Some p -> note p
                   | None -> List.iter note (struct_args instr))
             | _ -> ()))
        llfn)
    fns;
  List.rev_map (fun g -> object_of st g g) !order

(* A global's components at the start: its initial value, an array
   as [const_array(0)] with its nonzero leaves stored.  A global that is
   only declared has no initial value to read: each component starts as
   one arbitrary value ([undef] at the component's sort, so an array
   component is an arbitrary array).  A declared mutex is refused, since a
   mutex is read as its lock word and must start unlocked. *)
let global_initial st ~undef o =
  if Llvm.is_declaration o.ovalue then (
    if Ir.is_sync_union o.elem then
      stop_unknown "the mutex %s is declared but not defined"
        (Llvm.value_name o.ovalue);
    List.map
      (fun cv ->
        ( cv.cname,
          undef
            (if cv.carray then T_array.SArray (index_sort st, cv.leaf)
             else cv.leaf) ))
      o.comps)
  else
  let at = o.ovalue in
  let constant (cv : cvar) c =
    let w = cv.comp.width in
    match Llvm.int64_of_const c with
    | _ when Llvm.classify_value c = UndefValue -> undef cv.leaf
    | _ when Llvm.classify_value c = ConstantFP && exact_floats st ->
        fp_const st at c
    (* under the havoc reading a floating-point constant's term is only
       copied (see [operand]) *)
    | _ when Llvm.classify_value c = ConstantFP -> undef cv.leaf
    | Some x when w = 1 ->
        if x = 0L then T_bool.mk_false () else T_bool.mk_true ()
    | Some x -> (
        match st.mode with
        | Int -> int_num (Z.of_int64 x)
        | Bv -> bv_num w (Z.of_int64 x))
    | None ->
        unknown at "the initial value of %s cannot be read"
          (Llvm.value_name o.ovalue)
  in
  let zero (cv : cvar) =
    let w = cv.comp.width in
    if exact_floats st && cv.comp.Memory.float then fp_zero (fmt_of_width w)
    else if w = 1 then T_bool.mk_false ()
    else match st.mode with Int -> T_int.zero () | Bv -> bv_num w Z.zero
  in
  let leaves =
    match
      Option.map
        (Memory.nonzero_leaves ~floats:st.floats)
        (Llvm.global_initializer o.ovalue)
    with
    | Some (Ok leaves) -> leaves
    | _ ->
        stop_unknown "the initial value of %s is not made of integers"
          (Llvm.value_name o.ovalue)
  in
  (* a struct read as an array ([array_image]): field [f]'s element [j] is
     the array's element [starts f + j] *)
  let leaves =
    match array_image st (Ir.global_value_type o.ovalue) with
    | Some (_, _, starts) ->
        List.map
          (fun (path, idx, c) ->
            match (path, idx) with
            | [ f ], [] -> ([], [ List.nth starts f ], c)
            | [ f ], [ j ] -> ([], [ List.nth starts f + j ], c)
            | _ -> stop_unknown "the initial value of %s" (Llvm.value_name o.ovalue))
          leaves
    | None -> leaves
  in
  (* a mutex is read as its lock word, so its initialiser must be the
     default one (all zeros) *)
  if
    Ir.is_sync_union o.elem
    && List.exists (fun (_, _, c) -> Llvm.classify_value c <> UndefValue) leaves
  then
    stop_unknown "the mutex %s has an initialiser other than the default"
      (Llvm.value_name o.ovalue);
  List.map
    (fun cv ->
      let mine = List.filter (fun (p, _, _) -> p = cv.comp.path) leaves in
      if cv.carray then
        ( cv.cname,
          List.fold_left
            (fun a (_, idx, c) ->
              let i =
                linear st cv
                  (List.map (fun j -> const_index (Z.of_int j)) (0 :: idx))
              in
              T_array.mk_store (index_sort st) cv.leaf a (index_term st i)
                (constant cv c))
            (T_array.mk_const_array (index_sort st) cv.leaf (zero cv))
            mine )
      else
        ( cv.cname,
          match mine with [ (_, _, c) ] -> constant cv c | _ -> zero cv ))
    o.comps

(* -- The map for witnesses ----------------------------------------------- *)

(* What a correctness witness needs to turn the solution of a loop head's
   predicate into an invariant of the C program the IR was compiled from:
   where the loop is, and which C variable each parameter holds.

   A parameter holds a C variable [v] at a loop head when, on every path from
   the function's entry to the head, the last [llvm.dbg.value] for [v] names
   that parameter's SSA value with an empty expression: that call says [v]
   has that value from there on, until the next call for [v].  This is a
   forward must-analysis with an optimistic start; a call that names
   anything else (a constant, undef, a computed location) leaves [v] unknown
   from there on.  The calls at the head itself, after its phis and before
   its first other instruction, are where mem2reg describes the phis.

   A global holds a C variable when it is a scalar integer object of one
   component whose debug information names exactly one variable, described
   by an empty expression. *)

module VMap = Map.Make (String)

let is_dbg_call instr =
  Llvm.instr_opcode instr = Call
  && Llvm.classify_value (Ir.callee instr) = Function
  && String.starts_with ~prefix:"llvm.dbg." (Llvm.value_name (Ir.callee instr))

(* The effect of an instruction on what each C variable holds: a variable ->
   the id of the SSA value it holds, with its debug description.  A record
   the inliner copied in from another function describes a variable of that
   function, which the debug information names like any of this function's
   (the helpers Ptr2Arr writes have parameters i, n, j): it says nothing of
   this function's variables, so it leaves the map as it is.  Read as one of
   them, it gave a C variable of the caller the callee's value. *)
let dbg_transfer st m instr =
  if
    is_dbg_call instr
    && Llvm.value_name (Ir.callee instr) = "llvm.dbg.value"
    && not (Ir.debug_inlined instr)
  then
    match Ir.dbg_variable instr with
    | None -> m
    | Some dv -> (
        let id =
          match Ir.dbg_value_operand instr with
          | Some v when dv.Ir.dv_plain && is_tracked st v ->
              Hashtbl.find_opt st.index v
          | _ -> None
        in
        match id with
        | Some id -> VMap.add dv.dv_name (id, dv) m
        | None -> VMap.remove dv.dv_name m)
  else m

(* What each C variable holds at the head of each block of [f], once the
   head's phis are described: [None] for a block no path reaches. *)
let dbg_heads st f =
  let cfg = f.cfg in
  let nb = Array.length cfg.blocks in
  let preds = Array.make nb [] in
  Array.iteri
    (fun i ss -> List.iter (fun j -> preds.(j) <- i :: preds.(j)) ss)
    cfg.succs;
  let meet a b =
    VMap.merge
      (fun _ x y ->
        match (x, y) with
        | Some (i, d), Some (j, _) when i = j -> Some (i, d)
        | _ -> None)
      a b
  in
  let same a b = VMap.equal (fun (i, _) (j, _) -> i = j) a b in
  let out = Array.make nb None in
  let input i =
    if i = 0 then Some VMap.empty
    else
      List.fold_left
        (fun acc p ->
          match (out.(p), acc) with
          | None, _ -> acc
          | Some m, None -> Some m
          | Some m, Some a -> Some (meet a m))
        None preds.(i)
  in
  let changed = ref true in
  while !changed do
    changed := false;
    for i = 0 to nb - 1 do
      match input i with
      | None -> ()
      | Some m ->
          let m' = Llvm.fold_left_instrs (dbg_transfer st) m cfg.blocks.(i) in
          if not (match out.(i) with Some o -> same o m' | None -> false) then (
            out.(i) <- Some m';
            changed := true)
    done
  done;
  let rec lead m = function
    | Llvm.Before instr when Llvm.instr_opcode instr = PHI || is_dbg_call instr
      ->
        lead (dbg_transfer st m instr) (Llvm.instr_succ instr)
    | _ -> m
  in
  Array.init nb (fun i ->
      Option.map (fun m -> lead m (Llvm.instr_begin cfg.blocks.(i))) (input i))

let cvar_of (dv : Ir.dbg_variable) ~width ~global =
  match dv.dv_kind with
  | (Ir.Signed | Ir.Unsigned) when dv.dv_bits = width && dv.dv_plain ->
      Some
        {
          LLVMWitness.Cmap.name = dv.dv_name;
          ctype = { LLVMWitness.Cmap.signed = dv.dv_kind = Ir.Signed; width };
          global;
        }
  | _ -> None

(* The C globals: a global component's name in the problem -> the C variable. *)
let witness_globals global_objects =
  List.filter_map
    (fun o ->
      match o.comps with
      | [ cv ] when (not cv.carray) && o.count = Some 1 && is_int_type o.elem ->
          Option.bind (Ir.global_dbg_variable o.ovalue) (fun dv ->
              Option.map
                (fun v -> (cv.cname, v))
                (cvar_of dv ~width:(Llvm.integer_bitwidth o.elem) ~global:true))
      | _ -> None)
    global_objects

(* The map of every kept point of the property's predicates (the
   function entries, the cut points, the joins): a loop head carries its
   loop's location, and every point the debug locations of the first
   located instruction of its block and of the last of each predecessor
   block, from which a witness places it before a C statement. *)
let witness_map st order global_objects =
  let globals = witness_globals global_objects in
  (* an instruction the inliner copied in stands where the call it was
     copied in for stands: within that call's statement, not in the callee,
     whose statements are not this function's *)
  let located x = if is_dbg_call x then None else Ir.outer_debug_loc x in
  let first_located blk =
    Llvm.fold_right_instrs
      (fun x acc -> match located x with Some l -> Some l | None -> acc)
      blk None
  in
  let last_located blk =
    Llvm.fold_left_instrs
      (fun acc x -> match located x with Some l -> Some l | None -> acc)
      None blk
  in
  let points =
    List.concat_map
      (fun f ->
        let heads = lazy (dbg_heads st f) in
        List.filter_map
          (fun i ->
            if not (kept st f P i) then None
            else
              let cfg = f.cfg in
              let before =
                List.init (Array.length cfg.blocks) Fun.id
                |> List.filter_map (fun j ->
                    if List.mem i cfg.succs.(j) then last_located cfg.blocks.(j)
                    else None)
                |> List.sort_uniq compare
              in
              let loc =
                List.find_map
                  (fun j ->
                    if List.mem i cfg.succs.(j) then
                      (* a loop the inliner copied in is a loop of the
                         callee, not a loop statement of this function *)
                      Option.bind (Llvm.block_terminator cfg.blocks.(j))
                        (fun t ->
                          if Ir.loop_inlined t then None else Ir.loop_start t)
                    else None)
                  (List.init (Array.length cfg.blocks) Fun.id)
              in
              let locals =
                match (Lazy.force heads).(i) with
                | None -> []
                | Some m ->
                    (* a value two C variables hold is left out: which of
                       them the input's loop can name is not known here *)
                    let holders id =
                      VMap.fold
                        (fun _ (j, _) n -> if j = id then n + 1 else n)
                        m 0
                    in
                    VMap.fold
                      (fun _ (id, dv) acc ->
                        let x = var_name id in
                        if (not (IntSet.mem id cfg.live.(i))) || holders id > 1
                        then acc
                        else
                          let width = width st (Hashtbl.find st.values id) in
                          match cvar_of dv ~width ~global:false with
                          | Some v -> (x, v) :: acc
                          | None -> acc)
                      m []
                    |> List.rev
              in
              Some
                {
                  LLVMWitness.Cmap.pred =
                    (match pred_name st f P i with Ident.Pvar n -> n);
                  func = Llvm.value_name f.llfn;
                  loc =
                    (* a transition invariant needs the head to be a cut
                       point; a loop invariant only its predicate *)
                    (match st.property with
                    | Unreach_call -> loc
                    | Termination ->
                        if Hashtbl.mem f.cut (P, i) then loc else None);
                  start = first_located cfg.blocks.(i);
                  before;
                  entry = i = 0;
                  params = locals @ globals;
                })
          (List.init (Array.length f.cfg.blocks) Fun.id))
      order
  in
  {
    LLVMWitness.Cmap.mode =
      (match st.mode with
      | Int -> LLVMWitness.Cmap.Int
      | Bv -> LLVMWitness.Cmap.Bv);
    points;
    threads = [];
    globals = [];
    preds = [];
  }

(* With [LLVMFRONT_WITNESS_MAP] set, the witness map, one line per point
   and per thread site on stderr, as the translation built it: what a test
   compares, since the lines a solution gives show a point's names only when
   the solution keeps a conjunct over them.  Locations are LINE:COLUMN, [-]
   for none; a point's parameters are PARAM=VARIABLE. *)
let dump_witness_map (m : LLVMWitness.Cmap.t) =
  if Sys.getenv_opt "LLVMFRONT_WITNESS_MAP" <> None then begin
    let loc = function Some (l, c) -> Printf.sprintf "%d:%d" l c | None -> "-" in
    let locs ls = "[" ^ String.concat " " (List.map (fun l -> loc (Some l)) ls) ^ "]" in
    List.iter
      (fun (p : LLVMWitness.Cmap.point) ->
        Printf.eprintf "witness-map point %s func=%s loc=%s start=%s before=%s%s params=%s\n"
          p.pred p.func (loc p.loc) (loc p.start) (locs p.before)
          (if p.entry then " entry" else "")
          (String.concat ","
             (List.map (fun (x, (v : LLVMWitness.Cmap.var)) -> x ^ "=" ^ v.name) p.params)))
      m.points;
    List.iter
      (fun (th : LLVMWitness.Cmap.thread) ->
        List.iter
          (fun (s : LLVMWitness.Cmap.site) ->
            Printf.eprintf "witness-map site %d %s sloc=%s before=%s%s\n" th.index s.site
              (loc s.sloc) (locs s.before) (if s.step then "" else " nostep"))
          th.sites)
      m.threads;
    flush stderr
  end

let sanitize name =
  String.map
    (fun c ->
      match c with 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' -> c | _ -> '_')
    name

(* -- The concurrent mode: the product of the threads' control ----------- *)

(* The threads: a static tree of create sites.  Thread 0 is [main]; each
   [pthread_create] site of a thread's function is a thread of its own,
   provided the site runs at most once (not on a cycle of the function) and
   no function creates a thread of itself transitively. *)
type thread = { tfn : fn; tchildren : (Llvm.llvalue * int) list }

let thread_tree st fns main_fn =
  let acc = (* global-ok: local to one call *) ref [] and count = ref 0 in
  let rec make path f =
    let idx = !count in
    incr count;
    let sites =
      List.rev
        (Scope.fold_calls
           (fun sites call ->
             match Scope.classify_callee ~floats:st.floats call with
             | Modelled (Thread_create, _) -> call :: sites
             | _ -> sites)
           [] f.llfn)
    in
    let children =
      List.map
        (fun site ->
          let b = Hashtbl.find f.cfg.block_index (Llvm.instr_parent site) in
          if f.cfg.on_cycle.(b) then
            unknown site
              "pthread_create inside a loop (the number of threads is not \
               fixed)";
          let g = fn_of fns site (Scope.thread_start site) in
          if List.memq g.llfn (f.llfn :: path) then
            unknown site "a thread creating a thread of its own function";
          (site, make (f.llfn :: path) g))
        sites
    in
    acc := (idx, { tfn = f; tchildren = children }) :: !acc;
    idx
  in
  ignore (make [] main_fn);
  Array.of_list
    (List.map snd (List.sort (fun (a, _) (b, _) -> compare a b) !acc))

let point_name = function
  | Not_started -> "n"
  | Done -> "d"
  | Head b -> Printf.sprintf "b%d" b
  | At (b, i) -> Printf.sprintf "b%di%d" b i

(* The start of a concurrent program, for its query: [main]'s values (argc
   when it reads it), the globals' initial values, the variables standing
   for the arbitrary ones (a global's padding, argc), to be quantified
   universally, and the fact argc satisfies (nonnegative, as C requires). *)
let initial_values st global_objects ~argc =
  let undefs = (* global-ok: local to one call *) ref [] in
  let undef sort =
    let x, sort = fresh_var st sort in
    undefs := (x, sort) :: !undefs;
    Term.mk_var x sort
  in
  let globs =
    List.fold_left
      (fun m (name, t) -> SMap.add name t m)
      SMap.empty
      (List.concat_map (global_initial st ~undef) global_objects)
  in
  let vals, argc_vars, argc_fact =
    match argc with
    | None -> (IntMap.empty, [], fmla_true)
    | Some p ->
        let w = width st p in
        let x, sort = fresh_var st (sort_of_width st w) in
        let t = Term.mk_var x sort in
        let nonneg =
          match st.mode with
          | Int ->
              Formula.mk_and
                (atom (T_int.mk_geq t (T_int.zero ())))
                (atom (T_int.mk_lt t (int_num (pow2 (w - 1)))))
          | Bv -> Formula.mk_neg (bv_negative w t)
        in
        (IntMap.singleton (number st p) t, [ (x, sort) ], nonneg)
  in
  (vals, globs, argc_vars @ !undefs, argc_fact)

(* -- Reduction: steps that commute with the other threads ---------------- *)

(* With [concurrent_reduction], a step joins the segment before it when it
   is a left mover (Lipton's reduction): it commutes with every step the
   other threads may take between the segment's head and it.  Two kinds are
   recognised, at the control the segment has reached:
   - an access to a global that every other thread able to run touches only
     while it holds a lock this thread holds at the access, or not at all:
     the lock word keeps them from touching it until this thread moves on;
   - the release of a lock this thread holds on every path to it, when no
     other thread able to run may [trylock] it (a failure the release, moved
     earlier, would turn into a success) or write its word.
   A thread is able to run from its position on; one not yet created from
   its entry, unless this thread creates it (a create is a step, never a
   mover, so it cannot happen meanwhile); a finished one not at all.  Under
   the symbolic control, where positions are terms, every other thread is
   taken from its entry, which covers every position it can be at.  A held
   lock is a [Mutex_lock] on a constant address in a global whose word only
   the lock calls write once a thread may exist ([init] then could release
   it under its holder).  A segment then starts with any step and continues
   with left movers and the thread's own computation, without a loop: every
   interleaving that reaches the error or a state where every thread waits
   is matched by one where each segment runs without interruption, an
   unfinished segment being completed (its rest cannot wait) -- except a
   path dropped as undefined behaviour inside that rest, as already for
   the thread's own computation after a step. *)

let global_root p =
  match root_of p with
  | Some r when Llvm.classify_value r = GlobalVariable ->
      Some (Llvm.value_name r)
  | _ -> None

(* A mutex operand as a lock and the global it lies in: the global's name,
   or the text of a constant address inside it; [None] for a computed
   address, which may be any lock. *)
let lock_of p =
  match global_root p with
  | Some g when Llvm.classify_value p = GlobalVariable -> Some (g, g)
  | Some g when Llvm.is_constant p -> Some (Llvm.string_of_llvalue p, g)
  | _ -> None

let modelled st instr =
  if
    Llvm.instr_opcode instr = Call
    && Llvm.classify_value (Ir.callee instr) = Function
  then
    match Scope.classify_callee ~floats:st.floats instr with
    | Modelled (k, _) -> Some k
    | _ -> None
  else None

(* The globals an instruction reads or writes in memory (as [is_step] sees
   them), and those it writes. *)
let global_accesses st instr =
  let r p = Option.to_list (global_root p) in
  match Llvm.instr_opcode instr with
  | Load -> (r (Llvm.operand instr 0), [])
  | Store ->
      let w = r (Llvm.operand instr 1) in
      (w, w)
  | AtomicRMW | AtomicCmpXchg ->
      let w = r (Llvm.operand instr 0) in
      (w, w)
  | Call when Llvm.classify_value (Ir.callee instr) = Function -> (
      let name = Llvm.value_name (Ir.callee instr) in
      let w () = r (Llvm.operand instr 0) in
      if String.starts_with ~prefix:"llvm.memset." name then (w (), w ())
      else if
        String.starts_with ~prefix:"llvm.memcpy." name
        || String.starts_with ~prefix:"llvm.memmove." name
      then (w () @ r (Llvm.operand instr 1), w ())
      else
        match modelled st instr with
        | Some
            ( Mutex_init | Barrier_init | Barrier_arrive | Rwlock_init
            | Rwlock_rdlock | Rwlock_wrlock | Rwlock_unlock ) ->
            (w (), w ())
        | Some Barrier_await -> (w (), [])
        | _ -> ([], []))
  | _ -> ([], [])

let instrs_of (f : fn) =
  Array.map
    (fun blk -> Llvm.fold_right_instrs (fun x acc -> x :: acc) blk [])
    f.cfg.blocks

(* Whether the instruction [i] of block [b] of [f] may run while another
   thread exists: all of them, except in [main] those no create site
   precedes. *)
let may_run_concurrently st (f : fn) ~is_main =
  let cfg = f.cfg in
  let nb = Array.length cfg.blocks in
  let from = Array.make nb (if is_main then max_int else 0) in
  let rec reach b =
    if from.(b) <> 0 then (
      from.(b) <- 0;
      List.iter reach cfg.succs.(b))
  in
  if is_main then
    Array.iteri
      (fun b xs ->
        List.iteri
          (fun i x ->
            match modelled st x with
            | Some Thread_create ->
                from.(b) <- min from.(b) (i + 1);
                List.iter reach cfg.succs.(b)
            | _ -> ())
          xs)
      (instrs_of f);
  fun b i -> i >= from.(b)

(* The globals whose word, read as a lock, only the lock calls write once a
   thread may exist. *)
let kept_lock_globals st (threads : thread array) =
  let written = (* global-ok: local to one call *) ref SSet.empty
  and any = ref false
  and seen = Hashtbl.create 8 in
  Array.iteri
    (fun k th ->
      let f = th.tfn in
      if not (Hashtbl.mem seen (f.fname, k = 0)) then (
        Hashtbl.add seen (f.fname, k = 0) ();
        let conc = may_run_concurrently st f ~is_main:(k = 0) in
        Array.iteri
          (fun b xs ->
            List.iteri
              (fun i x ->
                if conc b i then (
                  written :=
                    List.fold_left
                      (fun s g -> SSet.add g s)
                      !written
                      (snd (global_accesses st x));
                  match modelled st x with
                  | Some Mutex_init when global_root (Llvm.operand x 0) = None
                    ->
                      any := true
                  | _ -> ()))
              xs)
          (instrs_of f)))
    threads;
  fun g -> (not !any) && not (SSet.mem g !written)

(* The locks [f]'s thread holds on every path to each point, [held b i]
   before the instruction [i] of block [b] (a greatest fixpoint over the
   control-flow graph).  A [trylock] adds nothing, since it may fail; a
   release or an [init] of a computed address may release any; a write into
   a lock's global (an [init] among them, which can come before the first
   create, where [kept_lock_globals] does not look) releases its locks. *)
let held_locks st kept (f : fn) =
  let cfg = f.cfg and xs = instrs_of f in
  let nb = Array.length cfg.blocks in
  let preds = Array.make nb [] in
  Array.iteri
    (fun b ss -> List.iter (fun s -> preds.(s) <- b :: preds.(s)) ss)
    cfg.succs;
  let global_of = (* global-ok: local to one call *) Hashtbl.create 8 in
  let step s x =
    let s =
      match snd (global_accesses st x) with
      | [] -> s
      | written ->
          SSet.filter
            (fun id -> not (List.mem (Hashtbl.find global_of id) written))
            s
    in
    match modelled st x with
    | Some Mutex_lock -> (
        match lock_of (Llvm.operand x 0) with
        | Some (id, g) when kept g ->
            Hashtbl.replace global_of id g;
            SSet.add id s
        | _ -> s)
    | Some Mutex_unlock -> (
        match lock_of (Llvm.operand x 0) with
        | Some (id, _) -> SSet.remove id s
        | None -> SSet.empty)
    | Some Mutex_init when lock_of (Llvm.operand x 0) = None -> SSet.empty
    | _ -> s
  in
  let out = Array.make nb None in
  let entry b =
    if b = 0 then Some SSet.empty
    else
      List.fold_left
        (fun acc p ->
          match (out.(p), acc) with
          | None, _ -> acc
          | Some s, None -> Some s
          | Some s, Some a -> Some (SSet.inter s a))
        None preds.(b)
  in
  let changed = (* global-ok: local to one call *) ref true in
  while !changed do
    changed := false;
    for b = 0 to nb - 1 do
      match entry b with
      | None -> ()
      | Some s -> (
          let o = List.fold_left step s xs.(b) in
          match out.(b) with
          | Some o' when SSet.equal o o' -> ()
          | _ ->
              out.(b) <- Some o;
              changed := true)
    done
  done;
  let before =
    Array.mapi
      (fun b l ->
        let s = ref (Option.value (entry b) ~default:SSet.empty) in
        Array.of_list
          (List.map
             (fun x ->
               let h = !s in
               s := step h x;
               h)
             l))
      xs
  in
  fun b i -> if i < Array.length before.(b) then before.(b).(i) else SSet.empty

(* A handle's address as the reduction compares them: a local variable, or
   an element of a local array at constant indices ([pthread_t t[3]]). *)
let handle_address v =
  match Llvm.classify_value v with
  | Instruction Alloca -> Some (v, "", [])
  | Instruction GetElementPtr
    when Llvm.classify_value (Llvm.operand v 0) = Instruction Alloca ->
      let indices =
        List.init
          (Llvm.num_operands v - 1)
          (fun i -> Llvm.int64_of_const (Llvm.operand v (i + 1)))
      in
      if List.for_all Option.is_some indices then
        Some
          ( Llvm.operand v 0,
            Llvm.string_of_lltype (Ir.gep_source_element_type v),
            List.map Option.get indices )
      else None
  | _ -> None

let same_address (b1, t1, i1) (b2, t2, i2) =
  b1 == b2 && String.equal t1 t2 && i1 = i2

(* Whether a local variable or array holding handles of [th] is only read,
   stored to and passed to its create sites, directly or through constant
   [getelementptr]s: then no write to it escapes [joined_threads]'s view. *)
let handle_slot (th : thread) base =
  let simple = (* global-ok: local to one call *) ref true in
  let is_site user = List.exists (fun (site, _) -> site == user) th.tchildren in
  let rec check v =
    Llvm.iter_uses
      (fun use ->
        let user = Llvm.user use in
        match Llvm.instr_opcode user with
        | Load -> ()
        | Store when Llvm.operand user 1 == v && Llvm.operand user 0 != v -> ()
        | Call when is_site user && Llvm.operand user 0 == v -> ()
        | GetElementPtr when v == base && handle_address user <> None ->
            check user
        | _ -> simple := false)
      v
  in
  check base;
  !simple

(* The thread a [pthread_join] of thread [th] waits for, when its handle is
   read straight from such a variable at the address one create site
   writes: [joined_threads] then counts the join only where that create ran
   after the last store to the variable on every path. *)
let joined_by (th : thread) x =
  let h = Llvm.operand x 0 in
  if Llvm.classify_value h = Instruction Load then
    match handle_address (Llvm.operand h 0) with
    | Some ((base, _, _) as addr) when handle_slot th base -> (
        match
          List.filter
            (fun (site, _) ->
              match handle_address (Llvm.operand site 0) with
              | Some a -> same_address a addr
              | None -> false)
            th.tchildren
        with
        | [ (_, j) ] -> Some j
        | _ -> None)
    | _ -> None
  else None

(* The threads [th] has joined on every path to each point, [joined b i]
   before the instruction [i] of block [b]: a join counts only where the
   create site of the thread it names ran on every path, since an
   uninitialised handle names no thread in particular. *)
let joined_threads st (th : thread) =
  let f = th.tfn in
  let cfg = f.cfg and xs = instrs_of f in
  let nb = Array.length cfg.blocks in
  let names = joined_by th in
  let preds = Array.make nb [] in
  Array.iteri
    (fun b ss -> List.iter (fun s -> preds.(s) <- b :: preds.(s)) ss)
    cfg.succs;
  let step ((created, joined) as s) x =
    match modelled st x with
    | Some Thread_create -> (
        match List.assq_opt x th.tchildren with
        | Some j -> (IntSet.add j created, joined)
        | None -> s)
    | Some Thread_join -> (
        match names x with
        | Some j when IntSet.mem j created -> (created, IntSet.add j joined)
        | _ -> s)
    | _ when Llvm.instr_opcode x = Store -> (
        (* a store into a variable holding handles: a create before it may
           no longer be what a join reads *)
        match handle_address (Llvm.operand x 1) with
        | Some (base, _, _) ->
            ( List.fold_left
                (fun c (site, j) ->
                  match handle_address (Llvm.operand site 0) with
                  | Some (b, _, _) when b == base -> IntSet.remove j c
                  | _ -> c)
                created th.tchildren,
              joined )
        | None -> s)
    | _ -> s
  in
  let equal (c1, j1) (c2, j2) = IntSet.equal c1 c2 && IntSet.equal j1 j2 in
  let out = Array.make nb None in
  let entry b =
    if b = 0 then Some (IntSet.empty, IntSet.empty)
    else
      List.fold_left
        (fun acc p ->
          match (out.(p), acc) with
          | None, _ -> acc
          | Some s, None -> Some s
          | Some (c, j), Some (c', j') ->
              Some (IntSet.inter c c', IntSet.inter j j'))
        None preds.(b)
  in
  let changed = (* global-ok: local to one call *) ref true in
  while !changed do
    changed := false;
    for b = 0 to nb - 1 do
      match entry b with
      | None -> ()
      | Some s -> (
          let o = List.fold_left step s xs.(b) in
          match out.(b) with
          | Some o' when equal o o' -> ()
          | _ ->
              out.(b) <- Some o;
              changed := true)
    done
  done;
  let before =
    Array.mapi
      (fun b l ->
        let s =
          ref (Option.value (entry b) ~default:(IntSet.empty, IntSet.empty))
        in
        Array.of_list
          (List.map
             (fun x ->
               let h = !s in
               s := step h x;
               snd h)
             l))
      xs
  in
  fun b i ->
    if i < Array.length before.(b) then before.(b).(i) else IntSet.empty

(* An access as the reduction reads it: the locks held at it, and the
   threads joined before it (it cannot happen while one of them runs). *)
module Access = struct
  type t = SSet.t * IntSet.t

  let compare (l1, j1) (l2, j2) =
    match SSet.compare l1 l2 with 0 -> IntSet.compare j1 j2 | c -> c
end

module ASet = Set.Make (Access)

(* What a thread may still do from a point: the accesses it may make to
   each global; the globals holding a lock it may [trylock], or all
   ([tries_any], a computed address).  For partial-order reduction also the
   writes: [writes] the globals it may write, a synchronisation call's
   operand in a global counting as one (a lock word, a handle), and
   [writes_any] a synchronisation call on an address that is neither a
   global nor a local variable, which may be anything. *)
type future = {
  touches : ASet.t SMap.t;
  tries : SSet.t;
  tries_any : bool;
  writes : ASet.t SMap.t;
  writes_any : bool;
}

let no_future =
  {
    touches = SMap.empty;
    tries = SSet.empty;
    tries_any = false;
    writes = SMap.empty;
    writes_any = false;
  }

let future_join a b =
  {
    touches =
      SMap.union (fun _ x y -> Some (ASet.union x y)) a.touches b.touches;
    tries = SSet.union a.tries b.tries;
    tries_any = a.tries_any || b.tries_any;
    writes = SMap.union (fun _ x y -> Some (ASet.union x y)) a.writes b.writes;
    writes_any = a.writes_any || b.writes_any;
  }

let future_equal a b =
  SMap.equal ASet.equal a.touches b.touches
  && SSet.equal a.tries b.tries && a.tries_any = b.tries_any
  && SMap.equal ASet.equal a.writes b.writes
  && a.writes_any = b.writes_any

(* The memory a synchronisation call may write, as [(globals, any)]: the
   global under each pointer operand (a lock word, a handle slot, a join's
   result slot), and whether some pointer operand lies in no global and in
   no local variable of the thread.  The start routine passed to a create
   is code, not memory. *)
let sync_writes st x =
  match modelled st x with
  | Some k when Scope.is_thread_kind k ->
      List.fold_left
        (fun (gs, any) i ->
          let p = Llvm.operand x i in
          if Llvm.classify_type (Llvm.type_of p) <> Llvm.TypeKind.Pointer then
            (gs, any)
          else
            match Llvm.classify_value p with
            | Function | ConstantPointerNull | NullValue -> (gs, any)
            | _ -> (
                match global_root p with
                | Some g -> (g :: gs, any)
                | None -> (
                    match root_of p with
                    | Some _ -> (gs, any)
                    | None -> (gs, true))))
        ([], false)
        (List.init (Llvm.num_operands x - 1) Fun.id)
  | _ -> ([], false)

(* [futures held joined f b i]: what [f]'s thread may do from the
   instruction [i] of block [b] on (a least fixpoint, backwards). *)
let futures st held joined (f : fn) =
  let cfg = f.cfg and xs = Array.map Array.of_list (instrs_of f) in
  let nb = Array.length cfg.blocks in
  let gen b i x fu =
    let a = (held b i, joined b i) in
    let fu =
      List.fold_left
        (fun fu g ->
          {
            fu with
            touches =
              SMap.update g
                (function
                  | None -> Some (ASet.singleton a)
                  | Some s -> Some (ASet.add a s))
                fu.touches;
          })
        fu
        (fst (global_accesses st x))
    in
    let sw, sany = sync_writes st x in
    let fu =
      List.fold_left
        (fun fu g ->
          {
            fu with
            writes =
              SMap.update g
                (function
                  | None -> Some (ASet.singleton a)
                  | Some s -> Some (ASet.add a s))
                fu.writes;
          })
        { fu with writes_any = fu.writes_any || sany }
        (snd (global_accesses st x) @ sw)
    in
    match modelled st x with
    | Some Mutex_trylock -> (
        match lock_of (Llvm.operand x 0) with
        | Some (_, g) -> { fu with tries = SSet.add g fu.tries }
        | None -> { fu with tries_any = true })
    | _ -> fu
  in
  let from b i fu =
    let r = ref fu in
    for j = Array.length xs.(b) - 1 downto i do
      r := gen b j xs.(b).(j) !r
    done;
    !r
  in
  let fin = Array.make nb no_future in
  let fout b =
    List.fold_left
      (fun acc s -> future_join acc fin.(s))
      no_future cfg.succs.(b)
  in
  let changed = (* global-ok: local to one call *) ref true in
  while !changed do
    changed := false;
    for b = nb - 1 downto 0 do
      let v = from b 0 (fout b) in
      if not (future_equal v fin.(b)) then (
        fin.(b) <- v;
        changed := true)
    done
  done;
  fun b i -> from b i (fout b)

(* [movers threads k env x]: whether the step [x] of thread [k] is a left
   mover at the control [env] holds (see the head of this section).  An
   access of another thread counts unless it holds a lock [k] holds or
   comes after a join of [k]. *)
let movers st (threads : thread array) =
  let n = Array.length threads in
  let creator = Array.make n (-1) in
  Array.iteri
    (fun k th -> List.iter (fun (_, j) -> creator.(j) <- k) th.tchildren)
    threads;
  let kept = kept_lock_globals st threads in
  let helds = (* global-ok: local to one call *) Hashtbl.create 8
  and analyses = Hashtbl.create 8
  and memo = Hashtbl.create 64 in
  let held k =
    let f = threads.(k).tfn in
    match Hashtbl.find_opt helds f.fname with
    | Some h -> h
    | None ->
        let h = held_locks st kept f in
        Hashtbl.add helds f.fname h;
        h
  in
  let analysis j =
    match Hashtbl.find_opt analyses j with
    | Some a -> a
    | None ->
        let a =
          futures st (held j) (joined_threads st threads.(j)) threads.(j).tfn
        in
        Hashtbl.add analyses j a;
        a
  in
  let future j b i =
    match Hashtbl.find_opt memo (j, b, i) with
    | Some fu -> fu
    | None ->
        let fu = analysis j b i in
        Hashtbl.add memo (j, b, i) fu;
        fu
  in
  fun k env x ->
    let f = threads.(k).tfn in
    let held =
      held k
        (Hashtbl.find f.cfg.block_index (Llvm.instr_parent x))
        (Hashtbl.find f.cfg.instr_pos x)
    in
    (* the futures of the threads that may run while [k] waits at [x].  The
       product knows every position.  Under [Symbolic] the positions are
       terms, so every other thread counts from its entry, whatever its
       position, created or not, finished or not: the accesses reachable
       from its entry include those reachable from any position it can be
       at, each with the same locks held and joins passed (both are facts
       about every path from the entry), so a step judged a mover against
       them is one at every control the segment can have reached.  Under
       [Partial] each thread is read the way its position is held. *)
    let at_point j = function
      | Head b -> Some (future j b 0)
      | At (b, i) -> Some (future j b i)
      | Done -> None
      | Not_started -> if creator.(j) = k then None else Some (future j 0 0)
    in
    let others () =
      match env.ctl with
      | Symbolic _ ->
          List.filter_map
            (fun j -> if j = k then None else Some (future j 0 0))
            (List.init n Fun.id)
      | Explicit t ->
          List.filter_map
            (fun j -> if j = k then None else at_point j t.pcs.(j))
            (List.init n Fun.id)
      | Partial q ->
          List.filter_map
            (fun j ->
              if j = k then None
              else
                match q.ppcs.(j) with
                | Static p -> at_point j p
                | Dynamic _ -> (
                    match
                      if Array.length q.pstat > 0 then q.pstat.(j) else -1
                    with
                    | 1 -> None
                    | 0 -> at_point j Not_started
                    | _ -> Some (future j 0 0)))
            (List.init n Fun.id)
    in
    let excluded (locks, joined) =
      IntSet.mem k joined || not (SSet.disjoint locks held)
    in
    match (Llvm.instr_opcode x, modelled st x) with
    | (Load | Store | Call), None ->
        let gs = fst (global_accesses st x) in
        gs <> []
        &&
        let others = others () in
        List.for_all
          (fun g ->
            List.for_all
              (fun fu ->
                match SMap.find_opt g fu.touches with
                | None -> true
                | Some s -> ASet.for_all excluded s)
              others)
          gs
    | _, Some Mutex_unlock -> (
        match lock_of (Llvm.operand x 0) with
        | Some (id, g) when SSet.mem id held ->
            List.for_all
              (fun fu ->
                (not fu.tries_any)
                && (not (SSet.mem g fu.tries))
                && not (SMap.mem g fu.touches))
              (others ())
        | _ -> false)
    | _ -> false

(* -- Partial-order reduction: persistent sets of one thread ------------- *)

(* With [concurrent_por], a tuple builds the segment of one thread [k]
   alone, instead of every enabled thread's, when that segment is
   independent of everything the other threads may do before [k] moves:
   - the atomic region is free (otherwise only its owner runs anyway);
   - the segment completes from every state at the tuple: its steps are
     accesses to globals (loads, stores, [memset]/[memcpy]/[memmove],
     atomic read-modify-writes), never a synchronisation call, an
     [assume], an error or the end of the process, and none of its paths
     stops early (undefined behaviour read as stopping the path,
     [unreachable], a trap, a cut);
   - for each global the segment reads, no other thread able to run (as
     for the movers above) may write it, and for each it writes, none may
     touch it, an access counting only unless it comes after a join of [k]
     or under a lock [k] holds at the segment's head; a synchronisation
     call on an address of unknown root counts as writing every global;
   - the segment does not reach a block head kept as a position that lies
     on a cycle of the control-flow graph: every cycle of a thread's
     positions passes one (each cycle passes a cut point), so every cycle
     of the reduced tuples passes a tuple whose segments are all built, and
     no thread is postponed forever;
   - for global deadlock, the segment does not finish the thread: a thread
     that waits inside the atomic region to join it is deadlocked when the
     thread has not finished, and would not be if it ran first.
   Then every interleaving that reaches the error or a state where no
   thread can move, from a state at the tuple, is matched by one that
   starts with [k]'s segment: [k]'s segment commutes with each segment of
   the others before [k]'s first one, and when [k] does not run at all
   before the error, it can run first all the same, since it always
   completes and changes nothing the others read; the cycle condition
   bounds how often that can happen in a row.  This is the persistent-set
   reduction (Godefroid, LNCS 1032, 1996) with the cycle proviso, the
   independence decided statically per tuple; [concurrent_reduction]'s
   movers change which steps a segment holds, and the argument above is
   made for segments that end before every step. *)
let por_independent st (threads : thread array) =
  let n = Array.length threads in
  let creator = Array.make n (-1) in
  Array.iteri
    (fun k th -> List.iter (fun (_, j) -> creator.(j) <- k) th.tchildren)
    threads;
  let kept = kept_lock_globals st threads in
  let helds = (* global-ok: local to one call *) Hashtbl.create 8
  and analyses = Hashtbl.create 8
  and memo = Hashtbl.create 64 in
  let held k =
    let f = threads.(k).tfn in
    match Hashtbl.find_opt helds f.fname with
    | Some h -> h
    | None ->
        let h = held_locks st kept f in
        Hashtbl.add helds f.fname h;
        h
  in
  let analysis j =
    match Hashtbl.find_opt analyses j with
    | Some a -> a
    | None ->
        let a =
          futures st (held j) (joined_threads st threads.(j)) threads.(j).tfn
        in
        Hashtbl.add analyses j a;
        a
  in
  let future j b i =
    match Hashtbl.find_opt memo (j, b, i) with
    | Some fu -> fu
    | None ->
        let fu = analysis j b i in
        Hashtbl.add memo (j, b, i) fu;
        fu
  in
  fun (pcs : point array) k (steps : Llvm.llvalue list) ->
    let plain x =
      match Llvm.instr_opcode x with
      | Load | Store | AtomicRMW | AtomicCmpXchg -> true
      | Call -> modelled st x = None && fst (global_accesses st x) <> []
      | _ -> false
    in
    List.for_all plain steps
    &&
    let held =
      match pcs.(k) with
      | Head b -> held k b 0
      | At (b, i) -> held k b i
      | Not_started | Done -> SSet.empty
    in
    let others =
      List.filter_map
        (fun j ->
          if j = k then None
          else
            match pcs.(j) with
            | Head b -> Some (future j b 0)
            | At (b, i) -> Some (future j b i)
            | Done -> None
            | Not_started ->
                if creator.(j) = k then None else Some (future j 0 0))
        (List.init n Fun.id)
    in
    let excluded (locks, joined) =
      IntSet.mem k joined || not (SSet.disjoint locks held)
    in
    let reads = List.concat_map (fun x -> fst (global_accesses st x)) steps
    and writes = List.concat_map (fun x -> snd (global_accesses st x)) steps in
    let none m g =
      match SMap.find_opt g m with
      | None -> true
      | Some s -> ASet.for_all excluded s
    in
    List.for_all
      (fun fu ->
        (not fu.writes_any)
        && List.for_all (fun g -> none fu.writes g) reads
        && List.for_all (fun g -> none fu.touches g && none fu.writes g) writes)
      others

(* What a concurrent problem asks; each is a muCLP problem of its own, all
   over the same interleavings.  [Safe]: no interleaving reaches the error.
   [No_deadlock]: no reachable state has a started, unfinished thread while
   no thread can move.  For a thread [i] (0 is main): [Finite i], no
   infinite execution in which [i] never finishes; [Not_stuck i], no finite
   maximal execution that stops before [i] finishes; [Ends i], every maximal
   execution reaches [i]'s end, which holds exactly when the two others do.
   No fairness is assumed, so an execution in which [i] is never scheduled
   again counts against [i].  The end of the process (main's return, exit,
   abort, reach_error) ends every thread, an execution dropped at UB counts
   against nothing, and a thread never created is asked nothing. *)
type obligation =
  | Safe
  | No_deadlock
  | Finite of int
  | Not_stuck of int
  | Ends of int

(* -- Shared by the concurrent drivers ----------------------------------- *)

(* A local [id] of thread [k] as a variable of the problem: the ids are
   renamed per thread, since two threads of one function share them. *)
let thread_var st k id =
  let Ident.Tvar name, sort = id_var st id in
  (Ident.Tvar (Printf.sprintf "t%d_%s" k name), sort)

(* -- Variable priorities ------------------------------------------------- *)

(* A hint for a solver of a concurrent unreach-call problem: for each
   predicate, a tier per parameter, lower to be looked at first when the
   solver writes its first candidate invariants.  Nothing in the problem
   depends on it, so a solver may ignore it, and [] means no hint.

   Tier 0: the shared variables and main's ([t0_*], and every variable not
   of a thread); tier 1: the position of a thread other than main
   ([t<k>_pc], k >= 1); tier 2: that thread's other locals ([t<k>_*],
   k >= 1).  An invariant is often written over the shared variables
   alone, and a thread's locals are wanted only to tell its positions
   apart, so its position comes before them.

   The tier is read off the name, which is exact because this module mints
   every variable of a concurrent problem: a thread's locals and position
   only through [thread_var] and the drivers' [pc_var], as [t<k>_<name>] and
   [t<k>_pc]; every other variable is a global's component ([g_*]), a local
   object's ([m<n>_*]), an SSA value ([x<n>]) or a fresh one ([n<n>]), none
   of which starts with [t] and a digit. *)
let var_tier (Ident.Tvar name) =
  let is_digit c = '0' <= c && c <= '9' in
  match String.index_opt name '_' with
  | Some i when i >= 2 && name.[0] = 't' ->
      let k = String.sub name 1 (i - 1) in
      if String.for_all is_digit k && int_of_string k >= 1 then
        if String.sub name (i + 1) (String.length name - i - 1) = "pc" then 1
        else 2
      else 0
  | _ -> 0

(* The tiers of [problem]'s predicates, in its order, each list as long as
   the predicate's parameters; [] when no parameter is above tier 0 (a
   problem with no thread but main, or a sequential one), since then the
   hint says nothing. *)
let var_priority (problem : MuCLP.Problem.t) =
  let tiers =
    List.map
      (fun (p : MuCLP.Pred.t) ->
        (p.name, List.map (fun (x, _) -> var_tier x) p.args))
      problem.preds
  in
  if List.exists (fun (_, ts) -> List.exists (fun t -> t > 0) ts) tiers then
    tiers
  else []

(* Whether [priority] fits [problem]: each predicate it names is one of the
   problem's, named once, with one tier per parameter, and no tier is
   negative.  What [var_priority] returns fits the problem it was given; the
   check is for a problem changed after it was taken. *)
let var_priority_fits (problem : MuCLP.Problem.t) priority =
  let rec distinct = function
    | [] -> true
    | (p, _) :: rest ->
        (not (List.exists (fun (q, _) -> Ident.pvar_equal p q) rest))
        && distinct rest
  in
  distinct priority
  && List.for_all
       (fun (p, tiers) ->
         List.for_all (fun t -> t >= 0) tiers
         && List.exists
              (fun (q : MuCLP.Pred.t) ->
                Ident.pvar_equal q.name p
                && List.length q.args = List.length tiers)
              problem.preds)
       priority

let block_instrs (f : fn) b =
  Llvm.fold_right_instrs (fun x acc -> x :: acc) f.cfg.blocks.(b) []

(* The block of a position and the instructions of a segment from it. *)
let segment_instrs (f : fn) = function
  | Head b -> (b, block_instrs f b)
  | At (b, i) -> (b, List.filteri (fun j _ -> j >= i) (block_instrs f b))
  | Not_started | Done -> assert false

(* The locals of thread [k] live at a position, memoised in [memo] per
   function, block and index (two threads of one function share it). *)
let live_at_point st (threads : thread array) memo k = function
  | Not_started | Done -> IntSet.empty
  | Head b -> threads.(k).tfn.cfg.live.(b)
  | At (b, i) -> (
      let key = (threads.(k).tfn.fname, b, i) in
      match Hashtbl.find_opt memo key with
      | Some l -> l
      | None ->
          let l = live_at st threads.(k).tfn.llfn threads.(k).tfn.cfg b i in
          Hashtbl.add memo key l;
          l)

(* Every local of each thread: the union over the thread's positions of the
   SSA values and local components live there. *)
let thread_locals st (threads : thread array) =
  Array.map
    (fun th ->
      let f = th.tfn in
      let acc = ref IntSet.empty in
      Array.iteri
        (fun b _ ->
          if Hashtbl.mem f.visited (P, b) then begin
            acc := IntSet.union !acc f.cfg.live.(b);
            List.iteri
              (fun i instr ->
                if is_step st instr then
                  acc := IntSet.union !acc (live_at st f.llfn f.cfg b i))
              (block_instrs f b)
          end)
        f.cfg.blocks;
      IntSet.elements !acc)
    threads

(* The zero of a sort, given to a local that is not live; an array has none. *)
let zero_of = function
  | T_int.SInt -> Some (T_int.zero ())
  | T_bool.SBool -> Some (T_bool.mk_false ())
  | T_bv.SBV size -> Some (T_bv.mk_bvnum ~size Z.zero)
  | _ -> None

(* [normalise st threads memo locals k p vals]: thread [k]'s locals [vals]
   (over [locals.(k)], every local of the thread) with every local not live
   at [p] replaced by the zero of its sort (a sort without a zero here, an
   array, keeps its value).  Used where a thread's position is a term: it
   is applied to the thread whose position a segment changes -- the thread
   that ran, and a thread the segment created -- and to the query, so every
   state reached from the query has every dead local at zero; the other
   threads' locals are passed on unchanged, which keeps that.  Sound
   because a local not live at [p] is defined again before it is read on
   every path from [p]: its value enters no formula reached from [p], so
   replacing it leaves the truth value of every equation at the states
   reached unchanged.  Without it a dead local keeps a stale value, and
   states equal in everything observable become distinct ground atoms (up to
   half as many again on small weak-memory programs). *)
let normalise st threads memo (locals : int list array) k p vals =
  let live = live_at_point st threads memo k p in
  List.fold_left
    (fun m id ->
      if IntSet.mem id live then m
      else
        match zero_of (snd (thread_var st k id)) with
        | Some z -> IntMap.add id z m
        | None -> m)
    vals locals.(k)

(* One predicate per reachable tuple (every thread's position, the owner
   of the atomic region).  Its arguments are each thread's live SSA values
   and local components at its position, renamed per thread (two threads
   of one function share the ids), then the globals.  [B], the conjunction
   over the enabled threads of that thread's segment to its next position,
   ranges over every successor; [En], the disjunction of their blocking
   conditions, says some thread can move.  By [obligation]: [Safe] is
   [S =nu B], the error being [false]; [No_deadlock] is [D =nu En /\ B]
   where some thread is active, [B] elsewhere.  For a target [i], a tuple
   where [i] is not yet created is [R =nu B], one where it finished is not a
   predicate but [true], and the others are [F =mu B] ([Finite]),
   [N =nu En /\ B] ([Not_stuck]) or [T =mu En /\ B] ([Ends]).  The [R]
   predicates refer to the others and never conversely ([i], once created,
   is never uncreated), so they come first.  The tuples are made by a
   worklist from the initial one. *)
(* raised by [product_problem ~tuple_budget] once more tuples than the budget
   have been built *)
exception Product_over_budget

let product_problem ?tuple_budget st fns main_fn starts global_objects ~argc
    ~obligation =
  search st fns P (main_fn :: List.map (Hashtbl.find fns) starts);
  let threads = thread_tree st fns main_fn in
  let n = Array.length threads in
  let live_memo = (* global-ok: local to one call *) Hashtbl.create 256 in
  let locals_at k p =
    IntSet.elements (live_at_point st threads live_memo k p)
  in
  let var = thread_var st in
  let target =
    match obligation with
    | Finite i | Not_stuck i | Ends i -> Some i
    | Safe | No_deadlock -> None
  in
  (* reduction keeps the interleavings that reach the error or a state where
     every thread waits, not the infinite ones the targets ask about *)
  let mover =
    match obligation with
    | (Safe | No_deadlock) when st.config.Config.concurrent_reduction ->
        movers st threads
    | _ -> fun _ _ _ -> false
  in
  (* partial-order reduction keeps the same interleavings as the movers do;
     see [por_independent] *)
  let por =
    match obligation with
    | (Safe | No_deadlock) when st.config.Config.concurrent_por ->
        Some (por_independent st threads)
    | _ -> None
  in
  let reduced = (* global-ok: local to one call *) ref 0 in
  let waiting (pcs, _) =
    match target with Some i -> pcs.(i) = Not_started | None -> false
  in
  let ended (pcs, _) =
    match target with Some i -> pcs.(i) = Done | None -> false
  in
  let prefix t =
    match obligation with
    | Safe -> "S"
    | No_deadlock -> "D"
    | (Finite _ | Not_stuck _ | Ends _) when waiting t -> "R"
    | Finite _ -> "F"
    | Not_stuck _ -> "N"
    | Ends _ -> "T"
  in
  let kind t =
    match obligation with
    | (Finite _ | Ends _) when not (waiting t) -> Predicate.Mu
    | _ -> Predicate.Nu
  in
  let error = match obligation with Safe -> fmla_false | _ -> fmla_true in
  let globs_vars =
    List.map (fun (name, sort) -> (Ident.Tvar name, sort)) st.globals
  in
  let name_of ((pcs, owner) as t) =
    Ident.Pvar
      (Printf.sprintf "%s_%s_a%d" (prefix t)
         (String.concat "_" (Array.to_list (Array.map point_name pcs)))
         (owner + 1))
  in
  let args_of (pcs, _) =
    List.concat (List.init n (fun k -> List.map (var k) (locals_at k pcs.(k))))
    @ globs_vars
  in
  (* [head_of t]: [name_of t] and the sorts of [args_of t], made once per
     tuple.  Both are pure functions of [t] (a tuple's arrays are never
     written after it is made), so the memo returns what a fresh call would.
     Why: every application rebuilt the parameter list, a formatted name and
     a sort lookup for each live local of each thread, only to read its
     sorts, and with thousands of applications per tuple that rebuilding
     can be nearly all of a translation's time. *)
  let head_memo = (* global-ok: local to one call *) Hashtbl.create 256 in
  let head_of t =
    match Hashtbl.find_opt head_memo t with
    | Some h -> h
    | None ->
        let h = (name_of t, List.map snd (args_of t)) in
        Hashtbl.add head_memo t h;
        h
  in
  let app ((pcs, _) as t) ~vals ~globs =
    let terms =
      List.concat
        (List.init n (fun k ->
             (* [vals k] once per thread, when a local first asks for it: it
                is a pure function of [k], and rebuilding its map for each
                local made the translation quadratic in a thread's locals *)
             let vals_k = lazy (vals k) in
             List.map
               (fun id ->
                 match IntMap.find_opt id (Lazy.force vals_k) with
                 | Some t -> t
                 | None ->
                     Outcome.stop
                       (Internal_error
                          (Printf.sprintf "thread %d: no value for id %d" k id)))
               (locals_at k pcs.(k))))
      @ List.map (fun (name, _) -> SMap.find name globs) st.globals
    in
    let name, sorts = head_of t in
    atom (Atom.mk_pvar_app name sorts terms)
  in
  let seen = (* global-ok: local to one call *) Hashtbl.create 256
  and queue = Queue.create () in
  let enqueue t =
    if not (Hashtbl.mem seen t) then (
      Hashtbl.add seen t ();
      Queue.push t queue)
  in
  let body ((pcs, owner) as t) =
    let base_vals j =
      List.fold_left
        (fun m id ->
          let x, s = var j id in
          IntMap.add id (Term.mk_var x s) m)
        IntMap.empty
        (locals_at j pcs.(j))
    in
    let globs =
      List.fold_left
        (fun m (name, sort) ->
          SMap.add name (Term.mk_var (Ident.Tvar name) sort) m)
        SMap.empty st.globals
    in
    let enabled k =
      (match pcs.(k) with Head _ | At _ -> true | Not_started | Done -> false)
      && (owner = -1 || owner = k)
    in
    let start_of k =
      let f = threads.(k).tfn in
      let b, instrs = segment_instrs f pcs.(k) in
      (f, b, instrs)
    in
    let env_of k =
      {
        vals = base_vals k;
        globs;
        ctl = Explicit { pcs; owner; entries = IntMap.empty };
      }
    in
    (* [k]'s segment, the tuples it reaches (enqueued only when the
       segment is kept), whether it reaches a kept block head, and what it
       did *)
    let segment k =
      let f, b, instrs = start_of k in
      let succs = ref [] and loops = ref false and finishes = ref false in
      let yield env' p' =
        let reached = explicit env' in
        let pcs' = Array.copy reached.pcs in
        pcs'.(k) <- p';
        (match p' with
        | Head h when f.cfg.on_cycle.(h) -> loops := true
        | Done -> finishes := true
        | Head _ | At _ | Not_started -> ());
        let t' = (pcs', reached.owner) in
        if ended t' then fmla_true
        else begin
          succs := t' :: !succs;
          let vals j =
            if j = k then env'.vals
            else
              match IntMap.find_opt j reached.entries with
              | Some e -> e
              | None -> base_vals j
          in
          app t' ~vals ~globs:env'.globs
        end
      in
      let c =
        {
          thread = k;
          start = List.hd instrs;
          children = threads.(k).tchildren;
          yield;
          error;
          mover = mover k;
          steps = [];
          may_stop = false;
        }
      in
      st.conc <- Some c;
      st.splits <- 0;
      let body = instructions st fns f Prop (env_of k) b instrs in
      st.conc <- None;
      (* a thread's end enables the joins that wait for it: run first, it
         could take a deadlock away *)
      let excluded = !loops || (!finishes && obligation = No_deadlock) in
      (k, body, List.rev !succs, excluded, c)
    in
    let ks = List.filter enabled (List.init n Fun.id) in
    st.loop_kind <- kind t;
    let segs = List.map segment ks in
    let segs =
      match por with
      | Some independent when owner = -1 && List.length segs > 1 -> (
          match
            List.find_opt
              (fun (k, _, _, excluded, c) ->
                (not excluded) && (not c.may_stop) && independent pcs k c.steps)
              segs
          with
          | Some s ->
              incr reduced;
              [ s ]
          | None -> segs)
      | _ -> segs
    in
    List.iter (fun (_, _, succs, _, _) -> List.iter enqueue succs) segs;
    let b = Formula.and_of (List.map (fun (_, body, _, _, _) -> body) segs) in
    let en () =
      Formula.or_of
        (List.map
           (fun k ->
             let _, _, instrs = start_of k in
             blocking st (env_of k) k (List.hd instrs))
           ks)
    in
    let active =
      Array.exists
        (function Head _ | At _ -> true | Not_started | Done -> false)
        pcs
    in
    let body =
      match obligation with
      | Safe | Finite _ -> b
      | No_deadlock -> if active then Formula.mk_and (en ()) b else b
      | Not_stuck _ | Ends _ ->
          if waiting t then b else Formula.mk_and (en ()) b
    in
    MuCLP.Pred.make (kind t) (name_of t) (args_of t) body
  in
  let initial =
    (Array.init n (fun k -> if k = 0 then Head 0 else Not_started), -1)
  in
  enqueue initial;
  let waits = (* global-ok: local to one call *) ref [] and preds = ref [] in
  let built = (* global-ok: local to one call *) ref 0 in
  while not (Queue.is_empty queue) do
    let t = Queue.pop queue in
    incr built;
    (match tuple_budget with
    | Some b when !built > b -> raise Product_over_budget
    | _ -> ());
    let p = body t in
    if waiting t then waits := p :: !waits else preds := p :: !preds
  done;
  if Sys.getenv_opt "LLVMFRONT_STATS" <> None then
    Printf.eprintf "product: %d threads, %d tuples, %d reduced\n%!" n
      (List.length !waits + List.length !preds)
      !reduced;
  let query =
    let vals, globs, vars, argc_fact = initial_values st global_objects ~argc in
    forall_vars vars
      (Formula.mk_imply argc_fact
         (app initial
            ~vals:(fun k -> if k = 0 then vals else IntMap.empty)
            ~globs))
  in
  (* the loop form's predicates, made while the segments were built
     ([variable_length_copy = Loop]), are fixpoints of their own *)
  MuCLP.Problem.make
    (List.rev !waits @ List.rev !preds @ List.rev st.loops)
    query

(* [region_held f b i]: whether the thread running [f] holds the atomic
   region before the instruction [i] of block [b] on every path from [f]'s
   entry to it, that is whether the last [__VERIFIER_atomic_begin] or
   [__VERIFIER_atomic_end] of [f] on every such path is a begin (a forward
   must-analysis; a call of a defined function may do either, so after one
   nothing is known).  A thread starts outside the region.  In every state
   reached, a thread for which this holds at its position is the owner: the
   owner becomes [k] only by [k]'s begin and stops being [k] only by [k]'s
   end, since another thread runs, and so begins or ends, only while the
   owner is nobody or itself. *)
let region_held st (f : fn) =
  let cfg = f.cfg and xs = instrs_of f in
  let nb = Array.length cfg.blocks in
  let preds = Array.make nb [] in
  Array.iteri
    (fun b ss -> List.iter (fun s -> preds.(s) <- b :: preds.(s)) ss)
    cfg.succs;
  (* [Some true]: held; [Some false]: not held; [None]: not known *)
  let step s x =
    match modelled st x with
    | Some Atomic_begin -> Some true
    | Some Atomic_end -> Some false
    | Some _ -> s
    | None -> (
        if Llvm.instr_opcode x <> Call then s
        else if Llvm.classify_value (Ir.callee x) <> Function then None
        else
          match Scope.classify_callee ~floats:st.floats x with
          | Defined _ -> None
          | Modelled _ | Intrinsic _ -> s)
  in
  (* [out.(b)]: [None] while [b] is not reached from the entry *)
  let out = Array.make nb None in
  let join a b =
    match (a, b) with Some x, Some y when Bool.equal x y -> Some x | _ -> None
  in
  let entry b =
    if b = 0 then Some (Some false)
    else
      List.fold_left
        (fun acc p ->
          match (out.(p), acc) with
          | None, _ -> acc
          | Some s, None -> Some s
          | Some s, Some a -> Some (join s a))
        None preds.(b)
  in
  let changed = (* global-ok: local to one call *) ref true in
  while !changed do
    changed := false;
    for b = 0 to nb - 1 do
      match entry b with
      | None -> ()
      | Some s ->
          let o = List.fold_left step s xs.(b) in
          if not (Option.equal (Option.equal Bool.equal) (Some o) out.(b)) then (
            out.(b) <- Some o;
            changed := true)
    done
  done;
  fun b i ->
    match entry b with
    | None -> false
    | Some s ->
        Option.value ~default:false
          (List.fold_left step s (List.filteri (fun j _ -> j < i) xs.(b)))

(* [region_held_at threads k p]: whether thread [k] holds the atomic region
   at its position [p] on every path ([region_held], computed once per
   function). *)
let region_held_at st (threads : thread array) =
  let regions = (* global-ok: local to one call *) Hashtbl.create 8 in
  fun k p ->
    let f = threads.(k).tfn in
    let h =
      match Hashtbl.find_opt regions f.fname with
      | Some h -> h
      | None ->
          let h = region_held st f in
          Hashtbl.add regions f.fname h;
          h
    in
    match p with
    | Head b -> h b 0
    | At (b, i) -> h b i
    | Not_started | Done -> false

(* [literal_domains name params others body query]: for each parameter of
   the greatest-fixpoint predicate [name] (parameters [params], body [body])
   the set of integer literals it can hold, or [None].  A parameter has a set
   when, in every application of [name] in [body], its argument is the
   parameter itself or an integer literal; in every application in [others]
   (the bodies of the other predicates, whose variables are not [name]'s
   parameters) and in [query], an integer literal.  The set is those
   literals.
   Guarantee: in every state reached from the query by unfolding [name], each
   such parameter holds a literal of its set -- the query gives one, and each
   unfolding either passes the parameter on or writes a literal of the set.
   Assumes no binder in [body] reuses a parameter's name, which is checked: a
   name bound in [body] gets no set.  Applications hidden in terms (a formula
   used as a Boolean term) are visited too, since missing one would leave a
   value out of the set. *)
let literal_domains name params others body query =
  let params = Array.of_list params in
  let doms = Array.make (Array.length params) (Some []) in
  let bound = Formula.quantified_sort_env_of body in
  Array.iteri
    (fun i (x, _) ->
      if Core.Set.exists bound ~f:(fun (y, _) -> Ident.tvar_equal x y) then
        doms.(i) <- None)
    params;
  let query_apps = (* global-ok: local to one call *) ref 0 in
  let note i = function
    | Term.FunApp (T_int.Int c, [], _) -> (
        match doms.(i) with
        | Some l when not (List.exists (Z.equal c) l) ->
            doms.(i) <- Some (c :: l)
        | _ -> ())
    | _ -> doms.(i) <- None
  in
  let rec visit_formula ~own phi =
    Formula.iter_atom phi ~f:(fun atm ->
        (match atm with
        | Atom.App (Predicate.Var (p, _), terms, _) when Ident.pvar_equal p name
          ->
            if Array.length params <> List.length terms then
              Array.fill doms 0 (Array.length doms) None
            else
              List.iteri
                (fun i t ->
                  match t with
                  | Term.Var (x, _, _)
                    when own && Ident.tvar_equal x (fst params.(i)) ->
                      ()
                  | _ -> note i t)
                terms
        | _ -> ());
        match atm with
        | Atom.App (_, terms, _) -> List.iter (visit_term ~own) terms
        | _ -> ())
  and visit_term ~own = function
    | Term.FunApp (T_bool.Formula phi, args, _) ->
        visit_formula ~own phi;
        List.iter (visit_term ~own) args
    | Term.FunApp (_, args, _) -> List.iter (visit_term ~own) args
    | Term.LetTerm (_, _, def, body, _) ->
        visit_term ~own def;
        visit_term ~own body
    | Term.Var _ -> ()
  in
  visit_formula ~own:true body;
  List.iter (visit_formula ~own:false) others;
  Formula.iter_atom query ~f:(function
    | Atom.App (Predicate.Var (p, _), _, _) when Ident.pvar_equal p name ->
        incr query_apps
    | _ -> ());
  visit_formula ~own:false query;
  if !query_apps = 0 then Array.map (fun _ -> None) doms else doms

(* [with_literal_domains name params others body query]: [body] under the
   premise that each parameter with a set ([literal_domains]) holds one of
   its literals.  The query's value is unchanged: the premise holds in every
   state reached from the query, and the value of a greatest fixpoint at the
   states reached does not depend on the body elsewhere (the reached states
   are closed under the unfolding). *)
let with_literal_domains name params others body query =
  let doms = literal_domains name params others body query in
  let premises =
    List.concat
      (List.mapi
         (fun i (x, sort) ->
           match doms.(i) with
           | Some (_ :: _ as l) ->
               let v = Term.mk_var x sort in
               [
                 Formula.or_of
                   (List.map
                      (fun c ->
                        Formula.mk_atom (T_bool.mk_eq v (T_int.mk_int c)))
                      (List.sort Z.compare l));
               ]
           | _ -> [])
         params)
  in
  if premises = [] then body
  else Formula.mk_imply (Formula.and_of premises) body

(* [preds_with_literal_domains preds others query]: [literal_domains]'s rule
   for a system of greatest-fixpoint predicates applying each other (the
   partial product's), each body put under the premise that each parameter
   with a set holds one of its literals.  The set of parameter [i] of [X] is
   the least one closed under: an application of [X] anywhere in a body of
   [preds] or in [query] whose argument at [i] is an integer literal adds that
   literal; one inside the body of [Y] whose argument at [i] is [Y]'s own
   parameter [j] adds [Y]'s set at [j].  Any other argument there (a term, a
   variable bound inside the body, an application inside [others] -- the
   loops' bodies -- that is not a literal) leaves [X]'s parameter [i] with no
   set, and so does an application whose arity differs from [X]'s.
   Guarantee: in every state reached from the query by unfolding the
   predicates, each parameter with a set holds a literal of it (induction on
   the unfolding: the query gives literals, and an unfolding of [Y] that
   applies [X] passes a literal of the set or a value of [Y]'s parameter,
   whose set is included).  So the query's value is unchanged, by the same
   argument as [with_literal_domains]: the reached states are closed under
   the unfolding and the premise holds at each of them.  With one predicate
   this is [literal_domains]'s rule. *)
let preds_with_literal_domains (preds : MuCLP.Pred.t list) others query =
  let preds_a = Array.of_list preds in
  let index_of p =
    let r = ref None in
    Array.iteri
      (fun i (q : MuCLP.Pred.t) ->
        if Ident.pvar_equal q.name p then r := Some i)
      preds_a;
    !r
  in
  (* the sets: [None] = no set; [Some l] = the literals so far *)
  let doms =
    Array.map
      (fun (q : MuCLP.Pred.t) -> Array.make (List.length q.args) (Some []))
      preds_a
  in
  let changed = (* global-ok: local to one call *) ref true in
  let add x i lits =
    match (doms.(x).(i), lits) with
    | None, _ -> ()
    | Some _, None ->
        doms.(x).(i) <- None;
        changed := true
    | Some l, Some new_l ->
        let l' =
          List.fold_left
            (fun acc c -> if List.exists (Z.equal c) acc then acc else c :: acc)
            l new_l
        in
        if List.length l' <> List.length l then (
          doms.(x).(i) <- Some l';
          changed := true)
  in
  (* [visit ~own phi]: every application of a predicate of [preds] in [phi];
     [own] is the enclosing predicate's index and its parameters (excluding
     those rebound in its body), or [None] *)
  let rec visit_formula ~own phi =
    Formula.iter_atom phi ~f:(fun atm ->
        (match atm with
        | Atom.App (Predicate.Var (p, _), terms, _) -> (
            match index_of p with
            | None -> ()
            | Some x ->
                if Array.length doms.(x) <> List.length terms then
                  Array.iteri (fun i _ -> add x i None) doms.(x)
                else
                  List.iteri
                    (fun i t ->
                      match t with
                      | Term.FunApp (T_int.Int c, [], _) -> add x i (Some [ c ])
                      | Term.Var (v, _, _) -> (
                          match own with
                          | Some (y, params) -> (
                              match
                                List.find_index
                                  (fun (w, _) -> Ident.tvar_equal v w)
                                  params
                              with
                              | Some j -> add x i doms.(y).(j)
                              | None -> add x i None)
                          | None -> add x i None)
                      | _ -> add x i None)
                    terms)
        | _ -> ());
        match atm with
        | Atom.App (_, terms, _) -> List.iter (visit_term ~own) terms
        | _ -> ())
  and visit_term ~own = function
    | Term.FunApp (T_bool.Formula phi, args, _) ->
        visit_formula ~own phi;
        List.iter (visit_term ~own) args
    | Term.FunApp (_, args, _) -> List.iter (visit_term ~own) args
    | Term.LetTerm (_, _, def, body, _) ->
        visit_term ~own def;
        visit_term ~own body
    | Term.Var _ -> ()
  in
  let own_of y (q : MuCLP.Pred.t) =
    let bound = Formula.quantified_sort_env_of q.body in
    (* a parameter rebound inside the body is not the parameter there *)
    let params =
      List.map
        (fun ((x, s) as p) ->
          if Core.Set.exists bound ~f:(fun (z, _) -> Ident.tvar_equal x z) then
            (Ident.Tvar "", s)
          else p)
        q.args
    in
    Some (y, params)
  in
  while !changed do
    changed := false;
    Array.iteri
      (fun y (q : MuCLP.Pred.t) -> visit_formula ~own:(own_of y q) q.body)
      preds_a;
    List.iter (visit_formula ~own:None) others;
    visit_formula ~own:None query
  done;
  List.mapi
    (fun x (q : MuCLP.Pred.t) ->
      let premises =
        List.concat
          (List.mapi
             (fun i (v, sort) ->
               match doms.(x).(i) with
               | Some (_ :: _ as l) ->
                   let t = Term.mk_var v sort in
                   [
                     Formula.or_of
                       (List.map
                          (fun c ->
                            Formula.mk_atom (T_bool.mk_eq t (T_int.mk_int c)))
                          (List.sort Z.compare l));
                   ]
               | _ -> [])
             q.args)
      in
      if premises = [] then q
      else { q with body = Formula.mk_imply (Formula.and_of premises) q.body })
    preds

(* The symbolic encoding: one greatest-fixpoint predicate [S], which holds
   when no interleaving from the state reaches the error.  Its arguments are
   every thread's position number, the owner of the atomic region (both of
   sort [Int]), every thread's locals (the union over the thread's positions
   of the SSA values and local components live there, renamed per thread as
   in the product), then the globals.  Its body is the conjunction, over
   every thread [k] and every position [p] a segment of [k] starts from, of
   "if [k] is at [p] and may run, the product's segment from [p]", whose end
   applies [S] to the state reached.  Every local of a thread that is not
   live at the thread's position holds the zero of its sort (see
   [normalise]), so two states that agree on everything a later step can read
   are one ground atom.
   It is the product with the positions as data: the same segments, guarded
   by the position instead of selected by the predicate's name (with
   [concurrent_reduction], fewer movers: a step is judged against every
   other thread from its entry, the product's against the tuple).  Positions
   are numbered per thread in the order they are first reached, after the
   three every thread has. *)
let symbolic_problem st fns main_fn starts global_objects ~argc ~obligation =
  if obligation <> Safe then
    stop_unknown
      "termination and deadlock under the symbolic control (built on the \
       product only)";
  search st fns P (main_fn :: List.map (Hashtbl.find fns) starts);
  let threads = thread_tree st fns main_fn in
  let n = Array.length threads in
  let locals = thread_locals st threads in
  let var = thread_var st in
  let live_memo = (* global-ok: local to one call *) Hashtbl.create 256 in
  (* [normalise k p vals]: thread [k]'s locals with those not live at [p]
     at zero (see [normalise] above) *)
  let normalise = normalise st threads live_memo locals in
  let pc_var k = (Ident.Tvar (Printf.sprintf "t%d_pc" k), T_int.SInt) in
  let owner_var = (Ident.Tvar "atomic_owner", T_int.SInt) in
  let to_term (x, s) = Term.mk_var x s in
  let name = Ident.Pvar "S" in
  let args =
    List.init n pc_var @ [ owner_var ]
    @ List.concat (List.init n (fun k -> List.map (var k) locals.(k)))
    @ List.map (fun (g, sort) -> (Ident.Tvar g, sort)) st.globals
  in
  let app ~pcs ~owner ~vals ~globs =
    let terms =
      Array.to_list pcs @ [ owner ]
      @ List.concat
          (List.init n (fun k ->
               (* [vals k] once per thread, as in the product encoding's
                  [app] *)
               let vals_k = lazy (vals k) in
               List.map
                 (fun id ->
                   match IntMap.find_opt id (Lazy.force vals_k) with
                   | Some t -> t
                   | None ->
                       Outcome.stop
                         (Internal_error
                            (Printf.sprintf "thread %d: no value for id %d" k id)))
                 locals.(k)))
      @ List.map (fun (g, _) -> SMap.find g globs) st.globals
    in
    atom (Atom.mk_pvar_app name (List.map snd args) terms)
  in
  let base_vals k =
    List.fold_left
      (fun m id -> IntMap.add id (to_term (var k id)) m)
      IntMap.empty locals.(k)
  in
  let base_pcs = Array.init n (fun k -> to_term (pc_var k)) in
  let base_globs =
    List.fold_left
      (fun m (g, sort) -> SMap.add g (Term.mk_var (Ident.Tvar g) sort) m)
      SMap.empty st.globals
  in
  (* the position numbers, assigned and queued when first reached; every
     thread's entry is registered before any segment is built, so it gets
     [code_entry], the number [start_thread] writes *)
  let codes =
    (* global-ok: local to one call *) Array.init n (fun _ -> Hashtbl.create 32)
  and queue = Queue.create () in
  let code k p =
    match p with
    | Not_started -> code_not_started
    | Done -> code_done
    | Head _ | At _ -> (
        match Hashtbl.find_opt codes.(k) p with
        | Some c -> c
        | None ->
            let c = code_entry + Hashtbl.length codes.(k) in
            Hashtbl.add codes.(k) p c;
            Queue.push (k, p) queue;
            c)
  in
  let eq_code t c = atom (T_bool.mk_eq t (int_code c)) in
  (* with [concurrent_reduction], a left mover joins the segment before it
     ([movers], which under this control judges a step against everything
     every other thread can do from its entry on); only [Safe] is asked
     here, for which the reduction keeps every interleaving that reaches the
     error *)
  let mover =
    if st.config.Config.concurrent_reduction then movers st threads
    else fun _ _ _ -> false
  in
  let held_region = region_held_at st threads in
  let segment k p =
    let f = threads.(k).tfn in
    let b, instrs = segment_instrs f p in
    (* a segment from a position where [k] holds the atomic region on every
       path (a join or loop head inside the region, or an [assume] there)
       starts with the owner known to be [k], so that, as in a segment that
       entered the region itself, its steps need no positions of their own
       ([holds_region]); a kept block's head still ends it, so every cycle
       still passes a position.  Exact: in every state reached where [k] is
       at [p], the owner is [k] ([region_held]), and the other states are
       not reached from the query, so [S]'s value there does not matter. *)
    let owner = if held_region k p then int_code k else to_term owner_var in
    let env =
      {
        vals = base_vals k;
        globs = base_globs;
        ctl =
          Symbolic { spcs = base_pcs; sowner = owner; sentries = IntMap.empty };
      }
    in
    let yield env' p' =
      match env'.ctl with
      | Symbolic s ->
          let pcs = Array.copy s.spcs in
          pcs.(k) <- int_code (code k p');
          let vals j =
            if j = k then normalise k p' env'.vals
            else
              match IntMap.find_opt j s.sentries with
              | Some e ->
                  IntMap.union
                    (fun _ entry _ -> Some entry)
                    e
                    (normalise j (Head 0) (base_vals j))
              | None -> base_vals j
          in
          app ~pcs ~owner:s.sowner ~vals ~globs:env'.globs
      | Explicit _ | Partial _ ->
          Outcome.stop
            (Internal_error "a product tuple in the symbolic encoding")
    in
    st.conc <-
      Some
        {
          thread = k;
          start = List.hd instrs;
          children = threads.(k).tchildren;
          yield;
          error = fmla_false;
          mover = mover k;
          steps = [];
          may_stop = false;
        };
    st.splits <- 0;
    let body = instructions st fns f Prop env b instrs in
    st.conc <- None;
    let turn =
      Formula.mk_or
        (eq_code (to_term owner_var) (-1))
        (eq_code (to_term owner_var) k)
    in
    Formula.mk_imply
      (Formula.mk_and (eq_code base_pcs.(k) (code k p)) turn)
      body
  in
  for k = 0 to n - 1 do
    ignore (code k (Head 0))
  done;
  let conjuncts = (* global-ok: local to one call *) ref [] in
  while not (Queue.is_empty queue) do
    let k, p = Queue.pop queue in
    conjuncts := segment k p :: !conjuncts
  done;
  if Sys.getenv_opt "LLVMFRONT_STATS" <> None then
    Printf.eprintf "symbolic: %d threads, %d positions, %d arguments\n%!" n
      (List.length !conjuncts) (List.length args);
  let body = Formula.and_of (List.rev !conjuncts) in
  let query =
    let vals, globs, vars, argc_fact = initial_values st global_objects ~argc in
    let pcs =
      Array.init n (fun k ->
          int_code (if k = 0 then code_entry else code_not_started))
    in
    (* A local not given by [vals] is not live at main's entry or in a thread
       not yet created, so its value is never read before the thread
       defines it again: any value gives the query the same truth value.
       It is given the zero of its sort rather than quantified, so that the
       query is closed and a solver that explores the ground states reachable
       from a closed query can decide it; a sort without a zero here (an
       array) stays quantified. *)
    let free =
      List.concat
        (List.init n (fun k ->
             List.filter_map
               (fun id ->
                 if k = 0 && IntMap.mem id vals then None else Some (k, id))
               locals.(k)))
    in
    let fixed, quantified =
      List.partition_map
        (fun (k, id) ->
          let ((_, sort) as x) = var k id in
          match zero_of sort with
          | Some z -> Either.Left (k, id, z)
          | None -> Either.Right x)
        free
    in
    let start_vals k =
      let given =
        List.fold_left
          (fun m (k', id, z) -> if k' = k then IntMap.add id z m else m)
          (base_vals k) fixed
      in
      if k = 0 then
        normalise 0 (Head 0) (IntMap.union (fun _ v _ -> Some v) vals given)
      else given
    in
    forall_vars (vars @ quantified)
      (Formula.mk_imply argc_fact
         (app ~pcs ~owner:(int_code (-1)) ~vals:start_vals ~globs))
  in
  let body =
    if st.config.Config.symbolic_literal_domains then
      with_literal_domains name args
        (List.map (fun p -> p.MuCLP.Pred.body) st.loops)
        body query
    else body
  in
  let pred = MuCLP.Pred.make Predicate.Nu name args body in
  MuCLP.Problem.make (pred :: List.rev st.loops) query

(* The partial product: the control of the threads of [explicit] (and the
   owner of the atomic region, when [explicit_owner]) selects a predicate by
   its name, as in [product_problem]; the other threads' positions (and the
   owner otherwise) are arguments of sort [Int], as in [symbolic_problem].
   One greatest-fixpoint predicate per reachable key (the explicit threads'
   positions, the owner when explicit), named [S_<positions>_a<owner + 1>]
   with [s] in a symbolic thread's place and no owner suffix when the owner
   is symbolic; [S] when nothing is explicit.  Its arguments are the
   symbolic threads' position numbers, then the owner when symbolic, then
   per thread its locals (an explicit thread's: those live at its position,
   as the product; a symbolic thread's: every local, as the symbolic
   control), then the globals.  Its body is the conjunction, over every
   thread [k] enabled there (with the owner explicit: [k] created and
   unfinished for an explicit [k], the owner nobody or [k]; with the owner
   symbolic: every created, unfinished explicit thread and every symbolic
   thread), of [k]'s segments: one from its position for an explicit [k];
   for a symbolic [k] one per position [p] of [k], guarded by [pc_k = p];
   either guarded by "the owner is nobody or [k]" when the owner is
   symbolic.  A segment's end applies the predicate of the key reached to
   the terms of the rest, with a symbolic thread's dead locals at zero
   ([normalise]).  The keys are made by a worklist from the initial one,
   and a symbolic thread's positions are numbered per thread in the order
   first reached, after the three every thread has; a position reached
   after a key was made adds that key a conjunct.
   Exact with respect to both: every thread's segments, their guards and
   the states they reach are the product's and the symbolic control's, only
   split between the name and the arguments, so with every thread and the
   owner explicit the problem is [product_problem]'s and with none
   [symbolic_problem]'s, character for character.  A segment from a
   position where [k] holds the region on every path starts with the owner
   term the constant [k] when the owner is symbolic ([symbolic_problem]'s
   argument); with the owner explicit the key already says so.
   With [reachable_only] a symbolic thread's conjuncts at a key are only
   those from the positions it can be at under that key, found by a
   control-only reachability (facts and flows below) instead of every
   position it has; at either end nothing changes, since with every thread
   explicit there is no symbolic thread and with one key every position
   reached is a fact of it. *)
let partial_problem st fns main_fn starts global_objects ~argc ~obligation
    ~explicit ~explicit_owner ~reachable_only ~explicit_status =
  if obligation <> Safe then
    stop_unknown
      "termination and deadlock under the partial control (built on the \
       product only)";
  search st fns P (main_fn :: List.map (Hashtbl.find fns) starts);
  let threads = thread_tree st fns main_fn in
  let n = Array.length threads in
  let is_explicit = Array.init n (fun k -> List.mem k explicit) in
  let all_symbolic = (not explicit_owner) && Array.for_all not is_explicit in
  let locals = thread_locals st threads in
  let var = thread_var st in
  let live_memo = (* global-ok: local to one call *) Hashtbl.create 256 in
  let normalise = normalise st threads live_memo locals in
  (* a key: the explicit threads' positions (a symbolic thread's entry is
     [Not_started] and unread) and the owner ([-1] and unread when symbolic) *)
  (* with [explicit_status] a symbolic thread's place in a key is its
     status: [Not_started], [Done], or [Head 0] standing for "running" *)
  let running pcs k =
    match pcs.(k) with Head _ | At _ -> true | Not_started | Done -> false
  in
  let carries_pc (pcs, _) k =
    (not is_explicit.(k)) && ((not explicit_status) || running pcs k)
  in
  let locals_at k ((pcs, _) as key) =
    if is_explicit.(k) then
      IntSet.elements (live_at_point st threads live_memo k pcs.(k))
    else if carries_pc key k then locals.(k)
    else []
  in
  let dead_value sort =
    match (zero_of sort, sort) with
    | Some z, _ -> z
    | None, T_array.SArray (s1, s2) -> (
        match zero_of s2 with
        | Some z -> T_array.mk_const_array s1 s2 z
        | None ->
            stop_unknown
              "a thread local of a sort with no constant, under the partial \
               control with the threads' status")
    | None, _ ->
        stop_unknown
          "a thread local of a sort with no constant, under the partial \
           control with the threads' status"
  in
  let stat_code = function
    | Not_started -> 0
    | Done -> 1
    | Head _ | At _ -> 2
  in
  let stat_point = function 0 -> Not_started | 1 -> Done | _ -> Head 0 in
  let key_of (q : part) =
    ( Array.mapi
        (fun j -> function
          | Static p -> p
          | Dynamic _ ->
              if explicit_status then stat_point q.pstat.(j) else Not_started)
        q.ppcs,
      match q.powner with Owner o -> o | Owner_term _ -> -1 )
  in
  let pc_var k = (Ident.Tvar (Printf.sprintf "t%d_pc" k), T_int.SInt) in
  let owner_var = (Ident.Tvar "atomic_owner", T_int.SInt) in
  let to_term (x, s) = Term.mk_var x s in
  let globs_vars =
    List.map (fun (name, sort) -> (Ident.Tvar name, sort)) st.globals
  in
  let symbolic_threads =
    List.filter (fun k -> not is_explicit.(k)) (List.init n Fun.id)
  in
  let name_of (pcs, owner) =
    if all_symbolic then Ident.Pvar "S"
    else
      Ident.Pvar
        (Printf.sprintf "S_%s%s"
           (String.concat "_"
              (List.init n (fun k ->
                   if is_explicit.(k) then point_name pcs.(k)
                   else if explicit_status then
                     "s"
                     ^
                     match pcs.(k) with
                     | Not_started -> "n"
                     | Done -> "d"
                     | _ -> "r"
                   else "s")))
           (if explicit_owner then Printf.sprintf "_a%d" (owner + 1) else ""))
  in
  let args_of key =
    List.map pc_var (List.filter (carries_pc key) symbolic_threads)
    @ (if explicit_owner then [] else [ owner_var ])
    @ List.concat (List.init n (fun k -> List.map (var k) (locals_at k key)))
    @ globs_vars
  in
  (* [head_of key]: [name_of key] and the sorts of [args_of key], made once
     per key; exact for the reason given at the product encoding's
     [head_of] (a key's arrays are made fresh by [key_of] and never
     written).  Why: on pthread-wmm's no-data-race tasks this encoding's
     translation ran for the whole 900 s, every stack sample inside the
     rebuilding of [args_of] for each application. *)
  let head_memo = (* global-ok: local to one call *) Hashtbl.create 256 in
  let head_of key =
    match Hashtbl.find_opt head_memo key with
    | Some h -> h
    | None ->
        let h = (name_of key, List.map snd (args_of key)) in
        Hashtbl.add head_memo key h;
        h
  in
  let app (q : part) ~vals ~globs =
    let key = key_of q in
    let terms =
      List.map
        (fun k ->
          match q.ppcs.(k) with Dynamic t -> t | Static _ -> assert false)
        (List.filter (carries_pc key) symbolic_threads)
      @ (match q.powner with Owner _ -> [] | Owner_term t -> [ t ])
      @ List.concat
          (List.init n (fun k ->
               (* [vals k] once per thread, as in the product encoding's
                  [app] *)
               let vals_k = lazy (vals k) in
               List.map
                 (fun id ->
                   match IntMap.find_opt id (Lazy.force vals_k) with
                   | Some t -> t
                   | None ->
                       Outcome.stop
                         (Internal_error
                            (Printf.sprintf "thread %d: no value for id %d" k id)))
                 (locals_at k key)))
      @ List.map (fun (name, _) -> SMap.find name globs) st.globals
    in
    let name, sorts = head_of key in
    atom (Atom.mk_pvar_app name sorts terms)
  in
  let base_vals key k =
    List.fold_left
      (fun m id -> IntMap.add id (to_term (var k id)) m)
      IntMap.empty (locals_at k key)
  in
  let base_globs =
    List.fold_left
      (fun m (g, sort) -> SMap.add g (Term.mk_var (Ident.Tvar g) sort) m)
      SMap.empty st.globals
  in
  let enabled (pcs, owner) k =
    ((not (is_explicit.(k) || explicit_status)) || running pcs k)
    && ((not explicit_owner) || owner = -1 || owner = k)
  in
  (* the worklist: a key first reached (its explicit threads' segments are
     built, and a conjunct is queued for each known position of each
     symbolic thread enabled there), and a segment of a symbolic thread at a
     key *)
  let queue = Queue.create () in
  let seen = (* global-ok: local to one call *) Hashtbl.create 256
  and keys = ref [] in
  let enqueue key =
    if not (Hashtbl.mem seen key) then (
      Hashtbl.add seen key ();
      keys := key :: !keys;
      Queue.push (`Key key) queue)
  in
  let queued = (* global-ok: local to one call *) Hashtbl.create 256 in
  let push_segment key k p =
    if not (Hashtbl.mem queued (key, k, p)) then (
      Hashtbl.add queued (key, k, p) ();
      Queue.push (`Segment (key, k, p)) queue)
  in
  (* With [reachable_only], the positions a symbolic thread [j] can be at
     under a key: a control-only reachability from the initial key, as
     facts (key, [j], position) and flows "(key, [j]) feeds (key', [j])",
     one per segment from [key] to [key'] run by another thread, which
     leaves [j]'s position as it was ([j] created in the segment is at its
     entry instead).  A symbolic thread's segment at a key is built only
     for a fact.  Exact: a position that is no fact is held at no state
     reached with the key, so its conjunct's guard is false there and
     dropping it changes the body at no reached state; the reached states
     are closed under the transitions, so the query keeps its value.
     Without it every position a symbolic thread has is conjoined at every
     key where it is enabled. *)
  let pos = (* global-ok: local to one call *) Hashtbl.create 256
  and flows = Hashtbl.create 256 in
  let positions_at key j =
    Option.value ~default:[] (Hashtbl.find_opt pos (key, j))
  in
  let rec fact key j p =
    let ps = positions_at key j in
    if not (List.mem p ps) then begin
      Hashtbl.replace pos (key, j) (p :: ps);
      (match p with
      | Head _ | At _ -> if enabled key j then push_segment key j p
      | Not_started | Done -> ());
      List.iter
        (fun key' -> fact key' j p)
        (Option.value ~default:[] (Hashtbl.find_opt flows (key, j)))
    end
  in
  let flow key j key' =
    let known = Option.value ~default:[] (Hashtbl.find_opt flows (key, j)) in
    if key <> key' && not (List.mem key' known) then begin
      Hashtbl.replace flows (key, j) (key' :: known);
      List.iter (fun p -> fact key' j p) (positions_at key j)
    end
  in
  (* a symbolic thread's position numbers, assigned when first reached;
     every such thread's entry is registered before any segment is built,
     so it gets [code_entry], the number [start_thread] writes.  Without
     [reachable_only] a position first reached adds its segment to every
     key where the thread is enabled *)
  let codes =
    (* global-ok: local to one call *) Array.init n (fun _ -> Hashtbl.create 32)
  and positions = Array.make n [] in
  let code k p =
    match p with
    | Not_started -> code_not_started
    | Done -> code_done
    | Head _ | At _ -> (
        match Hashtbl.find_opt codes.(k) p with
        | Some c -> c
        | None ->
            let c = code_entry + Hashtbl.length codes.(k) in
            Hashtbl.add codes.(k) p c;
            positions.(k) <- p :: positions.(k);
            if not reachable_only then
              List.iter
                (fun key -> if enabled key k then push_segment key k p)
                (List.rev !keys);
            c)
  in
  let eq_code t c = atom (T_bool.mk_eq t (int_code c)) in
  (* with [concurrent_reduction], a left mover joins the segment before it
     ([movers]: a thread whose position is explicit is judged at it, one
     whose position is a term from its entry); only [Safe] is asked here,
     for which the reduction keeps every interleaving that reaches the
     error *)
  let mover =
    if st.config.Config.concurrent_reduction then movers st threads
    else fun _ _ _ -> false
  in
  let held_region = region_held_at st threads in
  let conjuncts = (* global-ok: local to one call *) Hashtbl.create 256 in
  let segment ((pcs, owner) as key) k p =
    let f = threads.(k).tfn in
    let b, instrs = segment_instrs f p in
    let powner =
      if explicit_owner then Owner owner
      else
        Owner_term (if held_region k p then int_code k else to_term owner_var)
    in
    let ppcs =
      Array.init n (fun j ->
          if is_explicit.(j) then Static pcs.(j)
          else if carries_pc key j then Dynamic (to_term (pc_var j))
          else Dynamic (int_code (stat_code pcs.(j))))
    in
    let pstat =
      if explicit_status then
        Array.init n (fun j ->
            if is_explicit.(j) then -1 else stat_code pcs.(j))
      else [||]
    in
    let env =
      {
        vals = base_vals key k;
        globs = base_globs;
        ctl = Partial { ppcs; powner; pentries = IntMap.empty; pstat };
      }
    in
    let yield env' p' =
      match env'.ctl with
      | Partial q ->
          let ppcs = Array.copy q.ppcs in
          ppcs.(k) <-
            (if is_explicit.(k) then Static p'
             else Dynamic (int_code (code k p')));
          let pstat = Array.copy q.pstat in
          if Array.length pstat > 0 && pstat.(k) >= 0 then
            pstat.(k) <- stat_code p';
          let q' = { q with ppcs; pstat } in
          let key' = key_of q' in
          enqueue key';
          if reachable_only then
            List.iter
              (fun j ->
                if j = k then fact key' k p'
                else if IntMap.mem j q.pentries then fact key' j (Head 0)
                else flow key j key')
              symbolic_threads;
          let vals j =
            if j = k then
              if is_explicit.(k) then env'.vals else normalise k p' env'.vals
            else
              match IntMap.find_opt j q.pentries with
              | Some e ->
                  if is_explicit.(j) then e
                  else if explicit_status then
                    (* created here, so the key it came from held none of
                       its locals: every one not given is dead at its entry
                       and gets a constant (an array the constant array of
                       its element sort's zero) *)
                    IntMap.union
                      (fun _ entry _ -> Some entry)
                      e
                      (List.fold_left
                         (fun m id ->
                           IntMap.add id (dead_value (snd (var j id))) m)
                         IntMap.empty locals.(j))
                  else
                    IntMap.union
                      (fun _ entry _ -> Some entry)
                      e
                      (normalise j (Head 0) (base_vals key j))
              | None -> base_vals key j
          in
          app q' ~vals ~globs:env'.globs
      | Explicit _ | Symbolic _ ->
          Outcome.stop
            (Internal_error "a control of another kind in the partial product")
    in
    st.conc <-
      Some
        {
          thread = k;
          start = List.hd instrs;
          children = threads.(k).tchildren;
          yield;
          error = fmla_false;
          mover = mover k;
          steps = [];
          may_stop = false;
        };
    st.splits <- 0;
    let body = instructions st fns f Prop env b instrs in
    st.conc <- None;
    let guards =
      (if is_explicit.(k) then []
       else [ eq_code (to_term (pc_var k)) (code k p) ])
      @
      if explicit_owner then []
      else
        [
          Formula.mk_or
            (eq_code (to_term owner_var) (-1))
            (eq_code (to_term owner_var) k);
        ]
    in
    let conjunct =
      match guards with
      | [] -> body
      | _ -> Formula.mk_imply (Formula.and_of guards) body
    in
    Hashtbl.replace conjuncts key
      (conjunct :: Option.value ~default:[] (Hashtbl.find_opt conjuncts key))
  in
  List.iter (fun k -> ignore (code k (Head 0))) symbolic_threads;
  let initial =
    ( Array.init n (fun k ->
          if k = 0 && (is_explicit.(0) || explicit_status) then Head 0
          else Not_started),
      -1 )
  in
  enqueue initial;
  if reachable_only then
    List.iter
      (fun j -> fact initial j (if j = 0 then Head 0 else Not_started))
      symbolic_threads;
  let segments = (* global-ok: local to one call *) ref 0 in
  while not (Queue.is_empty queue) do
    match Queue.pop queue with
    | `Key ((pcs, _) as key) ->
        for k = 0 to n - 1 do
          if enabled key k then
            if is_explicit.(k) then (
              incr segments;
              segment key k pcs.(k))
            else if not reachable_only then
              List.iter (fun p -> push_segment key k p) (List.rev positions.(k))
        done
    | `Segment (key, k, p) ->
        incr segments;
        segment key k p
  done;
  let preds =
    List.rev_map
      (fun key ->
        let body =
          Formula.and_of
            (List.rev
               (Option.value ~default:[] (Hashtbl.find_opt conjuncts key)))
        in
        MuCLP.Pred.make Predicate.Nu (name_of key) (args_of key) body)
      !keys
  in
  if Sys.getenv_opt "LLVMFRONT_STATS" <> None then
    Printf.eprintf
      "partial: %d threads, explicit [%s]%s%s, %d tuples, %d segments, %d \
       arguments at most\n\
       %!"
      n
      (String.concat " "
         (List.filter_map
            (fun k -> if is_explicit.(k) then Some (string_of_int k) else None)
            (List.init n Fun.id)))
      (if explicit_owner then " and the owner" else "")
      (if reachable_only then ", reachable only" else "")
      (List.length preds) !segments
      (List.fold_left
         (fun m (p : MuCLP.Pred.t) -> max m (List.length p.args))
         0 preds);
  let query =
    let vals, globs, vars, argc_fact = initial_values st global_objects ~argc in
    let q =
      {
        ppcs =
          Array.init n (fun k ->
              if is_explicit.(k) then
                Static (if k = 0 then Head 0 else Not_started)
              else
                Dynamic
                  (int_code (if k = 0 then code_entry else code_not_started)));
        powner =
          (if explicit_owner then Owner (-1) else Owner_term (int_code (-1)));
        pentries = IntMap.empty;
        pstat =
          (if explicit_status then
             Array.init n (fun k ->
                 if is_explicit.(k) then -1 else if k = 0 then 2 else 0)
           else [||]);
      }
    in
    (* an explicit thread's arguments are those live at its position, which
       [vals] gives (main's, argc) or which are none (a thread not yet
       created); a symbolic thread's local not given by [vals] is not live
       there, so, as in [symbolic_problem], it gets the zero of its sort to
       keep the query closed, and only a sort without a zero (an array) is
       quantified *)
    let free =
      List.concat_map
        (fun k ->
          List.filter_map
            (fun id ->
              if k = 0 && IntMap.mem id vals then None else Some (k, id))
            (locals_at k initial))
        symbolic_threads
    in
    let fixed, quantified =
      List.partition_map
        (fun (k, id) ->
          let ((_, sort) as x) = var k id in
          match zero_of sort with
          | Some z -> Either.Left (k, id, z)
          | None -> Either.Right x)
        free
    in
    let start_vals k =
      if is_explicit.(k) then if k = 0 then vals else IntMap.empty
      else
        let given =
          List.fold_left
            (fun m (k', id, z) -> if k' = k then IntMap.add id z m else m)
            (base_vals initial k) fixed
        in
        if k = 0 then
          normalise 0 (Head 0) (IntMap.union (fun _ v _ -> Some v) vals given)
        else given
    in
    forall_vars (vars @ quantified)
      (Formula.mk_imply argc_fact (app q ~vals:start_vals ~globs))
  in
  let preds =
    if st.config.Config.symbolic_literal_domains then
      preds_with_literal_domains preds
        (List.map (fun p -> p.MuCLP.Pred.body) st.loops)
        query
    else preds
  in
  MuCLP.Problem.make (preds @ List.rev st.loops) query

(* The translation state and the functions of the module, ready for one
   problem: every reachable function numbered and its CFG built, the
   globals' components, argc when main reads it.  A problem marks the
   functions (the cut-point search) and extends the state (fresh names, the
   loop form's predicates), so each problem is made from a preparation of
   its own. *)
let prepare ~concurrent ~mode ~property ~(config : Config.t) llmodule =
  if concurrent && config.Config.progress_rule then
    stop_unknown
      "progress_rule in a program that creates threads (the rule is read for \
       one thread)";
  let main = Scope.main_function llmodule in
  let starts =
    if concurrent then
      Scope.thread_starts ~floats:(Config.floats config) llmodule
    else []
  in
  let st =
    {
      mode;
      property;
      config;
      index = Hashtbl.create 64;
      values = Hashtbl.create 64;
      fresh = 0;
      named = 0;
      splits = 0;
      globals = [];
      layout = Llvm_target.DataLayout.of_string (Llvm.data_layout llmodule);
      objects = Hashtbl.create 16;
      comp_ids = Hashtbl.create 16;
      aggs = Hashtbl.create 8;
      loops = [];
      error_events = [];
      ub_site = "";
      loop_kind = Predicate.Nu;
      aux = None;
      conc = None;
      inexact = None;
      pending_rounding = None;
      floats = Config.floats config;
      consts = Hashtbl.create 8;
    }
  in
  let global_objects =
    accessed_globals st (Scope.reachable ~floats:st.floats llmodule)
  in
  (* a constant global with a fully known initialiser (no padding read as
     arbitrary) of at most [constant_terms_max] nonzero elements is a term,
     not part of the state: a table the program only reads then adds no
     variable to every predicate.  A larger one stays state, since its term
     is copied into every body that reads it at a variable index (see the
     field) *)
  let small g =
    match st.config.Config.constant_terms_max with
    | None -> true
    | Some max -> (
        match
          Option.map
            (Memory.nonzero_leaves ~floats:st.floats)
            (Llvm.global_initializer g)
        with
        | Some (Ok leaves) -> List.length leaves <= max
        | _ -> false)
  in
  let global_objects =
    List.filter
      (fun o ->
        let g = o.ovalue in
        if
          Llvm.is_declaration g
          || (not (Llvm.is_global_constant g))
          || not (small g)
        then true
        else
          let partial = ref false in
          let undef _ =
            partial := true;
            T_bool.mk_true ()
          in
          let init = global_initial st ~undef o in
          if !partial then true
          else (
            List.iter (fun (name, t) -> Hashtbl.replace st.consts name t) init;
            false))
      global_objects
  in
  st.globals <-
    List.concat_map
      (fun o -> List.map (fun cv -> (cv.cname, cv.csort)) o.comps)
      global_objects;
  let fns = Hashtbl.create 16 in
  let used_names = Hashtbl.create 16 in
  let order =
    List.map
      (fun llfn ->
        let base = sanitize (Llvm.value_name llfn) in
        let fname =
          if Hashtbl.mem used_names base then
            Printf.sprintf "%s_%d" base (Hashtbl.length used_names)
          else base
        in
        Hashtbl.add used_names fname ();
        let name = Llvm.value_name llfn in
        let ret = Llvm.return_type (Ir.global_value_type llfn) in
        let is_start = List.memq llfn starts in
        let value_sorts =
          match Llvm.classify_type ret with
          | Void -> []
          | Integer -> [ sort_of_width st (Llvm.integer_bitwidth ret) ]
          | (Float | Double | X86fp80) when Ir.is_held_float ~floats:st.floats ret
            ->
              [ sort_of_type st ret ]
          | Struct -> leaf_sorts st ret
          | Pointer when is_start -> [] (* a thread's result is not read *)
          | _ ->
              stop_unknown
                "%s: it returns a value that is neither an integer nor a struct"
                name
        in
        let struct_params =
          List.filter
            (fun p -> Ir.struct_param_of_arg p <> None)
            (Array.to_list (Ir.params llfn))
        in
        Array.iter
          (fun p ->
            if
              (not (Ir.is_scalar ~floats:st.floats (Llvm.type_of p)))
              && llfn != main
              && Ir.struct_param_of_arg p = None
              && not (is_start && Ir.is_pointer (Llvm.type_of p))
            then
              stop_unknown
                "%s: a parameter that is neither an integer nor a struct \
                 passed by pointer"
                name;
            if is_tracked st p then ignore (number st p))
          (Ir.params llfn);
        let sret =
          List.find_opt
            (fun p ->
              match Ir.struct_param_of_arg p with
              | Some (Sret _) -> true
              | _ -> false)
            struct_params
        in
        let entry_at =
          match Llvm.instr_begin (Llvm.entry_block llfn) with
          | Llvm.Before i -> i
          | Llvm.At_end _ -> stop_unknown "%s: an empty function" name
        in
        let slot_sorts =
          match sret with
          | Some p ->
              List.map (fun cv -> cv.csort) (object_of st entry_at p).comps
          | None -> []
        in
        let cfg = build_cfg st llfn in
        let params =
          (Array.to_list (Ir.params llfn)
          |> List.filter (is_tracked st)
          |> List.map (number st))
          @ List.concat_map
              (fun p -> comp_ids (object_of st entry_at p))
              struct_params
          |> IntSet.of_list
        in
        if
          Array.length cfg.blocks > 0 && not (IntSet.subset cfg.live.(0) params)
        then stop_unknown "%s: a value is used before it is defined" name;
        let f =
          {
            llfn;
            fname;
            cfg;
            rets = slot_sorts @ value_sorts;
            sret;
            cut = Hashtbl.create 8;
            visited = Hashtbl.create 32;
            gat = Hashtbl.create 8;
            gacc = None;
            region =
              (if st.config.Config.progress_rule then
                 let ctx = Llvm.module_context llmodule in
                 let marked =
                   List.filter
                     (fun j ->
                       match Llvm.block_terminator cfg.blocks.(j) with
                       | Some t -> Allowlist.marks_progress ctx t
                       | None -> false)
                     (List.init (Array.length cfg.blocks) Fun.id)
                 in
                 begin match Progress.regions cfg.succs marked with
                 | Progress.Regions r -> r
                 | Progress.Irreducible j ->
                     stop_unknown
                       "%s: a loop marked llvm.loop.mustprogress whose back \
                        edge at block %d goes to no block dominating it \
                        (irreducible)"
                       name j
                 end
               else Array.make (Array.length cfg.blocks) None);
          }
        in
        Hashtbl.add fns llfn f;
        f)
      (Scope.reachable ~floats:st.floats llmodule)
  in
  let main_fn = Hashtbl.find fns main in
  (* argc, when main reads it; argv is refused by Scope *)
  let argc =
    match Ir.params main with
    | [||] -> None
    | ps ->
        if
          is_tracked st ps.(0)
          && IntSet.mem (number st ps.(0)) main_fn.cfg.live.(0)
        then Some ps.(0)
        else None
  in
  let argc_ids =
    match argc with
    | Some p -> IntSet.singleton (number st p)
    | None -> IntSet.empty
  in
  if not (IntSet.subset main_fn.cfg.live.(0) argc_ids) then
    stop_unknown "main: a value is used before it is defined";
  (st, fns, order, main_fn, starts, global_objects, argc)

(* The map a witness of a program that creates threads needs (the product's
   tuples, see LLVMWitness.Cmap): for each thread of [thread_tree], in its
   order, its start function, the debug location of the pthread_create call
   that creates it, and every step position of its start function with the
   debug location of its instruction and of the instructions that can run
   just before it, whether it calls reach_error, the globals of [globals]
   it may write and the threads joined on every path to it; and the C
   variable each scalar integer global of one component stands for
   ([globals]); and the names of [problem]'s predicates.  An instruction
   is located when its debug location has a
   line; the debug intrinsics are not instructions of the program and are
   passed over.  The writes cover every write into such a global: a step is
   every access whose address has a global as its root, and an address
   computed otherwise is refused before this point.  Only the product names
   its predicates by their tuples, so only it has a map. *)
let concurrent_witness_map st fns main_fn global_objects
    (problem : MuCLP.Problem.t) =
  let located x =
    if is_dbg_call x then None
    else
      match Ir.debug_line x with
      | 0 -> None
      | line -> Some (line, Ir.debug_column x)
  in
  let threads = thread_tree st fns main_fn in
  let created_at = Array.make (Array.length threads) None
  and creator = Array.make (Array.length threads) None in
  Array.iteri
    (fun k th ->
      List.iter
        (fun (site, j) ->
          created_at.(j) <- located site;
          creator.(j) <- Some k)
        th.tchildren)
    threads;
  let globals = witness_globals global_objects in
  (* an LLVM global's name -> its component's name in the problem, for the
     globals of [globals] *)
  let component =
    List.fold_left
      (fun m o ->
        match o.comps with
        | [ cv ] when List.mem_assoc cv.cname globals ->
            SMap.add (Llvm.value_name o.ovalue) cv.cname m
        | _ -> m)
      SMap.empty global_objects
  in
  let writes x =
    let into ops =
      List.sort_uniq compare
        (List.filter_map
           (fun o ->
             Option.bind (global_root o) (fun g -> SMap.find_opt g component))
           ops)
    in
    match Llvm.instr_opcode x with
    | Store -> into [ Llvm.operand x 1 ]
    | AtomicRMW | AtomicCmpXchg -> into [ Llvm.operand x 0 ]
    | Call -> into (List.init (Llvm.num_operands x - 1) (Llvm.operand x))
    | _ -> []
  in
  let sites (th : thread) =
    let f = th.tfn in
    let cfg = f.cfg and xs = instrs_of f in
    let joined = joined_threads st th in
    let nb = Array.length cfg.blocks in
    let preds = Array.make nb [] in
    Array.iteri
      (fun b ss -> List.iter (fun s -> preds.(s) <- b :: preds.(s)) ss)
      cfg.succs;
    (* Where an instruction [p] that runs before the step [x] stands, seen
       from [x]'s function: every function is inlined into the thread's start
       function, so [p] may lie in a callee [x]'s statement calls (the
       inliner gives [p] the callee's location, with the call's location as
       its inlinedAt).  Seen from [x], such a [p] stands at that call, inside
       [x]'s statement: a step that comes back from an inlined call is in the
       middle of its statement, not at its start.  Read with the callee's
       location instead, it was taken for the statement's first evaluation,
       and a location invariant was written before the statement over the
       globals after the call had run.  [p] in [x]'s own function, or in a
       function [x] is inlined into (x is a callee's first step), stands at
       its own location. *)
    let seen_from x p =
      let cx = Ir.debug_chain x and cp = Ir.debug_chain p in
      let d = List.length cx and e = List.length cp in
      let rec drop n l = if n <= 0 then l else match l with [] -> [] | _ :: r -> drop (n - 1) r in
      if d > 0 && e > d && drop (e - d + 1) cp = drop 1 cx then
        Some (List.nth cp (e - d))
      else located p
    in
    let last_located x l =
      List.fold_left
        (fun acc p -> match seen_from x p with Some loc -> Some loc | None -> acc)
        None l
    in
    List.concat
      (List.init nb (fun b ->
           List.concat
             (List.mapi
                (fun i x ->
                  let step = is_step st x in
                  (* a located instruction that is no step is listed with
                     no position (Cmap.site's [step]) *)
                  if (not step) && located x = None then []
                  else
                    let before =
                      match
                        last_located x (List.filteri (fun j _ -> j < i) xs.(b))
                      with
                      | Some loc -> [ loc ]
                      | None ->
                          List.sort_uniq compare
                            (List.filter_map
                               (fun p -> last_located x xs.(p))
                               preds.(b))
                    in
                    [
                      {
                        LLVMWitness.Cmap.site = point_name (At (b, i));
                        step;
                        sloc = located x;
                        before;
                        error =
                          step
                          && (match modelled st x with
                             | Some (Reach_error _) -> true
                             | _ -> false);
                        writes = (if step then writes x else []);
                        joined = (if step then IntSet.elements (joined b i) else []);
                        head =
                          (if step && i = 0 then Some (point_name (Head b))
                           else None);
                      };
                    ])
                xs.(b))))
  in
  {
    LLVMWitness.Cmap.mode =
      (match st.mode with
      | Int -> LLVMWitness.Cmap.Int
      | Bv -> LLVMWitness.Cmap.Bv);
    points = [];
    globals;
    preds =
      List.map
        (fun (p : MuCLP.Pred.t) -> Ident.name_of_pvar p.name)
        problem.preds;
    threads =
      Array.to_list
        (Array.mapi
           (fun k th ->
             {
               LLVMWitness.Cmap.index = k;
               tfunc = th.tfn.fname;
               sites = sites th;
               creator = creator.(k);
               created_at = created_at.(k);
             })
           threads);
  }

(* [concurrent_problem ~config ?reprepare prepared ~obligation]: the problem
   under the configured control, the prepared state it was built from, and
   whether it is the product (only the product has a witness map).  [Auto]
   for [Safe] builds the product up to the budget and, past it, builds the
   partial problem from a fresh state ([reprepare ()]: the abandoned product
   has written into the first one, e.g. the loop form's predicates); without
   [reprepare], or for another obligation, [Auto] is the product. *)
let concurrent_problem ~(config : Config.t) ?reprepare prepared ~obligation =
  let product ?tuple_budget (st, fns, _, main_fn, starts, global_objects, argc)
      =
    product_problem ?tuple_budget st fns main_fn starts global_objects ~argc
      ~obligation
  in
  let partial ~explicit ~explicit_owner ~reachable_only ~explicit_status
      (st, fns, _, main_fn, starts, global_objects, argc) =
    partial_problem st fns main_fn starts global_objects ~argc ~obligation
      ~explicit ~explicit_owner ~reachable_only ~explicit_status
  in
  match config.concurrent_control with
  | Product -> (product prepared, prepared, true)
  | Symbolic ->
      let st, fns, _, main_fn, starts, global_objects, argc = prepared in
      ( symbolic_problem st fns main_fn starts global_objects ~argc ~obligation,
        prepared,
        false )
  | Partial
      { explicit_threads; explicit_owner; reachable_only; explicit_status } ->
      ( partial ~explicit:explicit_threads ~explicit_owner ~reachable_only
          ~explicit_status prepared,
        prepared,
        false )
  | Auto { product_tuple_budget } -> (
      match (obligation, reprepare) with
      | Safe, Some reprepare -> (
          try
            (product ~tuple_budget:product_tuple_budget prepared, prepared, true)
          with Product_over_budget ->
            if Sys.getenv_opt "LLVMFRONT_STATS" <> None then
              Printf.eprintf
                "auto: the product exceeds %d tuples, the partial control \
                 instead\n\
                 %!"
                product_tuple_budget;
            let prepared = reprepare () in
            ( partial ~explicit:[ 0 ] ~explicit_owner:true ~reachable_only:true
                ~explicit_status:true prepared,
              prepared,
              false ))
      | _ -> (product prepared, prepared, true))

let translate ~concurrent ~mode ~property ~(config : Config.t) llmodule =
  if concurrent && property = Termination then
    stop_unknown
      "termination of a program that creates threads (asked per thread by -p \
       llvmconc)";
  let ((st, fns, order, main_fn, _, global_objects, argc) as prepared) =
    prepare ~concurrent ~mode ~property ~config llmodule
  in
  if concurrent then
    let problem, (st, fns, _, main_fn, _, global_objects, _), is_product =
      concurrent_problem ~config
        ~reprepare:(fun () ->
          prepare ~concurrent ~mode ~property ~config llmodule)
        prepared ~obligation:Safe
    in
    let map =
      if is_product && config.witness then
        Some
          (let m = concurrent_witness_map st fns main_fn global_objects problem in
           dump_witness_map m;
           m)
      else None
    in
    (problem, map, st.inexact)
  else begin
    search st fns P [ main_fn ];
    let called =
      List.filter
        (fun f ->
          List.exists
            (fun caller ->
              Scope.fold_calls
                (fun acc call ->
                  acc
                  || Hashtbl.mem caller.visited
                       ( P,
                         Hashtbl.find caller.cfg.block_index
                           (Llvm.instr_parent call) )
                     &&
                     match Scope.classify_callee ~floats:st.floats call with
                     | Defined c -> c == f.llfn
                     | _ -> false)
                false caller.llfn)
            order)
        order
    in
    search st fns R called;
    (match st.config.Config.cut_points with
    | Config.Back_edges -> ()
    | Config.Feedback_set ->
        feedback_cuts st fns P order;
        feedback_cuts st fns R called);
    if st.config.Config.global_liveness then global_sets st fns order;
    let kind rk f i =
      if Hashtbl.mem f.cut (rk, i) then
        match (rk, property) with
        | P, Termination -> Predicate.Mu
        | P, Unreach_call | R, _ -> Predicate.Nu
      else Predicate.MuOrNu
    in
    let var_env st f i globals extra_globs =
      {
        vals =
          List.fold_left
            (fun m x ->
              IntMap.add x
                (let v, sort = id_var st x in
                 Term.mk_var v sort)
                m)
            IntMap.empty
            (IntSet.elements f.cfg.live.(i));
        globs =
          List.fold_left
            (fun m (name, sort) ->
              SMap.add name (Term.mk_var (Ident.Tvar (extra_globs name)) sort) m)
            SMap.empty globals;
        ctl = no_ctl;
      }
    in
    (* the progress rule's predicates, where they change the question
       (Config.progress_rule): beside reach-error safety under [Literal_c],
       every cut point inside a marked loop also asks [ND] (no silent
       divergence from here); under termination with [Stop_path], [DV]
       (silent divergence from here) is a way to end.  Every silent
       divergence stays in its loop for ever, so it passes a cut point of the
       loop again and again: asking at the cut points asks at every state of
       the loop the run reaches.  The other two combinations need neither:
       an infinite run already violates termination under [Literal_c], and a
       silently diverging run reaches no error. *)
    let aux_kind =
      if not st.config.Config.progress_rule then None
      else
        match (property, st.config.Config.ub_reading) with
        | Unreach_call, Literal_c -> Some Non_divergent
        | Termination, Stop_path -> Some Divergent
        | Unreach_call, Stop_path | Termination, Literal_c -> None
    in
    let anchor rk f i env body =
      match (aux_kind, rk, f.region.(i)) with
      | Some kind, P, Some head when Hashtbl.mem f.cut (P, i) -> (
          let a = aux_app st f { kind; head } i env in
          match kind with
          | Non_divergent -> Formula.mk_and a body
          | Divergent -> Formula.mk_or a body)
      | _ -> body
    in
    let sorts = (* global-ok: local to one call *) Hashtbl.create 64
    and raw = Hashtbl.create 64 in
    let build rk f i =
      let args = pred_args st f rk i in
      let env = var_env st f i (globals_at st f rk i) Fun.id in
      let role =
        match rk with
        | P -> Prop
        | R ->
            Ret
              {
                re =
                  List.mapi
                    (fun i s -> Term.mk_var (Ident.Tvar (re_var i)) s)
                    f.rets;
                ge = (var_env st f i (summary_globals st f) ge_var).globs;
              }
      in
      st.loop_kind <-
        (match (rk, property) with
        | P, Termination -> Predicate.Mu
        | _ -> Predicate.Nu);
      Hashtbl.replace raw (pred_name st f rk i)
        ( kind rk f i,
          args,
          (st.splits <- 0;
           anchor rk f i env
             (drop_implied_guards_in st (block_body st fns f role env i))) )
    in
    (* one predicate per kept point of a marked loop, of one fixpoint kind
       throughout (a system of least, or of greatest, equations alone, whose
       solution does not depend on their order), over the point's [S]/[W]
       arguments *)
    let build_aux kind (f, i) =
      match f.region.(i) with
      | None -> None
      | Some head ->
          let a = { kind; head } in
          let fix =
            match kind with
            | Non_divergent -> Predicate.Mu
            | Divergent -> Predicate.Nu
          in
          st.loop_kind <- fix;
          st.aux <- Some a;
          st.splits <- 0;
          let env = var_env st f i (globals_at st f P i) Fun.id in
          let body =
            Fun.protect
              ~finally:(fun () -> st.aux <- None)
              (fun () ->
                drop_implied_guards_in st (block_body st fns f Prop env i))
          in
          (* the divergence of [DV] is "some successor diverges"; a
             quantifier here is a choice inside the loop that is not an
             event (an undefined value, a havoc float), which the body reads
             for every value, so it would ask too little *)
          (match kind with
          | Divergent when not (Formula.is_quantifier_free body) ->
              stop_unknown
                "%s: a loop the progress rule reads chooses a value that is \
                 not an input (silent divergence would be read universally)"
                f.fname
          | _ -> ());
          Some (MuCLP.Pred.make fix (aux_name f a i) (pred_args st f P i) body)
    in
    (* With [merge_occurrences], the occurrences of a [MuOrNu] predicate [q] in
     a body are merged when that saves at least [merge_saving] nodes once
     the solver inlines the [MuOrNu] predicates, as MuVal's optimizer does:
     each further occurrence of [q] would be a copy of [q]'s inlined body.
     [inlined q] is that body's size, [q]'s own body (merged first) with
     every [MuOrNu] predicate in it counted at its own inlined size; the
     [MuOrNu] predicates form no cycle, so the recursion ends.  A cut point
     is not inlined and counts one node, as does a predicate of the loop form
     or one [sorts] does not know.  Sizes saturate at [max_int / 4]. *)
    let merged = (* global-ok: local to one call *) Hashtbl.create 64
    and sizes = Hashtbl.create 64 in
    let merging = (* global-ok: local to one call *) ref st.config.Config.merge_occurrences in
    let merge_saving = (* global-ok: local to one call *) ref st.config.Config.merge_saving in
    let cap = max_int / 4 in
    let add a b = min cap (a + b)
    and mul a b = if a = 0 || b <= cap / a then min cap (a * b) else cap in
    let is_inlined q =
      match Hashtbl.find_opt raw q with
      | Some (k, _, _) -> Stdlib.( = ) k Predicate.MuOrNu
      | None -> false
    in
    let rec body_of q =
      match Hashtbl.find_opt merged q with
      | Some phi -> phi
      | None ->
          let _, _, phi = Hashtbl.find raw q in
          let phi =
            if !merging then
              merge_occurrences st sorts phi ~select:(fun q n ->
                  is_inlined q
                  && mul (n - 1) (inlined q) >= !merge_saving
                  && inlined q > st.config.Config.merge_min_size)
            else phi
          in
          Hashtbl.replace merged q phi;
          phi
    and inlined q =
      match Hashtbl.find_opt sizes q with
      | Some n -> n
      | None ->
          let n =
            if not (is_inlined q) then 1
            else
              let phi = body_of q in
              Hashtbl.fold
                (fun q' k n ->
                  if is_inlined q' then add n (mul k (inlined q' - 1)) else n)
                (pvar_counts phi) (Formula.ast_size phi)
          in
          Hashtbl.replace sizes q n;
          n
    in
    let make rk f i =
      let name = pred_name st f rk i in
      let kind, args, _ = Hashtbl.find raw name in
      MuCLP.Pred.make kind name args (body_of name)
    in
    (* The cut points come first and the [MuOrNu] predicates after them.  A lower
     index is an outer equation, and MuVal reads [MuOrNu] as a greatest
     fixpoint, also in the dual problem it solves for a refutation (the dual
     keeps [MuOrNu]).  The [MuOrNu] predicates form no cycle among themselves
     (every cycle passes a cut point), so as the innermost equations each has
     one solution given the cut points, and reading it as greatest or least
     changes nothing.  Placed before a cut point of its cycle, a join inside
     a loop read as greatest would make a loop that never ends terminate. *)
    let points =
      List.concat_map
        (fun f ->
          List.concat_map
            (fun rk ->
              List.init (Array.length f.cfg.blocks) (fun i -> (rk, f, i)))
            [ P; R ])
        order
      |> List.filter (fun (rk, f, i) -> kept st f rk i)
    in
    List.iter
      (fun (rk, f, i) ->
        Hashtbl.replace sorts (pred_name st f rk i)
          (List.map snd (pred_args st f rk i)))
      points;
    let is_cut (rk, f, i) = Hashtbl.mem f.cut (rk, i) in
    let preds =
      List.iter (fun (rk, f, i) -> build rk f i) (List.filter is_cut points);
      List.iter
        (fun (rk, f, i) -> build rk f i)
        (List.filter (fun p -> not (is_cut p)) points);
      (* [merge_above_ratio]: the size once the solver inlines, against the size
         as built, both before any merging *)
      (match st.config.Config.merge_above_ratio with
      | Some c when not !merging ->
          let built = Hashtbl.fold (fun _ (_, _, phi) n -> add n (Formula.ast_size phi)) raw 0 in
          let after =
            Hashtbl.fold
              (fun q (_, _, phi) n ->
                if is_inlined q then n
                else
                  add n
                    (Hashtbl.fold
                       (fun q' k n -> if is_inlined q' then add n (mul k (inlined q' - 1)) else n)
                       (pvar_counts phi) (Formula.ast_size phi)))
              raw 0
          in
          if Float.of_int after > c *. Float.of_int built then (
            merging := true;
            merge_saving := 0;
            Hashtbl.reset merged;
            Hashtbl.reset sizes)
      | _ -> ());
      let cut =
        List.map (fun (rk, f, i) -> make rk f i) (List.filter is_cut points)
      in
      let fix =
        List.map
          (fun (rk, f, i) -> make rk f i)
          (List.filter (fun p -> not (is_cut p)) points)
      in
      let aux =
        match aux_kind with
        | None -> []
        | Some kind ->
            List.filter_map (build_aux kind)
              (List.filter_map
                 (fun (rk, f, i) -> if rk = P then Some (f, i) else None)
                 points)
      in
      (* the loop form's predicates are cut points of their own *)
      cut @ List.rev st.loops @ fix @ aux @ List.rev st.error_events
    in
    let query =
      (* padding in a global's initial value is arbitrary, as is
       argc, which C requires to be nonnegative *)
      let undefs = (* global-ok: local to one call *) ref [] in
      let undef sort =
        let x, sort = fresh_var st sort in
        undefs := (x, sort) :: !undefs;
        Term.mk_var x sort
      in
      let globs =
        List.fold_left
          (fun m (name, t) -> SMap.add name t m)
          SMap.empty
          (List.concat_map (global_initial st ~undef) global_objects)
      in
      let vals, argc_vars, argc_fact =
        match argc with
        | None -> (IntMap.empty, [], fmla_true)
        | Some p ->
            let n = width st p in
            let x, sort = fresh_var st (sort_of_width st n) in
            let t = Term.mk_var x sort in
            let nonneg =
              match mode with
              | Int ->
                  Formula.mk_and
                    (atom (T_int.mk_geq t (T_int.zero ())))
                    (atom (T_int.mk_lt t (int_num (pow2 (n - 1)))))
              | Bv -> Formula.mk_neg (bv_negative n t)
            in
            (IntMap.singleton (number st p) t, [ (x, sort) ], nonneg)
      in
      forall_vars (argc_vars @ !undefs)
        (Formula.mk_imply argc_fact
           (pred_app st main_fn Prop 0 { vals; globs; ctl = no_ctl }))
    in
    let map =
      if config.witness then (
        let m = witness_map st order global_objects in
        dump_witness_map m;
        Some m)
      else None
    in
    (MuCLP.Problem.make preds query, map, st.inexact)
  end

(* The termination and deadlock obligations of a program that creates
   threads, each a problem of its own: global deadlock, then per thread
   ("main", or "t<k>:<start function>") whether it runs forever ("fin")
   and whether it stops before its end ("nodead"); with
   [solve_term_directly] also its termination asked as one question
   ("term-direct").  [derived] names the answers made from others: a
   thread's termination is "fin" and "nodead" together.  [approximate]
   says why a negative answer may not be one of the program: it went
   through Ptr2Arr, whose accesses to [memoryK] may split one C access into
   several steps, so the answer may come from an interleaving C does not
   have; or a problem over-approximates it under the havoc float reading
   (see [inexact]).  [LLVMFRONT_OBLIGATION], when set, keeps
   only the obligation of that name (for running them one at a time). *)
let translate_obligations ~mode ~(config : Config.t) llmodule =
  let prepare () =
    prepare ~concurrent:true ~mode ~property:Unreach_call ~config llmodule
  in
  let ((st, fns, _, main_fn, _, global_objects, _) as prepared) = prepare () in
  let names =
    Array.mapi
      (fun k th ->
        if k = 0 then "main" else Printf.sprintf "t%d:%s" k th.tfn.fname)
      (thread_tree st fns main_fn)
  in
  let per_thread =
    List.concat
      (List.init (Array.length names) (fun i ->
           let name = names.(i) in
           [
             ("fin[" ^ name ^ "]", Finite i);
             ("nodead[" ^ name ^ "]", Not_stuck i);
           ]
           @
           if config.solve_term_directly then
             [ ("term-direct[" ^ name ^ "]", Ends i) ]
           else []))
  in
  let wanted =
    List.filter
      (fun (name, _) ->
        match Sys.getenv_opt "LLVMFRONT_OBLIGATION" with
        | Some only -> String.equal only name
        | None -> true)
      (("deadlock", No_deadlock) :: per_thread)
  in
  let built =
    List.mapi
      (fun j (name, obligation) ->
        let ((st, _, _, _, _, _, _) as prepared) =
          if j = 0 then prepared else prepare ()
        in
        let problem, _, _ = concurrent_problem ~config prepared ~obligation in
        ((name, problem), st.inexact))
      wanted
  in
  let problems = List.map fst built in
  let derived =
    List.filter_map
      (fun name ->
        let parts = [ "fin[" ^ name ^ "]"; "nodead[" ^ name ^ "]" ] in
        if List.for_all (fun p -> List.mem_assoc p problems) parts then
          Some ("term[" ^ name ^ "]", parts)
        else None)
      (Array.to_list names)
  in
  let approximate =
    if List.exists (fun o -> o.memoryk) global_objects then
      Some "Ptr2Arr may split one C access into several steps"
    else
      Option.map
        (fun reason -> "a refutation of an over-approximation (" ^ reason ^ ")")
        (List.find_map snd built)
  in
  (problems, derived, approximate)
