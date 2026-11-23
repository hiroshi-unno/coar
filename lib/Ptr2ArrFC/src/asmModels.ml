(* GCC inline assembly statements whose x86 instructions have a C reading,
   rewritten into that C on the parse tree (before typing), so that the rest
   of the transformation never meets them.

   The reading is the instruction's effect on the operands the statement
   names, executed by one processor: a fence, a prefetch, a cache flush, a
   pause and an empty template have none; [ud2] (the kernel's BUG) ends the
   execution (abort); [in] reads an arbitrary value from the device and
   [out] writes nothing the program can read back; moves, the arithmetic and
   logic instructions, the bit tests, exchanges, compare-and-exchange,
   byte swap and bit scans compute their documented results (Intel SDM vol.
   2) on the operands, and the carry and zero flags they set are carried in
   locals while the statement runs.  A [lock] prefix, and [xchg] with a
   memory operand, make the instruction atomic; in a program that creates
   threads, a statement with one is one atomic region
   ([__VERIFIER_atomic_begin] .. [__VERIFIER_atomic_end]); without threads
   atomicity changes nothing.  Section directives ([.pushsection] ..
   [.popsection], [.section] .. [.previous]) only fill tables the kernel
   reads (the lock sites, the bug table), so they are dropped; an
   instruction inside one (exception fixup code) is not read.

   Operands follow GCC's rules: the expressions of the inputs and the
   addresses of the outputs are evaluated before the instructions; a
   register output is a local written back after them; an output tied to an
   input by a digit constraint starts with the input's value; an output
   with [+] starts with its own; a register output with [=] that an
   instruction reads before writing holds an unspecified value in GCC, and
   the statement is not read; one that no instruction writes likewise.  A
   memory-only operand (["m"]) is the object itself, and a bit test on one
   addresses the bit string that starts there (a bit offset beyond the
   object reaches the following elements of its type, as the instruction
   does).

   What the text cannot tell, the operands' sizes, is checked once the
   program is typed ([resolve]): each statement becomes
   [if (__p2a_asm_model) { __p2a_asm_check(C); <reading> } else <the
   statement>], where C states the sizes the reading assumes (the
   instruction's width for each operand it accesses at that width, equal
   sizes for a move or an exchange); [resolve] keeps the reading when C
   holds and the statement otherwise, so a statement the reading does not
   fit is refused where it is reached, as before.

   The kernel's per-CPU accesses ([%%gs:%P1] with an address operand
   ["p"], or [%%gs:%1] with a memory operand) read and write the variable
   itself, as on one processor, when it is not a pointer; a read of the
   pointer [current_task] gives the address of one task object of
   arbitrary contents.  In the normal mode, [__get_user_N] and
   [__put_user_N] are read as a user access that either succeeds or
   returns -EFAULT (see [user_access]), and the alternative call of
   [copy_user_generic] as a copy that succeeds or copies nothing (see
   [copy_user]); an instruction of no effect among the boot-time
   alternatives ([.altinstr_replacement]) is dropped.  Three other calls are
   read: the paravirt interrupt-flag operations through [pv_irq_ops]
   ([save_fl], [restore_fl], [irq_disable], [irq_enable]) and
   [pv_cpu_ops.read_tsc] (no memory of the program changes, each register
   output holds any value), and
   [__sw_hweight32]/[__sw_hweight64] (the population count of the [D]
   register into the [a] one).  [.skip] padding with nops, where boot-time
   alternatives patch in an instruction of the same effect, is dropped.

   Not read (the statement stays): an instruction outside the table, a
   per-CPU pointer other than a read of [current_task], a named register in
   the template, an indirect operand other than a prefetch's, any other
   [call] ([get_user] and [put_user] in a safety mode, other paravirt
   operations), the string
   instructions ([rep; ins], [rep; outs]), other directives in the code
   ([.byte]: alternatives patched at boot), [asm goto].

   Contract: [rewrite file] returns the file with every statement it reads
   so rewritten (and the prototypes they call added); [resolve ()] then
   chooses, in the typed program, the reading or the statement for each,
   and returns the number of statements read. *)

module C = Cabs

let model_flag = "__p2a_asm_model"

(* [ud2] calls this function, defined at the top of the file, which calls
   abort: a function's local variable may be named abort *)
let bug_fun = "__p2a_asm_bug"
let check_fun = "__p2a_asm_check"

(* ---- the parse tree ---- *)

let mk loc node = { C.expr_loc = loc; expr_node = node }
let stmt node = { C.stmt_ghost = false; stmt_node = node }
let var loc name = mk loc (C.VARIABLE name)
let call loc f args = mk loc (C.CALL (var loc f, args, []))
let paren loc e = mk loc (C.PAREN e)
let int_const loc n = mk loc (C.CONSTANT (C.CONST_INT n))
let bin loc op a b = mk loc (C.BINARY (op, paren loc a, paren loc b))
let un loc op a = mk loc (C.UNARY (op, paren loc a))
let assign loc l r = mk loc (C.BINARY (C.ASSIGN, l, r))
let computation loc e = stmt (C.COMPUTATION (e, loc))
let block loc ss = stmt (C.BLOCK ({ C.blabels = []; battrs = []; bstmts = ss }, loc, loc))
let if_ loc c a b = stmt (C.IF (c, a, b, loc))
let nop loc = stmt (C.NOP (None, loc))
let typeof e = [ C.SpecType (C.TtypeofE e) ]
let ull_spec = [ C.SpecType C.Tunsigned; C.SpecType C.Tlong; C.SpecType C.Tlong ]
let int_spec = [ C.SpecType C.Tint ]
let cast loc spec e = mk loc (C.CAST ((spec, C.JUSTBASE), C.SINGLE_INIT e))
let ull loc e = cast loc ull_spec e
let sizeof loc e = mk loc (C.EXPR_SIZEOF (paren loc e))

let declare loc spec decl name init =
  stmt (C.DEFINITION (C.DECDEF (None, (spec, [ ((name, decl, [], loc), init) ]), loc)))

let prototype loc spec name =
  let void_param = ([ C.SpecType C.Tvoid ], ("", C.JUSTBASE, [], loc)) in
  C.DECDEF
    ( None,
      ( C.SpecStorage C.EXTERN :: spec,
        [ ((name, C.PROTO (C.JUSTBASE, [ void_param ], [], false), [], loc), C.NO_INIT) ] ),
      loc )

let fresh =
  let n = ref 0 in
  fun base ->
    incr n;
    Printf.sprintf "__p2a_asm_%s%d" base !n

(* Whether a statement read so far fills memory with any values
   ([__VERIFIER_nondet_memory], declared by [rewrite]). *)
let nondet_memory_used = ref false

(* ---- the template ---- *)

exception Unread of string

let unread fmt = Printf.ksprintf (fun s -> raise (Unread s)) fmt

type opref = { num : int; modifier : char option }

type arg =
  | Op of opref  (** [%0], [%b1], [%[name]] *)
  | Imm of string  (** [$12], [$0xffff] *)
  | Indirect of opref  (** [(%1)] *)
  | Gs of opref  (** [%%gs:%P1], [%%gs:%0]: the operand's per-CPU object *)
  | Target of opref  (** [*%c2]: a call through the address an operand gives *)
  | Sym of string  (** [__sw_hweight32]: a call's named target *)

type insn = { mnemonic : string; args : arg list; locked : bool; line : string }

let trim = String.trim

module Str_contains = struct
  let contains s sub =
    let n = String.length s and m = String.length sub in
    let rec at i = i + m <= n && (String.sub s i m = sub || at (i + 1)) in
    at 0
end

let starts_with p s = String.length s >= String.length p && String.sub s 0 (String.length p) = p

(* A leading label ([1:], [671:], [.Lfoo:]) *)
let rec strip_labels s =
  let s = trim s in
  match String.index_opt s ':' with
  | Some i
    when i > 0
         && String.for_all
              (fun c -> (c >= '0' && c <= '9') || (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c = '_' || c = '.')
              (String.sub s 0 i)
         && not (String.contains (String.sub s 0 i) '%') ->
      strip_labels (String.sub s (i + 1) (String.length s - i - 1))
  | _ -> s

(* Split on commas outside parentheses. *)
let split_args s =
  let parts = ref [] and buf = Buffer.create 16 and depth = ref 0 in
  String.iter
    (fun c ->
      match c with
      | '(' -> incr depth; Buffer.add_char buf c
      | ')' -> decr depth; Buffer.add_char buf c
      | ',' when !depth = 0 -> parts := Buffer.contents buf :: !parts; Buffer.clear buf
      | _ -> Buffer.add_char buf c)
    s;
  if trim (Buffer.contents buf) <> "" || !parts <> [] then parts := Buffer.contents buf :: !parts;
  List.rev_map trim !parts

let parse_opref ?(allow = []) names s =
  (* s starts after '%' *)
  let n = String.length s in
  if n = 0 then unread "empty operand";
  let modifier, rest =
    match s.[0] with
    | ('b' | 'w' | 'k' | 'q' | 'h' | 'P' | 'c') as m when n > 1 -> (Some m, String.sub s 1 (n - 1))
    | _ -> (None, s)
  in
  let num =
    if starts_with "[" rest && String.ends_with ~suffix:"]" rest then
      let name = String.sub rest 1 (String.length rest - 2) in
      match List.assoc_opt name names with Some k -> k | None -> unread "operand name %s" name
    else match int_of_string_opt rest with Some k -> k | None -> unread "operand %%%s" s
  in
  (match modifier with
   | Some (('h' | 'P' | 'c') as m) when not (List.mem m allow) -> unread "operand modifier in %%%s" s
   | _ -> ());
  { num; modifier }

let parse_arg names a =
  if starts_with "$" a then
    let v = String.sub a 1 (String.length a - 1) in
    match Int64.of_string_opt v with
    | Some _ -> Imm v
    | None -> unread "immediate %s" a
  else if starts_with "%%gs:%" a then Gs (parse_opref ~allow:[ 'P' ] names (String.sub a 6 (String.length a - 6)))
  else if starts_with "%%" a then unread "register %s" a
  else if starts_with "*%" a then Target (parse_opref ~allow:[ 'c'; 'P' ] names (String.sub a 2 (String.length a - 2)))
  else if starts_with "__get_user_%" a || starts_with "__put_user_%" a then
    (* [call __get_user_%P3]: the width is the immediate operand's, which
       [user_access] checks against the pointer's target *)
    Sym (String.sub a 0 11 ^ "P")
  else if a <> "" && String.for_all (fun c -> c = '_' || (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9')) a
          && not (a.[0] >= '0' && a.[0] <= '9') then Sym a
  else if starts_with "%" a then Op (parse_opref names (String.sub a 1 (String.length a - 1)))
  else if starts_with "(%" a && String.ends_with ~suffix:")" a && not (starts_with "(%%" a) then
    Indirect (parse_opref names (String.sub a 2 (String.length a - 3)))
  else unread "operand %s" a

(* The instructions of the code section, with the section directives
   dropped. *)
let parse_template names (template : string) : insn list =
  let pieces =
    String.split_on_char '\n' template
    |> List.concat_map (String.split_on_char ';')
    |> List.map strip_labels
    |> List.filter (fun s -> s <> "")
  in
  let depth = ref 0 and lock = ref false and rep = ref false and out = ref [] in
  (* the sections entered, innermost first *)
  let sections = ref [] in
  List.iter
    (fun p ->
      if p.[0] = '.' then begin
        let word = match String.index_from_opt (p ^ " ") 0 ' ' with Some i -> String.sub p 0 i | None -> p in
        let word = match String.index_opt word '\t' with Some i -> String.sub word 0 i | None -> word in
        match word with
        | ".pushsection" | ".section" ->
            incr depth;
            let rest = trim (String.sub p (String.length word) (String.length p - String.length word)) in
            let name = match String.index_opt rest ',' with Some i -> trim (String.sub rest 0 i) | None -> rest in
            sections := name :: !sections
        | ".popsection" | ".previous" ->
            if !depth = 0 then unread "unbalanced %s" word
            else begin
              decr depth;
              sections := (match !sections with _ :: r -> r | [] -> [])
            end
        | ".skip" when !depth = 0 && String.ends_with ~suffix:",0x90" (String.concat "" (String.split_on_char ' ' p)) ->
            (* padding with nops, where boot-time alternatives patch in an
               instruction of the same effect *)
            ()
        | _ -> if !depth = 0 then unread "directive %s in the code" word
      end
      else if !depth > 0 then begin
        (* a boot-time alternative of the code (Linux's ALTERNATIVE): it
           replaces the code with an instruction of the same effect, so one
           with no effect on the program (prefetchw for prefetcht0) is
           dropped; any other is not read *)
        let mnemonic = match String.index_opt (String.map (fun c -> if c = '\t' then ' ' else c) p) ' ' with Some i -> String.sub p 0 i | None -> p in
        match (!sections, mnemonic) with
        | ".altinstr_replacement" :: _,
          ("nop" | "pause" | "lfence" | "mfence" | "sfence" | "prefetch" | "prefetchw" | "prefetcht0" | "prefetcht1"
          | "prefetcht2" | "prefetchnta") ->
            ()
        | _ -> unread "instruction in another section: %s" p
      end
      else begin
        let p = String.map (fun c -> if c = '\t' then ' ' else c) p in
        let mnemonic, rest =
          match String.index_opt p ' ' with
          | Some i -> (String.sub p 0 i, trim (String.sub p i (String.length p - i)))
          | None -> (p, "")
        in
        let rec prefixes mnemonic rest =
          match mnemonic with
          | ("lock" | "rep") when rest <> "" ->
              if mnemonic = "lock" then lock := true else rep := true;
              (match String.index_opt rest ' ' with
               | Some i -> prefixes (String.sub rest 0 i) (trim (String.sub rest i (String.length rest - i)))
               | None -> prefixes rest "")
          | _ -> (mnemonic, rest)
        in
        let mnemonic, rest = prefixes mnemonic rest in
        match mnemonic with
        | "lock" when rest = "" -> lock := true
        | "rep" when rest = "" -> rep := true
        | _ ->
            let args = if rest = "" then [] else List.map (parse_arg names) (split_args rest) in
            let mnemonic =
              if !rep then
                match mnemonic with
                | "nop" -> "pause"
                | "bsf" | "bsfl" | "bsfq" | "bsfw" -> "tzcnt" ^ String.sub mnemonic 3 (String.length mnemonic - 3)
                | "insb" | "insw" | "insl" | "outsb" | "outsw" | "outsl" -> "rep_" ^ mnemonic
                | _ -> unread "rep %s" mnemonic
              else mnemonic
            in
            out := { mnemonic; args; locked = !lock; line = p } :: !out;
            lock := false;
            rep := false
      end)
    pieces;
  if !depth <> 0 then unread "unbalanced section";
  if !lock || !rep then unread "prefix without an instruction";
  List.rev !out

(* ---- operands ---- *)

type kind =
  | Memory  (** memory only: the object itself *)
  | Value  (** a register (or anything GCC may put in one): a local *)

type operand = {
  index : int;
  expr : C.expression;
  output : bool;
  plus : bool;
  kind : kind;
  regs : char list;  (** the specific registers the constraint names *)
  tied : int option;  (** an input tied to output [k] *)
  constraint_ : string;
}

let parse_constraint s =
  let letters = String.to_seq s |> List.of_seq |> List.filter (fun c -> not (List.mem c [ '='; '+'; '&'; '%'; '!'; '*' ])) in
  let tied =
    let digits = List.filter (fun c -> c >= '0' && c <= '9') letters in
    match digits with [] -> None | ds -> Some (int_of_string (String.of_seq (List.to_seq ds)))
  in
  let regs = List.filter (fun c -> List.mem c [ 'a'; 'b'; 'c'; 'd'; 'S'; 'D' ]) letters in
  if List.exists (fun c -> List.mem c [ 'x'; 'y'; 'f'; 't'; 'u'; 'A' ]) letters then unread "constraint %s" s;
  let kind =
    if letters <> [] && List.for_all (fun c -> List.mem c [ 'm'; 'o'; 'V' ]) letters then Memory else Value
  in
  (kind, regs, tied)

(* ---- the reading ---- *)

type flag = CF | ZF

type state = {
  loc : C.cabsloc;
  ops : operand array;
  (* the expression that reads operand k, and the statement that writes e
     into it *)
  get : int -> C.expression;
  set : int -> C.expression -> C.statement;
  defined : bool array;  (** a register output holds a value *)
  written : bool array;
  mutable flags : (flag * string) list;  (** the flags set so far, by local *)
  mutable checks : C.expression list;
  mutable decls : C.statement list;  (** locals the instructions declare *)
  mutable locked : bool;
  mutable aborts : bool;
  mutable nondets : string list;
}

let operand st (a : arg) =
  match a with
  | Op r ->
      if r.num < 0 || r.num >= Array.length st.ops then unread "operand %d" r.num;
      r
  | _ -> unread "not an operand"

let read st k =
  if st.ops.(k).output && st.ops.(k).kind = Value && not st.defined.(k) then
    unread "operand %d read before it holds a value" k;
  st.get k

let write st k e =
  (* a register input written is GCC's undefined behaviour; a memory-only
     input is the object itself, which the kernel's MMIO stores ([writel]:
     an input "m" with the clobber "memory") write *)
  if (not st.ops.(k).output) && st.ops.(k).kind = Value then unread "input %d written" k;
  st.defined.(k) <- true;
  st.written.(k) <- true;
  st.set k e

(* The width in bytes an instruction states: its suffix or an operand
   modifier; [None]: the width of its destination operand. *)
let suffix_width = function 'b' -> Some 1 | 'w' -> Some 2 | 'l' -> Some 4 | 'q' -> Some 8 | _ -> None

let modifier_width = function Some 'b' -> Some 1 | Some 'w' -> Some 2 | Some 'k' -> Some 4 | Some 'q' -> Some 8 | _ -> None

let bases =
  [ "mov"; "add"; "sub"; "and"; "or"; "xor"; "adc"; "sbb"; "cmp"; "test"; "inc"; "dec"; "neg"; "not"; "xchg"; "xadd";
    "cmpxchg"; "bt"; "bts"; "btr"; "btc"; "bswap"; "bsf"; "bsr"; "tzcnt"; "in"; "out"; "rol"; "ror"; "cmovz"; "cmove";
    "cmovnz"; "cmovne" ]

let split_mnemonic m =
  if List.mem m bases then (m, None)
  else
    let n = String.length m in
    let base = String.sub m 0 (n - 1) in
    match suffix_width m.[n - 1] with
    | Some w when n > 1 && List.mem base bases -> (base, Some w)
    | _ -> (m, None)

(* the size of operand k, from the statement's own expression (sizeof does
   not evaluate it, and it names nothing the reading declares) *)
let sz st k =
  let k = match st.ops.(k).tied with Some j -> j | None -> k in
  sizeof st.loc st.ops.(k).expr

(* operand k is accessed at w bytes *)
let require st k w =
  st.checks <- bin st.loc C.EQ (sz st k) (int_const st.loc (string_of_int w)) :: st.checks

let require_same st k1 k2 = st.checks <- bin st.loc C.EQ (sz st k1) (sz st k2) :: st.checks

(* all ones in the low [sizeof operand k] bytes *)
let mask st k =
  let loc = st.loc in
  mk loc
    (C.QUESTION
       ( bin loc C.GE (sz st k) (int_const loc "8"),
         un loc C.BNOT (int_const loc "0ULL"),
         bin loc C.SUB (bin loc C.SHL (int_const loc "1ULL") (bin loc C.MUL (int_const loc "8") (sz st k))) (int_const loc "1ULL") ))

let imm loc v =
  if starts_with "-" v then un loc C.MINUS (int_const loc (String.sub v 1 (String.length v - 1))) else int_const loc v

(* the value of an argument as unsigned long long, at the width of operand
   [like] *)
let value st ~like (a : arg) =
  let loc = st.loc in
  match a with
  | Imm v -> bin loc C.BAND (ull loc (imm loc v)) (mask st like)
  | Op r -> bin loc C.BAND (ull loc (read st r.num)) (mask st like)
  | Indirect _ | Gs _ | Target _ | Sym _ -> unread "operand of this kind"

let set_flag st f e =
  let loc = st.loc in
  let name =
    match List.assoc_opt f st.flags with
    | Some n -> n
    | None ->
        let n = fresh (match f with CF -> "cf" | ZF -> "zf") in
        st.decls <- st.decls @ [ declare loc int_spec C.JUSTBASE n C.NO_INIT ];
        st.flags <- (f, n) :: st.flags;
        n
  in
  computation loc (assign loc (var loc name) (paren loc e))

let get_flag st f =
  match List.assoc_opt f st.flags with Some n -> var st.loc n | None -> unread "flag read before it is set"

(* a local holding e (unsigned long long) *)
let let_ull st base e =
  let loc = st.loc in
  let n = fresh base in
  (declare loc ull_spec C.JUSTBASE n (C.SINGLE_INIT e), var loc n)

let check_width st (i : insn) ~(dst : int) others =
  let _, sw = split_mnemonic i.mnemonic in
  let mw =
    List.find_map (function Op r -> modifier_width r.modifier | _ -> None) i.args
  in
  (match (sw, mw) with
   | Some a, Some b when a <> b -> unread "width of %s" i.line
   | _ -> ());
  (match (match sw with Some w -> Some w | None -> mw) with
   | Some w -> List.iter (fun k -> require st k w) (dst :: others)
   | None -> List.iter (fun k -> require_same st dst k) others);
  ()

(* A register destination the instruction only writes may be narrower than
   the instruction's width: the object receives the register's low bytes
   (Linux's fls64 writes an int through [%q0]). *)
let require_at_most st k w =
  st.checks <- bin st.loc C.LE (sz st k) (int_const st.loc (string_of_int w)) :: st.checks

let check_width_written st (i : insn) ~(dst : int) others =
  let _, sw = split_mnemonic i.mnemonic in
  let mw = List.find_map (function Op r -> modifier_width r.modifier | _ -> None) i.args in
  (match (sw, mw) with Some a, Some b when a <> b -> unread "width of %s" i.line | _ -> ());
  match (match sw with Some w -> Some w | None -> mw) with
  | Some w ->
      if st.ops.(dst).kind = Value then require_at_most st dst w else require st dst w;
      List.iter (fun k -> require st k w) others
  | None -> List.iter (fun k -> require_same st dst k) others

let zero_flag st ~like r = set_flag st ZF (bin st.loc C.EQ (bin st.loc C.BAND r (mask st like)) (int_const st.loc "0ULL"))

(* [e] converted to the type of operand k.  A move, an exchange and a
   compare-and-exchange between operands of one type need no conversion,
   and the cast is then dropped by the front end; the kernel's macros also
   write the statements for the other widths of a switch on sizeof, which
   are dropped once typed (see [resolve]) but must type first, with
   operands of other types. *)
let as_type st k e = cast st.loc (typeof (st.get k)) e

(* The statements of one instruction. *)
let instruction st (i : insn) : C.statement list =
  let loc = st.loc in
  let base, _ = split_mnemonic i.mnemonic in
  if i.locked then st.locked <- true;
  let lit n = int_const loc n in
  let ops2 () = match i.args with [ a; b ] -> (a, b) | _ -> unread "operands of %s" i.line in
  let op1 () = match i.args with [ a ] -> a | _ -> unread "operands of %s" i.line in
  match (base, i.mnemonic) with
  | _, ("nop" | "pause" | "lfence" | "mfence" | "sfence" | "clflush" | "prefetch" | "prefetcht0" | "prefetcht1"
       | "prefetcht2" | "prefetchnta" | "prefetchw") ->
      []
  | _, "ud2" ->
      st.aborts <- true;
      [ computation loc (call loc bug_fun []) ]
  | "mov", _ ->
      let a, b = ops2 () in
      let d = (operand st b).num in
      (match a with
       | Op r ->
           check_width st i ~dst:d [ r.num ];
           [ write st d (as_type st d (read st r.num)) ]
       | Imm v ->
           check_width st i ~dst:d [];
           [ write st d (cast loc (typeof (st.get d)) (imm loc v)) ]
       | Indirect _ | Gs _ | Target _ | Sym _ -> unread "%s" i.line)
  | ("sbb" | "xor" | "sub"), _
    when (match i.args with [ Op r1; Op r2 ] -> r1.num = r2.num | _ -> false) ->
      (* [sbb r, r] is minus the carry, [xor r, r] and [sub r, r] zero:
         the old value is not read *)
      let d = (operand st (List.hd i.args)).num in
      check_width st i ~dst:d [];
      let r =
        if base = "sbb" then bin loc C.BAND (un loc C.MINUS (ull loc (get_flag st CF))) (mask st d) else lit "0ULL"
      in
      let dr, vr = let_ull st "r" r in
      [ dr ]
      @ (if base = "sbb" then [] else [ set_flag st CF (lit "0") ])
      @ [ zero_flag st ~like:d vr; write st d (cast loc (typeof (st.get d)) vr) ]
  | ("add" | "sub" | "and" | "or" | "xor" | "adc" | "sbb" | "cmp" | "test"), _ ->
      let a, b = ops2 () in
      let d = (operand st b).num in
      check_width st i ~dst:d (match a with Op r -> [ r.num ] | _ -> []);
      let x = value st ~like:d (Op { num = d; modifier = None }) and y = value st ~like:d a in
      let dx, vx = let_ull st "x" x and dy, vy = let_ull st "y" y in
      let carry_in = match base with "adc" | "sbb" -> ull loc (get_flag st CF) | _ -> lit "0ULL" in
      let r =
        match base with
        | "add" | "adc" -> bin loc C.ADD (bin loc C.ADD vx vy) carry_in
        | "sub" | "sbb" | "cmp" -> bin loc C.SUB (bin loc C.SUB vx vy) carry_in
        | "and" | "test" -> bin loc C.BAND vx vy
        | "or" -> bin loc C.BOR vx vy
        | _ -> bin loc C.XOR vx vy
      in
      let dr, vr = let_ull st "r" (bin loc C.BAND r (mask st d)) in
      let cf =
        match base with
        | "add" | "adc" -> Some (bin loc C.OR (bin loc C.LT vr vx) (bin loc C.AND (bin loc C.EQ vr vx) (bin loc C.NE carry_in (lit "0ULL"))))
        | "sub" | "sbb" | "cmp" -> Some (bin loc C.OR (bin loc C.LT vx vy) (bin loc C.AND (bin loc C.EQ vx vy) (bin loc C.NE carry_in (lit "0ULL"))))
        | _ -> Some (lit "0")
      in
      [ dx; dy; dr ]
      @ (match cf with Some c -> [ set_flag st CF c ] | None -> [])
      @ [ zero_flag st ~like:d vr ]
      @ (match base with "cmp" | "test" -> [] | _ -> [ write st d (cast loc (typeof (st.get d)) vr) ])
  | ("inc" | "dec" | "neg" | "not"), _ ->
      let d = (operand st (op1 ())).num in
      check_width st i ~dst:d [];
      let x = value st ~like:d (Op { num = d; modifier = None }) in
      let r =
        match base with
        | "inc" -> bin loc C.ADD x (lit "1ULL")
        | "dec" -> bin loc C.SUB x (lit "1ULL")
        | "neg" -> un loc C.MINUS x
        | _ -> un loc C.BNOT x
      in
      let dr, vr = let_ull st "r" (bin loc C.BAND r (mask st d)) in
      [ dr ]
      @ (match base with
         | "inc" | "dec" -> [ zero_flag st ~like:d vr ]
         | "neg" -> [ zero_flag st ~like:d vr; set_flag st CF (bin loc C.NE vr (lit "0ULL")) ]
         | _ -> [])
      @ [ write st d (cast loc (typeof (st.get d)) vr) ]
  | "xchg", _ ->
      let a, b = ops2 () in
      let ka = (operand st a).num and kb = (operand st b).num in
      check_width st i ~dst:kb [ ka ];
      if st.ops.(ka).kind = Memory || st.ops.(kb).kind = Memory then st.locked <- true;
      let t = fresh "t" in
      [ declare loc (typeof (st.get kb)) C.JUSTBASE t (C.SINGLE_INIT (read st kb));
        write st kb (as_type st kb (read st ka));
        write st ka (as_type st ka (var loc t)) ]
  | "xadd", _ ->
      let a, b = ops2 () in
      let ka = (operand st a).num and kb = (operand st b).num in
      check_width st i ~dst:kb [ ka ];
      let dx, vx = let_ull st "x" (value st ~like:kb b) and dy, vy = let_ull st "y" (value st ~like:kb a) in
      let dr, vr = let_ull st "r" (bin loc C.BAND (bin loc C.ADD vx vy) (mask st kb)) in
      let old = fresh "t" in
      [ dx; dy; dr;
        declare loc (typeof (st.get kb)) C.JUSTBASE old (C.SINGLE_INIT (read st kb));
        set_flag st CF (bin loc C.LT vr vx);
        zero_flag st ~like:kb vr;
        write st kb (cast loc (typeof (st.get kb)) vr);
        write st ka (var loc old) ]
  | "cmpxchg", _ ->
      let a, b = ops2 () in
      let ks = (operand st a).num and kd = (operand st b).num in
      check_width st i ~dst:kd [ ks ];
      let acc =
        match
          List.filter (fun o -> o.output && List.mem 'a' o.regs) (Array.to_list st.ops)
        with
        | [ o ] -> o.index
        | _ -> unread "cmpxchg without one accumulator output"
      in
      require_same st kd acc;
      let eq = bin loc C.EQ (read st acc) (as_type st acc (read st kd)) in
      let z = set_flag st ZF eq in
      let zf = get_flag st ZF in
      let then_ = block loc [ write st kd (as_type st kd (read st ks)) ] in
      let else_ = block loc [ write st acc (as_type st acc (read st kd)) ] in
      [ z; if_ loc zf then_ else_ ]
  | ("bt" | "bts" | "btr" | "btc"), _ ->
      let a, b = ops2 () in
      let kb = (operand st b).num in
      let sw = snd (split_mnemonic i.mnemonic) in
      (match sw with Some w -> require st kb w | None -> ());
      let bits = bin loc C.MUL (lit "8") (sz st kb) in
      (* the offset, as a signed long long *)
      let off =
        match a with
        | Imm v -> cast loc [ C.SpecType C.Tlong; C.SpecType C.Tlong ] (imm loc v)
        | Op r -> cast loc [ C.SpecType C.Tlong; C.SpecType C.Tlong ] (read st r.num)
        | Indirect _ | Gs _ | Target _ | Sym _ -> unread "%s" i.line
      in
      let doff, voff =
        let n = fresh "off" in
        (declare loc [ C.SpecType C.Tlong; C.SpecType C.Tlong ] C.JUSTBASE n (C.SINGLE_INIT off), var loc n)
      in
      let memory_string = st.ops.(kb).kind = Memory && (match a with Op _ -> true | _ -> false) in
      if memory_string then begin
        (* the bit string at the operand's address: element floor(off/B),
           bit off mod B, B the operand's width in bits *)
        let bits_s = cast loc [ C.SpecType C.Tlong; C.SpecType C.Tlong ] bits in
        let q = bin loc C.DIV voff bits_s and m = bin loc C.MOD voff bits_s in
        let neg = bin loc C.LT m (lit "0LL") in
        let didx, vidx =
          let n = fresh "idx" in
          (declare loc [ C.SpecType C.Tlong; C.SpecType C.Tlong ] C.JUSTBASE n
             (C.SINGLE_INIT (mk loc (C.QUESTION (neg, bin loc C.SUB q (lit "1LL"), q)))), var loc n)
        in
        let dbit, vbit =
          let n = fresh "bit" in
          (declare loc [ C.SpecType C.Tlong; C.SpecType C.Tlong ] C.JUSTBASE n
             (C.SINGLE_INIT (mk loc (C.QUESTION (neg, bin loc C.ADD m bits_s, m)))), var loc n)
        in
        let elem = mk loc (C.INDEX (paren loc (un loc C.ADDROF (st.get kb)), vidx)) in
        let dx, vx = let_ull st "x" (bin loc C.BAND (ull loc elem) (mask st kb)) in
        let one = bin loc C.SHL (lit "1ULL") vbit in
        let r =
          match base with
          | "bts" -> Some (bin loc C.BOR vx one)
          | "btr" -> Some (bin loc C.BAND vx (un loc C.BNOT one))
          | "btc" -> Some (bin loc C.XOR vx one)
          | _ -> None
        in
        if st.ops.(kb).output then (st.defined.(kb) <- true; st.written.(kb) <- true)
        else ();
        [ doff; didx; dbit; dx; set_flag st CF (bin loc C.NE (bin loc C.BAND vx one) (lit "0ULL")) ]
        @ match r with Some r -> [ computation loc (assign loc elem (cast loc (typeof elem) r)) ] | None -> []
      end
      else begin
        (* a register, or an immediate offset: offset modulo the width *)
        let bits_s = cast loc [ C.SpecType C.Tlong; C.SpecType C.Tlong ] bits in
        let m = bin loc C.MOD voff bits_s in
        let dbit, vbit =
          let n = fresh "bit" in
          (declare loc [ C.SpecType C.Tlong; C.SpecType C.Tlong ] C.JUSTBASE n
             (C.SINGLE_INIT (mk loc (C.QUESTION (bin loc C.LT m (lit "0LL"), bin loc C.ADD m bits_s, m)))), var loc n)
        in
        let dx, vx = let_ull st "x" (value st ~like:kb b) in
        let one = bin loc C.SHL (lit "1ULL") vbit in
        let r =
          match base with
          | "bts" -> Some (bin loc C.BOR vx one)
          | "btr" -> Some (bin loc C.BAND vx (un loc C.BNOT one))
          | "btc" -> Some (bin loc C.XOR vx one)
          | _ -> None
        in
        [ doff; dbit; dx; set_flag st CF (bin loc C.NE (bin loc C.BAND vx one) (lit "0ULL")) ]
        @ match r with Some r -> [ write st kb (cast loc (typeof (st.get kb)) r) ] | None -> []
      end
  | "bswap", _ ->
      let d = (operand st (op1 ())).num in
      check_width st i ~dst:d [];
      st.checks <- bin loc C.ADD (bin loc C.EQ (sz st d) (lit "4")) (bin loc C.EQ (sz st d) (lit "8")) :: st.checks;
      let dx, vx = let_ull st "x" (value st ~like:d (Op { num = d; modifier = None })) in
      let byte k = bin loc C.BAND (bin loc C.SHR vx (lit (string_of_int (8 * k)))) (lit "0xffULL") in
      let swap n =
        List.init n (fun k -> bin loc C.SHL (byte k) (lit (string_of_int (8 * (n - 1 - k)))))
        |> List.fold_left (fun acc e -> match acc with None -> Some e | Some a -> Some (bin loc C.BOR a e)) None
        |> Option.get
      in
      let r = mk loc (C.QUESTION (bin loc C.EQ (sz st d) (lit "8"), swap 8, swap 4)) in
      [ dx; write st d (cast loc (typeof (st.get d)) r) ]
  | ("bsf" | "bsr" | "tzcnt"), _ ->
      let a, b = ops2 () in
      let d = (operand st b).num in
      let src = match a with Op r -> r.num | _ -> unread "%s" i.line in
      check_width_written st i ~dst:d [ src ];
      (* the source at its own width; the index fits any destination *)
      let dx, vx = let_ull st "x" (value st ~like:src a) in
      (* the index of the lowest (bsf) or highest (bsr) set bit, by halving,
         without a loop *)
      let n = fresh "n" and v = fresh "v" in
      let steps =
        List.concat_map
          (fun s ->
            let s' = lit (string_of_int s) in
            if base = "bsr" then
              [ if_ loc (bin loc C.NE (bin loc C.SHR (var loc v) s') (lit "0ULL"))
                  (block loc [ computation loc (assign loc (var loc n) (bin loc C.ADD (var loc n) s'));
                               computation loc (assign loc (var loc v) (bin loc C.SHR (var loc v) s')) ])
                  (nop loc) ]
            else
              [ if_ loc
                  (bin loc C.EQ (bin loc C.BAND (var loc v) (bin loc C.SUB (bin loc C.SHL (lit "1ULL") s') (lit "1ULL"))) (lit "0ULL"))
                  (block loc [ computation loc (assign loc (var loc n) (bin loc C.ADD (var loc n) s'));
                               computation loc (assign loc (var loc v) (bin loc C.SHR (var loc v) s')) ])
                  (nop loc) ])
          [ 32; 16; 8; 4; 2; 1 ]
      in
      let zero = bin loc C.EQ vx (lit "0ULL") in
      let index =
        block loc
          ([ declare loc ull_spec C.JUSTBASE n (C.SINGLE_INIT (lit "0ULL"));
             declare loc ull_spec C.JUSTBASE v (C.SINGLE_INIT vx) ]
          @ steps
          @ [ write st d (cast loc (typeof (st.get d)) (var loc n)) ])
      in
      let on_zero =
        if base = "tzcnt" then block loc [ write st d (cast loc (typeof (st.get d)) (bin loc C.MUL (lit "8") (sz st src))) ]
        else (
          (* the destination is left as it is (AMD documents it; Intel's
             processors do it) *)
          if st.ops.(d).output && st.ops.(d).kind = Value && not st.defined.(d) then
            unread "bit scan of zero leaves an unset destination";
          nop loc)
      in
      [ dx; set_flag st ZF zero; set_flag st CF (if base = "tzcnt" then zero else lit "0"); if_ loc zero on_zero index ]
  | ("rol" | "ror"), _ ->
      let a, b = ops2 () in
      let d = (operand st b).num in
      check_width st i ~dst:d [];
      let n = match a with Imm v -> v | _ -> unread "%s" i.line in
      let dx, vx = let_ull st "x" (value st ~like:d b) in
      let bits = bin loc C.MUL (lit "8") (sz st d) in
      let k = bin loc C.MOD (lit n) bits in
      let l, r = if base = "rol" then (C.SHL, C.SHR) else (C.SHR, C.SHL) in
      let res =
        mk loc
          (C.QUESTION
             ( bin loc C.EQ k (lit "0"),
               vx,
               bin loc C.BAND (bin loc C.BOR (bin loc l vx k) (bin loc r vx (bin loc C.SUB bits k))) (mask st d) ))
      in
      [ dx; write st d (cast loc (typeof (st.get d)) res) ]
  | ("cmovz" | "cmove" | "cmovnz" | "cmovne"), _ ->
      let a, b = ops2 () in
      let d = (operand st b).num in
      check_width st i ~dst:d (match a with Op r -> [ r.num ] | _ -> []);
      let zf = get_flag st ZF in
      let c = if base = "cmovz" || base = "cmove" then zf else un loc C.NOT zf in
      let src = match a with Op r -> read st r.num | _ -> unread "%s" i.line in
      [ if_ loc c (block loc [ write st d (as_type st d src) ]) (nop loc) ]
  | _, ("setc" | "setb" | "setnae" | "setnc" | "setae" | "setnb" | "sete" | "setz" | "setne" | "setnz") ->
      let d = (operand st (op1 ())).num in
      require st d 1;
      let f, neg =
        match i.mnemonic with
        | "setc" | "setb" | "setnae" -> (CF, false)
        | "setnc" | "setae" | "setnb" -> (CF, true)
        | "sete" | "setz" -> (ZF, false)
        | _ -> (ZF, true)
      in
      let v = get_flag st f in
      let v = if neg then un loc C.NOT v else bin loc C.NE v (lit "0") in
      [ write st d (cast loc (typeof (st.get d)) v) ]
  | "in", _ ->
      let _port, b = ops2 () in
      let d = (operand st b).num in
      let w =
        match (snd (split_mnemonic i.mnemonic), modifier_width (match b with Op r -> r.modifier | _ -> None)) with
        | Some w, _ | None, Some w -> w
        | None, None -> unread "width of %s" i.line
      in
      require st d w;
      let f =
        match w with
        | 1 -> "__VERIFIER_nondet_uchar"
        | 2 -> "__VERIFIER_nondet_ushort"
        | 4 -> "__VERIFIER_nondet_uint"
        | _ -> "__VERIFIER_nondet_ulong"
      in
      if not (List.mem f st.nondets) then st.nondets <- f :: st.nondets;
      [ write st d (cast loc (typeof (st.get d)) (call loc f [])) ]
  | "out", _ ->
      let a, _port = ops2 () in
      (match a with Op r -> ignore (read st r.num) | _ -> ());
      []
  | _, ("rep_insb" | "rep_insw" | "rep_insl" | "rep_outsb" | "rep_outsw" | "rep_outsl") ->
      (* the kernel's insb/insw/insl and outsb/outsw/outsl
         (arch/x86/include/asm/io.h): [rep; insW] with the buffer in [+D] and
         the count in [+c] stores count elements read from the port into the
         buffer, [rep; outsW] with the buffer in [+S] reads them and writes
         nothing the program can read back; both leave the buffer register
         past the elements and the count 0 (the direction flag is clear, as
         the kernel's ABI has it).  The elements read from the device are any
         values.  Normal mode only: a safety mode would have to check the
         range read *)
      if Options.Mode.get () <> "normal" then unread "%s outside the normal mode" i.line;
      if i.args <> [] then unread "operands of %s" i.line;
      let ins = String.length i.mnemonic > 7 && String.sub i.mnemonic 4 3 = "ins" in
      let w = match i.mnemonic.[String.length i.mnemonic - 1] with 'b' -> "1" | 'w' -> "2" | _ -> "4" in
      let find c =
        match List.filter (fun o -> o.output && o.plus && o.regs = [ c ]) (Array.to_list st.ops) with
        | [ o ] -> o.index
        | _ -> unread "operands of %s" i.line
      in
      let buf = find (if ins then 'D' else 'S') and cnt = find 'c' in
      let bytes = bin loc C.MUL (paren loc (read st cnt)) (lit w) in
      let char_ptr e = mk loc (C.CAST (([ C.SpecType C.Tchar ], C.PTR ([], C.JUSTBASE)), C.SINGLE_INIT e)) in
      let fill =
        if ins then begin
          nondet_memory_used := true;
          [ computation loc (call loc "__VERIFIER_nondet_memory" [ read st buf; bytes ]) ]
        end
        else []
      in
      fill
      @ [ write st buf (cast loc (typeof (st.get buf)) (bin loc C.ADD (char_ptr (read st buf)) bytes));
          write st cnt (cast loc (typeof (st.get cnt)) (lit "0")) ]
  | _, "call" -> (
      match i.args with
      | [ Target r ] -> (
          (* a paravirt operation: the kernel calls through a table of
             function pointers the hypervisor fills.  The interrupt-flag
             operations and the time-stamp counter touch no memory of the
             program: [save_fl] returns the flags and [read_tsc] the counter
             (any value here), [restore_fl], [irq_disable] and [irq_enable]
             change the flags; each register output is left holding any
             value *)
          let rec strip e =
            match e.C.expr_node with C.PAREN e | C.CAST (_, C.SINGLE_INIT e) -> strip e | _ -> e
          in
          (* [&pv_irq_ops.save_fl], or [&pv_irq_ops.save_fl.func] in
             kernels whose callee-save operations are wrapped in a
             structure: the table and its first member *)
          let rec path e =
            match (strip e).C.expr_node with
            | C.VARIABLE tbl -> Some (tbl, [])
            | C.MEMBEROF (t, f) -> Option.map (fun (tbl, fs) -> (tbl, fs @ [ f ])) (path t)
            | _ -> None
          in
          let op =
            match (strip st.ops.(r.num).expr).C.expr_node with
            | C.UNARY (C.ADDROF, e) -> (
                match path e with
                | Some (tbl, [ f ]) | Some (tbl, [ f; "func" ]) -> Some (tbl, f)
                | _ -> None)
            | _ -> None
          in
          match op with
          | Some ("pv_irq_ops", ("save_fl" | "restore_fl" | "irq_disable" | "irq_enable"))
          | Some ("pv_cpu_ops", "read_tsc") ->
              let f = "__VERIFIER_nondet_ulong" in
              if not (List.mem f st.nondets) then st.nondets <- f :: st.nondets;
              Array.to_list st.ops
              |> List.filter (fun o -> o.output)
              |> List.map (fun o ->
                     if o.kind <> Value then unread "paravirt call with a memory output";
                     write st o.index (cast loc (typeof (st.get o.index)) (call loc f [])))
          | Some (tbl, f) -> unread "paravirt call %s.%s" tbl f
          | None -> unread "call through operand %d" r.num)
      | [ Sym (("__sw_hweight32" | "__sw_hweight64") as f) ] ->
          (* the population count of the argument register (rdi, constraint
             [D]) into the result register (rax, [a]); the alternative patched
             in at boot, popcnt, computes the same *)
          let find c out =
            match List.filter (fun o -> o.output = out && List.mem c o.regs) (Array.to_list st.ops) with
            | [ o ] -> o.index
            | _ -> unread "%s without its register operands" f
          in
          let src = find 'D' false and dst = find 'a' true in
          let w = if f = "__sw_hweight32" then "0xffffffffULL" else "0xffffffffffffffffULL" in
          let dx, vx = let_ull st "x" (bin loc C.BAND (ull loc (read st src)) (lit w)) in
          let step x m sh = bin loc C.ADD (bin loc C.BAND x (lit m)) (bin loc C.BAND (bin loc C.SHR x (lit sh)) (lit m)) in
          let d1, v1 = let_ull st "x" (bin loc C.SUB vx (bin loc C.BAND (bin loc C.SHR vx (lit "1")) (lit "0x5555555555555555ULL"))) in
          let d2, v2 = let_ull st "x" (step v1 "0x3333333333333333ULL" "2") in
          let d3, v3 = let_ull st "x" (bin loc C.BAND (bin loc C.ADD v2 (bin loc C.SHR v2 (lit "4"))) (lit "0x0f0f0f0f0f0f0f0fULL")) in
          let count = bin loc C.SHR (bin loc C.MUL v3 (lit "0x0101010101010101ULL")) (lit "56") in
          [ dx; d1; d2; d3; write st dst (cast loc (typeof (st.get dst)) count) ]
      | [ Sym f ] -> unread "call %s" f
      | _ -> unread "call")
  | _ -> unread "instruction %s" i.mnemonic

(* ---- one statement ---- *)

type outcome = {
  stmts : C.statement list;  (** the reading, checked *)
  locked : bool;
  aborts : bool;
  nondets : string list;
}

let rec simple_variable e =
  match e.C.expr_node with C.VARIABLE _ -> true | C.PAREN e -> simple_variable e | _ -> false

(* The function the reading of [get_user] and [put_user] asks whether the
   access succeeds; the transformation replaces each call (see
   [Transform]).  And the object the kernel's per-CPU pointer [current_task]
   points to, defined by [rewrite]. *)
let user_ok_fun = "__p2a_user_ok"
let current_task_var = "current_task"
let current_task_obj = "__p2a_current_task"

(* Whether some statement read so far used them. *)
let user_ok_used = ref false
let current_task_used = ref false

(* The type [current_task] points to, from its declaration in the file
   ([None]: not declared, and not read) *)
let current_task_spec : C.specifier option ref = ref None

(* -EFAULT, which the kernel's [__get_user_N] and [__put_user_N] return for an
   address they cannot access *)
let efault = "14"

let rec strip_parens e = match e.C.expr_node with C.PAREN e -> strip_parens e | _ -> e

(* [current_task], or the object of [&current_task] (an address operand
   ["p"] is read as [*(&current_task)]) *)
let is_current_task e =
  match (strip_parens e).C.expr_node with
  | C.VARIABLE n -> n = current_task_var
  | C.UNARY (C.MEMOF, p) -> (
      match (strip_parens p).C.expr_node with
      | C.UNARY (C.ADDROF, v) -> (
          match (strip_parens v).C.expr_node with C.VARIABLE n -> n = current_task_var | _ -> false)
      | _ -> false)
  | _ -> false

(* Linux's [get_user] and [put_user] on x86 (arch/x86/include/asm/uaccess.h):
   [call __get_user_N] takes the user pointer in [a] (an input tied to the
   result, output 0, [=a]) and returns 0 in [a] and the [N] bytes read,
   zero-extended, in [d] (output 1); [call __put_user_N] takes the value in
   [a] (an input tied to the result) and the pointer in [c], writes the
   value and returns 0.  For an address it cannot access, either returns
   -EFAULT, and [__get_user_N] returns 0 as the value.  [N] is 1, 2, 4 or 8,
   or the immediate operand sizeof the target ([__get_user_%P3]); the
   kernel's switch on that size calls [__get_user_X]/[__put_user_X] for any
   other, which is not read (a statement the switch never reaches is
   dropped once typed).

   Reading, in the normal mode only (the safety modes would need the access
   checked against the block, which they do not yet do here):
   [ok = __p2a_user_ok(p); if (ok) { if (ok == 1) access else [v = any];
   r = 0; } else { [v = 0;] r = -EFAULT; }].  The transformation gives [ok]
   0 when [p]'s class holds no object of the program (a number made into a
   pointer: the kernel's address check or the page fault refuses it); for a
   class that holds objects and no number, 1 or 0 by a nondeterministic
   choice for a non-null [p], so that an execution where the kernel fails
   the access is kept; for a class that numbers made into pointers also
   reach (its pointers hold addresses), 2 or 0: a success that touches no
   memory of the program (the value read is any, a write is lost), since
   such a pointer may be a user address the program has no object at, and
   accessing the program's memory there could change an object it never
   names.  It drops the branch of a guard that cannot hold ([ok], or
   [ok == 1]), so that no access through such a pointer is left.  Assumes
   one processor and no fault on an object of the program other than the
   one the choice gives. *)
let user_access loc (ops : operand array) name : C.statement list =
  if Options.Mode.get () <> "normal" then unread "call %s outside the normal mode" name;
  let get = starts_with "__get_user_" name in
  let width = String.sub name 11 (String.length name - 11) in
  let outs = List.filter (fun o -> o.output) (Array.to_list ops)
  and ins = List.filter (fun o -> not o.output) (Array.to_list ops) in
  let result, value_out =
    match (get, outs) with
    | true, [ r; v ] when r.regs = [ 'a' ] && v.kind = Value -> (r, Some v)
    | false, [ r ] when r.regs = [ 'a' ] -> (r, None)
    | _ -> unread "operands of call %s" name
  in
  let tied = List.filter (fun o -> o.tied = Some result.index) ins in
  let ptr, value_in =
    match (get, tied) with
    | true, [ p ] -> (p.expr, None)
    | false, [ v ] -> (
        match List.filter (fun o -> o.regs = [ 'c' ] && o.tied = None) ins with
        | [ p ] -> (p.expr, Some v.expr)
        | _ -> unread "operands of call %s" name)
    | _ -> unread "operands of call %s" name
  in
  let lit n = int_const loc n in
  let p = fresh "p" and ok = fresh "ok" in
  let pv = var loc p in
  let target = un loc C.MEMOF pv in
  (* from the statement's own pointer: the check comes before the locals *)
  let size = sizeof loc (un loc C.MEMOF (paren loc ptr)) in
  let check =
    match width with
    | "1" | "2" | "4" | "8" -> bin loc C.EQ size (lit width)
    | "P" -> (
        match List.filter (fun o -> o.constraint_ = "i") ins with
        | [ i ] -> bin loc C.EQ size (paren loc i.expr)
        | _ -> unread "operands of call %s" name)
    | _ -> unread "call %s" name
  in
  user_ok_used := true;
  let set lv e = computation loc (assign loc lv e) in
  let r = result.expr in
  let success, failure =
    match (value_out, value_in) with
    | Some v, _ ->
        (* the bytes read, zero-extended into the register *)
        let m =
          mk loc
            (C.QUESTION
               ( bin loc C.GE size (lit "8"),
                 un loc C.BNOT (lit "0ULL"),
                 bin loc C.SUB (bin loc C.SHL (lit "1ULL") (bin loc C.MUL (lit "8") size)) (lit "1ULL") ))
        in
        ( [ if_ loc
              (bin loc C.EQ (var loc ok) (lit "1"))
              (block loc [ set v.expr (cast loc (typeof v.expr) (bin loc C.BAND (ull loc target) m)) ])
              (block loc
                 [ set v.expr
                     (cast loc (typeof v.expr) (bin loc C.BAND (ull loc (call loc "__VERIFIER_nondet_ulong" [])) m)) ]) ],
          [ set v.expr (cast loc (typeof v.expr) (lit "0")) ] )
    | None, Some x ->
        ([ if_ loc (bin loc C.EQ (var loc ok) (lit "1")) (block loc [ set target (cast loc (typeof target) (paren loc x)) ]) (block loc []) ], [])
    | None, None -> assert false
  in
  [ computation loc (call loc check_fun [ check ]);
    declare loc (typeof ptr) C.JUSTBASE p (C.SINGLE_INIT ptr);
    (* assigned, not initialised: the transformation reads the call as an
       instruction *)
    declare loc int_spec C.JUSTBASE ok C.NO_INIT;
    set (var loc ok) (call loc user_ok_fun [ pv ]);
    if_ loc (var loc ok)
      (block loc (success @ [ set r (cast loc (typeof r) (lit "0")) ]))
      (block loc (failure @ [ set r (cast loc (typeof r) (un loc C.MINUS (lit efault))) ])) ]

let may_be_aggregate : (C.expression -> bool) ref = ref (fun _ -> false)
let may_be_pointer : (C.expression -> bool) ref = ref (fun _ -> false)

(* Linux's copy_user_generic (arch/x86/include/asm/uaccess_64.h), the body
   of copy_from_user and copy_to_user: [alternative_call_2] calls one of
   copy_user_generic_unrolled, _string and enhanced_fast_string (the
   immediate operands [old], [new1], [new2]) with the destination in [D], the
   source in [S] and the length in [d] (outputs tied to inputs 1, 2, 3), and
   returns in [a] the number of bytes not copied.  Read like [user_access],
   in the normal mode only: when both pointers may succeed, 0 is returned and
   a destination of the program receives the source's bytes (or any bytes
   when the source is a possible user address), or nothing is copied and
   the length returned (a partial copy is not represented); otherwise the
   length is returned. *)
let copy_user_names = [ "copy_user_generic_unrolled"; "copy_user_generic_string"; "copy_user_enhanced_fast_string" ]

let memcpy_used = ref false

let copy_user loc (ops : operand array) : C.statement list option =
  let names_function o =
    match (strip_parens o.expr).C.expr_node with
    | C.UNARY (C.ADDROF, v) -> (
        match (strip_parens v).C.expr_node with C.VARIABLE n -> List.mem n copy_user_names | _ -> false)
    | _ -> false
  in
  if not (Array.exists (fun o -> (not o.output) && names_function o) ops) then None
  else begin
    if Options.Mode.get () <> "normal" then unread "copy_user_generic outside the normal mode";
    let out c =
      match List.filter (fun o -> o.output && o.regs = [ c ]) (Array.to_list ops) with
      | [ o ] -> o
      | _ -> unread "operands of copy_user_generic"
    in
    let ret = out 'a' and dst = out 'D' and src = out 'S' and len = out 'd' in
    let input_of o =
      match List.filter (fun i -> (not i.output) && i.tied = Some o.index) (Array.to_list ops) with
      | [ i ] -> i.expr
      | _ -> unread "operands of copy_user_generic"
    in
    let lit n = int_const loc n in
    let t = fresh "to" and f = fresh "from" and n = fresh "len" and ok1 = fresh "ok" and ok2 = fresh "ok" in
    let set lv e = computation loc (assign loc lv e) in
    let failed = set ret.expr (cast loc (typeof ret.expr) (var loc n)) in
    user_ok_used := true;
    memcpy_used := true;
    nondet_memory_used := true;
    Some
      [ computation loc (call loc check_fun [ lit "1" ]);
        declare loc (typeof (input_of dst)) C.JUSTBASE t (C.SINGLE_INIT (input_of dst));
        declare loc (typeof (input_of src)) C.JUSTBASE f (C.SINGLE_INIT (input_of src));
        declare loc (typeof (input_of len)) C.JUSTBASE n (C.SINGLE_INIT (input_of len));
        declare loc int_spec C.JUSTBASE ok1 C.NO_INIT;
        declare loc int_spec C.JUSTBASE ok2 C.NO_INIT;
        set (var loc ok1) (call loc user_ok_fun [ var loc t ]);
        if_ loc (var loc ok1)
          (block loc
             [ set (var loc ok2) (call loc user_ok_fun [ var loc f ]);
               if_ loc (var loc ok2)
                 (block loc
                    [ (* a destination of the program receives the source's
                         bytes, or any bytes from a user address; a user
                         destination receives nothing the program reads *)
                      if_ loc
                        (bin loc C.EQ (var loc ok1) (lit "1"))
                        (block loc
                           [ if_ loc
                               (bin loc C.EQ (var loc ok2) (lit "1"))
                               (block loc [ computation loc (call loc "memcpy" [ var loc t; var loc f; var loc n ]) ])
                               (block loc
                                  [ computation loc (call loc "__VERIFIER_nondet_memory" [ var loc t; var loc n ]) ]) ])
                        (block loc []);
                      set ret.expr (cast loc (typeof ret.expr) (lit "0")) ])
                 (block loc [ failed ]) ])
          (block loc [ failed ]);
        (* the registers' values after the call, which the kernel does not
           read *)
        set dst.expr (var loc t);
        set src.expr (var loc f);
        set len.expr (var loc n) ]
  end

let read_statement loc (template : string list) (details : C.asm_details option) : outcome =
  let d = match details with Some d -> d | None -> { C.aoutputs = []; ainputs = []; aclobbers = []; alabels = [] } in
  if d.alabels <> [] then unread "asm goto";
  let raw = List.map (fun o -> (o, true)) d.aoutputs @ List.map (fun i -> (i, false)) d.ainputs in
  let names = List.mapi (fun k ((n, _, _), _) -> (n, k)) raw |> List.filter_map (fun (n, k) -> Option.map (fun n -> (n, k)) n) in
  let ops =
    Array.of_list
      (List.mapi
         (fun index ((_, cons, expr), output) ->
           let kind, regs, tied = parse_constraint cons in
           let tied = if output then None else tied in
           (* an address operand (["p"]): the object it points to, which
              only a per-CPU access ([%%gs:%P1]) names *)
           let expr, kind = if String.contains cons 'p' then (un loc C.MEMOF expr, Memory) else (expr, kind) in
           { index; expr; output; plus = String.contains cons '+'; kind; regs; tied; constraint_ = cons })
         raw)
  in
  Array.iter (fun o -> if !may_be_aggregate o.expr then unread "operand %d may have a structure or union type" o.index) ops;
  let nout = List.length d.aoutputs in
  Array.iter
    (fun o -> match o.tied with Some k when k >= nout -> unread "tied to an input" | _ -> ())
    ops;
  match copy_user loc ops with
  | Some stmts -> { stmts; locked = false; aborts = false; nondets = [] }
  | None ->
  let text = String.concat "" template in
  (* Linux's bug table: flags 0 is BUG, which never returns; a WARN (flags
     BUGFLAG_WARNING, kernels from 4.11) returns from the exception and is
     not an end of the execution *)
  (let rec find_word i =
     match String.index_from_opt text i '.' with
     | None -> ()
     | Some j ->
         if j + 5 <= String.length text && String.sub text j 5 = ".word" then begin
           let line_end = match String.index_from_opt text j '\n' with Some e -> e | None -> String.length text in
           let line = String.sub text j (line_end - j) in
           match String.split_on_char ',' line with
           | [ _; flags ] when trim flags = "0" -> ()
           | _ -> unread "bug table entry whose flags are not 0"
         end;
         find_word (j + 1)
   in
   if Str_contains.contains text "__bug_table" then find_word 0);
  let insns = parse_template names text in
  match insns with
  | [ { mnemonic = "call"; args = [ Sym s ]; _ } ] when starts_with "__get_user_" s || starts_with "__put_user_" s ->
      { stmts = user_access loc ops s; locked = false; aborts = false;
        nondets = (if starts_with "__get_user_" s then [ "__VERIFIER_nondet_ulong" ] else []) }
  | _ ->
  (* the operands an instruction reads or writes; an input that is only a
     constant for the directives (the bug table's file and line) or a
     call's target gets no local *)
  let referenced = Array.make (Array.length ops) false in
  List.iter
    (fun i ->
      List.iter
        (function
          | Op r | Gs r | Indirect r ->
              if r.num < 0 || r.num >= Array.length ops then unread "operand %d" r.num;
              referenced.(r.num) <- true;
              (match ops.(r.num).tied with Some j -> referenced.(j) <- true | None -> ())
          | Target r -> if r.num < 0 || r.num >= Array.length ops then unread "operand %d" r.num
          | Imm _ | Sym _ -> ())
        i.args)
    insns;
  let immediate_only o =
    let letters = String.to_seq o.constraint_ |> List.of_seq |> List.filter (fun c -> not (List.mem c [ '='; '+'; '&'; '%' ])) in
    letters <> [] && List.for_all (fun c -> List.mem c [ 'i'; 'n'; 'I'; 'J'; 'K'; 'L'; 'M'; 'N'; 'e'; 'Z'; 's' ]) letters
  in
  (* a per-CPU access: the object of operand k, read as the variable itself
     (one processor); an address operand is only that *)
  let percpu = Array.make (Array.length ops) false in
  List.iter (fun i -> List.iter (function Gs r -> percpu.(r.num) <- true | _ -> ()) i.args) insns;
  Array.iter
    (fun o ->
      if percpu.(o.index) then begin
        if o.kind <> Memory then unread "per-CPU operand %d not in memory" o.index;
        if is_current_task o.expr && (not o.output) && !current_task_spec <> None then begin
          (* the current task, on one processor running one task: the
             address of one object of the program, which only a context
             switch would change.  An input is only read (a write to it is
             refused by [write]) *)
          current_task_used := true;
          ops.(o.index) <- { o with expr = un loc C.ADDROF (var loc current_task_obj); kind = Value }
        end
        else if !may_be_pointer o.expr then unread "per-CPU operand %d may be a pointer" o.index
      end)
    ops;
  List.iter
    (fun i ->
      List.iter
        (function
          | Op r when String.contains ops.(r.num).constraint_ 'p' -> unread "address operand %d used as a value" r.num
          | _ -> ())
        i.args)
    insns;
  (* the locals and pointers the operands live in *)
  let pre = ref [] in
  let access = Array.make (Array.length ops) (var loc "") in
  let temp = Array.make (Array.length ops) None in
  Array.iter
    (fun o ->
      if o.output then begin
        let place =
          if simple_variable o.expr then o.expr
          else
            let p = fresh "p" in
            pre := !pre @ [ declare loc (typeof o.expr) (C.PTR ([], C.JUSTBASE)) p (C.SINGLE_INIT (un loc C.ADDROF o.expr)) ];
            un loc C.MEMOF (var loc p)
        in
        match o.kind with
        | Memory -> access.(o.index) <- place
        | Value ->
            let t = fresh "o" in
            let tied_input = Array.to_list ops |> List.find_opt (fun i -> i.tied = Some o.index) in
            let init =
              match tied_input with
              | Some i -> C.SINGLE_INIT i.expr
              | None -> if o.plus then C.SINGLE_INIT place else C.NO_INIT
            in
            pre := !pre @ [ declare loc (typeof o.expr) C.JUSTBASE t init ];
            access.(o.index) <- var loc t;
            temp.(o.index) <- Some place
      end)
    ops;
  Array.iter
    (fun o ->
      if not o.output then
        match o.tied with
        | Some k -> access.(o.index) <- access.(k)
        | None -> (
            match o.kind with
            | Memory ->
                if simple_variable o.expr then access.(o.index) <- o.expr
                else
                  let p = fresh "p" in
                  pre := !pre @ [ declare loc (typeof o.expr) (C.PTR ([], C.JUSTBASE)) p (C.SINGLE_INIT (un loc C.ADDROF o.expr)) ];
                  access.(o.index) <- un loc C.MEMOF (var loc p)
            | Value when (not referenced.(o.index)) && immediate_only o -> ()
            | Value ->
                let t = fresh "i" in
                pre := !pre @ [ declare loc (typeof o.expr) C.JUSTBASE t (C.SINGLE_INIT o.expr) ];
                access.(o.index) <- var loc t))
    ops;
  let defined =
    Array.map
      (fun o ->
        (not o.output) || o.kind = Memory || o.plus
        || Array.exists (fun i -> i.tied = Some o.index) ops)
      ops
  in
  (* an input tied to an output is that output: writing it writes the
     output *)
  let target k = match ops.(k).tied with Some j -> j | None -> k in
  let st =
    {
      loc;
      ops;
      get = (fun k -> access.(k));
      set = (fun k e -> computation loc (assign loc access.(k) e));
      defined;
      written = Array.make (Array.length ops) false;
      flags = [];
      checks = [];
      decls = [];
      locked = false;
      aborts = false;
      nondets = [];
    }
  in
  let st =
    { st with
      set = (fun k e -> computation loc (assign loc access.(target k) e)) }
  in
  (* a write to a tied input is a write to its output *)
  let body =
    List.concat_map
      (fun i ->
        let i =
          { i with
            args =
              List.map
                (function
                  | Op r when ops.(r.num).tied <> None -> Op { r with num = target r.num }
                  | Gs r -> Op { r with modifier = None }
                  | a -> a)
                i.args }
        in
        instruction st i)
      insns
  in
  Array.iter
    (fun o ->
      if o.output && o.kind = Value && not st.defined.(o.index) then unread "output %d never written" o.index)
    ops;
  let writeback =
    Array.to_list ops
    |> List.filter_map (fun o ->
           match temp.(o.index) with
           | Some place when o.plus || st.written.(o.index) || Array.exists (fun i -> i.tied = Some o.index) ops ->
               Some (computation loc (assign loc place access.(o.index)))
           | _ -> None)
  in
  let check =
    match st.checks with
    | [] -> int_const loc "1"
    | c :: cs -> List.fold_left (fun acc e -> bin loc C.MUL acc e) c cs
  in
  {
    stmts = (computation loc (call loc check_fun [ check ]) :: !pre) @ st.decls @ body @ writeback;
    locked = st.locked;
    aborts = st.aborts;
    nondets = st.nondets;
  }

(* ---- the file ---- *)

let read_count = ref 0

(* Why a statement was not read, by the line it starts on, for the
   refusal's message. *)
let unread_reasons : (string * int, string) Hashtbl.t = Hashtbl.create 16

let key_of (start : Filepos.t) = (Filepath.to_string (Filepos.path start), Filepos.line start)

let reason (loc : Filepos.t * Filepos.t) = Hashtbl.find_opt unread_reasons (key_of (fst loc))

(* Whether an operand may have a structure or union type, or a pointer
   type, from the declarations of the file (by name, so conservatively: a
   name declared with such a type anywhere counts).  GCC passes a small
   structure in a register, which the kernel's ticket spinlock does, and no
   reading of an arithmetic instruction types with one; a per-CPU object is
   read as the variable itself only when it is not a pointer.  A variable
   declared with [__typeof__ (e)] has e's verdict; a member access has the
   verdict of the member's name among the fields of the structures and
   unions its base may have (by the tags the declarations of a variable
   base name, [v.f] and [v->f]), or of the file's structures and unions
   (any other base, or a tag whose members the file does not list). *)
type class_ = Aggregate | Pointer

(* The function whose statements [rewrite] is reading, for [type_tests]'
   scopes *)
let current_function : string option ref = ref None

(* The declarations of one scope: the file (every declaration, the
   conservative fallback) or one function (its parameters and locals, which
   hide the file's) *)
type scope = {
  declared : (string, unit) Hashtbl.t;
  names : (string, class_ list) Hashtbl.t;
  typeofs : (string, C.expression) Hashtbl.t;
  (* the tags a variable name is declared with as a structure or union
     ([var_tags]) or a pointer to one ([ptr_tags]), and the names also
     declared, as a variable or a pointer, with a type of no known tag *)
  var_tags : (string, string list) Hashtbl.t;
  ptr_tags : (string, string list) Hashtbl.t;
  var_untagged : (string, unit) Hashtbl.t;
  ptr_untagged : (string, unit) Hashtbl.t;
}

let new_scope () =
  {
    declared = Hashtbl.create 16;
    names = Hashtbl.create 16;
    typeofs = Hashtbl.create 16;
    var_tags = Hashtbl.create 16;
    ptr_tags = Hashtbl.create 16;
    var_untagged = Hashtbl.create 16;
    ptr_untagged = Hashtbl.create 16;
  }

let type_tests (file : C.file) =
  let typedefs = Hashtbl.create 64 and fields = Hashtbl.create 64 in
  let global = new_scope () in
  let functions : (string, scope) Hashtbl.t = Hashtbl.create 64 in
  let current : scope option ref = ref None in
  (* the classes of each tag's members; the tag a typedef names *)
  let tag_fields : (string, (string, class_ list) Hashtbl.t) Hashtbl.t = Hashtbl.create 64 in
  let typedef_tags = Hashtbl.create 64 in
  let tag_of_spec spec =
    List.find_map
      (function
        | C.SpecType (C.Tstruct (t, _, _) | C.Tunion (t, _, _)) when t <> "" -> Some t
        | C.SpecType (C.Tnamed n) -> Hashtbl.find_opt typedef_tags n
        | _ -> None)
      spec
  in
  let rec class_of_spec spec =
    List.find_map
      (function
        | C.SpecType (C.Tstruct _ | C.Tunion _) -> Some Aggregate
        | C.SpecType (C.Tnamed n) -> Hashtbl.find_opt typedefs n
        | C.SpecType (C.TtypeofT (sp, dt)) -> (
            (* [__typeof__ (T)], as the kernel declares per-CPU objects *)
            match dt with C.PTR _ | C.PARENTYPE (_, C.PTR _, _) -> Some Pointer | _ -> class_of_spec sp)
        | _ -> None)
      spec
  in
  let typeof_of spec = List.find_map (function C.SpecType (C.TtypeofE e) -> Some e | _ -> None) spec in
  let add table n c =
    let l = Option.value ~default:[] (Hashtbl.find_opt table n) in
    if not (List.mem c l) then Hashtbl.replace table n (c :: l)
  in
  (* the class of a declaration into [table] *)
  let note_class spec (n, decl, _, _) table typeofs =
    match decl with
    | C.JUSTBASE | C.PARENTYPE (_, C.JUSTBASE, _) -> (
        (match class_of_spec spec with Some c -> add table n c | None -> ());
        match typeof_of spec with Some e -> Hashtbl.replace typeofs n e | None -> ())
    | C.PTR _ | C.PARENTYPE (_, C.PTR _, _) -> add table n Pointer
    | _ -> ()
  in
  let note_in sc spec ((n, decl, _, _) as name) =
    Hashtbl.replace sc.declared n ();
    note_class spec name sc.names sc.typeofs;
    match (decl, tag_of_spec spec) with
    | (C.JUSTBASE | C.PARENTYPE (_, C.JUSTBASE, _)), Some t -> add sc.var_tags n t
    | (C.PTR (_, C.JUSTBASE) | C.PARENTYPE (_, C.PTR (_, C.JUSTBASE), _)), Some t -> add sc.ptr_tags n t
    | (C.JUSTBASE | C.PARENTYPE (_, C.JUSTBASE, _)), None -> Hashtbl.replace sc.var_untagged n ()
    | _ -> Hashtbl.replace sc.ptr_untagged n ()
  in
  (* a declaration of a variable: into the file's scope, and into the
     function's when inside one *)
  let note spec name =
    note_in global spec name;
    match !current with Some sc -> note_in sc spec name | None -> ()
  in
  let note_typedef spec (n, decl, _, _) =
    (match (decl, tag_of_spec spec) with
     | (C.JUSTBASE | C.PARENTYPE (_, C.JUSTBASE, _)), Some t -> Hashtbl.replace typedef_tags n t
     | _ -> ());
    match decl with
    | C.JUSTBASE | C.PARENTYPE (_, C.JUSTBASE, _) -> (
        match class_of_spec spec with Some c -> Hashtbl.replace typedefs n c | None -> ())
    | C.PTR _ | C.PARENTYPE (_, C.PTR _, _) -> Hashtbl.replace typedefs n Pointer
    | _ -> ()
  in
  let rec field_groups tag fs =
    List.iter
      (function
        | C.FIELD (spec, ns) ->
            List.iter (fun (n, _) -> note_class spec n fields (Hashtbl.create 1)) ns;
            (match tag with
             | Some t ->
                 let own =
                   match Hashtbl.find_opt tag_fields t with
                   | Some h -> h
                   | None ->
                       let h = Hashtbl.create 16 in
                       Hashtbl.replace tag_fields t h;
                       h
                 in
                 List.iter (fun (n, _) -> note_class spec n own (Hashtbl.create 1)) ns
             | None -> ());
            fields_in_spec spec
        | _ -> ())
      fs
  and fields_in_spec spec =
    List.iter
      (function
        | C.SpecType (C.Tstruct (t, Some fs, _) | C.Tunion (t, Some fs, _)) ->
            field_groups (if t = "" then None else Some t) fs
        | _ -> ())
      spec
  in
  let v =
    object
      inherit Cabsvisit.nopCabsVisitor

      method! vdef d =
        match d with
        | C.FUNDEF (_, (_, (fname, C.PROTO (_, params, _, _), _, _)), _, _, _) ->
            let sc = new_scope () in
            Hashtbl.replace functions fname sc;
            current := Some sc;
            List.iter (fun (spec, n) -> note spec n) params;
            Cil.ChangeDoChildrenPost ([ d ], fun x -> current := None; x)
        | _ ->
            (match d with
             | C.TYPEDEF ((spec, ns), _) -> fields_in_spec spec; List.iter (note_typedef spec) ns
             | C.ONLYTYPEDEF (spec, _) -> fields_in_spec spec
             | C.DECDEF (_, (spec, decls), _) -> fields_in_spec spec; List.iter (fun (n, _) -> note spec n) decls
             | _ -> ());
            Cil.DoChildren
    end
  in
  ignore (Cabsvisit.visitCabsFile v file);
  (* the scope that decides name n where [rewrite] is: the function's when
     it declares n, the file's otherwise *)
  let scope_of n =
    match !current_function with
    | Some f -> (
        match Hashtbl.find_opt functions f with
        | Some sc when Hashtbl.mem sc.declared n -> sc
        | _ -> global)
    | None -> global
  in
  let has table n c = match Hashtbl.find_opt table n with Some l -> List.mem c l | None -> false in
  (* member f of a base that is a variable declared with known tags: the
     verdict among those tags' members; otherwise among all the file's *)
  let by_tags ~ptr b f c =
    let rec unparen e = match e.C.expr_node with C.PAREN e -> unparen e | _ -> e in
    match (unparen b).C.expr_node with
    | C.VARIABLE v -> (
        let sc = scope_of v in
        let tags, untagged = if ptr then (sc.ptr_tags, sc.ptr_untagged) else (sc.var_tags, sc.var_untagged) in
        match Hashtbl.find_opt tags v with
        | Some ts when (not (Hashtbl.mem untagged v)) && List.for_all (fun t -> Hashtbl.mem tag_fields t) ts ->
            List.exists (fun t -> has (Hashtbl.find tag_fields t) f c) ts
        | _ -> has fields f c)
    | _ -> has fields f c
  in
  let rec test c depth e =
    depth < 8
    &&
    match e.C.expr_node with
    | C.PAREN e -> test c depth e
    | C.UNARY (C.MEMOF, p) -> (
        let rec unparen e = match e.C.expr_node with C.PAREN e -> unparen e | _ -> e in
        match (unparen p).C.expr_node with C.UNARY (C.ADDROF, e) -> test c depth e | _ -> false)
    | C.MEMBEROF (b, f) -> by_tags ~ptr:false b f c
    | C.MEMBEROFPTR (b, f) -> by_tags ~ptr:true b f c
    | C.VARIABLE n -> (
        let sc = scope_of n in
        has sc.names n c || match Hashtbl.find_opt sc.typeofs n with Some e' -> test c (depth + 1) e' | None -> false)
    | _ -> false
  in
  (test Aggregate 0, test Pointer 0)

let uses_threads (file : C.file) =
  let found = ref false in
  let v =
    object
      inherit Cabsvisit.nopCabsVisitor

      method! vexpr e =
        (match e.C.expr_node with C.VARIABLE "pthread_create" -> found := true | _ -> ());
        Cil.DoChildren
    end
  in
  ignore (Cabsvisit.visitCabsFile v file);
  !found

let rewrite ((path, defs) as file : C.file) : C.file =
  read_count := 0;
  Hashtbl.reset unread_reasons;
  user_ok_used := false;
  memcpy_used := false;
  current_task_used := false;
  nondet_memory_used := false;
  current_task_spec :=
    List.find_map
      (function
        | _, C.DECDEF (_, (spec, decls), _)
          when List.exists (fun ((n, d, _, _), _) -> n = current_task_var && match d with C.PTR (_, C.JUSTBASE) -> true | _ -> false) decls ->
            Some (List.filter (function C.SpecStorage _ | C.SpecInline -> false | _ -> true) spec)
        | _ -> None)
      defs;
  let threads = uses_threads file in
  (let agg, ptr = type_tests file in
   may_be_aggregate := agg;
   may_be_pointer := ptr);
  let aborts = ref false and nondets = ref [] and regions = ref false in
  let v =
    object
      inherit Cabsvisit.nopCabsVisitor

      method! vdef d =
        match d with
        | C.FUNDEF (_, (_, (fname, _, _, _)), _, _, _) ->
            current_function := Some fname;
            Cil.ChangeDoChildrenPost ([ d ], fun x -> current_function := None; x)
        | _ -> Cil.DoChildren

      method! vstmt s =
        match s.C.stmt_node with
        | C.ASM (_, template, details, loc) -> (
            match read_statement loc template details with
            | o ->
                incr read_count;
                if o.aborts then aborts := true;
                List.iter (fun f -> if not (List.mem f !nondets) then nondets := f :: !nondets) o.nondets;
                let model =
                  if o.locked && threads then begin
                    regions := true;
                    (* the check first, so that [resolve] finds it *)
                    match o.stmts with
                    | c :: rest ->
                        (c :: computation loc (call loc "__VERIFIER_atomic_begin" []) :: rest)
                        @ [ computation loc (call loc "__VERIFIER_atomic_end" []) ]
                    | [] -> []
                  end
                  else o.stmts
                in
                Cil.ChangeTo [ if_ loc (var loc model_flag) (block loc model) (block loc [ s ]) ]
            | exception Unread reason ->
                Hashtbl.replace unread_reasons (key_of (fst loc)) reason;
                Cil.SkipChildren)
        | _ -> Cil.DoChildren
    end
  in
  let path, defs = Cabsvisit.visitCabsFile v (path, defs) in
  if !read_count = 0 then (path, defs)
  else
    let loc =
      match defs with
      | (_, (C.FUNDEF (_, _, _, l, _) | C.DECDEF (_, _, l) | C.TYPEDEF (_, l) | C.ONLYTYPEDEF (_, l))) :: _ -> l
      | _ -> (Filepos.unknown, Filepos.unknown)
    in
    let flag_decl =
      C.DECDEF (None, ([ C.SpecStorage C.EXTERN; C.SpecType C.Tint ], [ ((model_flag, C.JUSTBASE, [], loc), C.NO_INIT) ]), loc)
    in
    let nondet_spec = function
      | "__VERIFIER_nondet_uchar" -> [ C.SpecType C.Tunsigned; C.SpecType C.Tchar ]
      | "__VERIFIER_nondet_ushort" -> [ C.SpecType C.Tunsigned; C.SpecType C.Tshort ]
      | "__VERIFIER_nondet_uint" -> [ C.SpecType C.Tunsigned; C.SpecType C.Tint ]
      | _ -> [ C.SpecType C.Tunsigned; C.SpecType C.Tlong ]
    in
    let check_proto =
      let p = ([ C.SpecType C.Tint ], ("", C.JUSTBASE, [], loc)) in
      C.DECDEF
        ( None,
          ( [ C.SpecStorage C.EXTERN; C.SpecType C.Tvoid ],
            [ ((check_fun, C.PROTO (C.JUSTBASE, [ p ], [], false), [], loc), C.NO_INIT) ] ),
          loc )
    in
    let protos =
      [ flag_decl; check_proto ]
      @ (if !aborts then
           [ prototype loc [ C.SpecType C.Tvoid ] "abort";
             C.FUNDEF
               ( None,
                 ( [ C.SpecStorage C.STATIC; C.SpecType C.Tvoid ],
                   (bug_fun, C.PROTO (C.JUSTBASE, [ ([ C.SpecType C.Tvoid ], ("", C.JUSTBASE, [], loc)) ], [], false), [], loc) ),
                 { C.blabels = []; battrs = []; bstmts = [ computation loc (call loc "abort" []) ] },
                 loc,
                 loc ) ]
         else [])
      @ List.map (fun f -> prototype loc (nondet_spec f) f) !nondets
      @ (if !regions then
           [ prototype loc [ C.SpecType C.Tvoid ] "__VERIFIER_atomic_begin";
             prototype loc [ C.SpecType C.Tvoid ] "__VERIFIER_atomic_end" ]
         else [])
      @ (if !memcpy_used then
           (* the C library's, with size_t as the program's own *)
           [ C.DECDEF
               ( None,
                 ( [ C.SpecStorage C.EXTERN; C.SpecType C.Tvoid ],
                   [ ( ( "memcpy",
                         C.PTR
                           ( [],
                             C.PROTO
                               ( C.JUSTBASE,
                                 [ ([ C.SpecType C.Tvoid ], ("", C.PTR ([], C.JUSTBASE), [], loc));
                                   ([ C.SpecCV C.CV_CONST; C.SpecType C.Tvoid ], ("", C.PTR ([], C.JUSTBASE), [], loc));
                                   (typeof (sizeof loc (int_const loc "0")), ("", C.JUSTBASE, [], loc)) ],
                                 [],
                                 false ) ),
                         [],
                         loc ),
                       C.NO_INIT ) ] ),
                 loc ) ]
         else [])
      @ (if !user_ok_used then
           let p = ([ C.SpecType C.Tvoid ], ("", C.PTR ([], C.JUSTBASE), [], loc)) in
           [ C.DECDEF
               ( None,
                 ( [ C.SpecStorage C.EXTERN; C.SpecType C.Tint ],
                   [ ((user_ok_fun, C.PROTO (C.JUSTBASE, [ p ], [], false), [], loc), C.NO_INIT) ] ),
                 loc ) ]
         else [])
      @
      match (!current_task_used, !current_task_spec) with
      | true, Some spec ->
          [ C.DECDEF (None, (C.SpecStorage C.EXTERN :: spec, [ ((current_task_obj, C.JUSTBASE, [], loc), C.NO_INIT) ]), loc) ]
      | _ -> []
    in
    let protos =
      protos
      @
      if !nondet_memory_used || (!current_task_used && !current_task_spec <> None) then
            (* size_t, as the program's own declaration has it *)
          [ C.DECDEF
              ( None,
                ( [ C.SpecStorage C.EXTERN; C.SpecType C.Tvoid ],
                  [ ( ( "__VERIFIER_nondet_memory",
                        C.PROTO
                          ( C.JUSTBASE,
                            [ ([ C.SpecType C.Tvoid ], ("", C.PTR ([], C.JUSTBASE), [], loc));
                              (typeof (sizeof loc (int_const loc "0")), ("", C.JUSTBASE, [], loc)) ],
                            [],
                            false ),
                        [],
                        loc ),
                      C.NO_INIT ) ] ),
                loc ) ]
      else []
    in
    let defs =
      match (!current_task_used, !current_task_spec) with
      | true, Some spec ->
          (* the current task's contents are any (the harness does not
             build a task): written once, at the start of main *)
          let obj = var loc current_task_obj in
          let havoc =
            computation loc (call loc "__VERIFIER_nondet_memory" [ un loc C.ADDROF obj; sizeof loc obj ])
          in
          List.map
            (function
              | g, C.FUNDEF (sn, ((_, ("main", _, _, _)) as name), body, l1, l2) ->
                  (g, C.FUNDEF (sn, name, { body with C.bstmts = havoc :: body.C.bstmts }, l1, l2))
              | d -> d)
            defs
          @ [ (false, C.DECDEF (None, (spec, [ ((current_task_obj, C.JUSTBASE, [], loc), C.NO_INIT) ]), loc)) ]
      | _ -> defs
    in
    (path, List.map (fun d -> (false, d)) protos @ defs)

(* ---- the typed program ---- *)

open Cil_types

(* The check's argument, folded to a constant. *)
let check_holds (e : exp) =
  match Cil.constFoldToInt ~machdep:true e with
  | Some z -> not (Z.is_zero z)
  | None -> false

let rec first_check (b : block) =
  match b.bstmts with
  | { skind = Instr (Call (None, Var f, [ arg ], _)); _ } :: rest
    when f.vname = check_fun ->
      Some (arg, rest)
  | ({ skind = Block b'; _ } as s) :: rest -> (
      match first_check b' with
      | Some (arg, rest') ->
          Some (arg, { s with skind = Block { b' with bstmts = rest' } } :: rest)
      | None -> None)
  | _ -> None

(* The statements of [fd] reachable from its entry when a switch on a
   constant goes only to the case of that value (to [default], or past the
   switch, when no case has it), and an if on a constant only to the branch
   it takes.  The kernel's [xchg], [cmpxchg] and [xadd]
   macros switch on [sizeof] of the operand and write one statement per
   width; the statements for the other widths are never run. *)
let reachable_folding_switches (fd : fundec) =
  Cfg.clearCFGinfo ~clear_id:false fd;
  Cfg.cfgFun fd;
  let seen = Hashtbl.create 64 in
  let const e = Cil.constFoldToInt ~machdep:true e in
  let rec go (s : stmt) =
    if not (Hashtbl.mem seen s.sid) then begin
      Hashtbl.replace seen s.sid ();
      let next =
        match s.skind with
        | Switch (e, _, cases, _) -> (
            match const e with
            | None -> s.succs
            | Some v ->
                let matches (c : stmt) =
                  List.exists
                    (function Case (ce, _) -> (match const ce with Some z -> Z.equal z v | None -> true) | _ -> false)
                    c.labels
                in
                let is_default (c : stmt) = List.exists (function Default _ -> true | _ -> false) c.labels in
                match List.filter matches cases with
                | _ :: _ as l -> l
                | [] -> (
                    match List.filter is_default cases with
                    | _ :: _ as l -> l
                    | [] -> List.filter (fun x -> not (List.memq x cases)) s.succs))
        | If (c, then_, else_, _) -> (
            (* a condition on constants (old CIL lowers a switch into such
               ifs and gotos): the branch it takes *)
            let first (b : block) = match b.bstmts with x :: _ -> Some x | [] -> None in
            match const c with
            | None -> s.succs
            | Some v -> (
                let taken, other = if Z.is_zero v then (else_, then_) else (then_, else_) in
                match first taken with
                | Some x -> [ x ]
                | None -> (
                    match first other with
                    | Some y -> List.filter (fun x -> x != y) s.succs
                    | None -> s.succs)))
        | _ -> s.succs
      in
      List.iter go next
    end
  in
  (match fd.sbody.bstmts with first :: _ -> go first | [] -> ());
  fun (s : stmt) -> Hashtbl.mem seen s.sid

(* Choose, for each rewritten statement, its reading or the statement;
   remove the flag and the check.  A statement put back, or one never read
   (the kernel's [__put_user_X] in the default case of a switch on sizeof),
   that a switch on a constant never runs is removed (a skip).  Returns the
   readings kept and the statements put back. *)
let resolve () =
  let kept = ref 0 and back = ref 0 in
  let file = Ast.get () in
  (* the assembly statements put back, by function, and whether each was
     read (a statement never read keeps its own reason) *)
  let put_back : (fundec * stmt) list ref = ref [] in
  let never_read : (int, unit) Hashtbl.t = Hashtbl.create 8 in
  let current = ref None in
  let v =
    object
      inherit Visitor.frama_c_inplace

      method! vfunc fd =
        current := Some fd;
        Cil.DoChildren

      method! vstmt_aux s =
        match s.skind with
        | If ({ enode = Lval (Var f, NoOffset); _ }, then_, else_, _) when f.vname = model_flag ->
            let chosen =
              match first_check then_ with
              | Some (arg, rest) when check_holds arg ->
                  incr kept;
                  { then_ with bstmts = rest }
              | _ ->
                  let rec asm_stmts (b : block) =
                    List.concat_map
                      (fun (x : stmt) ->
                        match x.skind with
                        | Instr (Asm _) -> [ x ]
                        | Block b' -> asm_stmts b'
                        | _ -> [])
                      b.bstmts
                  in
                  (match !current with
                   | Some fd -> List.iter (fun a -> put_back := (fd, a) :: !put_back) (asm_stmts else_)
                   | None -> ());
                  else_
            in
            s.skind <- Block chosen;
            Cil.DoChildren
        | Instr (Asm (_, _, _, loc)) when Hashtbl.mem unread_reasons (key_of (fst loc)) ->
            (match !current with
             | Some fd ->
                 put_back := (fd, s) :: !put_back;
                 Hashtbl.replace never_read s.sid ()
             | None -> ());
            Cil.DoChildren
        | _ -> Cil.DoChildren
    end
  in
  if !read_count > 0 then begin
    Visitor.visitFramacFileSameGlobals v file;
    let fundecs = List.sort_uniq (fun (a : fundec) b -> compare a.svar.vid b.svar.vid) (List.map fst !put_back) in
    List.iter
      (fun fd ->
        let reached = reachable_folding_switches fd in
        List.iter
          (fun (fd', (a : stmt)) ->
            if fd' == fd then
              if reached a then begin
                if not (Hashtbl.mem never_read a.sid) then begin
                  incr back;
                  Hashtbl.replace unread_reasons (key_of (fst (Cil_datatype.Stmt.loc a)))
                    "the operand sizes do not fit the instructions"
                end
              end
              else begin
                (* the front end's assigns clauses of the statement go with
                   it: they name the objects as the input declared them *)
                let annots = ref [] in
                Annotations.iter_code_annot (fun e ca -> annots := (e, ca) :: !annots) a;
                List.iter (fun (e, ca) -> Annotations.remove_code_annot e a ca) !annots;
                a.skind <- Instr (Skip (Cil_datatype.Stmt.loc a))
              end)
          !put_back)
      fundecs;
    file.globals <-
      List.filter
        (function
          | GVarDecl (vi, _) when vi.vname = model_flag -> false
          | GFunDecl (_, vi, _) when vi.vname = check_fun -> false
          | _ -> true)
        file.globals;
    (* the untyped AST, which the source map reads, survives the change *)
    Ast.mark_as_changed ();
    UntypedAst.restore ()
  end;
  (!kept, !back)
