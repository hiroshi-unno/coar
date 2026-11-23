(* Models of external functions that take or return a pointer: those that
   read a program's input (fscanf and scanf with integer conversions, fgets,
   atoi, recv, connect and bind, with which the Juliet tasks read their
   data), the string and memory searches (memcmp, strncmp, strchr, strrchr,
   memchr), GCC's unsigned overflow builtins and __builtin_object_size,
   the verifier's __VERIFIER_nondet_memory, and libm's frexp and modf (and
   their float versions), which store a part of their result through a
   pointer.  Each takes or returns a pointer
   into the program's memory, which puts it outside the fragment: what an
   external function reads and writes through a pointer is unknown in
   general.  For these it is known, and the input they read is arbitrary.

   Before the fragment check, each call is replaced by a call to a function
   added to the program, written with the fragment's constructs and
   __VERIFIER_nondet_* draws.  The added functions are then transformed as any
   other: their reads and writes are reads and writes of the regions their
   pointers point into, checked in a safety mode, so a buffer smaller than
   what the call may write is the invalid dereference it is in the input.

   What each model does, for an arbitrary input (C11 7.21.6.2, 7.21.7.2,
   7.22.1.2; POSIX recv, connect, bind):

   - fscanf(stream, fmt, p1, ..., pk) and scanf(fmt, p1, ..., pk), where the
     format is a string literal whose conversions are d i u o x X with an
     optional length (hh h l ll j z t) and no width, possibly suppressed with
     *: returns some m in -1..k and stores an arbitrary value of its type
     through each of p1..pm (the first m conversions matched, the rest left
     as they are; -1 is end of input before the first conversion).  A value
     out of the type's range is undefined in C, so any value is a value C
     allows.  The stream is not read.
   - fgets(s, n, stream): for n <= 0 returns NULL and writes nothing (C does
     not define this case; glibc does the same).  Otherwise one of: NULL with
     the array unchanged (end of input before any character); NULL with
     s[0..n-1] arbitrary (a read error: C makes the contents indeterminate);
     or s, having written k arbitrary characters, 0 <= k <= n-1, and a 0
     after them.  The model allows a newline before the last character,
     which fgets does not produce: an over-approximation.
   - atoi(s): what C specifies, character by character: white space
     skipped, an optional sign, then decimal digits up to the first
     non-digit; a value int cannot represent is undefined in C, and the
     model returns an arbitrary int for it.
   - recv(fd, buf, len, flags): returns some r in -1..len and writes r
     arbitrary bytes from buf.
   - connect(fd, addr, len) and bind(fd, addr, len): return 0 or -1.  The
     address is not read: an address the kernel cannot read is an error
     (EFAULT, -1), not undefined behaviour.

   - memcmp(a, b, n): reads all n characters of both (C lets it), and
     returns the sign of the first difference as unsigned chars (-1, 0, 1:
     C fixes only the sign).
   - strncmp(a, b, n): reads up to the first difference, the first 0 or n
     characters, and returns the sign as memcmp does.
   - strchr(s, c), strrchr(s, c): read the string up to its 0 and return
     the first (last) position holding (char) c, the 0 included, or NULL.
   - memchr(s, c, n): reads up to the first character equal to
     (unsigned char) c, at most n, and returns its position or NULL.
   - __builtin_u{add,sub,mul}{,l,ll}_overflow(a, b, res): stores the result
     modulo 2^w through res and returns whether the mathematical one differs
     (for the multiplication: a != 0 and the stored result divided by a is
     not b).  Only with GCC's prototype: two operands of one unsigned type
     and a pointer to it.
   - __builtin_object_size(p, t), t a constant: (size_t)-1 for t 0 or 1, 0
     for t 2 or 3, the answers GCC gives for an object it cannot size, which
     it may give for any.
   - __VERIFIER_nondet_memory(p, n): writes n arbitrary bytes from p, by one
     draw per byte when n is a small constant.  Otherwise, when p points to
     integers (not _Bool) and the program creates no thread, the call is left
     for the transformation, which writes the cells of p's region as one
     range ([range_left]); in the remaining cases, by a loop.

   - frexp(x, e), frexpf(x, e) (C11 7.12.6.4): for x zero, infinite or a
     NaN, stores 0 through e and returns x (C leaves *e unspecified for the
     last two; glibc stores 0); otherwise stores the k and returns the m
     with x = m * 2^k and 0.5 <= |m| < 1.  Computed exactly on the IEEE 754
     encoding, through the output's reinterpretation functions
     (Fragment.float_bits_functions): the biased exponent field E of a
     normal x gives k = E - 1022 (binary64; E - 126 for binary32), and m is
     x with E replaced by 1022 (126).  A subnormal x is first multiplied by
     2^54 (2^25), which is exact and makes it normal, and k is lowered by
     54 (25).
   - modf(x, ip), modff(x, ip) (C11 7.12.6.12): stores trunc(x) through ip
     and returns copysign(x - trunc(x), x), or copysign(0, x) for an
     infinite x (told by its encoding, read as frexp's is).  For a finite x, x - trunc(x) is exact (its bits are x's
     fraction bits), and copysign gives the sign C requires of a zero
     fraction (modf(-3.0) is -0.0, while -3.0 - -3.0 is +0.0); a NaN gives
     a NaN for both.  trunc and copysign are libm functions without errno,
     which compilers make the corresponding instructions.

   - sprintf(s, fmt, ...) and snprintf(s, n, fmt, ...) (C11 7.21.6.1,
     7.21.6.5-6) with a string-literal format whose conversions are %s
     (with an optional constant precision), %c, d i u x X o (with a length
     modifier), each with an optional constant width and the flags - and 0,
     and %%: exactly, in every mode ([printf_conversions]).  The output is
     built character by character as the C library builds it: a %s reads
     its argument up to its 0 or the precision, an integer is converted to
     the length modifier's type and written in its base, most significant
     digit first.  sprintf writes every character and a 0; snprintf writes
     the first n - 1 and a 0 (nothing for n = 0); both return the length of
     the whole output.  So every read and write is the library's, and the
     memory-checking modes check them.
   - sprintf and snprintf with any other string-literal format without %n,
     outside the modes that check memory accesses: return some r >= 0 (the
     length of the full output), bounded by the most the format can print
     when every conversion has a bound ([format_bound]); write m arbitrary
     non-zero characters from s and a 0 after them, where m is r for
     sprintf and, for snprintf with n > 0, the smaller of r and n - 1 (n = 0
     writes nothing).  The arguments are not read, which is why the
     memory-checking modes keep such a call (and refuse it).  An encoding
     error, the one negative result, does not arise for the byte strings
     these programs print and is left out.

   - sscanf(str, fmt, p1, ..., pk): as scanf.  In the modes that check
     memory accesses the string is first read up to its 0 (C requires it
     to be a string); elsewhere it is not read.  Either way the stored
     values are arbitrary rather than those it spells.
   - strstr(h, n) (C11 7.24.5.7): the first position of h at which n's
     characters up to its 0 appear, h itself for an empty n, or NULL.  It
     reads h's characters from each position only while they match n's,
     so every read is inside h's string or n's.
   - strncat(d, s, n) (C11 7.24.3.2): reads d up to its 0, then copies s's
     characters until its 0 or n of them, and a 0 after them; returns d.
     It reads s no further than C lets it (s need not be a string when n is
     smaller than its length).
   - strcspn(s, r) (C11 7.24.5.3): the length of s's initial segment of
     characters not in r, reading s up to the first character in r or its
     0, and r, for each character of s read but its 0, up to that
     character's match or r's 0.
   - puts(s): reads s up to its 0 and returns some value >= 0 or EOF (-1)
     (C11 7.21.7.9: a write error is possible).
   - fopen(name, mode): reads both strings up to their 0, and returns NULL
     or the address of an object of type FILE of static storage duration
     (one per model, shared by every call of it), never allocated, so the
     memory-checking modes see no leak when it is not closed.  Only where
     FILE is a complete type (glibc's stdio.h defines it).  The program
     never looks into a FILE, and no model reads or writes one: the
     stream argument of the file functions below is not read, so a NULL or
     closed stream passed to them is not reported (an assumption: the
     programs read do not rely on the C library to fault on one).
   - fclose(f) and fseek(f, off, whence): 0 or -1; fgetc(f) (and getc):
     EOF (-1) or a value of unsigned char; feof(f), ferror(f): any int;
     ftell(f): any long >= -1.
   - fread(p, size, n, f) (C11 7.21.8.1): returns some r in 0..n and writes
     r * size arbitrary bytes from p.  The bytes of a partly read element,
     which C leaves indeterminate, are not written.
   - read(fd, buf, n) (POSIX): as recv.
   - __builtin_memcpy, __builtin_memmove, __builtin_memset: calls of memcpy,
     memmove and memset, which GCC makes of them; __builtin_memcmp: as
     memcmp.
   - __assert_fail(...), which glibc's assert calls when its condition is
     false: a call of abort (the message it prints is not modelled).
   - __builtin_prefetch(addr, ...): removed.  It is a hint to the cache with
     no effect on the program's state, and it does not fault on an invalid
     address (GCC's documentation of the builtin); its arguments, normalised
     into variables, have no side effect.

   Left as they are (and refused by the fragment check as before): a scanf
   format that is not a string literal or has another conversion (%s, %c,
   %f, %n, %[), a width, or arguments that do not match it; a scanf
   argument that does not point to an integer; in the memory-checking
   modes, a printf format the exact model does not cover. *)

open Cil_types

let loc0 = Fileloc.unknown

let rec strip_casts e = match e.enode with CastE (_, e') -> strip_casts e' | _ -> e

let literal_string e =
  match (strip_casts e).enode with
  | StartOf (Var vi, NoOffset) | AddrOf (Var vi, Index (_, NoOffset))
    when Ast_info.is_string_literal vi -> (
      match Globals.Vars.get_string_literal vi with Str s -> Some s | Wstr _ -> None)
  | _ -> None

(* The number of stored conversions of a scanf format, or None when it has
   anything but integer conversions without a width. *)
let scanf_conversions fmt =
  let n = String.length fmt in
  let rec go i k =
    if i >= n then Some k
    else if fmt.[i] <> '%' then go (i + 1) k
    else if i + 1 < n && fmt.[i + 1] = '%' then go (i + 2) k
    else begin
      let j = ref (i + 1) in
      let suppressed = !j < n && fmt.[!j] = '*' in
      if suppressed then incr j;
      if !j < n && fmt.[!j] >= '0' && fmt.[!j] <= '9' then None
      else begin
        while !j < n && String.contains "hljzt" fmt.[!j] do incr j done;
        if !j < n && String.contains "diuoxX" fmt.[!j] then go (!j + 1) (if suppressed then k else k + 1)
        else None
      end
    end
  in
  go 0 0

(* The integer kind of what a pointer argument points to. *)
let pointee_ikind e =
  match Ast_types.unroll_node (Cil.typeOf e) with
  | TPtr t -> (
      match Ast_types.unroll_node t with
      | TInt (IInt128 | IUInt128) -> None
      | TInt k -> Some k
      | TEnum ei -> Some ei.ekind
      | _ -> None)
  | _ -> None

(* The name suffix and type of the __VERIFIER_nondet_ function for a kind. *)
let nondet_of_ikind = function
  | IBool -> ("bool", Cil_const.boolType)
  | IChar | ISChar -> ("char", Cil_const.charType)
  | IUChar -> ("uchar", Cil_const.ucharType)
  | IShort -> ("short", Cil_const.shortType)
  | IUShort -> ("ushort", Cil_const.ushortType)
  | IInt -> ("int", Cil_const.intType)
  | IUInt -> ("uint", Cil_const.uintType)
  | ILong -> ("long", Cil_const.longType)
  | IULong -> ("ulong", Cil_const.ulongType)
  | ILongLong -> ("longlong", Cil_const.longLongType)
  | IULongLong -> ("ulonglong", Cil_const.ulongLongType)
  | IInt128 | IUInt128 -> invalid_arg "nondet_of_ikind"

let find_function file name =
  List.find_map
    (function
      | GFun (fd, _) when fd.svar.vname = name -> Some fd.svar
      | GFunDecl (_, vi, _) when vi.vname = name -> Some vi
      | _ -> None)
    file.globals

(* The most characters printf can print for the format [fmt] (a string
   literal) when [str_len i] gives the length of the i-th argument when it
   is a string literal, or [None] when some conversion has no bound: a %s
   of a string the program holds without a precision, a * width or
   precision, a floating conversion, %n (which also writes through a
   pointer, refused by the caller) or an unknown conversion.  The integer
   conversions are bounded by their widest value of the length modifier's
   type at 64 bits (ILP32's narrower long is under it), plus a sign or a
   0x prefix for the flags. *)
let format_bound ~str_len fmt =
  let n = String.length fmt in
  let exception Unbounded in
  let total = ref 0 and arg = ref 0 in
  let i = ref 0 in
  try
    while !i < n do
      if fmt.[!i] <> '%' then (incr total; incr i)
      else if !i + 1 < n && fmt.[!i + 1] = '%' then (incr total; i := !i + 2)
      else begin
        incr i;
        let flags = ref 0 in
        while !i < n && String.contains "-+ #0'" fmt.[!i] do incr flags; incr i done;
        let num () =
          if !i < n && fmt.[!i] = '*' then raise Unbounded;
          let st = !i in
          while !i < n && fmt.[!i] >= '0' && fmt.[!i] <= '9' do incr i done;
          if !i = st then None else Some (int_of_string (String.sub fmt st (!i - st)))
        in
        let width = num () in
        let prec = if !i < n && fmt.[!i] = '.' then (incr i; Some (Option.value (num ()) ~default:0)) else None in
        let st = !i in
        while !i < n && String.contains "hljzt" fmt.[!i] do incr i done;
        let len = String.sub fmt st (!i - st) in
        if !i >= n then raise Unbounded;
        let c = fmt.[!i] in
        incr i;
        let wide = match len with "" -> 0 | "h" -> 1 | "hh" -> 2 | _ -> 3 in
        let digits =
          match c with
          | 'd' | 'i' -> [| 11; 6; 4; 20 |].(wide)
          | 'u' -> [| 10; 5; 3; 20 |].(wide)
          | 'x' | 'X' -> [| 8; 4; 2; 16 |].(wide)
          | 'o' -> [| 11; 6; 3; 22 |].(wide)
          | 'c' -> 1
          | 'p' -> 18
          | 's' -> (
              match (str_len !arg, prec) with
              | Some l, Some p -> min l p
              | Some l, None -> l
              | None, Some p -> p
              | None, None -> raise Unbounded)
          | _ -> raise Unbounded
        in
        incr arg;
        let body = match prec with Some p when c <> 's' && c <> 'c' -> max p digits | _ -> digits in
        let body = body + (if c <> 's' && c <> 'c' && !flags > 0 then 2 else 0) in
        total := !total + max body (Option.value width ~default:0)
      end
    done;
    Some !total
  with Unbounded | Failure _ -> None

(* Whether a printf format has a %n conversion, which writes the count
   printed so far through its argument. *)
let writes_count fmt =
  let n = String.length fmt in
  let rec go i =
    if i >= n then false
    else if fmt.[i] <> '%' then go (i + 1)
    else if i + 1 < n && fmt.[i + 1] = '%' then go (i + 2)
    else
      let j = ref (i + 1) in
      while !j < n && String.contains "-+ #0'*.0123456789hljztL" fmt.[!j] do incr j done;
      (!j < n && fmt.[!j] = 'n') || go (!j + 1)
  in
  go 0

(* A printf conversion that [Printf_exact] writes exactly: a character of
   the format, %s with an optional constant precision, %c, or an integer
   conversion (d i u x X o) with the flags - and 0 and a length modifier,
   each with a constant width (0 for none).  [ity] is the type the argument
   is converted to by the length modifier. *)
type fconv =
  | Lit of char
  | FStr of int option * int * bool (* precision, width, left-justified *)
  | FChr of int * bool (* width, left-justified *)
  | FInt of { base : int; upper : bool; signed : bool; ity : typ; width : int; zero : bool; left : bool }

(* The conversions of a printf format, or None when it has one [fconv]
   does not cover (another flag, a * width or precision, a precision on
   anything but %s, a floating conversion, %p, %n). *)
let printf_conversions fmt =
  let n = String.length fmt in
  let exception Unsupported in
  let out = ref [] in
  let i = ref 0 in
  try
    while !i < n do
      if fmt.[!i] <> '%' then (out := Lit fmt.[!i] :: !out; incr i)
      else if !i + 1 < n && fmt.[!i + 1] = '%' then (out := Lit '%' :: !out; i := !i + 2)
      else begin
        incr i;
        let left = ref false and zero = ref false in
        while !i < n && (fmt.[!i] = '-' || fmt.[!i] = '0') do
          if fmt.[!i] = '-' then left := true else zero := true;
          incr i
        done;
        let num () =
          let st = !i in
          while !i < n && fmt.[!i] >= '0' && fmt.[!i] <= '9' do incr i done;
          if !i = st then None else Some (int_of_string (String.sub fmt st (!i - st)))
        in
        let width = Option.value (num ()) ~default:0 in
        let prec = if !i < n && fmt.[!i] = '.' then (incr i; Some (Option.value (num ()) ~default:0)) else None in
        let st = !i in
        while !i < n && String.contains "hljzt" fmt.[!i] do incr i done;
        let len = String.sub fmt st (!i - st) in
        if !i >= n then raise Unsupported;
        let c = fmt.[!i] in
        incr i;
        let conv =
          match c with
          | 's' -> FStr (prec, width, !left)
          | 'c' when prec = None && len = "" -> FChr (width, !left)
          | ('d' | 'i' | 'u' | 'x' | 'X' | 'o') when prec = None ->
              let signed = c = 'd' || c = 'i' in
              let ity =
                match (len, signed) with
                | "", true -> Cil_const.intType
                | "", false -> Cil_const.uintType
                | "hh", true -> Cil_const.scharType
                | "hh", false -> Cil_const.ucharType
                | "h", true -> Cil_const.shortType
                | "h", false -> Cil_const.ushortType
                | ("l" | "z" | "t"), true -> Cil_const.longType
                | ("l" | "z" | "t"), false -> Cil_const.ulongType
                | ("ll" | "j"), true -> Cil_const.longLongType
                | ("ll" | "j"), false -> Cil_const.ulongLongType
                | _ -> raise Unsupported
              in
              FInt { base = (match c with 'x' | 'X' -> 16 | 'o' -> 8 | _ -> 10); upper = c = 'X'; signed; ity;
                     width; zero = !zero && not !left; left = !left }
          | _ -> raise Unsupported
        in
        out := conv :: !out
      end
    done;
    Some (List.rev !out)
  with Unsupported | Failure _ -> None

let consumes = function Lit _ -> false | _ -> true

(* What a call becomes: the model's key (one added function per key) and
   the arguments the added function takes. *)
type plan =
  | Scanf of ikind list * exp list (* the pointees' kinds, the pointers *)
  | Fgets of exp * exp (* s, n *)
  | Atoi of exp
  | Recv of ikind * exp * exp (* the element kind, buf, len *)
  | Connect
  | Nondet_memory of ikind * exp * exp (* the element kind, p, n *)
  | Object_size of int (* the value: -1 or 0 *)
  | Unsigned_overflow of binop * string * exp * exp * exp (* op, name, a, b, res *)
  | Memcmp of ikind * ikind * exp * exp * exp
  | Strncmp of exp * exp * exp
  | Strchr of bool * exp * exp (* the last occurrence (strrchr), s, c *)
  | Memchr of ikind * exp * exp * exp
  | Frexp of fkind * exp * exp (* the kind, x, e *)
  | Modf of fkind * exp * exp (* the kind, x, ip *)
  | Sprintf of exp * exp option * int option (* s, snprintf's n, the bound *)
  | Removed (* a call with no effect, dropped *)
  | Strstr of exp * exp
  | Fopen of typ * exp * exp (* the FILE type, name, mode *)
  | Printf_exact of int * exp * exp option * fconv list * exp list
    (* a number of its own, s, snprintf's n, the conversions, their arguments *)
  | Strncat of exp * exp * exp
  | Strcspn of exp * exp
  | Puts of exp
  | Sscanf_read of exp * ikind list * exp list (* str, the pointees' kinds, the pointers *)
  | File_result of string (* fclose, fgetc, feof, ferror, fseek, ftell: the name *)
  | Fread of ikind * exp * exp * exp (* the element kind, ptr, size, n *)
  | Renamed of string (* a call of a GCC builtin made a call of the library function *)
  | Abort (* __assert_fail: a call of abort *)

(* The count of a __VERIFIER_nondet_memory call when it is a constant of at
   most [nondet_memory_unroll_limit]: such a call gets a helper of its own
   whose body is one draw per byte, with no loop.  A loop of a constant number
   of draws is the same function, but a solver has to summarise it: proving
   that an error after it is reachable then needs a path through the loop
   with the drawn bytes carried in an array, which the existential side of
   the fixpoint solver did not find on a four-byte enum or an eight-byte
   struct in 45 s, while the unrolled body is a straight-line choice.  The
   limit keeps the helper's size bounded for large buffers, which keep the
   loop. *)
let nondet_memory_unroll_limit = 64

let constant_count n =
  match Cil.isInteger (Cil.constFold true n) with
  | Some z when Z.geq z Z.zero && Z.leq z (Z.of_int nondet_memory_unroll_limit) -> Some (Z.to_int z)
  | _ -> None

(* Whether a __VERIFIER_nondet_memory(p, n) call is left for the
   transformation rather than replaced by a model here: its count is not a
   small constant, p points to integer cells (an integer or enum other than
   _Bool, or an array of them), and the program creates no thread.  The
   transformation writes such a call as one function over the range of
   cells of p's region, named after the region array, which a downstream
   reading the output's IR translates as one update of the array over the
   whole range, with no loop: a verifier then chooses the range's contents at
   once instead of summarising a loop that draws them one by one.  Every
   value of an integer type's bytes is a value of the type, so arbitrary
   cells are arbitrary bytes.  A _Bool, a pointer, a float or a structure
   cell is not (or holds more than integers), and a model that writes a
   region of the program in a threaded program must be one the data-race
   instrumentation can check access by access: those keep the loop. *)
let range_left ~threads p n =
  let rec integer_cells t =
    match Ast_types.unroll_node t with
    | TInt (IBool | IInt128 | IUInt128) -> false
    | TInt _ | TEnum _ -> true
    | TArray (e, _) -> integer_cells e
    | _ -> false
  in
  (not threads)
  && constant_count n = None
  && match Ast_types.unroll_node (Cil.typeOf (strip_casts p)) with
     | TPtr t -> integer_cells t
     | _ -> false

let key = function
  | Scanf (ks, _) -> "scanf:" ^ String.concat "," (List.map (fun k -> fst (nondet_of_ikind k)) ks)
  | Fgets _ -> "fgets"
  | Atoi _ -> "atoi"
  | Recv (k, _, _) -> "recv:" ^ fst (nondet_of_ikind k)
  | Connect -> "connect"
  | Nondet_memory (k, _, n) -> (
      "nondet_memory:" ^ fst (nondet_of_ikind k)
      ^ match constant_count n with Some c -> ":" ^ string_of_int c | None -> "")
  | Object_size v -> "object_size:" ^ string_of_int v
  | Unsigned_overflow (_, name, _, _, _) -> name
  | Memcmp (ka, kb, _, _, _) -> "memcmp:" ^ fst (nondet_of_ikind ka) ^ "," ^ fst (nondet_of_ikind kb)
  | Strncmp _ -> "strncmp"
  | Strchr (last, _, _) -> if last then "strrchr" else "strchr"
  | Memchr (k, _, _, _) -> "memchr:" ^ fst (nondet_of_ikind k)
  | Frexp (k, _, _) -> if k = FFloat then "frexpf" else "frexp"
  | Modf (k, _, _) -> if k = FFloat then "modff" else "modf"
  | Removed -> "removed"
  | Strstr _ -> "strstr"
  | Fopen _ -> "fopen"
  | Printf_exact (id, _, _, _, _) -> "printf_exact:" ^ string_of_int id
  | Strncat _ -> "strncat"
  | Strcspn _ -> "strcspn"
  | Puts _ -> "puts"
  | Sscanf_read (_, ks, _) -> "sscanf:" ^ String.concat "," (List.map (fun k -> fst (nondet_of_ikind k)) ks)
  | File_result name -> "file:" ^ name
  | Fread (k, _, _, _) -> "fread:" ^ fst (nondet_of_ikind k)
  | Renamed name -> "renamed:" ^ name
  | Abort -> "abort"
  | Sprintf (_, n, b) ->
      (if n = None then "sprintf" else "snprintf")
      ^ match b with Some b -> ":" ^ string_of_int b | None -> ""

(* recv's buffer as a pointer to its characters: the address of a character
   array is the array's start, a pointer to characters is kept, anything
   else is read as bytes. *)
let recv_buffer e =
  let e' = strip_casts e in
  let char_kind t =
    match Ast_types.unroll_node t with
    | TInt ((IChar | ISChar | IUChar) as k) -> Some k
    | _ -> None
  in
  match Ast_types.unroll_node (Cil.typeOf e') with
  | TPtr t -> (
      match (Ast_types.unroll_node t, e'.enode) with
      | TArray (et, _), AddrOf lv when char_kind et <> None ->
          ((match char_kind et with Some k -> k | None -> IChar), Cil.new_exp ~loc:e'.eloc (StartOf lv))
      | _ -> (
          match char_kind t with
          | Some k -> (k, e')
          | None -> (IUChar, Cil.mkCast ~newt:Cil_const.ucharPtrType e')))
  | _ -> (IUChar, Cil.mkCast ~newt:Cil_const.ucharPtrType e)

(* The operation of a GCC unsigned overflow builtin
   (__builtin_u{add,sub,mul}{,l,ll}_overflow). *)
let unsigned_overflow_op name =
  let ops = [ ("add", PlusA); ("sub", MinusA); ("mul", Mult) ] in
  List.find_map
    (fun (o, op) ->
      if List.exists
           (fun w -> name = Printf.sprintf "__builtin_u%s%s_overflow" o w)
           [ ""; "l"; "ll" ]
      then Some op
      else None)
    ops

let printf_sites = ref 0

let start_run () = printf_sites := 0

let plan_of ?(threads = true) ?(checks_memory = true) f args =
  if Fragment.is_defined f then None
  else
    let exact_printf () =
      let s, n, fmt, rest =
        match (f.vname, args) with
        | "sprintf", s :: fmt :: rest -> (Some s, None, Some fmt, rest)
        | "snprintf", s :: n :: fmt :: rest -> (Some s, Some n, Some fmt, rest)
        | _ -> (None, None, None, [])
      in
      match (s, match Option.map literal_string fmt with Some (Some t) -> printf_conversions t | _ -> None) with
      | Some s, Some cs when List.length (List.filter consumes cs) = List.length rest ->
          Some (Printf_exact (0, s, n, cs, rest))
      | _ -> None
    in
    let file_ok () =
      match Ast_types.unroll_node f.vtype with
      | TFun (r, _, _) -> (
          match Ast_types.unroll_node r with
          | TPtr t when Cil.isCompleteType t -> Some t
          | _ -> None)
      | _ -> None
    in
    match (f.vname, args) with
    | ("sprintf" | "snprintf"), _ when exact_printf () <> None -> exact_printf ()
    | ("fscanf" | "__isoc99_fscanf"), _ :: fmt :: ps | ("scanf" | "__isoc99_scanf"), fmt :: ps -> (
        match match literal_string fmt with Some t -> scanf_conversions t | None -> None with
        | Some k when k = List.length ps -> (
            let ks = List.map pointee_ikind ps in
            if List.for_all Option.is_some ks then
              Some (Scanf (List.filter_map (fun k -> k) ks, ps))
            else None)
        | _ -> None)
    | ("sprintf" | "snprintf"), _ when not checks_memory -> (
        let s, n, fmt, rest =
          match (f.vname, args) with
          | "sprintf", s :: fmt :: rest -> (Some s, None, Some fmt, rest)
          | "snprintf", s :: n :: fmt :: rest -> (Some s, Some n, Some fmt, rest)
          | _ -> (None, None, None, [])
        in
        match (s, match fmt with Some e -> literal_string e | None -> None) with
        | Some s, Some text when not (writes_count text) ->
            let str_len i =
              match List.nth_opt rest i with
              | Some a -> Option.map String.length (literal_string a)
              | None -> None
            in
            Some (Sprintf (s, n, format_bound ~str_len text))
        | _ -> None)
    | ("sscanf" | "__isoc99_sscanf"), str :: fmt :: ps when checks_memory -> (
        match match literal_string fmt with Some t -> scanf_conversions t | None -> None with
        | Some k when k = List.length ps ->
            let ks = List.map pointee_ikind ps in
            if List.for_all Option.is_some ks then Some (Sscanf_read (str, List.filter_map (fun k -> k) ks, ps))
            else None
        | _ -> None)
    | ("sscanf" | "__isoc99_sscanf"), _ :: fmt :: ps when not checks_memory -> (
        match match literal_string fmt with Some t -> scanf_conversions t | None -> None with
        | Some k when k = List.length ps ->
            let ks = List.map pointee_ikind ps in
            if List.for_all Option.is_some ks then Some (Scanf (List.filter_map (fun k -> k) ks, ps)) else None
        | _ -> None)
    | "__builtin_prefetch", _ :: _ -> Some Removed
    | "strstr", [ h; n ] -> Some (Strstr (h, n))
    | "fopen", [ name; mode ] -> Option.map (fun t -> Fopen (t, name, mode)) (file_ok ())
    | "strncat", [ d; src; n ] -> Some (Strncat (d, src, n))
    | "strcspn", [ a; r ] -> Some (Strcspn (a, r))
    | "puts", [ a ] -> Some (Puts a)
    | ("fclose" | "fgetc" | "getc" | "_IO_getc" | "feof" | "ferror" | "ftell"), [ _ ]
    | "fseek", [ _; _; _ ] ->
        Some (File_result (match f.vname with "getc" | "_IO_getc" -> "fgetc" | n -> n))
    | "fread", [ p; size; n; _ ] ->
        let k, b = recv_buffer p in
        Some (Fread (k, b, size, n))
    | "read", [ _; buf; n ] ->
        let k, b = recv_buffer buf in
        Some (Recv (k, b, n))
    | ("__builtin_memcpy" | "__builtin_memmove" | "__builtin_memset"), _ ->
        Some (Renamed (String.sub f.vname 10 (String.length f.vname - 10)))
    | "__assert_fail", _ -> Some Abort
    | "fgets", [ s; n; _ ] -> Some (Fgets (s, n))
    | "atoi", [ s ] -> Some (Atoi s)
    | "recv", [ _; buf; len; _ ] ->
        let k, b = recv_buffer buf in
        Some (Recv (k, b, len))
    | ("connect" | "bind"), [ _; _; _ ] -> Some Connect
    | "__VERIFIER_nondet_memory", [ p; n ] when range_left ~threads p n -> None
    | "__VERIFIER_nondet_memory", [ p; n ] ->
        let k, b = recv_buffer p in
        Some (Nondet_memory (k, b, n))
    | "__builtin_object_size", [ _; t ] -> (
        match Cil.isInteger (Cil.constFold true t) with
        | Some z when Z.equal z Z.zero || Z.equal z Z.one -> Some (Object_size (-1))
        | Some z when Z.equal z (Z.of_int 2) || Z.equal z (Z.of_int 3) -> Some (Object_size 0)
        | _ -> None)
    | name, [ a; b; r ] when unsigned_overflow_op name <> None -> (
        (* only with the prototype GCC gives them: two operands of one
           unsigned type and a pointer to it *)
        let unsigned t = match Ast_types.unroll_node t with TInt k -> not (Cil.isSigned k) | _ -> false in
        match (unsigned_overflow_op name, Ast_types.unroll_node f.vtype) with
        | Some op, TFun (_, Some [ (_, ta, _); (_, tb, _); (_, tr, _) ], false)
          when unsigned ta
               && Cil_datatype.Typ.equal (Ast_types.unroll_deep ta) (Ast_types.unroll_deep tb)
               && (match Ast_types.unroll_node tr with
                   | TPtr t -> TypeNorm.same t ta
                   | _ -> false) ->
            Some (Unsigned_overflow (op, name, a, b, r))
        | _ -> None)
    | ("memcmp" | "__builtin_memcmp"), [ a; b; n ] ->
        let ka, a' = recv_buffer a and kb, b' = recv_buffer b in
        Some (Memcmp (ka, kb, a', b', n))
    | "strncmp", [ a; b; n ] -> Some (Strncmp (a, b, n))
    | "strchr", [ s; c ] -> Some (Strchr (false, s, c))
    | "strrchr", [ s; c ] -> Some (Strchr (true, s, c))
    | "memchr", [ p; c; n ] ->
        let k, b = recv_buffer p in
        Some (Memchr (k, b, c, n))
    | (("frexp" | "frexpf" | "modf" | "modff") as name), [ x; p ] -> (
        (* only with the C library's prototype *)
        let fk, pointee =
          match name with
          | "frexp" -> (FDouble, Cil_const.intType)
          | "frexpf" -> (FFloat, Cil_const.intType)
          | "modf" -> (FDouble, Cil_const.doubleType)
          | _ -> (FFloat, Cil_const.floatType)
        in
        let same = TypeNorm.same in
        match Ast_types.unroll_node f.vtype with
        | TFun (r, Some [ (_, tx, _); (_, tp, _) ], false)
          when same r (Cil_const.mk_tfloat fk) && same tx (Cil_const.mk_tfloat fk)
               && same tp (Cil_const.mk_tptr pointee) ->
            if String.starts_with ~prefix:"frexp" name then Some (Frexp (fk, x, p)) else Some (Modf (fk, x, p))
        | _ -> None)
    | _ -> None

(* Statement and expression builders for the added functions. *)
let stmt i = Cil.mkStmtOneInstr ~valid_sid:true i
let set lv e = stmt (Set (lv, Cil.mkCast ~newt:(Cil.typeOfLval lv) e, loc0))
let call r f args = stmt (Call (r, Var f, args, loc0))
let ret e = Cil.mkStmt ~valid_sid:true (Return (e, loc0))
let if_ c th el = Cil.mkStmt ~valid_sid:true (If (c, Cil.mkBlock th, Cil.mkBlock el, loc0))
let bin op a b = Cil.mkBinOp_exn ~loc:loc0 op a b
let int n = Cil.integer ~loc:loc0 n
let ev = Cil.evar ~loc:loc0
let deref p = Cil.new_exp ~loc:loc0 (Lval (Mem p, NoOffset))
let at p i =
  Cil.mkMem ~addr:(Cil.new_exp ~loc:loc0 (BinOp (PlusPI, p, i, Cil.typeOf p))) ~off:NoOffset
let while_ guard body =
  Cil.mkStmt ~valid_sid:true (Block (Cil.mkBlock (Cil.mkWhile ~guard ~body ())))
(* Conditions with && and || written as nested ifs: the later phases read
   normalised C, in which no expression holds a logical operator. The
   branches are thunks, since a statement may appear only once. *)
type cond = A of exp | And of cond * cond | Or of cond * cond

let rec if_b c th el =
  match c with
  | A e -> [ if_ e (th ()) (el ()) ]
  | And (x, y) -> if_b x (fun () -> if_b y th el) el
  | Or (x, y) -> if_b x th (fun () -> if_b y th el)

let while_b c body =
  while_ (int 1)
    (if_b c (fun () -> []) (fun () -> [ Cil.mkStmt ~valid_sid:true (Break loc0) ]) @ body)

(* [checks_memory]: the action checks the program's memory accesses
   (memory-safety, memory-cleanup), in which a model must read and write
   exactly what the function does. *)
let run ?(checks_memory = true) () =
  start_run ();
  let file = Ast.get () in
  (* 1: the calls to replace, by statement *)
  let plans = Hashtbl.create 8 in
  let threads = Pthread.creates_threads file in
  let collect =
    object (self)
      inherit Visitor.frama_c_inplace

      method! vinst i =
        (match i with
         | Call (_, Var f, args, _) | Local_init (_, ConsInit (f, args, Plain_func), _) -> (
             match plan_of ~threads ~checks_memory f args with
             | Some p ->
                 let p =
                   match p with
                   | Printf_exact (_, s, n, cs, rest) ->
                       incr printf_sites;
                       Printf_exact (!printf_sites, s, n, cs, rest)
                   | p -> p
                 in
                 Option.iter (fun st -> Hashtbl.replace plans st.sid (f, p)) self#current_stmt
             | None -> ())
         | _ -> ());
        Cil.SkipChildren
    end
  in
  Visitor.visitFramacFileSameGlobals collect file;
  if Hashtbl.length plans = 0 then 0
  else begin
    (* 2: the added functions, one per key, with the nondet declarations
       they call *)
    (* the globals added, in reverse order: each nondet declaration before
       the first added function that calls it *)
    let added = ref [] in
    let given = Hashtbl.create 8 in
    let fresh base =
      let rec go k =
        let n = Defunc.fresh_global_name file (if k = 0 then base else Printf.sprintf "%s_%d" base k) in
        if Hashtbl.mem given n then go (k + 1) else (Hashtbl.replace given n (); n)
      in
      go 0
    in
    let nondets = Hashtbl.create 8 in
    (* A function of the input that an added function calls.  The added
       globals go before the input's first function declaration or
       definition, so the input's own declaration of it comes later in the
       output: without a declaration of its own ahead of the added functions,
       the printed C calls it undeclared, and a C99 compiler then rejects the
       input's later prototype as conflicting with the implicit [int]
       declaration (a program that declares __VERIFIER_nondet_uchar after
       its type definitions and calls __VERIFIER_nondet_memory). *)
    let redeclare vi =
      added := GFunDecl (Cil.empty_funspec (), vi, loc0) :: !added;
      vi
    in
    let nondet k =
      let suffix, t = nondet_of_ikind k in
      let name = "__VERIFIER_nondet_" ^ suffix in
      match Hashtbl.find_opt nondets name with
      | Some vi -> vi
      | None ->
          let vi =
            match find_function file name with
            | Some vi -> redeclare vi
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
    (* the function [name] of the input, declared with the given type when
       there is none *)
    let extern name ret params =
      match Hashtbl.find_opt nondets name with
      | Some vi -> vi
      | None ->
          let vi =
            match find_function file name with
            | Some vi -> redeclare vi
            | None ->
                let ft = Cil_const.mk_tfun ret (Some (List.map (fun (n, t) -> (n, t, [])) params)) false in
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
    (* draws a value of kind [k] into [lv] *)
    let draws = ref 0 in
    let draw fd k lv =
      let _, t = nondet_of_ikind k in
      incr draws;
      let tmp = Cil.makeLocalVar fd (Printf.sprintf "nd%d" !draws) t in
      [ call (Some (Cil.var tmp)) (nondet k) []; set lv (ev tmp) ]
    in
    (* scanf's model: some m in -1..k, an arbitrary value through each of
       the first m pointers *)
    let scanf_body fd ks ps rty =
      let m = Cil.makeLocalVar fd "m" Cil_const.intType in
      let k = List.length ks in
      [ call (Some (Cil.var m)) (nondet IInt) [];
        if_ (bin Lt (ev m) (int (-1))) [ set (Cil.var m) (int (-1)) ] [];
        if_ (bin Gt (ev m) (int k)) [ set (Cil.var m) (int (-1)) ] [] ]
      @ List.concat
          (List.mapi
             (fun i (kd, pv) ->
               [ if_ (bin Ge (ev m) (int (i + 1))) (draw fd kd (Cil.mkMem ~addr:(ev pv) ~off:NoOffset)) [] ])
             (List.combine ks ps))
      @ [ ret (Some (Cil.mkCast ~newt:rty (ev m))) ]
    in
    (* reads the string [p] up to its 0, leaving its length in [i] *)
    let string_end i p =
      [ set (Cil.var i) (int 0);
        while_ (bin Ne (Cil.new_exp ~loc:loc0 (Lval (at (ev p) (ev i)))) (int 0))
          [ set (Cil.var i) (bin PlusA (ev i) (int 1)) ] ]
    in
    let helpers = Hashtbl.create 8 in
    let helper (f : varinfo) p =
      let k = key p in
      match Hashtbl.find_opt helpers k with
      | Some vi -> vi
      | None ->
          let rty =
            match Ast_types.unroll_node f.vtype with
            | TFun (r, _, _) -> Ast_types.unroll_deep r
            | _ -> Cil_const.intType
          in
          let base =
            match p with
            | Scanf _ -> "__p2a_scanf"
            | Fgets _ -> "__p2a_fgets"
            | Atoi _ -> "__p2a_atoi"
            | Recv _ -> "__p2a_recv"
            | Connect -> "__p2a_connect"
            | Nondet_memory _ -> "__p2a_nondet_memory"
            | Object_size _ -> "__p2a_object_size"
            | Unsigned_overflow (op, _, _, _, _) ->
                "__p2a_u" ^ (match op with PlusA -> "add" | MinusA -> "sub" | _ -> "mul") ^ "_overflow"
            | Memcmp _ -> "__p2a_memcmp"
            | Strncmp _ -> "__p2a_strncmp"
            | Strchr (last, _, _) -> if last then "__p2a_strrchr" else "__p2a_strchr"
            | Memchr _ -> "__p2a_memchr"
            | Frexp (k, _, _) -> if k = FFloat then "__p2a_frexpf" else "__p2a_frexp"
            | Modf (k, _, _) -> if k = FFloat then "__p2a_modff" else "__p2a_modf"
            | Sprintf (_, n, _) -> if n = None then "__p2a_sprintf" else "__p2a_snprintf"
            | Removed -> invalid_arg "LibModels.helper: a removed call has no model"
            | Strstr _ -> "__p2a_strstr"
            | Fopen _ -> "__p2a_fopen"
            | Printf_exact (_, _, n, _, _) -> if n = None then "__p2a_sprintf" else "__p2a_snprintf"
            | Strncat _ -> "__p2a_strncat"
            | Strcspn _ -> "__p2a_strcspn"
            | Puts _ -> "__p2a_puts"
            | Sscanf_read _ -> "__p2a_sscanf"
            | File_result name -> "__p2a_" ^ name
            | Fread _ -> "__p2a_fread"
            | Renamed _ | Abort -> invalid_arg "LibModels.helper: a renamed call has no model"
          in
          let fd = Cil.emptyFunction (fresh base) in
          let formals =
            match p with
            | Scanf (ks, _) ->
                List.mapi
                  (fun i k -> (Printf.sprintf "p%d" (i + 1), Cil_const.mk_tptr (snd (nondet_of_ikind k))))
                  ks
            | Fgets _ -> [ ("s", Cil_const.charPtrType); ("n", Cil_const.intType) ]
            | Atoi _ -> [ ("s", Cil_const.charConstPtrType) ]
            | Recv (k, _, len) ->
                [ ("buf", Cil_const.mk_tptr (snd (nondet_of_ikind k)));
                  ("len", Ast_types.unroll_deep (Cil.typeOf len)) ]
            | Connect | Object_size _ -> []
            | Nondet_memory (k, _, n) ->
                [ ("p", Cil_const.mk_tptr (snd (nondet_of_ikind k)));
                  ("n", Ast_types.unroll_deep (Cil.typeOf n)) ]
            | Unsigned_overflow _ -> (
                match Ast_types.unroll_node f.vtype with
                | TFun (_, Some [ (_, ta, _); (_, tb, _); (_, tr, _) ], _) ->
                    [ ("a", Ast_types.unroll_deep ta); ("b", Ast_types.unroll_deep tb);
                      ("res", Ast_types.unroll_deep tr) ]
                | _ -> invalid_arg "unsigned overflow builtin without a prototype")
            | Memcmp (ka, kb, _, _, n) ->
                [ ("a", Cil_const.mk_tptr (snd (nondet_of_ikind ka)));
                  ("b", Cil_const.mk_tptr (snd (nondet_of_ikind kb)));
                  ("n", Ast_types.unroll_deep (Cil.typeOf n)) ]
            | Strncmp (_, _, n) ->
                [ ("a", Cil_const.charConstPtrType); ("b", Cil_const.charConstPtrType);
                  ("n", Ast_types.unroll_deep (Cil.typeOf n)) ]
            | Strchr _ -> [ ("s", Cil_const.charConstPtrType); ("c", Cil_const.intType) ]
            | Memchr (k, _, _, n) ->
                [ ("s", Cil_const.mk_tptr (snd (nondet_of_ikind k))); ("c", Cil_const.intType);
                  ("n", Ast_types.unroll_deep (Cil.typeOf n)) ]
            | Frexp (k, _, _) -> [ ("x", Cil_const.mk_tfloat k); ("e", Cil_const.intPtrType) ]
            | Modf (k, _, _) ->
                [ ("x", Cil_const.mk_tfloat k); ("ip", Cil_const.mk_tptr (Cil_const.mk_tfloat k)) ]
            | Sprintf (_, n, _) ->
                ("s", Cil_const.charPtrType)
                :: (match n with Some n -> [ ("n", Ast_types.unroll_deep (Cil.typeOf n)) ] | None -> [])
            | Removed | Renamed _ | Abort -> []
            | Fopen _ -> [ ("name", Cil_const.charConstPtrType); ("mode", Cil_const.charConstPtrType) ]
            | Strstr _ -> [ ("h", Cil_const.charConstPtrType); ("n", Cil_const.charConstPtrType) ]
            | Printf_exact (_, _, n, cs, _) ->
                (("s", Cil_const.charPtrType)
                 :: (match n with Some n -> [ ("n", Ast_types.unroll_deep (Cil.typeOf n)) ] | None -> []))
                @ List.concat
                    (List.mapi
                       (fun i c ->
                         let a = Printf.sprintf "a%d" i in
                         match c with
                         | Lit _ -> []
                         | FStr _ -> [ (a, Cil_const.charConstPtrType) ]
                         | FChr _ -> [ (a, Cil_const.intType) ]
                         | FInt { ity; _ } -> [ (a, ity) ])
                       cs)
            | Strncat (_, _, n) ->
                [ ("d", Cil_const.charPtrType); ("src", Cil_const.charConstPtrType);
                  ("n", Ast_types.unroll_deep (Cil.typeOf n)) ]
            | Strcspn _ -> [ ("a", Cil_const.charConstPtrType); ("r", Cil_const.charConstPtrType) ]
            | Puts _ -> [ ("a", Cil_const.charConstPtrType) ]
            | Sscanf_read (_, ks, _) ->
                ("str", Cil_const.charConstPtrType)
                :: List.mapi
                     (fun i k -> (Printf.sprintf "p%d" (i + 1), Cil_const.mk_tptr (snd (nondet_of_ikind k))))
                     ks
            | File_result _ -> []
            | Fread (k, _, size, n) ->
                [ ("p", Cil_const.mk_tptr (snd (nondet_of_ikind k)));
                  ("size", Ast_types.unroll_deep (Cil.typeOf size)); ("n", Ast_types.unroll_deep (Cil.typeOf n)) ]
          in
          Cil.update_var_type fd.svar
            (Cil_const.mk_tfun rty (Some (List.map (fun (n, t) -> (n, t, [])) formals)) false);
          let fv = List.map (fun (n, t) -> Cil.makeFormalVar fd n t) formals in
          let local n t = Cil.makeLocalVar fd n t in
          let body =
            match (p, fv) with
            | Scanf (ks, _), ps -> scanf_body fd ks ps rty
            | Fgets _, [ s; n ] ->
                let null = Cil.mkCast ~newt:rty (int 0) in
                let c = local "c" Cil_const.intType and kk = local "k" Cil_const.intType in
                (* the [upto] characters from [s] get arbitrary values.  In a
                   program that creates no thread, as one range write
                   (__VERIFIER_nondet_memory, which the transformation turns
                   into one update of the region's cells, as for the calls
                   [range_left] leaves): every value of a char cell is a
                   character, so the same writes as one draw per character,
                   with no loop for a verifier to summarise.  With threads,
                   one draw per character in a loop, which the data-race
                   instrumentation checks access by access. *)
                let fill upto =
                  if not threads then
                    let size_t = Machine.sizeof_type () in
                    let nm =
                      extern "__VERIFIER_nondet_memory" Cil_const.voidType
                        [ ("p", Cil_const.voidPtrType); ("n", size_t) ]
                    in
                    [ call None nm [ ev s; Cil.mkCast ~newt:size_t upto ] ]
                  else
                    let i = local "i" Cil_const.intType in
                    [ set (Cil.var i) (int 0);
                      while_ (bin Lt (ev i) upto)
                        (draw fd IChar (at (ev s) (ev i)) @ [ set (Cil.var i) (bin PlusA (ev i) (int 1)) ]) ]
                in
                let res = local "res" rty in
                (* one return, as Frama-C's normalisation gives every function *)
                [ set (Cil.var res) null;
                  if_ (bin Gt (ev n) (int 0))
                    [ call (Some (Cil.var c)) (nondet IInt) [];
                      (* 0: end of input before any character, nothing written *)
                      if_ (bin Eq (ev c) (int 0)) []
                        [ if_ (bin Eq (ev c) (int 1))
                            (* a read error: the contents indeterminate *)
                            (fill (ev n))
                            ([ call (Some (Cil.var kk)) (nondet IInt) [];
                               if_ (bin Lt (ev kk) (int 0)) [ set (Cil.var kk) (int 0) ] [];
                               if_ (bin Gt (ev kk) (bin MinusA (ev n) (int 1))) [ set (Cil.var kk) (int 0) ] [] ]
                            @ fill (ev kk)
                            @ [ set (at (ev s) (ev kk)) (int 0); set (Cil.var res) (ev s) ]) ] ]
                    [];
                  ret (Some (ev res)) ]
            | Atoi _, [ s ] ->
                let ll = Cil_const.longLongType in
                let llc n = Cil.kinteger64 ~loc:loc0 ~kind:ILongLong n in
                let int_bits = Cil.bitsSizeOf Cil_const.intType in
                let imax = Cil.max_signed_number int_bits in
                let v = local "v" ll and neg = local "neg" Cil_const.intType in
                let big = local "big" Cil_const.intType and r = local "r" Cil_const.intType in
                let cur () = Cil.mkCast ~newt:Cil_const.intType (deref (ev s)) in
                let step () =
                  set (Cil.var s) (Cil.new_exp ~loc:loc0 (BinOp (PlusPI, ev s, int 1, Cil.typeOf (ev s))))
                in
                let ch c = int (Char.code c) in
                [ set (Cil.var v) (int 0); set (Cil.var neg) (int 0); set (Cil.var big) (int 0);
                  while_b
                    (Or (A (bin Eq (cur ()) (ch ' ')),
                         And (A (bin Ge (cur ()) (int 9)), A (bin Le (cur ()) (int 13)))))
                    [ step () ];
                  if_ (bin Eq (cur ()) (ch '-')) [ set (Cil.var neg) (int 1); step () ]
                    [ if_ (bin Eq (cur ()) (ch '+')) [ step () ] [] ];
                  while_b
                    (And (A (bin Ge (cur ()) (ch '0')), A (bin Le (cur ()) (ch '9'))))
                    [ if_ (bin Le (ev v) (llc (Z.succ imax)))
                        [ set (Cil.var v)
                            (bin PlusA (bin Mult (ev v) (llc (Z.of_int 10)))
                               (Cil.mkCast ~newt:ll (bin MinusA (cur ()) (ch '0')))) ]
                        [ set (Cil.var big) (int 1) ];
                      step () ] ]
                @
                (* a value int cannot represent: undefined in C, any int here *)
                let undefined () = [ call (Some (Cil.var r)) (nondet IInt) [] ] in
                [ if_ (ev big) (undefined ())
                    [ if_ (ev neg)
                        [ if_ (bin Gt (ev v) (llc (Z.succ imax))) (undefined ())
                            [ set (Cil.var r) (Cil.new_exp ~loc:loc0 (UnOp (Neg, ev v, ll))) ] ]
                        [ if_ (bin Gt (ev v) (llc imax)) (undefined ()) [ set (Cil.var r) (ev v) ] ] ];
                  ret (Some (Cil.mkCast ~newt:rty (ev r))) ]
            | Recv (k, _, _), [ buf; len ] ->
                let r = local "r" rty and i = local "i" rty in
                let rk = match Ast_types.unroll_node rty with TInt k -> k | _ -> ILong in
                [ call (Some (Cil.var r)) (nondet rk) [];
                  if_ (bin Lt (ev r) (Cil.mkCast ~newt:rty (int (-1)))) [ set (Cil.var r) (int (-1)) ] [];
                  if_ (bin Gt (ev r) (Cil.mkCast ~newt:rty (int 0)))
                    [ if_ (bin Gt (Cil.mkCast ~newt:(Cil.typeOf (ev len)) (ev r)) (ev len))
                        [ set (Cil.var r) (int (-1)) ] [] ]
                    [];
                  set (Cil.var i) (int 0);
                  while_ (bin Lt (ev i) (ev r))
                    (draw fd k (at (ev buf) (ev i)) @ [ set (Cil.var i) (bin PlusA (ev i) (int 1)) ]);
                  ret (Some (ev r)) ]
            | Connect, [] ->
                let m = local "m" Cil_const.intType in
                [ call (Some (Cil.var m)) (nondet IInt) [];
                  if_ (bin Ne (ev m) (int 0)) [ set (Cil.var m) (int (-1)) ] [];
                  ret (Some (Cil.mkCast ~newt:rty (ev m))) ]
            | Nondet_memory (k, _, c), [ p; _ ] when constant_count c <> None ->
                let c = Option.get (constant_count c) in
                List.concat (List.init c (fun j -> draw fd k (at (ev p) (int j)))) @ [ ret None ]
            | Nondet_memory (k, _, _), [ p; n ] ->
                let i = local "i" (Cil.typeOf (ev n)) in
                [ set (Cil.var i) (int 0);
                  while_ (bin Lt (ev i) (ev n))
                    (draw fd k (at (ev p) (ev i)) @ [ set (Cil.var i) (bin PlusA (ev i) (int 1)) ]);
                  ret None ]
            | Object_size v, [] -> [ ret (Some (Cil.mkCast ~newt:rty (int v))) ]
            | Unsigned_overflow (op, _, _, _, _), [ a; b; res ] ->
                let t = Cil.typeOf (ev a) in
                let r = local "r" t and ov = local "ov" Cil_const.intType in
                let overflow =
                  match op with
                  | PlusA -> [ if_ (bin Lt (ev r) (ev a)) [ set (Cil.var ov) (int 1) ] [] ]
                  | MinusA -> [ if_ (bin Lt (ev a) (ev b)) [ set (Cil.var ov) (int 1) ] [] ]
                  | _ ->
                      [ if_ (bin Ne (ev a) (Cil.mkCast ~newt:t (int 0)))
                          [ if_ (bin Ne (bin Div (ev r) (ev a)) (ev b)) [ set (Cil.var ov) (int 1) ] [] ]
                          [] ]
                in
                [ set (Cil.var r) (bin op (ev a) (ev b));
                  set (Cil.mkMem ~addr:(ev res) ~off:NoOffset) (ev r);
                  set (Cil.var ov) (int 0) ]
                @ overflow
                @ [ ret (Some (Cil.mkCast ~newt:rty (ev ov))) ]
            | Memcmp _, [ a; b; n ] ->
                (* every one of the n characters is read, as C allows the
                   function to; the sign is the first difference's *)
                let uc = Cil_const.ucharType in
                let i = local "i" (Cil.typeOf (ev n)) and res = local "res" Cil_const.intType in
                let ca = local "ca" uc and cb = local "cb" uc in
                [ set (Cil.var res) (int 0); set (Cil.var i) (int 0);
                  while_ (bin Lt (ev i) (ev n))
                    [ set (Cil.var ca) (Cil.new_exp ~loc:loc0 (Lval (at (ev a) (ev i))));
                      set (Cil.var cb) (Cil.new_exp ~loc:loc0 (Lval (at (ev b) (ev i))));
                      if_ (bin Eq (ev res) (int 0))
                        [ if_ (bin Lt (ev ca) (ev cb)) [ set (Cil.var res) (int (-1)) ]
                            [ if_ (bin Gt (ev ca) (ev cb)) [ set (Cil.var res) (int 1) ] [] ] ]
                        [];
                      set (Cil.var i) (bin PlusA (ev i) (int 1)) ];
                  ret (Some (Cil.mkCast ~newt:rty (ev res))) ]
            | Strncmp _, [ a; b; n ] ->
                let uc = Cil_const.ucharType in
                let brk () = Cil.mkStmt ~valid_sid:true (Break loc0) in
                let i = local "i" (Cil.typeOf (ev n)) and res = local "res" Cil_const.intType in
                let ca = local "ca" uc and cb = local "cb" uc in
                [ set (Cil.var res) (int 0); set (Cil.var i) (int 0);
                  while_ (bin Lt (ev i) (ev n))
                    [ set (Cil.var ca) (Cil.new_exp ~loc:loc0 (Lval (at (ev a) (ev i))));
                      set (Cil.var cb) (Cil.new_exp ~loc:loc0 (Lval (at (ev b) (ev i))));
                      if_ (bin Ne (ev ca) (ev cb))
                        [ if_ (bin Lt (ev ca) (ev cb)) [ set (Cil.var res) (int (-1)) ]
                            [ set (Cil.var res) (int 1) ];
                          brk () ]
                        [];
                      if_ (bin Eq (ev ca) (int 0)) [ brk () ] [];
                      set (Cil.var i) (bin PlusA (ev i) (int 1)) ];
                  ret (Some (Cil.mkCast ~newt:rty (ev res))) ]
            | Strchr (last, _, _), [ s; c ] ->
                let brk () = Cil.mkStmt ~valid_sid:true (Break loc0) in
                let p = local "p" Cil_const.charConstPtrType and r = local "r" Cil_const.charConstPtrType in
                let ch = local "ch" Cil_const.charType in
                let cur () = Cil.new_exp ~loc:loc0 (Lval (Cil.mkMem ~addr:(ev p) ~off:NoOffset)) in
                [ set (Cil.var r) (Cil.mkCast ~newt:Cil_const.charConstPtrType (int 0));
                  set (Cil.var ch) (ev c);
                  set (Cil.var p) (ev s);
                  while_ (int 1)
                    [ if_ (bin Eq (cur ()) (ev ch))
                        ((set (Cil.var r) (ev p)) :: (if last then [] else [ brk () ]))
                        [];
                      if_ (bin Eq (cur ()) (int 0)) [ brk () ] [];
                      set (Cil.var p)
                        (Cil.new_exp ~loc:loc0 (BinOp (PlusPI, ev p, int 1, Cil.typeOf (ev p)))) ];
                  ret (Some (Cil.mkCast ~newt:rty (ev r))) ]
            | Memchr _, [ s; c; n ] ->
                let brk () = Cil.mkStmt ~valid_sid:true (Break loc0) in
                let uc = Cil_const.ucharType in
                let st = Cil.typeOf (ev s) in
                let i = local "i" (Cil.typeOf (ev n)) and r = local "r" st in
                [ set (Cil.var r) (Cil.mkCast ~newt:st (int 0)); set (Cil.var i) (int 0);
                  while_ (bin Lt (ev i) (ev n))
                    [ if_
                        (bin Eq
                           (Cil.mkCast ~newt:uc (Cil.new_exp ~loc:loc0 (Lval (at (ev s) (ev i)))))
                           (Cil.mkCast ~newt:uc (ev c)))
                        [ set (Cil.var r) (Cil.new_exp ~loc:loc0 (BinOp (PlusPI, ev s, ev i, st))); brk () ]
                        [];
                      set (Cil.var i) (bin PlusA (ev i) (int 1)) ];
                  ret (Some (Cil.mkCast ~newt:rty (ev r))) ]
            | Frexp (k, _, _), [ x; e ] ->
                (* binary64: 52 fraction bits, an 11-bit exponent biased by
                   1023; binary32: 23, 8 bits, 127 *)
                let w, frac, emax, half, sub_k, sub_scale =
                  if k = FFloat then (32, 23, 255, 126, 25, "0x1p25f") else (64, 52, 2047, 1022, 54, "0x1p54")
                in
                let bt = if w = 32 then Cil_const.uintType else Cil_const.ulongLongType in
                let ik = if w = 32 then IUInt else IULongLong in
                let u z = Cil.kinteger64 ~loc:loc0 ~kind:ik z in
                let p2 n = Z.shift_left Z.one n in
                let b2f_n, f2b_n = Fragment.float_bits_functions w in
                let ft = Cil_const.mk_tfloat k in
                let b2f = extern b2f_n ft [ ("b", bt) ] and f2b = extern f2b_n bt [ ("v", ft) ] in
                let b = local "b" bt and ex = local "ex" bt and adj = local "adj" Cil_const.intType in
                let xs = local "xs" ft and res = local "res" ft in
                let field () = bin Mod (bin Div (ev b) (u (p2 frac))) (u (Z.of_int (emax + 1))) in
                let scale =
                  Cil.new_exp ~loc:loc0
                    (Const (CReal (Z.to_float (p2 sub_k), k, Some sub_scale)))
                in
                [ set (Cil.var xs) (ev x);
                  set (Cil.var res) (ev x);
                  set (Cil.var adj) (int 0);
                  call (Some (Cil.var b)) f2b [ ev xs ];
                  set (Cil.var ex) (field ()) ]
                @ if_b
                    (Or (A (bin Eq (ev ex) (u (Z.of_int emax))),
                         A (bin Eq (bin Mod (ev b) (u (p2 (w - 1)))) (u Z.zero))))
                    (fun () -> [ set (Cil.mkMem ~addr:(ev e) ~off:NoOffset) (int 0) ])
                    (fun () ->
                      [ if_ (bin Eq (ev ex) (u Z.zero))
                          [ set (Cil.var xs) (bin Mult (ev xs) scale);
                            call (Some (Cil.var b)) f2b [ ev xs ];
                            set (Cil.var ex) (field ());
                            set (Cil.var adj) (int sub_k) ]
                          [];
                        set (Cil.mkMem ~addr:(ev e) ~off:NoOffset)
                          (bin MinusA (bin MinusA (Cil.mkCast ~newt:Cil_const.intType (ev ex)) (int half)) (ev adj));
                        set (Cil.var b)
                          (bin PlusA
                             (bin MinusA (ev b) (bin Mult (ev ex) (u (p2 frac))))
                             (u (Z.mul (Z.of_int half) (p2 frac))));
                        call (Some (Cil.var res)) b2f [ ev b ] ])
                @ [
                  ret (Some (ev res)) ]
            | Modf (k, _, _), [ x; ip ] ->
                let ft = Cil_const.mk_tfloat k in
                let sfx = if k = FFloat then "f" else "" in
                let w = if k = FFloat then 32 else 64 in
                let bt = if w = 32 then Cil_const.uintType else Cil_const.ulongLongType in
                let u z = Cil.kinteger64 ~loc:loc0 ~kind:(if w = 32 then IUInt else IULongLong) z in
                let _, f2b_n = Fragment.float_bits_functions w in
                let f2b = extern f2b_n bt [ ("v", ft) ] in
                let trunc = extern ("trunc" ^ sfx) ft [ ("x", ft) ] in
                let copysign = extern ("copysign" ^ sfx) ft [ ("x", ft); ("y", ft) ] in
                let t = local "t" ft and res = local "res" ft and d = local "d" ft in
                let b = local "b" bt in
                let zero = Cil.new_exp ~loc:loc0 (Const (CReal (0.0, k, Some ("0.0" ^ sfx)))) in
                (* x is infinite when the bits other than the sign are those
                   of +infinity: all exponent bits set, a zero fraction *)
                let inf = if w = 32 then Z.of_string "0x7f800000" else Z.of_string "0x7ff0000000000000" in
                [ call (Some (Cil.var t)) trunc [ ev x ];
                  set (Cil.mkMem ~addr:(ev ip) ~off:NoOffset) (ev t);
                  call (Some (Cil.var b)) f2b [ ev x ];
                  if_
                    (bin Eq (bin Mod (ev b) (u (Z.shift_left Z.one (w - 1)))) (u inf))
                    [ call (Some (Cil.var res)) copysign [ zero; ev x ] ]
                    [ set (Cil.var d) (bin MinusA (ev x) (ev t));
                      call (Some (Cil.var res)) copysign [ ev d; ev x ] ];
                  ret (Some (ev res)) ]
            | Sprintf (_, _, bound), s :: n ->
                let r = local "r" Cil_const.intType and m = local "m" Cil_const.intType in
                let i = local "i" Cil_const.intType and c = local "c" Cil_const.charType in
                let fill =
                  [ set (Cil.var i) (int 0);
                    while_ (bin Lt (ev i) (ev m))
                      (draw fd IChar (Cil.var c)
                      @ [ if_ (bin Eq (ev c) (int 0)) [ set (Cil.var c) (int 1) ] [];
                          set (at (ev s) (ev i)) (ev c);
                          set (Cil.var i) (bin PlusA (ev i) (int 1)) ]);
                    set (at (ev s) (ev m)) (int 0) ]
                in
                [ call (Some (Cil.var r)) (nondet IInt) [];
                  if_ (bin Lt (ev r) (int 0)) [ set (Cil.var r) (int 0) ] [] ]
                @ (match bound with
                   | Some b -> [ if_ (bin Gt (ev r) (int b)) [ set (Cil.var r) (int b) ] [] ]
                   | None -> [])
                @ [ set (Cil.var m) (ev r) ]
                @ (match n with
                   | [ n ] ->
                       let nt = Cil.typeOf (ev n) in
                       [ if_ (bin Gt (ev n) (Cil.mkCast ~newt:nt (int 0)))
                           (if_ (bin Ge (Cil.mkCast ~newt:nt (ev r)) (ev n))
                              [ set (Cil.var m) (bin MinusA (ev n) (Cil.mkCast ~newt:nt (int 1))) ]
                              []
                           :: fill)
                           [] ]
                   | _ -> fill)
                @ [ ret (Some (Cil.mkCast ~newt:rty (ev r))) ]
            | Strstr _, [ h; n ] ->
                let brk () = Cil.mkStmt ~valid_sid:true (Break loc0) in
                let p = local "p" Cil_const.charConstPtrType and r = local "r" Cil_const.charConstPtrType in
                let i = local "i" Cil_const.intType in
                let pi () = Cil.new_exp ~loc:loc0 (Lval (at (ev p) (ev i))) in
                let ni () = Cil.new_exp ~loc:loc0 (Lval (at (ev n) (ev i))) in
                [ set (Cil.var r) (Cil.mkCast ~newt:Cil_const.charConstPtrType (int 0));
                  set (Cil.var p) (ev h);
                  while_ (int 1)
                    [ set (Cil.var i) (int 0);
                      (* n[i] is read first: p[i] only while n[0..i-1] matched
                         p[0..i-1], which are then not 0 *)
                      while_b
                        (And (A (bin Ne (ni ()) (int 0)), A (bin Eq (pi ()) (ni ()))))
                        [ set (Cil.var i) (bin PlusA (ev i) (int 1)) ];
                      if_ (bin Eq (ni ()) (int 0)) [ set (Cil.var r) (ev p); brk () ] [];
                      if_ (bin Eq (Cil.new_exp ~loc:loc0 (Lval (Cil.mkMem ~addr:(ev p) ~off:NoOffset))) (int 0))
                        [ brk () ] [];
                      set (Cil.var p)
                        (Cil.new_exp ~loc:loc0 (BinOp (PlusPI, ev p, int 1, Cil.typeOf (ev p)))) ];
                  ret (Some (Cil.mkCast ~newt:rty (ev r))) ]
            | Fopen (t, _, _), [ name; mode ] ->
                let fo = Cil.makeGlobalVar (fresh "__p2a_file") t in
                added := GVar (fo, { init = None }, loc0) :: !added;
                let c = local "c" Cil_const.intType and res = local "res" rty in
                let i = local "i" Cil_const.intType in
                string_end i name @ string_end i mode
                @ [ set (Cil.var res) (Cil.mkCast ~newt:rty (int 0));
                    call (Some (Cil.var c)) (nondet IInt) [];
                    if_ (bin Ne (ev c) (int 0)) [ set (Cil.var res) (Cil.mkAddrOf ~loc:loc0 (Cil.var fo)) ] [];
                    ret (Some (ev res)) ]
            | Printf_exact (_, _, n, cs, _), s :: rest ->
                let nv, avs = match n with Some _ -> (Some (List.hd rest), List.tl rest) | None -> (None, rest) in
                let k = local "k" Cil_const.intType and pad = local "pad" Cil_const.intType in
                let i = local "i" Cil_const.intType and len = local "len" Cil_const.intType in
                let ull = Cil_const.ulongLongType in
                let u z = Cil.kinteger64 ~loc:loc0 ~kind:IULongLong z in
                let mag = local "mag" ull and t = local "t" ull and pw = local "pw" ull in
                let neg = local "neg" Cil_const.intType and d = local "d" Cil_const.intType in
                let dg = local "dg" Cil_const.intType in
                let put c =
                  let w = set (at (ev s) (ev k)) c in
                  (match nv with
                   | None -> [ w ]
                   | Some n ->
                       let nt = Cil.typeOf (ev n) in
                       [ if_ (bin Lt (bin PlusA (Cil.mkCast ~newt:nt (ev k)) (Cil.mkCast ~newt:nt (int 1))) (ev n)) [ w ] [] ])
                  @ [ set (Cil.var k) (bin PlusA (ev k) (int 1)) ]
                in
                let chr ch = int (Char.code ch) in
                let pad_with ch =
                  [ while_ (bin Gt (ev pad) (int 0)) (put (chr ch) @ [ set (Cil.var pad) (bin MinusA (ev pad) (int 1)) ]) ]
                in
                let rec go cs avs =
                  match (cs, avs) with
                  | [], _ -> []
                  | Lit ch :: cs, avs -> put (chr ch) @ go cs avs
                  | FChr (w, left) :: cs, a :: avs ->
                      (if w > 1 then [ set (Cil.var pad) (int (w - 1)) ] else [])
                      @ (if w > 1 && not left then pad_with ' ' else [])
                      @ put (ev a)
                      @ (if w > 1 && left then pad_with ' ' else [])
                      @ go cs avs
                  | FStr (prec, w, left) :: cs, a :: avs ->
                      let cur () = Cil.new_exp ~loc:loc0 (Lval (at (ev a) (ev len))) in
                      let more = A (bin Ne (cur ()) (int 0)) in
                      [ set (Cil.var len) (int 0);
                        while_b (match prec with Some p -> And (A (bin Lt (ev len) (int p)), more) | None -> more)
                          [ set (Cil.var len) (bin PlusA (ev len) (int 1)) ] ]
                      @ (if w > 0 then [ set (Cil.var pad) (bin MinusA (int w) (ev len)) ] else [])
                      @ (if w > 0 && not left then pad_with ' ' else [])
                      @ [ set (Cil.var i) (int 0);
                          while_ (bin Lt (ev i) (ev len))
                            (put (Cil.new_exp ~loc:loc0 (Lval (at (ev a) (ev i))))
                            @ [ set (Cil.var i) (bin PlusA (ev i) (int 1)) ]) ]
                      @ (if w > 0 && left then pad_with ' ' else [])
                      @ go cs avs
                  | FInt { base; upper; signed; width; zero; left; _ } :: cs, a :: avs ->
                      let b = u (Z.of_int base) in
                      (if signed then
                         [ if_ (bin Lt (ev a) (Cil.mkCast ~newt:(Cil.typeOf (ev a)) (int 0)))
                             [ set (Cil.var neg) (int 1);
                               set (Cil.var mag)
                                 (bin PlusA
                                    (Cil.mkCast ~newt:ull
                                       (Cil.new_exp ~loc:loc0
                                          (UnOp (Neg, bin PlusA (ev a) (Cil.mkCast ~newt:(Cil.typeOf (ev a)) (int 1)),
                                                 Cil.typeOf (bin PlusA (ev a) (int 1))))))
                                    (u Z.one)) ]
                             [ set (Cil.var neg) (int 0); set (Cil.var mag) (Cil.mkCast ~newt:ull (ev a)) ] ]
                       else [ set (Cil.var neg) (int 0); set (Cil.var mag) (Cil.mkCast ~newt:ull (ev a)) ])
                      @ [ set (Cil.var t) (ev mag); set (Cil.var d) (int 1);
                          while_ (bin Ge (ev t) b)
                            [ set (Cil.var t) (bin Div (ev t) b); set (Cil.var d) (bin PlusA (ev d) (int 1)) ];
                          set (Cil.var pw) (u Z.one); set (Cil.var i) (int 1);
                          while_ (bin Lt (ev i) (ev d))
                            [ set (Cil.var pw) (bin Mult (ev pw) b); set (Cil.var i) (bin PlusA (ev i) (int 1)) ] ]
                      @ (if width > 0 then [ set (Cil.var pad) (bin MinusA (bin MinusA (int width) (ev d)) (ev neg)) ] else [])
                      @ (if width > 0 && (not left) && not zero then pad_with ' ' else [])
                      @ (if signed then [ if_ (ev neg) (put (chr '-')) [] ] else [])
                      @ (if width > 0 && zero then pad_with '0' else [])
                      @ [ while_ (bin Gt (ev pw) (u Z.zero))
                            ([ set (Cil.var dg) (Cil.mkCast ~newt:Cil_const.intType (bin Mod (bin Div (ev mag) (ev pw)) b));
                               if_ (bin Lt (ev dg) (int 10))
                                 (put (bin PlusA (chr '0') (ev dg)))
                                 (put (bin PlusA (int (Char.code (if upper then 'A' else 'a') - 10)) (ev dg))) ]
                            @ [ set (Cil.var pw) (bin Div (ev pw) b) ]) ]
                      @ (if width > 0 && left then pad_with ' ' else [])
                      @ go cs avs
                  | _ :: _, [] -> invalid_arg "LibModels: printf conversions without arguments"
                in
                [ set (Cil.var k) (int 0) ]
                @ go cs avs
                @ (match nv with
                   | None -> [ set (at (ev s) (ev k)) (int 0) ]
                   | Some n ->
                       let nt = Cil.typeOf (ev n) in
                       [ if_ (bin Gt (ev n) (Cil.mkCast ~newt:nt (int 0)))
                           [ if_ (bin Lt (Cil.mkCast ~newt:nt (ev k)) (ev n))
                               [ set (at (ev s) (ev k)) (int 0) ]
                               [ set (at (ev s) (bin MinusA (ev n) (Cil.mkCast ~newt:nt (int 1)))) (int 0) ] ]
                           [] ])
                @ [ ret (Some (Cil.mkCast ~newt:rty (ev k))) ]
            | Strncat _, [ d; src; n ] ->
                let i = local "i" Cil_const.intType and j = local "j" (Cil.typeOf (ev n)) in
                let q = local "q" Cil_const.charPtrType in
                string_end i d
                @ [ set (Cil.var q) (Cil.new_exp ~loc:loc0 (BinOp (PlusPI, ev d, ev i, Cil.typeOf (ev d))));
                    set (Cil.var j) (Cil.mkCast ~newt:(Cil.typeOf (ev n)) (int 0));
                    while_b
                      (And (A (bin Lt (ev j) (ev n)), A (bin Ne (Cil.new_exp ~loc:loc0 (Lval (at (ev src) (ev j)))) (int 0))))
                      [ set (at (ev q) (ev j)) (Cil.new_exp ~loc:loc0 (Lval (at (ev src) (ev j))));
                        set (Cil.var j) (bin PlusA (ev j) (Cil.mkCast ~newt:(Cil.typeOf (ev n)) (int 1))) ];
                    set (at (ev q) (ev j)) (int 0);
                    ret (Some (Cil.mkCast ~newt:rty (ev d))) ]
            | Strcspn _, [ a; r ] ->
                let brk () = Cil.mkStmt ~valid_sid:true (Break loc0) in
                let i = local "i" rty and j = local "j" rty and hit = local "hit" Cil_const.intType in
                let ai () = Cil.new_exp ~loc:loc0 (Lval (at (ev a) (ev i))) in
                let rj () = Cil.new_exp ~loc:loc0 (Lval (at (ev r) (ev j))) in
                [ set (Cil.var i) (int 0); set (Cil.var hit) (int 0);
                  while_ (bin Ne (ai ()) (int 0))
                    [ set (Cil.var j) (int 0);
                      while_ (bin Ne (rj ()) (int 0))
                        [ if_ (bin Eq (rj ()) (ai ())) [ set (Cil.var hit) (int 1); brk () ] [];
                          set (Cil.var j) (bin PlusA (ev j) (Cil.mkCast ~newt:rty (int 1))) ];
                      if_ (ev hit) [ brk () ] [];
                      set (Cil.var i) (bin PlusA (ev i) (Cil.mkCast ~newt:rty (int 1))) ];
                  ret (Some (ev i)) ]
            | Puts _, [ a ] ->
                let i = local "i" Cil_const.intType and r = local "r" Cil_const.intType in
                string_end i a
                @ [ call (Some (Cil.var r)) (nondet IInt) [];
                    if_ (bin Lt (ev r) (int 0)) [ set (Cil.var r) (int (-1)) ] [];
                    ret (Some (Cil.mkCast ~newt:rty (ev r))) ]
            | Sscanf_read (_, ks, _), str :: ps ->
                let i = local "i" Cil_const.intType in
                string_end i str @ scanf_body fd ks ps rty
            | File_result name, [] ->
                let rk = match Ast_types.unroll_node rty with TInt k -> k | _ -> IInt in
                let r = local "r" rty in
                let lit n = Cil.mkCast ~newt:rty (int n) in
                [ call (Some (Cil.var r)) (nondet rk) [] ]
                @ (match name with
                   | "fclose" | "fseek" -> [ if_ (bin Ne (ev r) (lit 0)) [ set (Cil.var r) (int (-1)) ] [] ]
                   | "fgetc" ->
                       [ if_ (bin Lt (ev r) (lit (-1))) [ set (Cil.var r) (int (-1)) ] [];
                         if_ (bin Gt (ev r) (lit 255)) [ set (Cil.var r) (int (-1)) ] [] ]
                   | "ftell" -> [ if_ (bin Lt (ev r) (lit (-1))) [ set (Cil.var r) (int (-1)) ] [] ]
                   | _ -> [])
                @ [ ret (Some (ev r)) ]
            | Fread (k, _, _, _), [ p; size; n ] ->
                let rk = match Ast_types.unroll_node rty with TInt k -> k | _ -> IULong in
                let st = Cil.typeOf (ev size) in
                let r = local "r" rty and total = local "total" st and i = local "i" st in
                [ call (Some (Cil.var r)) (nondet rk) [];
                  if_ (bin Gt (Cil.mkCast ~newt:(Cil.typeOf (ev n)) (ev r)) (ev n)) [ set (Cil.var r) (int 0) ] [];
                  set (Cil.var total) (bin Mult (Cil.mkCast ~newt:st (ev r)) (ev size));
                  set (Cil.var i) (Cil.mkCast ~newt:st (int 0));
                  while_ (bin Lt (ev i) (ev total))
                    (draw fd k (at (ev p) (ev i)) @ [ set (Cil.var i) (bin PlusA (ev i) (Cil.mkCast ~newt:st (int 1))) ]);
                  ret (Some (ev r)) ]
            | _ -> assert false
          in
          fd.sbody.bstmts <- body;
          added := GFun (fd, loc0) :: !added;
          Globals.Functions.replace_by_definition (Cil.empty_funspec ()) fd loc0;
          Cfg.cfgFun fd;
          Hashtbl.replace helpers k fd.svar;
          fd.svar
    in
    let args_of = function
      | Scanf (_, ps) -> ps
      | Fgets (s, n) -> [ s; n ]
      | Atoi s -> [ s ]
      | Recv (_, b, len) -> [ b; len ]
      | Connect | Object_size _ -> []
      | Nondet_memory (_, p, n) -> [ p; n ]
      | Unsigned_overflow (_, _, a, b, r) -> [ a; b; r ]
      | Memcmp (_, _, a, b, n) | Strncmp (a, b, n) -> [ a; b; n ]
      | Strchr (_, s, c) -> [ s; c ]
      | Memchr (_, s, c, n) -> [ s; c; n ]
      | Frexp (_, x, p) | Modf (_, x, p) -> [ x; p ]
      | Sprintf (s, n, _) -> s :: Option.to_list n
      | Removed | Renamed _ | Abort | File_result _ -> []
      | Fopen (_, name, mode) -> [ name; mode ]
      | Strstr (h, n) -> [ h; n ]
      | Printf_exact (_, s, n, _, rest) -> (s :: Option.to_list n) @ rest
      | Strncat (d, src, n) -> [ d; src; n ]
      | Strcspn (a, r) -> [ a; r ]
      | Puts a -> [ a ]
      | Sscanf_read (str, _, ps) -> str :: ps
      | Fread (_, p, size, n) -> [ p; size; n ]
    in
    let calls = Hashtbl.create 8 in
    let removed = Hashtbl.create 4 in
    Hashtbl.iter
      (fun sid (f, p) ->
        if (match p with Removed -> true | _ -> false) then Hashtbl.replace removed sid ()
        else
        match p with
        | Renamed name ->
            let params =
              match Ast_types.unroll_node f.vtype with
              | TFun (_, Some ps, _) -> List.map (fun (n, t, _) -> (n, t)) ps
              | _ -> []
            in
            let ret_t = match Ast_types.unroll_node f.vtype with TFun (r, _, _) -> r | _ -> Cil_const.voidPtrType in
            Hashtbl.replace calls sid (extern name ret_t params, None)
        | Abort -> Hashtbl.replace calls sid (extern "abort" Cil_const.voidType [], Some [])
        | _ ->
        let h = helper f p in
        let formals = match Ast_types.unroll_node h.vtype with
          | TFun (_, Some fs, _) -> List.map (fun (_, t, _) -> t) fs
          | _ -> []
        in
        let args = List.map2 (fun a t -> Cil.mkCast ~newt:t a) (args_of p) formals in
        Hashtbl.replace calls sid (h, Some args))
      plans;
    file.globals <- Defunc.insert_before_functions (List.rev !added) file.globals;
    (* 3: the calls replaced *)
    let rewrite =
      object (self)
        inherit Visitor.frama_c_inplace

        method! vinst i =
          match self#current_stmt with
          | Some s when Hashtbl.mem removed s.sid -> (
              match i with Call (None, _, _, _) -> Cil.ChangeTo [] | _ -> Cil.SkipChildren)
          | _ ->
          match match self#current_stmt with Some s -> Hashtbl.find_opt calls s.sid | None -> None with
          | None -> Cil.SkipChildren
          | Some (h, args) -> (
              (* [None]: the call's own arguments; [Some []]: abort, whose
                 call has neither arguments nor a result *)
              match (i, args) with
              | Call (_, _, _, loc), Some [] when h.vname = "abort" -> Cil.ChangeTo [ Call (None, Var h, [], loc) ]
              | Call (r, _, a, loc), _ -> Cil.ChangeTo [ Call (r, Var h, Option.value args ~default:a, loc) ]
              | Local_init (v, ConsInit (_, a, k), loc), _ ->
                  Cil.ChangeTo [ Local_init (v, ConsInit (h, Option.value args ~default:a, k), loc) ]
              | _ -> Cil.SkipChildren)
      end
    in
    let helper_ids = Hashtbl.fold (fun _ vi acc -> vi.vid :: acc) helpers [] in
    List.iter
      (function
        | GFun (fd, _) when not (List.mem fd.svar.vid helper_ids) ->
            ignore (Visitor.visitFramacFunction rewrite fd)
        | _ -> ())
      file.globals;
    Fragment.mark_ast_changed ();
    Hashtbl.length plans
  end
