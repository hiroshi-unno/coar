The integer readings of --mode on inputs where they differ.  The verdicts
CoAR gives on these files in each mode are checked by
script/llvm2lts/check_verdicts.sh; here the translation is checked.

Which inputs each mode translates (a line names a refused input and its
reason):

  $ for f in intmodes/*.ll; do for m in bv int int-bitwise int-wrap-unsigned int-wrap-all; do llvm2lts --mode $m $f > /dev/null 2> err || echo "$(basename $f) $m: $(tail -1 err)"; done; done
  bitconst_false.ll int: UNKNOWN: main, line 11: a bitwise operation in Int mode
  bitconst_true.ll int: UNKNOWN: main, line 13: a bitwise operation in Int mode
  checked_left_shift_term.ll bv: UNKNOWN: main, line 11: the intrinsic llvm.ubsantrap
  checked_left_shift_term.ll int: UNKNOWN: main, line 11: the intrinsic llvm.ubsantrap
  checked_left_shift_term.ll int-bitwise: UNKNOWN: main, line 11: the intrinsic llvm.ubsantrap
  checked_left_shift_term.ll int-wrap-unsigned: UNKNOWN: main, line 11: the intrinsic llvm.ubsantrap
  checked_left_shift_term.ll int-wrap-all: UNKNOWN: main, line 11: the intrinsic llvm.ubsantrap
  overflow_builtin_true.ll int: UNKNOWN: main, line 14: an overflow-checking intrinsic in Int mode
  overflow_builtin_true.ll int-bitwise: UNKNOWN: main, line 14: an overflow-checking intrinsic in Int mode
  sdiv_min.ll int: UNKNOWN: main: a bitwise operation in Int mode

int-bitwise reads x | 4 in infinite two's complement as x + 4 - (x & 4),
and x & 4 (the bits [2, 3) of x) as (x mod 8) - (x mod 4), each remainder
made non-negative; nothing is reduced:

  $ llvm2lts --mode int-bitwise intmodes/bitconst_false.ll | grep ':='
  v2 := nondet_int();
  v3 := ((v2 + 4) - ((((v2 % 8) + 8) % 8) - (((v2 % 4) + 4) % 4)));
  v4 := 1;
  v2 := nondet_int();
  v3 := ((v2 + 4) - ((((v2 % 8) + 8) % 8) - (((v2 % 4) + 4) % 4)));
  v4 := 0;
  v6 := v4;
  v6 := v4;

The wrapping modes keep every value as its unsigned representative: the
nondet is confined to [0, 2^32), the sum is reduced, and nsw is read
(assumed) by int-wrap-unsigned only:

  $ llvm2lts --mode int-wrap-unsigned intmodes/signed_overflow_true.ll | grep -E 'assume|:='
  v2 := nondet();
  assume((v2 >= 0 && v2 < 4294967296));
  assume(v2 == 2147483647);
  v2 := nondet();
  assume((v2 >= 0 && v2 < 4294967296));
  assume(!(v2 == 2147483647));
  assume((((v2 - (4294967296 * (v2 / 2147483648))) + 1) >= (-2147483648) && ((v2 - (4294967296 * (v2 / 2147483648))) + 1) < 2147483648));
  v5 := ((v2 + 1) % 4294967296);
  assume((v5 - (4294967296 * (v5 / 2147483648))) > 0);
  v6 := 1;
  assume((((v2 - (4294967296 * (v2 / 2147483648))) + 1) >= (-2147483648) && ((v2 - (4294967296 * (v2 / 2147483648))) + 1) < 2147483648));
  v5 := ((v2 + 1) % 4294967296);
  assume(!((v5 - (4294967296 * (v5 / 2147483648))) > 0));
  v6 := 0;
  v8 := v6;
  assume(v6 != 0);
  v8 := v6;
  assume(!(v6 != 0));
  $ llvm2lts --mode int-wrap-all intmodes/signed_overflow_true.ll | grep -E 'assume|:='
  v2 := nondet();
  assume((v2 >= 0 && v2 < 4294967296));
  assume(v2 == 2147483647);
  v2 := nondet();
  assume((v2 >= 0 && v2 < 4294967296));
  assume(!(v2 == 2147483647));
  v5 := ((v2 + 1) % 4294967296);
  assume((v5 - (4294967296 * (v5 / 2147483648))) > 0);
  v6 := 1;
  v5 := ((v2 + 1) % 4294967296);
  assume(!((v5 - (4294967296 * (v5 / 2147483648))) > 0));
  v6 := 0;
  v8 := v6;
  assume(v6 != 0);
  v8 := v6;
  assume(!(v6 != 0));

trunc reduces (v6) and sext adds 2^32 - 2^8 when the sign bit is set (v7):

  $ llvm2lts --mode int-wrap-unsigned intmodes/conversion_true.ll | grep -E 'assume|:=' | head -12
  v2 := nondet();
  assume((v2 >= 0 && v2 < 4294967296));
  assume(v2 == 200);
  v3 := 1;
  v2 := nondet();
  assume((v2 >= 0 && v2 < 4294967296));
  assume(!(v2 == 200));
  v3 := 0;
  v5 := v3;
  assume(v5 != 0);
  v6 := (v2 % 256);
  v7 := (v6 + ((v6 / 128) * 4294967040));

llvm.sadd.with.overflow is an addition with the signed overflow test, in BV
(one bit wider) and in the wrapping modes (the exact signed sum in range):

  $ llvm2lts --mode bv intmodes/overflow_builtin_true.ll | grep -E '^p[0-9]+ :=|extract' | head -3
  p3 := (v2 + 1);
  assume((extract(32, 31, (sign_extend(32, 33, v2) + sign_extend(32, 33, 1))) == 0 || extract(32, 31, (sign_extend(32, 33, v2) + sign_extend(32, 33, 1))) == 3));
  p4 := 0;
  $ llvm2lts --mode int-wrap-unsigned intmodes/overflow_builtin_true.ll | grep -E '^p[0-9]+ :=|assume' | head -4
  assume((v2 >= 0 && v2 < 4294967296));
  p3 := ((v2 + 1) % 4294967296);
  assume((((v2 - (4294967296 * (v2 / 2147483648))) + 1) >= (-2147483648) && ((v2 - (4294967296 * (v2 / 2147483648))) + 1) < 2147483648));
  p4 := 0;

--unbounded-nondet, in int and int-bitwise: arithmetic is unbounded while a
__VERIFIER_nondet_int still returns a value of int's range (nondet_int());
with --nondet-range=any it returns any integer, written as T2's
unconstrained nondet():

  $ llvm2lts --mode int-bitwise --unbounded-nondet intmodes/bitconst_false.ll | grep 'v2 :='
  v2 := nondet_int();
  v2 := nondet_int();

  $ llvm2lts --mode int-bitwise --unbounded-nondet --nondet-range=any intmodes/bitconst_false.ll | grep 'v2 :='
  v2 := nondet();
  v2 := nondet();

It is refused with a mode that has no unbounded value:

  $ llvm2lts --mode bv --unbounded-nondet intmodes/bitconst_false.ll
  --unbounded-nondet is used only with --mode int or int-bitwise
  [2]
  $ llvm2lts --mode int-wrap-all --unbounded-nondet intmodes/bitconst_false.ll
  --unbounded-nondet is used only with --mode int or int-bitwise
  [2]

With --wrap-form=cases a reduction of a value already in its type's range
(a nondet of that type, a reduction, a constant, a phi of those) is the
identity, and of such a value plus or minus a constant one test against the
bound on the constant's side; any other argument keeps the remainder formula:

  $ llvm2lts --mode int --wrap-form=cases intmodes/wrapcases.ll
  START: start;
  ERROR: error;
  
  FROM: start;
  TO: b1;
  
  FROM: b1;
  v2 := nondet_int();
  v3 := v2;
  v5 := 0;
  TO: b4;
  
  FROM: b4;
  assume(v5 < v3);
  TO: b6;
  
  FROM: b4;
  assume(!(v5 < v3));
  TO: b7;
  
  FROM: b6;
  v8 := (v5 + 1);
  assume(v8 >= 2147483648);
  v9 := (v8 - 4294967296);
  TO: b6_10;
  
  FROM: b6;
  v8 := (v5 + 1);
  assume(v8 < 2147483648);
  v9 := v8;
  TO: b6_10;
  
  FROM: b6_10;
  v5 := v9;
  TO: b4;
  
  FROM: b7;
  v11 := (v3 - 3);
  assume(v11 < (-2147483648));
  v12 := (v11 + 4294967296);
  TO: b7_13;
  
  FROM: b7;
  v11 := (v3 - 3);
  assume(v11 >= (-2147483648));
  v12 := v11;
  TO: b7_13;
  
  FROM: b7_13;
  v14 := (v3 * 2);
  v15 := (((((v14 + 2147483648) % 4294967296) + 4294967296) % 4294967296) - 2147483648);
  v16 := (v5 + v12);
  v17 := (v16 + v15);
  TO: end;

--signed-overflow=stops reads a signed overflow in int and int-bitwise as
UB, as bv and int-wrap-unsigned do: before an nsw add, sub, mul or shl the
mathematical result is assumed to be in the signed range, and INT_MIN / -1,
INT_MIN % -1 and abs(INT_MIN) stop the execution.  INT_MAX + 1 now stops
instead of giving 2^31:

  $ llvm2lts --mode int --signed-overflow=stops intmodes/signed_overflow_true.ll | grep -A1 'v2 + 1) >='
  assume(((v2 + 1) >= (-2147483648) && (v2 + 1) < 2147483648));
  v5 := (v2 + 1);
  --
  assume(((v2 + 1) >= (-2147483648) && (v2 + 1) < 2147483648));
  v5 := (v2 + 1);

  $ llvm2lts --mode int-bitwise --signed-overflow=stops intmodes/sdiv_min.ll | grep -m 5 'assume((v3\|v2 \* 2\|v2 != '
  assume((v3 != 0 && (v3 != (-1) || v2 != (-2147483648))));
  assume((v3 != 0 && (v3 != (-1) || v2 != (-2147483648))));
  assume(((v2 * 2) >= (-2147483648) && (v2 * 2) < 2147483648));
  v9 := (v2 * 2);
  assume(v2 != (-2147483648));

Without it (continues, the default) the same input has none of these:

  $ llvm2lts --mode int-bitwise intmodes/sdiv_min.ll | grep -c '2147483648'
  0
  [1]

It is refused where signed overflow already has a reading of its own (bv,
int-wrap-unsigned, int-wrap-all) and with unbounded integers:

  $ for o in "--mode bv" "--mode int-wrap-unsigned" "--mode int-wrap-all" "--mode int --unbounded-nondet"; do llvm2lts $o --signed-overflow=stops intmodes/sdiv_min.ll; echo "exit $?"; done
  INPUT_ERROR: --signed-overflow=stops is admitted only with --mode int or int-bitwise and integers bounded by their types (without --unbounded-nondet)
  exit 2
  INPUT_ERROR: --signed-overflow=stops is admitted only with --mode int or int-bitwise and integers bounded by their types (without --unbounded-nondet)
  exit 2
  INPUT_ERROR: --signed-overflow=stops is admitted only with --mode int or int-bitwise and integers bounded by their types (without --unbounded-nondet)
  exit 2
  INPUT_ERROR: --signed-overflow=stops is admitted only with --mode int or int-bitwise and integers bounded by their types (without --unbounded-nondet)
  exit 2

--signed-overflow=arbitrary reads a signed overflow as yielding an
arbitrary value of its type: where the guard --signed-overflow=stops
assumes fails, the result is a fresh value, confined to the signed range in
int and int-bitwise, to the representatives in int-wrap-unsigned, and any
vector in bv.  INT_MAX + 1 is then any int:

  $ llvm2lts --mode int --signed-overflow=arbitrary intmodes/signed_overflow_true.ll | grep -B2 -A1 'v5 := nondet'
  FROM: b3;
  assume(!(((v2 + 1) >= (-2147483648) && (v2 + 1) < 2147483648)));
  v5 := nondet();
  assume((v5 >= (-2147483648) && v5 < 2147483648));

  $ for m in bv int-bitwise int-wrap-unsigned; do echo "$m:"; llvm2lts --mode $m --signed-overflow=arbitrary intmodes/signed_overflow_true.ll | grep -A1 'v5 := nondet'; done
  bv:
  v5 := nondet();
  TO: b3_6;
  int-bitwise:
  v5 := nondet();
  assume((v5 >= (-2147483648) && v5 < 2147483648));
  int-wrap-unsigned:
  v5 := nondet();
  assume((v5 >= 0 && v5 < 4294967296));

INT_MIN / -1, INT_MIN % -1, an nsw shift and abs(INT_MIN) each get a
choice; a zero divisor still stops the execution:

  $ llvm2lts --mode int-bitwise --signed-overflow=arbitrary intmodes/sdiv_min.ll | grep -E 'assume|:=' | sed -n '8,36p'
  assume(v3 != 0);
  assume((v3 != (-1) || v2 != (-2147483648)));
  v7 := (v2 / v3);
  assume(v3 != 0);
  assume(!((v3 != (-1) || v2 != (-2147483648))));
  v7 := nondet();
  assume((v7 >= (-2147483648) && v7 < 2147483648));
  assume(v3 != 0);
  assume((v3 != (-1) || v2 != (-2147483648)));
  v9 := (v2 % v3);
  assume(v3 != 0);
  assume(!((v3 != (-1) || v2 != (-2147483648))));
  v9 := nondet();
  assume((v9 >= (-2147483648) && v9 < 2147483648));
  assume(((v2 * 2) >= (-2147483648) && (v2 * 2) < 2147483648));
  v11 := (v2 * 2);
  assume(!(((v2 * 2) >= (-2147483648) && (v2 * 2) < 2147483648)));
  v11 := nondet();
  assume((v11 >= (-2147483648) && v11 < 2147483648));
  assume((v2 != (-2147483648) && v2 < 0));
  v13 := (-v2);
  assume((v2 != (-2147483648) && !(v2 < 0)));
  v13 := v2;
  assume(!(v2 != (-2147483648)));
  v13 := nondet();
  assume((v13 >= (-2147483648) && v13 < 2147483648));
  v15 := (v7 + v9);
  v16 := (v11 + v13);
  v17 := (v15 + v16);

A C left shift carries no nsw: its overflow is seen through clang's
-fsanitize=shift-base -fsanitize-trap=shift-base check, whose trap block
becomes a choice between the shift and a __VERIFIER_nondet_s32().  Without
the option the trap is refused as an intrinsic:

  $ llvm2lts --mode int-bitwise --property termination intmodes/checked_left_shift_term.ll
  UNKNOWN: main, line 11: the intrinsic llvm.ubsantrap
  [1]
  $ llvm2lts --mode int-bitwise --property termination --signed-overflow=arbitrary --dump-ll shift.ll intmodes/checked_left_shift_term.ll > /dev/null; grep -E 'shift_havoc|shift_value|ubsantrap' shift.ll
    %shift_havoc = tail call i32 @__VERIFIER_nondet_s32(), !dbg !23
    %shift_value = select i1 %9, i32 %11, i32 %shift_havoc, !dbg !23
    tail call void @llvm.dbg.value(metadata i32 %shift_value, metadata !17, metadata !DIExpression()), !dbg !16
    %13 = icmp sgt i32 %shift_value, 0, !dbg !25
  declare void @llvm.ubsantrap(i8 immarg) #2

It is refused in int-wrap-all, which defines signed overflow as wrapping,
and with unbounded integers:

  $ for o in "--mode int-wrap-all" "--mode int --unbounded-nondet"; do llvm2lts $o --signed-overflow=arbitrary intmodes/sdiv_min.ll; echo "exit $?"; done
  INPUT_ERROR: --signed-overflow=arbitrary is not admitted with --mode int-wrap-all, which defines signed overflow as wrapping
  exit 2
  INPUT_ERROR: --signed-overflow=arbitrary is not admitted with --unbounded-nondet: unbounded integers have no range to leave
  exit 2

In the non-wrapping modes an iN constant is read by the C type of the object
it is held in, which clang's debug information records (the IR's integers
carry no signedness): -1 assigned to an int stays -1, 0xffffffff assigned to
an unsigned int is 4294967295, 0xfffffffe compared for equality with an
unsigned int is either 4294967294 or -2 (a conversion from a signed type
leaves the signed value in the object, see below).  An arithmetic operand keeps the signed reading
(u + (-1) is add u, -1, which is u - 1 only so).  The wrapping modes read
every constant unsigned already:

  $ for m in int int-bitwise; do llvm2lts --mode $m intmodes/held_constant_signedness.ll | grep -E -- "4294967295|4294967294|-1" | sort -u; done
  assume(!((v9 == (-2) || v9 == 4294967294)));
  assume((v9 == (-2) || v9 == 4294967294));
  v6 := (-1);
  v9 := 4294967295;
  assume(!((v9 == (-2) || v9 == 4294967294)));
  assume((v9 == (-2) || v9 == 4294967294));
  v6 := (-1);
  v9 := 4294967295;

An equality with such an object takes both readings of the constant: these
modes read a conversion as the identity, so (unsigned long)i of an int
i = -5 holds -5 where C holds 2^64 - 5, and C's equality of the two unsigned
values is equality of their bit patterns.  Reading the constant unsigned
alone made the branch C takes exactly when i == -5 infeasible; a switch case
is the same equality:

  $ for m in int int-bitwise; do llvm2lts --property termination --mode $m termination/unsigned_cast_equality_false.ll | grep -E -- "-5|-7"; done
  assume((v3 == (-5) || v3 == 18446744073709551611));
  assume(!((v3 == (-5) || v3 == 18446744073709551611)));
  assume((v3 == (-7) || v3 == 18446744073709551609));
  assume((v3 != (-7) && v3 != 18446744073709551609));
  assume((v3 == (-5) || v3 == 18446744073709551611));
  assume(!((v3 == (-5) || v3 == 18446744073709551611)));
  assume((v3 == (-7) || v3 == 18446744073709551609));
  assume((v3 != (-7) && v3 != 18446744073709551609));
