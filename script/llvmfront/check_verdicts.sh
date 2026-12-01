#!/usr/bin/env bash
# Solves each row of the table at the end of this script (an LLVM IR input, the
# problem, the Int reading or BV mode, the expected answer) with the direct
# LLVM frontend (-p llvmsafe/llvmterm; BV mode by the frontend configuration's "integers") and the
# competition wrapper's MuVal configuration, and compares the answer with the
# expected one.  It asserts the verdict only: a timeout, an unexpected MAYBE
# or an error is a failure like a wrong answer, so the table holds only
# inputs answered within the budget.
#
#   script/llvmfront/check_verdicts.sh [PATTERN]
#
# PATTERN (an extended regular expression) keeps the rows whose input path
# matches it.  CoAR is the one script/llvmfront/dune.sh builds
# (_build_llvmfront/default/main.exe), run in the same development image
# (LLVMFRONT_IMAGE), two CPUs, 4 GB, 30 s per row.  Prints one line per row,
# then the count and DONE; exits 1 if a row's answer differs.
set -uo pipefail

root=$(cd "$(dirname "$0")/../.." && pwd)
image=${LLVMFRONT_IMAGE:-coar-llvm-dev:20261022}
exe=_build_llvmfront/default/main.exe
pattern=${1:-.}
[ -x "$root/$exe" ] || { echo "error: $exe not built (script/llvmfront/dune.sh)" >&2; exit 2; }

# The table: the expected verdicts live here, as script/check_smoke.sh keeps its own.
table() {
  cat <<'TABLE'
# The direct translation's regression inputs (this script):
# INPUT PROBLEM READING EXPECTED, tab-separated.  INPUT is relative to the
# repository root; PROBLEM is safe (unreach-call) or term (termination);
# READING is math (the default), mod, termcomp, wrapu, wrapa, hoist, hoistb, promote, scfg,
# licm, joins, havoc or exact (the default reading with loop-invariant reads moved, loop
# cells held in registers, simplifycfg or licm run, joins off cycles built
# in place, or floats read by havoc or exactly; hoistb is hoist with the back edges'
# targets as cut points; config/llvmfront/*.json), arb, modarb or wrapuarb
# (math, mod or wrapu with an overflowing signed operation yielding an
# arbitrary value), bv, bvwrapa, bvarb or bvexact (BV mode with signed arithmetic
# wrapping, with signed overflow yielding an arbitrary vector, or with floats
# read exactly);
# EXPECTED is YES or NO, or MAYBE where a float reading must turn a NO into
# MAYBE (havoc, or exact where a float's bits are read).
# the new Ptr2Arr's calls: wrap marks, cuts, region arrays
test/llvmfront/inputs/wrap_const_true.ll	safe	mod	YES
test/llvmfront/inputs/wrap_nondet_true.ll	safe	mod	YES
test/llvmfront/inputs/wrap_nondet_true.ll	safe	math	YES
test/llvmfront/inputs/wrap_nondet_true.ll	safe	bv	YES
test/llvmfront/inputs/wrap_nondet_false.ll	safe	mod	NO
test/llvmfront/inputs/wrap_signed_true.ll	safe	mod	YES
test/llvmfront/inputs/cut_true.ll	safe	mod	YES
test/llvmfront/inputs/cut_false.ll	safe	mod	NO
test/llvmfront/inputs/cut_term_true.ll	term	mod	YES
test/llvmfront/inputs/region_arbitrary_false.ll	safe	mod	NO
test/llvmfront/inputs/fc_malloc_read_false.ll	safe	math	NO
test/llvmfront/inputs/fc_malloc_read_false.ll	safe	bv	NO
test/llvmfront/inputs/fc_uint_wrap_nondet_true.ll	safe	mod	YES
test/llvmfront/inputs/region_arbitrary_safe_false.ll	safe	math	NO
test/llvmfront/inputs/region_arbitrary_term_false.ll	term	math	NO
test/llvmfront/inputs/region_input_error_safe_true.ll	safe	math	YES
test/llvmfront/inputs/region_input_error_term_true.ll	term	math	YES
test/llvmfront/inputs/region_scalar_cell_safe_false.ll	safe	math	NO
test/llvmfront/inputs/region_static_after_safe_true.ll	safe	math	YES
# a return of a constant (tail-call check)
test/llvmfront/inputs/fc_ballrajamani_ret_const_safe_false.ll	safe	mod	NO
test/llvmfront/inputs/fc_ballrajamani_ret_const_safe_false.ll	safe	bv	NO
test/llvmfront/inputs/fc_ballrajamani_ret_const_term_true.ll	term	mod	YES
test/llvmfront/inputs/fc_ballrajamani_ret_const_lp64_term_true.ll	term	termcomp	YES
# the unbounded reading
test/llvmfront/inputs/fc_aprove_b14_unbounded_eq_term_true.ll	term	termcomp	YES
test/llvmfront/inputs/fc_aprove_b15_unbounded_eq_term_true.ll	term	termcomp	YES
test/llvmfront/inputs/fc_uninit_uchar_heap_cell_at_most_255_term_true.ll	term	termcomp	YES
test/llvmfront/inputs/fc_uninit_uchar_heap_cell_may_be_255_term_false.ll	term	termcomp	NO
test/llvmfront/inputs/fc_uninit_uchar_local_array_at_most_255_term_true.ll	term	termcomp	YES
test/llvmfront/inputs/fc_uninit_uchar_variable_may_exceed_127_term_false.ll	term	termcomp	NO
test/llvmfront/inputs/fc_uninit_schar_heap_cell_at_least_minus_128_term_true.ll	term	termcomp	YES
# a nondet value's range under unbounded integers: termCOMP's rules give it its type's range; read as any
# integer (termcomp_any, the reading these two inputs were written for) c > 127 and x without bound are executions
test/llvmfront/inputs/termcomp_char_range_safe_false.ll	safe	termcomp_any	NO
test/llvmfront/inputs/termcomp_char_range_safe_false.ll	safe	termcomp	YES
test/llvmfront/inputs/unbounded_negmin_term_true.ll	term	termcomp	YES
test/llvmfront/inputs/unbounded_uint_max_safe_true.ll	safe	termcomp	YES
test/llvmfront/inputs/unbounded_NonTermination2_term_false.ll	term	termcomp_any	NO
test/llvmfront/inputs/unbounded_RecursiveMultiplication_term_true.ll	term	termcomp	YES
# an overflowing nsw result read across a call: the mathematical reading stops
# the execution (benchmarks/C/termination/simple/ compiled by clang 19)
test/llvmfront/inputs/unbounded_negmin_term_true.ll	term	math	YES
test/llvmfront/inputs/unbounded_RecursiveMultiplication_term_true.ll	term	math	YES
benchmarks/LLVM/termination/simple/recursive_negation_at_int_min_true-termination.ll	term	math	YES
benchmarks/LLVM/termination/simple/recursive_negation_at_int_min_true-termination.ll	term	termcomp	YES
benchmarks/LLVM/termination/simple/recursive_negation_alternates_false-termination.ll	term	math	NO
benchmarks/LLVM/termination/simple/recursive_negation_alternates_false-termination.ll	term	mod	NO
benchmarks/LLVM/termination/simple/recursive_negation_wrapped_by_unsigned_false-termination.ll	term	mod	NO
# a nondet int widened to long long exceeds INT_MAX only if the nondet is unbounded: termCOMP's rules
# (termcomp-reference c.tex: a declared-only function returns "a non-deterministic value according to
# the function's return type") give it int's range, so YES; read as any integer (termcomp_any), NO
test/llvmfront/inputs/int_bound_safe.ll	safe	termcomp	YES
test/llvmfront/inputs/int_bound_safe.ll	safe	termcomp_any	NO
test/llvmfront/inputs/int_bound_safe.ll	safe	math	YES
# the readings of signed overflow: undefined (the path stops), wrapping, and an
# arbitrary value of the type (each choice covered); recursive_negation_at_int_min
# recurses forever when -INT_MIN may be INT_MIN again, so it is NO under both of the latter
benchmarks/LLVM/termination/simple/overflowed_sum_guards_loop_true-termination_false-termination-arbitrary.ll	term	math	YES
benchmarks/LLVM/termination/simple/overflowed_sum_guards_loop_true-termination_false-termination-arbitrary.ll	term	arb	NO
benchmarks/LLVM/termination/simple/overflowed_sum_guards_loop_true-termination_false-termination-arbitrary.ll	term	wrapa	YES
benchmarks/LLVM/termination/simple/overflowed_sum_guards_loop_true-termination_false-termination-arbitrary.ll	term	mod	YES
benchmarks/LLVM/termination/simple/overflowed_sum_guards_loop_true-termination_false-termination-arbitrary.ll	term	modarb	NO
benchmarks/LLVM/termination/simple/overflowed_sum_guards_loop_true-termination_false-termination-arbitrary.ll	term	wrapu	YES
benchmarks/LLVM/termination/simple/overflowed_sum_guards_loop_true-termination_false-termination-arbitrary.ll	term	wrapuarb	NO
benchmarks/LLVM/termination/simple/overflowed_sum_guards_loop_true-termination_false-termination-arbitrary.ll	term	bv	YES
benchmarks/LLVM/termination/simple/overflowed_sum_guards_loop_true-termination_false-termination-arbitrary.ll	term	bvwrapa	YES
benchmarks/LLVM/termination/simple/overflowed_sum_guards_loop_true-termination_false-termination-arbitrary.ll	term	bvarb	NO
benchmarks/LLVM/termination/simple/rejected_left_shift_guards_loop_true-termination_false-termination-arbitrary.ll	term	math	YES
benchmarks/LLVM/termination/simple/rejected_left_shift_guards_loop_true-termination_false-termination-arbitrary.ll	term	arb	NO
benchmarks/LLVM/termination/simple/rejected_left_shift_guards_loop_true-termination_false-termination-arbitrary.ll	term	modarb	NO
benchmarks/LLVM/termination/simple/rejected_left_shift_guards_loop_true-termination_false-termination-arbitrary.ll	term	bv	YES
benchmarks/LLVM/termination/simple/rejected_left_shift_guards_loop_true-termination_false-termination-arbitrary.ll	term	bvarb	NO
benchmarks/LLVM/termination/simple/min_divided_by_minus_one_guards_loop_true-termination_false-termination-arbitrary.ll	term	math	YES
benchmarks/LLVM/termination/simple/min_divided_by_minus_one_guards_loop_true-termination_false-termination-arbitrary.ll	term	arb	NO
benchmarks/LLVM/termination/simple/min_divided_by_minus_one_guards_loop_true-termination_false-termination-arbitrary.ll	term	wrapa	YES
benchmarks/LLVM/termination/simple/min_divided_by_minus_one_guards_loop_true-termination_false-termination-arbitrary.ll	term	wrapuarb	NO
benchmarks/LLVM/termination/simple/min_divided_by_minus_one_guards_loop_true-termination_false-termination-arbitrary.ll	term	bv	YES
benchmarks/LLVM/termination/simple/min_divided_by_minus_one_guards_loop_true-termination_false-termination-arbitrary.ll	term	bvarb	NO
benchmarks/LLVM/termination/simple/recursive_negation_at_int_min_true-termination.ll	term	arb	NO
benchmarks/LLVM/termination/simple/recursive_negation_at_int_min_true-termination.ll	term	bvwrapa	NO
# SV-COMP task functions and attributes
test/llvmfront/inputs/verifier_error_safe_false.ll	safe	math	NO
test/llvmfront/inputs/verifier_error_safe_true.ll	safe	math	YES
test/llvmfront/inputs/verifier_error_term_true.ll	term	math	YES
test/llvmfront/inputs/defined_assume_term_false.ll	term	math	NO
test/llvmfront/inputs/defined_assume_term_true.ll	term	math	YES
test/llvmfront/inputs/defined_nondet_string_term_true.ll	term	math	YES
test/llvmfront/inputs/defnondet_int_true.ll	safe	math	YES
test/llvmfront/inputs/pure_nondet_false.ll	safe	math	NO
test/llvmfront/inputs/noalias_scope_decl_false.ll	safe	math	NO
test/llvmfront/inputs/free_safe_true.ll	safe	math	YES
test/llvmfront/inputs/free_term_true.ll	term	math	YES
test/llvm2lts/scope/leaf.ll	safe	math	NO
test/llvm2lts/scope/voidmain.ll	safe	math	NO
test/llvm2lts/scope/defnondet.ll	term	math	YES
test/llvm2lts/scope/defassume.ll	term	math	YES
# floating point under the havoc reading: copies, structs and calls answer;
# a NO stands only where no float value reaches the violation
test/llvmfront/inputs/float_havoc_copy_safe_true.ll	safe	havoc	YES
test/llvmfront/inputs/float_havoc_struct_safe_true.ll	safe	havoc	YES
test/llvmfront/inputs/float_havoc_call_safe_true.ll	safe	havoc	YES
test/llvmfront/inputs/float_havoc_term_true.ll	term	havoc	YES
test/llvmfront/inputs/float_havoc_unread_safe_false.ll	safe	havoc	NO
# and the default reading still refuses floats
test/llvmfront/inputs/float_havoc_unread_safe_false.ll	safe	math	MAYBE
test/llvmfront/inputs/float_havoc_fcmp_safe_false.ll	safe	havoc	MAYBE
test/llvmfront/inputs/float_havoc_fptosi_safe_false.ll	safe	havoc	MAYBE
test/llvmfront/inputs/float_havoc_pun_safe_false.ll	safe	havoc	MAYBE
# C's math library: sqrt and fdim exact, glibc's classifications exact (an int
# of the type where only its sign is fixed), tanhf any value in [-1, 1], so a
# NO resting on it is MAYBE; under havoc every result is arbitrary
test/llvmfront/inputs/float_libm_sqrt_safe_true.ll	safe	exact	YES
test/llvmfront/inputs/float_libm_sqrt_safe_false.ll	safe	exact	NO
test/llvmfront/inputs/float_libm_sqrt_safe_false.ll	safe	havoc	MAYBE
test/llvmfront/inputs/float_libm_fdim_safe_false.ll	safe	exact	NO
test/llvmfront/inputs/float_libm_classify_safe_true.ll	safe	exact	YES
test/llvmfront/inputs/float_libm_isinf_safe_false.ll	safe	exact	NO
test/llvmfront/inputs/float_libm_signbit_safe_true.ll	safe	exact	YES
test/llvmfront/inputs/float_libm_tanhf_safe_true.ll	safe	exact	YES
test/llvmfront/inputs/float_libm_tanhf_bound_safe_false.ll	safe	exact	MAYBE
# floating point under the exact reading (IEEE 754, round to nearest even):
# the havoc inputs' NOs stand, and rounding, NaN, underflow, conversions,
# frem and the bit-pattern casts answer both ways; a read of a float's bits
# (a NaN's pattern is not kept) turns a NO into MAYBE
test/llvmfront/inputs/float_havoc_copy_safe_true.ll	safe	exact	YES
test/llvmfront/inputs/float_havoc_struct_safe_true.ll	safe	exact	YES
test/llvmfront/inputs/float_havoc_call_safe_true.ll	safe	exact	YES
test/llvmfront/inputs/float_havoc_term_true.ll	term	exact	YES
test/llvmfront/inputs/float_havoc_unread_safe_false.ll	safe	exact	NO
test/llvmfront/inputs/float_havoc_fcmp_safe_false.ll	safe	exact	NO
test/llvmfront/inputs/float_havoc_fptosi_safe_false.ll	safe	exact	NO
test/llvmfront/inputs/float_havoc_pun_safe_false.ll	safe	exact	MAYBE
test/llvmfront/inputs/float_exact_absorb_safe_true.ll	safe	exact	YES
test/llvmfront/inputs/float_exact_absorb_safe_false.ll	safe	exact	NO
test/llvmfront/inputs/float_exact_double_to_float_safe_true.ll	safe	exact	YES
test/llvmfront/inputs/float_exact_nan_safe_false.ll	safe	exact	NO
test/llvmfront/inputs/float_exact_nan_guarded_safe_true.ll	safe	exact	YES
test/llvmfront/inputs/float_exact_square_underflow_safe_false.ll	safe	exact	NO
test/llvmfront/inputs/float_exact_fptosi_safe_true.ll	safe	exact	YES
test/llvmfront/inputs/float_exact_sitofp_safe_false.ll	safe	exact	NO
test/llvmfront/inputs/float_exact_int_square_safe_true.ll	safe	exact	YES
test/llvmfront/inputs/float_exact_fmod_safe_true.ll	safe	exact	YES
test/llvmfront/inputs/float_exact_intrinsics_safe_true.ll	safe	exact	YES
# MuVal's preprocessing leaves a negated IEEE literal, which
# MuCLP.Problem.has_only_forall must accept as a literal
test/llvmfront/inputs/float_exact_global_safe_true.ll	safe	exact	YES
test/llvmfront/inputs/float_exact_tobits_safe_true.ll	safe	exact	YES
test/llvmfront/inputs/float_exact_tobits_safe_false.ll	safe	exact	MAYBE
test/llvmfront/inputs/float_exact_frombits_safe_true.ll	safe	exact	YES
test/llvmfront/inputs/float_exact_frombits_safe_false.ll	safe	exact	NO
test/llvmfront/inputs/float_exact_fptosi_safe_true.ll	safe	bvexact	YES
test/llvmfront/inputs/float_exact_sitofp_safe_false.ll	safe	bvexact	NO
test/llvmfront/inputs/float_exact_int_square_safe_true.ll	safe	bvexact	YES
test/llvmfront/inputs/float_exact_tobits_safe_true.ll	safe	bvexact	YES
test/llvmfront/inputs/float_exact_frombits_safe_false.ll	safe	bvexact	NO
# the new Ptr2Arr's bit reinterpretations and inexact values: b2f keeps the
# bits, f2b makes a NO MAYBE, an inexact value reads as a nondet
test/llvmfront/inputs/float_bits_roundtrip_safe_true.ll	safe	havoc	YES
test/llvmfront/inputs/float_inexact_copy_safe_true.ll	safe	havoc	YES
test/llvmfront/inputs/float_bits_int_safe_false.ll	safe	havoc	NO
test/llvmfront/inputs/float_bits_read_safe_false.ll	safe	havoc	MAYBE
# the same names under the exact reading are the bit casts
test/llvmfront/inputs/float_bits_roundtrip_safe_true.ll	safe	exact	YES
test/llvmfront/inputs/float_bits_int_safe_false.ll	safe	exact	NO
test/llvmfront/inputs/float_bits_read_safe_false.ll	safe	exact	MAYBE
# a _Bool parameter, which clang copies into its slot through a zext
test/llvmfront/inputs/bool_param_assert_safe_true.ll	safe	math	YES
test/llvmfront/inputs/bool_param_assert_safe_false.ll	safe	math	NO
# library models
test/llvm2lts/scope/randtime.ll	safe	math	YES
test/llvm2lts/scope/randtime.ll	safe	bv	YES
test/llvm2lts/scope/socket.ll	safe	math	YES
test/llvm2lts/scope/socket.ll	safe	bv	YES
test/llvm2lts/scope/byteswap.ll	safe	math	YES
test/llvm2lts/scope/byteswap.ll	safe	mod	YES
test/llvm2lts/scope/byteswap.ll	safe	bv	YES
test/llvm2lts/scope/imaxabs.ll	safe	bv	YES
test/llvm2lts/scope/imaxabs.ll	safe	wrapu	YES
test/llvmfront/inputs/abs_result_negative_safe_true.ll	safe	math	YES
test/llvmfront/inputs/abs_result_negative_safe_true.ll	safe	mod	YES
test/llvmfront/inputs/abs_result_five_safe_false.ll	safe	math	NO
test/llvmfront/inputs/abs_result_five_safe_false.ll	safe	mod	NO
test/llvmfront/inputs/imaxabs_result_negative_safe_true.ll	safe	math	YES
test/llvmfront/inputs/imaxabs_result_negative_safe_true.ll	safe	mod	YES
test/llvmfront/inputs/bswap_roundtrip_true.ll	safe	math	YES
test/llvmfront/inputs/bswap_roundtrip_true.ll	safe	bv	YES
test/llvmfront/inputs/bswap_fixpoint_false.ll	safe	math	NO
test/llvmfront/inputs/bswap_fixpoint_false.ll	safe	bv	NO
# bit intrinsics (BV) and bitwise operations with a constant (Int)
test/llvm2lts/translate/bitops_true.ll	safe	bv	YES
test/llvm2lts/translate/bitops64_true.ll	safe	bv	YES
test/llvm2lts/translate/bitops_false.ll	safe	bv	NO
test/llvm2lts/intmodes/bitconst_true.ll	safe	math	YES
test/llvm2lts/intmodes/bitconst_true.ll	safe	mod	YES
test/llvm2lts/intmodes/bitconst_true.ll	safe	wrapu	YES
test/llvm2lts/intmodes/bitconst_false.ll	safe	math	NO
test/llvm2lts/intmodes/bitconst_false.ll	safe	termcomp	NO
test/llvm2lts/intmodes/bitconst_false.ll	safe	wrapa	NO
test/llvmfront/inputs/bitc_sign_true.ll	safe	math	YES
test/llvmfront/inputs/bitc_sign_true.ll	safe	mod	YES
test/llvmfront/inputs/bitc_sign_true.ll	safe	termcomp	YES
# the wrapping readings
test/llvm2lts/intmodes/array_range_true.ll	safe	wrapu	YES
test/llvm2lts/intmodes/array_range_true.ll	safe	wrapa	YES
test/llvm2lts/intmodes/conversion_true.ll	safe	wrapu	YES
test/llvm2lts/intmodes/overflow_builtin_true.ll	safe	wrapa	YES
test/llvm2lts/intmodes/signed_overflow_true.ll	safe	wrapu	YES
test/llvm2lts/intmodes/signed_overflow_true.ll	safe	wrapa	NO
test/llvm2lts/translate/nsw_true.ll	safe	wrapu	YES
test/llvm2lts/translate/nsw_true.ll	safe	wrapa	NO
test/llvm2lts/translate/unsigned_wrap_true.ll	safe	wrapu	YES
test/llvm2lts/translate/unsigned_wrap_true.ll	safe	wrapa	YES
# the old Ptr2Arr with SemanticAugmentor (C_Mod)
test/llvmfront/inputs/semaug_HeizmannHoenickeLeikePodelski-ATVA2013-Fig6_term_true.ll	term	mod	YES
test/llvmfront/inputs/semaug_Bangalore-2_term_true.ll	term	mod	YES
test/llvmfront/inputs/semaug_Bangalore_v4_term_true.ll	term	mod	YES
test/llvmfront/inputs/hoist_ptrbound_term.ll	term	hoist	YES
test/llvmfront/inputs/hoist_condbound_term.ll	term	hoist	YES
test/llvmfront/inputs/hoist_condread_term.ll	term	hoist	YES
# a nested loop: with the feedback-set cut points the inner head alone cuts both
# loops and the solver needs a lexicographic ranking function, 9-34 s against
# about 1 s with a cut point per loop head, so this row reads back edges
test/llvmfront/inputs/hoist_nested_term.ll	term	hoistb	YES
test/llvmfront/inputs/hoist_otherregion_term.ll	term	hoist	YES
test/llvmfront/inputs/hoist_globalbound_term.ll	term	hoist	YES
test/llvmfront/inputs/hoist_storedec_term.ll	term	hoist	YES
test/llvmfront/inputs/hoist_calldec_term.ll	term	hoist	YES
test/llvmfront/inputs/hoist_aliasdec_term.ll	term	hoist	YES
test/llvmfront/inputs/hoist_memsetloop_term.ll	term	hoist	YES
test/llvmfront/inputs/hoist_nonterm_term.ll	term	hoist	NO
test/llvmfront/inputs/hoist_exituse_true.ll	safe	hoist	YES
test/llvmfront/inputs/hoist_zerotrip_true.ll	safe	hoist	YES
test/llvmfront/inputs/hoist_unreachfn_term.ll	term	hoist	YES
test/llvmfront/inputs/scfg_divreach_true.ll	safe	scfg	YES
test/llvmfront/inputs/scfg_divreach_false.ll	safe	scfg	NO
test/llvmfront/inputs/scfg_divloop_term.ll	term	scfg	YES
test/llvmfront/inputs/joins_join_term.ll	term	joins	YES
test/llvmfront/inputs/joins_phi_true.ll	safe	joins	YES
test/llvmfront/inputs/joins_phi2_false.ll	safe	joins	NO
test/llvmfront/inputs/licm_sink2_true.ll	safe	licm	YES
test/llvmfront/inputs/licm_dead_true.ll	safe	licm	YES
test/llvmfront/inputs/licm_deadcmp_term.ll	term	licm	YES
test/llvmfront/inputs/licm_r1a_term.ll	term	licm	YES
test/llvmfront/inputs/licm_r19_term.ll	term	licm	YES
test/llvmfront/inputs/licm_r19g_term.ll	term	licm	YES
test/llvmfront/inputs/licm_r22_term.ll	term	licm	YES
test/llvmfront/inputs/licm_r6b_false.ll	safe	licm	NO
test/llvmfront/inputs/promote_dec_term.ll	term	promote	YES
test/llvmfront/inputs/promote_p1_term.ll	term	promote	NO
test/llvmfront/inputs/promote_p3_term.ll	term	promote	YES
test/llvmfront/inputs/promote_p4a_true.ll	safe	promote	YES
test/llvmfront/inputs/promote_p5_true.ll	safe	promote	YES
test/llvmfront/inputs/promote_p6_false.ll	safe	promote	NO
test/llvmfront/inputs/promote_p7_term.ll	term	promote	YES
test/llvmfront/inputs/promote_p13_true.ll	safe	promote	YES
# struct values indexed through an array, a nondet wider in the IR than its
# C type, a switch on an i1 (benchmarks/LLVM/safety/simple/)
benchmarks/LLVM/safety/simple/insertvalue_array_element_true.ll	safe	math	YES
benchmarks/LLVM/safety/simple/insertvalue_array_element_true.ll	safe	bv	YES
benchmarks/LLVM/safety/simple/extractvalue_array_of_structs_true.ll	safe	math	YES
benchmarks/LLVM/safety/simple/extractvalue_array_of_structs_true.ll	safe	bv	YES
benchmarks/LLVM/safety/simple/nondet_char_declared_int_true.ll	safe	math	YES
benchmarks/LLVM/safety/simple/nondet_char_declared_int_true.ll	safe	bv	YES
benchmarks/LLVM/safety/simple/switch_on_bool_true.ll	safe	math	YES
benchmarks/LLVM/safety/simple/switch_on_bool_true.ll	safe	bv	YES
# a global the module only declares: an object with an arbitrary initial value
test/llvmfront/inputs/extern_global_scalar_false.ll	safe	math	NO
test/llvmfront/inputs/extern_global_scalar_false.ll	safe	bv	NO
test/llvmfront/inputs/extern_global_scalar_true.ll	safe	math	YES
test/llvmfront/inputs/extern_global_scalar_true.ll	safe	bv	YES
test/llvmfront/inputs/extern_global_array_false.ll	safe	math	NO
test/llvmfront/inputs/extern_global_array_true.ll	safe	math	YES
test/llvmfront/inputs/extern_global_array_true.ll	safe	bv	YES
test/llvmfront/inputs/extern_global_struct_true.ll	safe	math	YES
test/llvmfront/inputs/extern_global_loop_term_false.ll	term	math	NO
test/llvmfront/inputs/extern_global_loop_term_true.ll	term	mod	YES
# a struct passed by value from an array element at a variable index, from
# a field of another struct, and a struct parameter passed on by value
test/llvmfront/inputs/struct_byval_array_element_safe_true.ll	safe	math	YES
test/llvmfront/inputs/struct_byval_array_element_safe_true.ll	safe	bv	YES
test/llvmfront/inputs/struct_byval_array_element_safe_false.ll	safe	math	NO
test/llvmfront/inputs/struct_byval_array_element_safe_false.ll	safe	bv	NO
test/llvmfront/inputs/struct_byval_field_forward_safe_true.ll	safe	math	YES
test/llvmfront/inputs/struct_byval_field_forward_safe_true.ll	safe	bv	YES
test/llvmfront/inputs/struct_byval_field_forward_safe_false.ll	safe	math	NO
test/llvmfront/inputs/struct_byval_field_forward_safe_false.ll	safe	bv	NO
TABLE
}

rows=$(table | grep -v '^#' | awk -F'\t' -v p="$pattern" 'NF == 4 && $1 ~ p')

# The benchmarks/LLVM/*/simple inputs compiled from C are not tracked: script/fetch_benchmarks.sh llvm-simple-ll
# writes them beside their sources (a pinned clang 19 image under Docker), run here when a selected one is missing.
if printf '%s\n' "$rows" | cut -f1 | { grep '^benchmarks/LLVM/' || true; } | while read -r f; do [ -e "$root/$f" ] || exit 1; done; then :; else
  echo "a benchmarks/LLVM input is missing: generating with script/fetch_benchmarks.sh llvm-simple-ll" >&2
  (cd "$root" && script/fetch_benchmarks.sh llvm-simple-ll) >&2 || { echo "error: llvm-simple-ll generation failed" >&2; exit 2; }
fi

docker run -i --rm --cpus=2 --memory=4g --user "$(id -u):$(id -g)" -e HOME=/tmp \
  -v "$root":/w -w /w "$image" bash -c '
exe=$1
config=./config/solver/muval_yesno.json
total=0 bad=0
while IFS=$(printf "\t") read -r input problem reading expected; do
  case $problem in safe) p=llvmsafe ;; term) p=llvmterm ;; *) echo "bad problem: $problem"; exit 2 ;; esac
  lf=
  case $reading in
    math) ;;
    mod) lf=./config/llvmfront/modulo.json ;;
    termcomp) lf=./config/llvmfront/termcomp.json ;;
    termcomp_any) lf=./config/llvmfront/termcomp_unconstrained.json ;;
    wrapu) lf=./config/llvmfront/wrap_unsigned.json ;;
    wrapa) lf=./config/llvmfront/wrap_all.json ;;
    arb) lf=./config/llvmfront/arbitrary_value.json ;;
    modarb) lf=./config/llvmfront/modulo_arbitrary_value.json ;;
    wrapuarb) lf=./config/llvmfront/wrap_unsigned_arbitrary_value.json ;;
    hoist) lf=./config/llvmfront/hoist.json ;;
    hoistb) lf=./config/llvmfront/hoist_back_edges.json ;;
    promote) lf=./config/llvmfront/promote.json ;;
    scfg) lf=./config/llvmfront/simplifycfg.json ;;
    joins) lf=./config/llvmfront/inline_joins.json ;;
    licm) lf=./config/llvmfront/licm.json ;;
    havoc) lf=./config/llvmfront/float_havoc.json ;;
    exact) lf=./config/llvmfront/float_exact.json ;;
    bv) lf=./config/llvmfront/bv.json ;;
    bvwrapa) lf=./config/llvmfront/bv_wrap_all.json ;;
    bvarb) lf=./config/llvmfront/bv_arbitrary_value.json ;;
    bvexact) lf=./config/llvmfront/bv_float_exact.json ;;
    *) echo "bad reading: $reading"; exit 2 ;;
  esac
  # a reading other than the default is the LLVM frontend configuration the solver
  # configuration names as frontend.llvmfront, in a copy written for the row
  run_config=$config
  if [ -n "$lf" ]; then
    run_config=/tmp/check_verdicts_solver.json
    script/solver_config_with.sh "$config" "\"frontend\": {\"llvmfront\": \"$lf\"}" > "$run_config" || exit 2
  fi
  out=$(timeout 30 "$exe" -c "$run_config" -p "$p" "$input" 2>/tmp/err); rc=$?
  answer=$(printf "%s\n" "$out" | tail -1)
  [ $rc -eq 124 ] && answer=timeout
  [ -z "$answer" ] && answer="rc=$rc"
  total=$((total + 1))
  if [ "$answer" = "$expected" ]; then mark=ok; else mark=WRONG; bad=$((bad + 1)); fi
  printf "%s\t%s\t%s\t%s\t%s\t%s\n" "$mark" "$input" "$problem" "$reading" "$expected" "$answer"
done
echo "$total rows, $bad not as expected"
[ $bad -eq 0 ]
' check "$exe" <<< "$rows"
status=$?
echo DONE
exit $status
