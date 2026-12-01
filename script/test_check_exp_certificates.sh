#!/bin/bash
# test_check_exp_certificates.sh -- fixture test of script/check_exp_certificates.py, both directions.
# Three certificate records the exponential-template stage printed (exp_templates.certificate) for three corpus files,
# one per form (an upper pre-fixpoint, a complement pre-fixpoint, a direct lower bound with its ranking function), must
# re-check (CHECKED); each mutant of them -- a halved prefactor, a changed base, a negated or zero ranking function,
# a restated query that differs from the file's, an answer that does not match the form -- must be refused (FAILED).
# Four more records cover the later forms: an upper bound refuting a lower-bound query (verdicts swapped), an upper
# pre-fixpoint on an interval closed set (boxes), a direct lower bound with an exponential u, and a polynomial-exponential
# template (its polynomial obligations decided in exact arithmetic); their mutants -- the answer or the query kind
# swapped, a shrunk box, a lambda of 1/2, doubled coefficients of h, coefficients of h scaled by 9/10 (a boundary row
# that fails at the real point and then at the lattice state 99) -- are FAILED.  The exact real decision of polynomial
# non-negativity is also tested on its own, both directions: (x - y)^2 and Motzkin's polynomial (non-negative, not a
# sum of squares) are decided non-negative on a box, Motzkin's minus 1/1000 is refuted at a point where it is
# negative, x^2 - 2 is decided on both sides of sqrt 2, (x - y)^2 (x - 1) on both sides of x = 1.
# A polynomial-exponential lower bound (three templates sharing the base 2/3, the killed walk with two restarts at its
# value, as the stage printed it) re-checks; its mutants -- one template's h scaled by 101/100 (a post-fixpoint
# obligation fails at a lattice state), by 9/10 (the bound misses the query), a base not shared, a zero ranking function,
# the answer swapped -- are FAILED.
# The seven systems of those certificates that come from pGCL programs (five exponential walks, two omega-regular
# walks) are not kept as files: the test generates each from its tracked program with script/gen_qhes_from_pgcl.sh,
# as script/fetch_benchmarks.sh does for the corpus, and first checks that the generated text is the one the fetch
# entry pins (one case per system; a frontend or printer change that moves it is a FAIL, and the certificates are
# then re-taken on the new text).  The certificates name the generated functions (#tvarN) and read integer arguments.
# The finite-table route's records (the exact value table on the four-card system's 129 reachable states, one valid
# and one invalid query) re-check; their mutants -- one state's value scaled by 101/100, a state dropped (the table is
# not closed), the value-0 states set to 1, the start state's value replaced, the file's bound moved, the answer swapped
# -- are FAILED.  On a one-state self-loop with no positive constant, the table 0 re-checks and the table 1, also a
# fixed point but not the least, is FAILED by the zero-set condition.
# The certstat line of a finite-table record reads the table's value at the query state (a record with no classes);
# a table whose start entry is not the query's state reads err:ValueError.  A certificate line truncated at 600 columns
# is UNCHECKED (exit 3, no traceback), and its certstat line reads err:JSONDecodeError.
# Run from the repository root with main.exe built (BIN, default ./_build/default/main.exe).  Prints one line per
# case and "test_check_exp_certificates: N passed, M failed"; exit 2 without main.exe.
set -u
D=script/test_check_exp_certificates.d
C=script/check_exp_certificates.py
UC=benchmarks/QFL/bounds/wang21/unreliable_biased_walk_20_to_100_failure_p_1_in_10000_paper_bound_valid.qhes
BIN=${BIN:-./_build/default/main.exe}
[ -x "$BIN" ] || { echo "test_check_exp_certificates: no $BIN (build main.exe first, or name it in BIN)"; exit 2; }
T=$(mktemp -d) || exit 3
trap 'rm -rf "$T"' EXIT
pass=0; fail=0
# twin VAR DIR STEM: VAR := the .qhes twin of benchmarks/pGCL/bounds/DIR/STEM.pgcl, generated into $T as the fetch entry
# generates it, and compared with that entry's pin (script/fetch/qfl-DIR.pinned, '_' read as '-')
twin() {
  local var=$1 dir=$2 stem=$3 src=benchmarks/pGCL/bounds/$2 want got
  local pin=script/fetch/qfl-${dir//_/-}.pinned out=$T/gen_$3
  printf '%s.pgcl\n' "$stem" > "$T/q_$stem"
  # the generator writes the fetch entry's name into the twin's header (line 3) only when FETCH_ENTRY names it, and the
  # pin is the text the entry qfl-DIR generates, so the call names that entry
  FETCH_ENTRY=qfl-${dir//_/-} BIN=$BIN script/gen_qhes_from_pgcl.sh --queries "$T/q_$stem" "$src" "$out" > "$T/gen_$stem.log" 2>&1
  want=$(awk -F'\t' -v p="$src/$stem.pgcl" '$1 == p { print $2 }' "$pin")
  got=$(sha256sum < "$out/$stem.qhes" 2>/dev/null | cut -d' ' -f1)
  if [ -n "$want" ] && [ "$want" = "$got" ]; then pass=$((pass+1)); echo "ok   twin $stem: the pinned text"
  else fail=$((fail+1)); echo "FAIL twin $stem: generated ${got:-nothing}, pinned ${want:-nothing} ($(tail -1 "$T/gen_$stem.log"))"; fi
  printf -v "$var" '%s' "$out/$stem.qhes"
}
twin UP exponential_walks walk_down_third_termination_from_3_upper_loose_valid
twin LO exponential_walks reset_walk_hit_one_from_3_upper_just_below_value_invalid
twin LB omega_regular_walks biased_walk_up_three_eighths_reach_zero_from_10_lower_above_value_invalid
twin BX exponential_walks nested_countdown_survive_from_3_upper_one_eighth_valid
twin EU exponential_walks walk_down_third_termination_from_1_lower_below_value_valid
twin LP exponential_walks killed_walk_two_restarts_reach_zero_from_3_lower_at_value_valid
twin PE omega_regular_walks biased_walk_up_51_hundredths_reach_100_before_9_from_50_upper_974_thousandths_valid
# mutate SRC DST PYTHON-EXPR-ON-c: rewrite the record's JSON with a Python statement on the dict c
mutate() {
  python3 -I -c '
import json, sys
from fractions import Fraction as F
if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)
line = open(sys.argv[1]).read()
c = json.loads(line.split(" ", 1)[1])
exec(sys.argv[3])
open(sys.argv[2], "w").write("[exp-certificate] " + json.dumps(c) + "\n")
' "$1" "$2" "$3"
}
# case NAME WANT FILE CERT [VERDICT]
case_() {
  local name=$1 want=$2 file=$3 cert=$4 verdict=${5:-} got
  got=$(python3 -I "$C" "$file" "$cert" $verdict | awk '{print $3}')
  if [ "$got" = "$want" ]; then pass=$((pass+1)); echo "ok   $name: $got"
  else fail=$((fail+1)); echo "FAIL $name: wanted $want, got $got"; fi
}
case_ upper_original CHECKED "$UP" "$D/upper.cert.txt" valid
mutate "$D/upper.cert.txt" "$T/u1" 'c["templates"][0]["u"] = str(F(c["templates"][0]["u"]) / 2)'
case_ upper_half_prefactor FAILED "$UP" "$T/u1" valid
mutate "$D/upper.cert.txt" "$T/u2" 'c["params"][0] = str(F(c["params"][0]) * F(9, 10))'
case_ upper_faster_base FAILED "$UP" "$T/u2" valid
mutate "$D/upper.cert.txt" "$T/u3" 'c["query"]["bound"] = "1/100"'
case_ upper_query_restated FAILED "$UP" "$T/u3" valid
case_ upper_answer_mismatch FAILED "$UP" "$D/upper.cert.txt" invalid
case_ compl_original CHECKED "$UC" "$D/upper_compl.cert.txt" valid
mutate "$D/upper_compl.cert.txt" "$T/c1" 'c["templates"][0]["u"] = str(F(c["templates"][0]["u"]) * F(9, 10))'
case_ compl_shrunk_prefactor FAILED "$UC" "$T/c1" valid
case_ lower_original CHECKED "$LO" "$D/lower_direct.cert.txt" invalid
mutate "$D/lower_direct.cert.txt" "$T/l1" 'c["ranking"] = [[str(-F(x)) for x in r] for r in c["ranking"]]'
case_ lower_negated_ranking FAILED "$LO" "$T/l1" invalid
mutate "$D/lower_direct.cert.txt" "$T/l2" 'c["ranking"] = [["0" for x in r] for r in c["ranking"]]'
case_ lower_zero_ranking FAILED "$LO" "$T/l2" invalid
mutate "$D/lower_direct.cert.txt" "$T/l3" 'c["templates"][0]["u"] = str(F(c["templates"][0]["u"]) * 2)'
case_ lower_doubled_prefactor FAILED "$LO" "$T/l3" invalid
case_ lb_upper_original CHECKED "$LB" "$D/lb_upper.cert.txt" invalid
case_ lb_upper_answer_swapped FAILED "$LB" "$D/lb_upper.cert.txt" valid
mutate "$D/lb_upper.cert.txt" "$T/b1" 'c["query"]["kind"] = "ub"'
case_ lb_upper_kind_restated FAILED "$LB" "$T/b1" invalid
case_ boxes_original CHECKED "$BX" "$D/upper_boxes.cert.txt" valid
mutate "$D/upper_boxes.cert.txt" "$T/x1" 'c["boxes"][c["templates"][1]["pred"]][0] = ["2", "3"]'
case_ boxes_shrunk FAILED "$BX" "$T/x1" valid
case_ expu_original CHECKED "$EU" "$D/lower_expu.cert.txt" valid
mutate "$D/lower_expu.cert.txt" "$T/e1" 'c["expu"]["lambda"] = "1/2"'
case_ expu_lambda_half FAILED "$EU" "$T/e1" valid
case_ polyexp_original CHECKED "$PE" "$D/upper_polyexp.cert.txt" valid
mutate "$D/upper_polyexp.cert.txt" "$T/p1" 'p = c["templates"][0]["poly"]; p["coef"] = [str(F(x) * 2) for x in p["coef"]]'
case_ polyexp_doubled_h FAILED "$PE" "$T/p1" valid
mutate "$D/upper_polyexp.cert.txt" "$T/p2" 'p = c["templates"][0]["poly"]; p["coef"] = [str(F(x) * F(9, 10)) for x in p["coef"]]'
case_ polyexp_scaled_h FAILED "$PE" "$T/p2" valid
case_ lpolyexp_original CHECKED "$LP" "$D/lower_polyexp.cert.txt" valid
mutate "$D/lower_polyexp.cert.txt" "$T/q1" 'p = c["templates"][0]["poly"]; p["coef"] = [str(F(x) * F(101, 100)) for x in p["coef"]]'
case_ lpolyexp_raised_h FAILED "$LP" "$T/q1" valid
mutate "$D/lower_polyexp.cert.txt" "$T/q2" 'p = c["templates"][0]["poly"]; p["coef"] = [str(F(x) * F(9, 10)) for x in p["coef"]]'
case_ lpolyexp_lowered_h FAILED "$LP" "$T/q2" valid
mutate "$D/lower_polyexp.cert.txt" "$T/q3" 'c["templates"][2]["poly"]["bases"] = ["3/4"]'
case_ lpolyexp_base_not_shared FAILED "$LP" "$T/q3" valid
mutate "$D/lower_polyexp.cert.txt" "$T/q4" 'c["ranking"] = [["0" for x in r] for r in c["ranking"]]'
case_ lpolyexp_zero_ranking FAILED "$LP" "$T/q4" valid
case_ lpolyexp_answer_swapped FAILED "$LP" "$D/lower_polyexp.cert.txt" invalid
# The polynomial lower template on a level split of two coordinates (the killed walk whose restart count is the
# variable k, from x = 3, k = 2): one template q(x) (2/3)^x per level of k, base 1 in k; the stage's certificate
# re-checks; one level's polynomial raised by a hundredth breaks post-fixedness at the start (FAILED); a base other
# than 1 in k leaves eta' a function of two coordinates on an unbounded leaf (UNDECIDED, never CHECKED); the answer
# swapped is FAILED.
LL=benchmarks/pGCL/bounds/exponential_walks/killed_walk_restart_counter_reach_zero_from_3_with_2_lower_at_value_valid.pgcl
case_ lpolylevels_original CHECKED "$LL" "$D/lower_polyexp_levels.cert.txt" valid
mutate "$D/lower_polyexp_levels.cert.txt" "$T/w1" 'p = c["templates"][2]["poly"]; p["coef"] = [str(F(x) * F(101, 100)) for x in p["coef"]]'
case_ lpolylevels_raised_level FAILED "$LL" "$T/w1" valid
mutate "$D/lower_polyexp_levels.cert.txt" "$T/w2" '[t["poly"].__setitem__("bases", [t["poly"]["bases"][0], "3/4"]) for t in c["templates"] if t.get("poly")]'
case_ lpolylevels_base_in_k UNDECIDED "$LL" "$T/w2" valid
case_ lpolylevels_answer_swapped FAILED "$LL" "$D/lower_polyexp_levels.cert.txt" invalid
# A level split (the walk of steps -2 and +1 from 10, upper, 16 levels of x from 0 and the rest): the stage's
# certificate re-checks; without its "levels" record the leaves lie in no class (UNDECIDED); a split off the claimed
# lattice is FAILED; a level's factor halved, or the rest's lowered by a tenth, breaks an obligation (FAILED).
LV=benchmarks/QFL/bounds/wang21/walk_down_two_up_one_past_1000_from_10_paper_bound_valid.qhes
case_ levels_original CHECKED "$LV" "$D/upper_levels.cert.txt" valid
mutate "$D/upper_levels.cert.txt" "$T/v1" 'c["levels"] = None'
case_ levels_dropped UNDECIDED "$LV" "$T/v1" valid
mutate "$D/upper_levels.cert.txt" "$T/v2" 'c["levels"]["L_init"][2] = "2"'
case_ levels_off_lattice FAILED "$LV" "$T/v2" valid
mutate "$D/upper_levels.cert.txt" "$T/v3" 'c["templates"][5]["u"] = str(F(c["templates"][5]["u"]) / 2)'
case_ levels_level_halved FAILED "$LV" "$T/v3" valid
mutate "$D/upper_levels.cert.txt" "$T/v4" 'c["templates"][-1]["u"] = str(F(c["templates"][-1]["u"]) * F(9, 10))'
case_ levels_rest_lowered FAILED "$LV" "$T/v4" valid
# A draw in a guard (rnd u in [0, 1]. if u <= 1/2 then ... else ...), read as the finite sum it equals (the cells
# between the draw's constant thresholds, each weighted by its length): the stage's upper certificate on the integer
# countdown re-checks; the same certificate on the file with the threshold moved to 3/5 (true value 9/25 > 3/10) is
# FAILED, and with the draw used as a value (a continuous draw) or an integer division in the body it is UNCHECKED.
RD=benchmarks/QFL/bounds/exact_values/integer_countdown_three_tenths_valid.qhes
case_ rnd_original CHECKED "$RD" "$D/upper_rnd.cert.txt" valid
sed 's/u <= 0.5/u <= 0.6/' "$RD" > "$T/rnd_moved.qhes"
case_ rnd_threshold_moved FAILED "$T/rnd_moved.qhes" "$D/upper_rnd.cert.txt" valid
sed 's/if u <= 0.5 then P (x - 1) else 0.0/u * P (x - 1)/' "$RD" > "$T/rnd_value.qhes"
case_ rnd_used_as_value UNCHECKED "$T/rnd_value.qhes" "$D/upper_rnd.cert.txt" valid
sed 's/P (x - 1)/P (x \/ 2)/' "$RD" > "$T/int_div.qhes"
case_ int_division UNCHECKED "$T/int_div.qhes" "$D/upper_rnd.cert.txt" valid
# The Printer's syntax (`where`, `#tvarN` names, int-sorted arguments) as the generator of the .qhes twins writes it,
# here the same countdown rewritten so; the system a record prints (real(p/q) literals, int_to_real around integer
# arithmetic: an SGCL program's lower bound) re-checks too, and its mutant with a halved query bound answered the
# other way is FAILED.
{ echo '#tvar0 2 <= 0.3'; echo 'where'; echo '#tvar0 (x : int) : real =mu'
  echo '  (if x <= 0 then 1.0 else (rnd u in [0.0, 1.0]. if u <= 0.5 then (#tvar0 ((- 1) + x)) else 0.0));'; } > "$T/printer.qhes"
mutate "$D/upper_rnd.cert.txt" "$T/r1" 'c["query"]["pred"] = "#tvar0"; c["lattice"] = {"#tvar0": c["lattice"]["P"]}; c["cut"] = ["#tvar0"]; c["boxes"] = {"#tvar0": c["boxes"]["P"]}; c["classes"] = {"#tvar0": c["classes"]["P"]}; c["templates"][0]["pred"] = "#tvar0"'
case_ printer_syntax CHECKED "$T/printer.qhes" "$T/r1" valid
SG=benchmarks/SGCL/bounds/simple/integer_difference_truncated_lower_valid.sgcl
case_ printed_int_to_real CHECKED "$SG" "$D/lower_printed_int.cert.txt" valid
case_ printed_answer_swapped FAILED "$SG" "$D/lower_printed_int.cert.txt" invalid
# algebra NAME WANT PYTHON-EXPR: WANT is "nonneg" when the expression (using c, the checker module, and F) is None
FV=benchmarks/QFL/bounds/finite_table/four_cards_draws_multiple_of_four_lower_26_hundredths_valid.qhes
FI=benchmarks/QFL/bounds/finite_table/four_cards_draws_multiple_of_four_lower_2643_ten_thousandths_invalid.qhes
case_ table_original CHECKED "$FV" "$D/finite_table_valid.cert.txt" valid
case_ table_invalid_original CHECKED "$FI" "$D/finite_table_invalid.cert.txt" invalid
mutate "$D/finite_table_valid.cert.txt" "$T/t1" 'c["states"][5][2] = str(F(c["states"][5][2]) * F(101, 100))'
case_ table_value_scaled FAILED "$FV" "$T/t1" valid
mutate "$D/finite_table_valid.cert.txt" "$T/t2" 'del c["states"][7]'
case_ table_state_dropped FAILED "$FV" "$T/t2" valid
mutate "$D/finite_table_valid.cert.txt" "$T/t3" '[s.__setitem__(2, "1") for s in c["states"] if F(s[2]) == 0]'
case_ table_zero_states_raised FAILED "$FV" "$T/t3" valid
mutate "$D/finite_table_valid.cert.txt" "$T/t4" 'c["value"] = "1/2"; c["states"][int(c["start"])][2] = "1/2"'
case_ table_start_replaced FAILED "$FV" "$T/t4" valid
sed 's/>= 0.26$/>= 0.27/' "$FV" > "$T/table_moved.qhes"
case_ table_bound_moved FAILED "$T/table_moved.qhes" "$D/finite_table_valid.cert.txt" valid
case_ table_answer_swapped FAILED "$FI" "$D/finite_table_invalid.cert.txt" valid
SL=$D/self_loop_zero_value_upper_half_valid.qhes
case_ table_least CHECKED "$SL" "$D/finite_table_loop_least.cert.txt" valid
case_ table_not_least FAILED "$SL" "$D/finite_table_loop_not_least.cert.txt" invalid
# A certificate line cut at a fixed width (a job that kept only the first 600 columns of each trace line) is not one
# JSON object: one RESULT line UNCHECKED naming the line and the parse error, exit 3, and nothing on stderr (no
# traceback); its certstat line reads no mode and the bound err:JSONDecodeError.
cut -c1-600 "$D/finite_table_valid.cert.txt" > "$T/cut600"
got=$(python3 -I "$C" "$FV" "$T/cut600" valid 2> "$T/cut600.err"); rc=$?
if [ $rc -eq 3 ] && [ ! -s "$T/cut600.err" ] && [[ $got == "RESULT $FV UNCHECKED malformed certificate line 1 of "*JSONDecodeError* ]]
then pass=$((pass+1)); echo "ok   table_truncated_line: exit $rc, $got"
else fail=$((fail+1)); echo "FAIL table_truncated_line: exit $rc, $got, stderr $(head -c 200 "$T/cut600.err")"; fi
# certstat_ NAME WANT FILE CERT VERDICT: the line script/measure/exptempl_rq.py's certstat writes into each job's
# summary must read the mode and the bound at the query state as WANT (the check's own result is case_'s).  A
# finite-table record has no classes or templates: its value at the query state is the table's start entry, which must
# be the query's own state.
certstat_() {
  local name=$1 want=$2 got
  got=$(python3 -I script/measure/exptempl_rq.py certstat "$3" "$4" "$5" 2>&1 | tail -1 | cut -f2,4 | tr '\t' ' ')
  if [ "$got" = "$want" ]; then pass=$((pass+1)); echo "ok   $name: $got"
  else fail=$((fail+1)); echo "FAIL $name: wanted $want, got $got"; fi
}
certstat_ table_certstat_value "finite_table 0.2642017" "$FV" "$D/finite_table_valid.cert.txt" valid
certstat_ table_invalid_certstat_value "finite_table 0.2642017" "$FI" "$D/finite_table_invalid.cert.txt" invalid
certstat_ table_loop_certstat_zero "finite_table 0" "$SL" "$D/finite_table_loop_least.cert.txt" valid
mutate "$D/finite_table_valid.cert.txt" "$T/t5" 'c["states"][0], c["states"][1] = c["states"][1], c["states"][0]'
certstat_ table_certstat_start_moved "finite_table err:ValueError" "$FV" "$T/t5" valid
certstat_ table_certstat_truncated "- err:JSONDecodeError" "$FV" "$T/cut600" valid
algebra() {
  local name=$1 want=$2 got
  got=$(python3 -I -c '
import importlib.util, sys
spec = importlib.util.spec_from_file_location("c", sys.argv[1]); c = importlib.util.module_from_spec(spec)
spec.loader.exec_module(c); F = c.F
box = [((F(1), F(0)), F(-3)), ((F(-1), F(0)), F(0)), ((F(0), F(1)), F(-3)), ((F(0), F(-1)), F(0))]
box1 = [((F(1), F(0)), F(-3)), ((F(-1), F(0)), F(1)), ((F(0), F(1)), F(-3)), ((F(0), F(-1)), F(0))]
big = [((F(1), F(0)), F(-5)), ((F(-1), F(0)), F(-5)), ((F(0), F(1)), F(-5)), ((F(0), F(-1)), F(-5))]
sq = {(2, 0): F(1), (1, 1): F(-2), (0, 2): F(1)}
mz = {(4, 2): F(1), (2, 4): F(1), (2, 2): F(-3), (0, 0): F(1)}
r = eval(sys.argv[2])
if r is not None and isinstance(r, tuple):
    p, reg = eval(sys.argv[3])
    assert c.peval(p, r) < 0 and all(c.aff_eval(h, r) <= 0 for h in reg)
print("nonneg" if r is None else "negative")
' "$C" "$3" "${4:-None}" 2>&1 | tail -1)
  if [ "$got" = "$want" ]; then pass=$((pass+1)); echo "ok   $name: $got"
  else fail=$((fail+1)); echo "FAIL $name: wanted $want, got $got"; fi
}
algebra square_on_box nonneg 'c.real_nonneg(sq, box, 2)'
algebra motzkin_on_box nonneg 'c.real_nonneg(mz, big, 2)'
algebra motzkin_minus negative 'c.real_nonneg({**mz, (0, 0): F(999, 1000)}, big, 2)' \
  '({**mz, (0, 0): F(999, 1000)}, big)'
algebra below_sqrt2 negative 'c.real_nonneg_1d([F(-2), F(0), F(1)], F(141421, 100000), F(2))'
algebra above_sqrt2 nonneg 'c.real_nonneg_1d([F(-2), F(0), F(1)], F(141422, 100000), F(2))'
algebra square_times_left negative 'c.real_nonneg(c.pmul(sq, {(1, 0): F(1), (0, 0): F(-1)}), box, 2)' \
  '(c.pmul(sq, {(1, 0): F(1), (0, 0): F(-1)}), box)'
algebra square_times_right nonneg 'c.real_nonneg(c.pmul(sq, {(1, 0): F(1), (0, 0): F(-1)}), box1, 2)'
echo "test_check_exp_certificates: $pass passed, $fail failed"
[ $fail -eq 0 ]
