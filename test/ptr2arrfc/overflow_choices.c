/* The choice functions of ptr2arr --wrap-integers=arbitrary against a
   reference. tests/overflow_conds.sh transforms tests/overflow_conds_ops.c
   with that option and compiles the output's choice functions (with main
   renamed away) with this file. Each choice function must draw from
   __VERIFIER_nondet_sN() exactly when the operation's exact result is out of
   its type's range -- for a left shift also when the shifted value is
   negative, which C11 leaves undefined -- and otherwise return the exact
   result. The operand pairs are those of tests/overflow_conds.c, less a
   division by zero and a shift count out of range, which stay undefined.
   Prints the number of disagreements per function and "checked N"; exit
   status 1 on any disagreement. */
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>

static int drawn;
#define SENTINEL 12345
int __VERIFIER_nondet_s32(void) { drawn = 1; return SENTINEL; }
long long __VERIFIER_nondet_s64(void) { drawn = 1; return SENTINEL; }
/* the draws of the transformed main, which is never called */
int __VERIFIER_nondet_int(void) { return 0; }
long long __VERIFIER_nondet_longlong(void) { return 0; }

int __p2a_choose_add_s32(int, int);
int __p2a_choose_sub_s32(int, int);
int __p2a_choose_mul_s32(int, int);
int __p2a_choose_neg_s32(int);
int __p2a_choose_div_s32(int, int);
int __p2a_choose_shl_s32_s32(int, int);
int __p2a_choose_rem_s32(int, int);
long long __p2a_choose_add_s64(long long, long long);
long long __p2a_choose_sub_s64(long long, long long);
long long __p2a_choose_mul_s64(long long, long long);
long long __p2a_choose_neg_s64(long long);
long long __p2a_choose_div_s64(long long, long long);
long long __p2a_choose_shl_s64_s32(long long, int);
long long __p2a_choose_rem_s64(long long, long long);
int __p2a_choose_shl_s32_by5(int);
long long __p2a_choose_shl_s64_by33(long long);

static unsigned long long state = 88172645463325252ULL;
static unsigned long long next(void) {
  state ^= state << 13; state ^= state >> 7; state ^= state << 17;
  return state;
}

static long long edges[200];
static int nedges;
static void edge_values(int w) {
  long long max = w == 64 ? LLONG_MAX : INT_MAX, min = w == 64 ? LLONG_MIN : INT_MIN;
  long long base[] = { 0, 1, -1, 2, -2, 3, -3, max, max - 1, max - 2, min, min + 1, min + 2,
                       max / 2, max / 2 + 1, min / 2, min / 2 - 1, max / 3, min / 3 };
  nedges = 0;
  for (unsigned i = 0; i < sizeof base / sizeof *base; i++) edges[nedges++] = base[i];
  for (int k = 1; k < w - 1; k += 3) {
    long long p = 1LL << k;
    edges[nedges++] = p; edges[nedges++] = -p; edges[nedges++] = p + 1; edges[nedges++] = -p - 1;
  }
}

static long long rnd(int w) {
  long long v = (long long)next();
  switch (next() % 4) {
  case 0: return w == 64 ? v : (int)v;
  case 1: return v % 70000;
  case 2: return edges[next() % nedges] + (long long)(next() % 5) - 2;
  default: return w == 64 ? v >> (next() % 63) : (int)(v >> (next() % 63));
  }
}

static int fits(long long v, int w) { return w == 64 || (v >= INT_MIN && v <= INT_MAX); }

/* the reference: does the operation yield an arbitrary value?  When it does
   not, *r is its exact result (b != 0 for a division, 0 <= b < w for a
   shift).  No __int128: the ILP32 build has none. */
static int ref(int op, long long a, long long b, int w, long long *r) {
  long long min = w == 64 ? LLONG_MIN : INT_MIN;
  int o;
  switch (op) {
  case 0: o = __builtin_add_overflow(a, b, r); break;
  case 1: o = __builtin_sub_overflow(a, b, r); break;
  case 2: o = __builtin_mul_overflow(a, b, r); break;
  case 3: o = a == min; *r = o ? 0 : -a; break;
  case 4: o = a == min && b == -1; *r = o ? 0 : a / b; break;
  case 5:
    if (a < 0) return 1;
    if (b == 63) { o = a != 0; *r = 0; break; }
    o = __builtin_mul_overflow(a, 1LL << b, r);
    break;
  default: o = a == min && b == -1; *r = o ? 0 : a % b;
  }
  return o || !fits(*r, w);
}

static long long call(int op, long long a, long long b, int w) {
  if (w == 32) {
    switch (op) {
    case 0: return __p2a_choose_add_s32((int)a, (int)b);
    case 1: return __p2a_choose_sub_s32((int)a, (int)b);
    case 2: return __p2a_choose_mul_s32((int)a, (int)b);
    case 3: return __p2a_choose_neg_s32((int)a);
    case 4: return __p2a_choose_div_s32((int)a, (int)b);
    case 5: return __p2a_choose_shl_s32_s32((int)a, (int)b);
    default: return __p2a_choose_rem_s32((int)a, (int)b);
    }
  } else {
    switch (op) {
    case 0: return __p2a_choose_add_s64(a, b);
    case 1: return __p2a_choose_sub_s64(a, b);
    case 2: return __p2a_choose_mul_s64(a, b);
    case 3: return __p2a_choose_neg_s64(a);
    case 4: return __p2a_choose_div_s64(a, b);
    case 5: return __p2a_choose_shl_s64_s32(a, (int)b);
    default: return __p2a_choose_rem_s64(a, b);
    }
  }
}

int main(void) {
  static const char *names[] = { "add", "sub", "mul", "neg", "div", "shl", "rem" };
  long long checked = 0, bad = 0;
  for (int w = 32; w <= 64; w += 32) {
    edge_values(w);
    for (int op = 0; op < 7; op++) {
      long long d = 0;
      for (int pass = 0; pass < 2; pass++) {
        long long n = pass == 0 ? (long long)nedges * nedges : 2000000;
        for (long long i = 0; i < n; i++) {
          long long a, b;
          if (pass == 0) { a = edges[i / nedges]; b = edges[i % nedges]; }
          else { a = rnd(w); b = rnd(w); }
          if (op == 5) b = pass == 0 ? (i % (w + 3)) - 1 : (long long)(next() % (w + 4)) - 2;
          if ((op == 4 || op == 6) && b == 0) continue;
          if (op == 5 && (b < 0 || b >= w)) continue;
          if (!fits(a, w) || (op != 5 && !fits(b, w))) continue;
          drawn = 0;
          long long r = call(op, a, b, w);
          checked++;
          long long x = 0;
          int expect = ref(op, a, b, w, &x);
          int ok = expect ? drawn && r == SENTINEL : !drawn && r == x;
          if (!ok) {
            if (d < 3) fprintf(stderr, "%s_s%d(%lld, %lld) = %lld: drawn %d, reference %d\n",
                               names[op], w, a, b, r, drawn, expect);
            d++;
          }
        }
      }
      printf("%s_s%d disagreements %lld\n", names[op], w, d);
      bad += d;
    }
  }
  /* the shifts by a constant count, against the same reference */
  for (int w = 32; w <= 64; w += 32) {
    int k = w == 32 ? 5 : 33;
    long long d = 0;
    edge_values(w);
    for (long long i = 0; i < nedges + 2000000; i++) {
      long long a = i < nedges ? edges[i] : rnd(w), x = 0;
      if (!fits(a, w)) continue;
      drawn = 0;
      long long r = w == 32 ? __p2a_choose_shl_s32_by5((int)a) : __p2a_choose_shl_s64_by33(a);
      checked++;
      int expect = ref(5, a, k, w, &x);
      if (!(expect ? drawn && r == SENTINEL : !drawn && r == x)) {
        if (d < 3) fprintf(stderr, "shl_s%d_by%d(%lld) = %lld: drawn %d, reference %d\n",
                           w, k, a, r, drawn, expect);
        d++;
      }
    }
    printf("shl_s%d_by%d disagreements %lld\n", w, k, d);
    bad += d;
  }
  printf("checked %lld\n", checked);
  return bad != 0;
}
