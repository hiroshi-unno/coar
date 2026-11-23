extern void abort(void);
extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((__nothrow__, __leaf__, __noreturn__));
void reach_error(void) { __assert_fail("0", "t.c", 3U, "reach_error"); }
extern int __VERIFIER_nondet_int(void);
extern float __VERIFIER_nondet_float(void);
extern double __VERIFIER_nondet_double(void);
extern unsigned long long __VERIFIER_nondet_ulonglong(void);
/* the new Ptr2Arr reinterpretation and approximation functions, declared only */
extern unsigned int __p2a_f2b_32(float);
extern float __p2a_b2f_32(unsigned int);
extern unsigned long long __p2a_f2b_64(double);
extern double __p2a_b2f_64(unsigned long long);
extern double __p2a_inexact_double(void);
/* a double taken to its bits and back, as a union of a double and two words is
   written: the violation is decided by integers alone, so YES */
int main(void) { double x = __VERIFIER_nondet_double(); unsigned long long b = __p2a_f2b_64(x); b = b % 4294967296ULL + (b / 4294967296ULL) * 4294967296ULL; double y = __p2a_b2f_64(b); int n = __VERIFIER_nondet_int(); if (n > 5 && y == y) { if (n < 3) reach_error(); } return 0; }
