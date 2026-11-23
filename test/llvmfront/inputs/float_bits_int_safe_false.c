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
/* a float made from bits and copied, the violation decided by an integer: NO */
int main(void) { float f = __p2a_b2f_32((unsigned)__VERIFIER_nondet_int()); float g = f; int n = __VERIFIER_nondet_int(); if (n == 1) reach_error(); return (int)sizeof g - 4; }
