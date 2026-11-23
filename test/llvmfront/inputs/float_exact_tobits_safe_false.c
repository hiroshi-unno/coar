extern void abort(void);
extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((__nothrow__, __leaf__, __noreturn__));
void reach_error(void) { __assert_fail("0", "t.c", 3U, "reach_error"); }
extern int __VERIFIER_nondet_int(void);
extern float __VERIFIER_nondet_float(void);
extern double __VERIFIER_nondet_double(void);
/* the error is reached, but a read of a float's bits keeps no NaN pattern, so MAYBE */
int main(void) { float f = 1.0f; unsigned u = __builtin_bit_cast(unsigned, f); if (u == 0x3f800000u) reach_error(); return 0; }
