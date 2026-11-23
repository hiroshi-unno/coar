extern void abort(void);
extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((__nothrow__, __leaf__, __noreturn__));
void reach_error(void) { __assert_fail("0", "t.c", 3U, "reach_error"); }
extern int __VERIFIER_nondet_int(void);
extern float __VERIFIER_nondet_float(void);
extern double __VERIFIER_nondet_double(void);
/* a float read as an unsigned through memcpy: its term is not its bit pattern, so MAYBE */
int main(void) { float f = __VERIFIER_nondet_float(); unsigned u; __builtin_memcpy(&u, &f, 4); if (u == 7) reach_error(); return 0; }
