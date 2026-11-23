extern void abort(void);
extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((__nothrow__, __leaf__, __noreturn__));
void reach_error(void) { __assert_fail("0", "t.c", 3U, "reach_error"); }
extern int __VERIFIER_nondet_int(void);
extern float __VERIFIER_nondet_float(void);
extern double __VERIFIER_nondet_double(void);
/* the violation depends on a conversion to int, which the havoc reading makes arbitrary: MAYBE */
int main(void) { double d = 2.5; int x = (int)d; if (x == 2) reach_error(); return 0; }
