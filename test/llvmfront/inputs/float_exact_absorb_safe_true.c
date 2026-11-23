extern void abort(void);
extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((__nothrow__, __leaf__, __noreturn__));
void reach_error(void) { __assert_fail("0", "t.c", 3U, "reach_error"); }
extern int __VERIFIER_nondet_int(void);
extern float __VERIFIER_nondet_float(void);
extern double __VERIFIER_nondet_double(void);
/* 1e8f + 1 rounds back to 1e8f (spacing 8), so the difference is 0 */
int main(void) { float x = 1e8f; float y = x + 1.0f; float r = y - x; if (r != 0.0f) reach_error(); return 0; }
