extern void abort(void);
extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((__nothrow__, __leaf__, __noreturn__));
void reach_error(void) { __assert_fail("0", "t.c", 3U, "reach_error"); }
extern int __VERIFIER_nondet_int(void);
extern float __VERIFIER_nondet_float(void);
extern double __VERIFIER_nondet_double(void);
/* an integer pattern read as a float: 0x40490fdb is pi rounded to float */
int main(void) { unsigned u = 0x40490fdbu; float f = __builtin_bit_cast(float, u); if (!(f > 3.14f && f < 3.15f)) reach_error(); return 0; }
