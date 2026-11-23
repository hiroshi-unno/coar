extern void abort(void);
extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((__nothrow__, __leaf__, __noreturn__));
void reach_error(void) { __assert_fail("0", "t.c", 3U, "reach_error"); }
extern int __VERIFIER_nondet_int(void);
extern float __VERIFIER_nondet_float(void);
extern double __VERIFIER_nondet_double(void);
/* the same float, which lies above 3.14f: reached, and no bits of a float are read, so NO */
int main(void) { unsigned u = 0x40490fdbu; float f = __builtin_bit_cast(float, u); if (f > 3.14f) reach_error(); return 0; }
