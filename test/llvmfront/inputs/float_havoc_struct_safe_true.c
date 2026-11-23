extern void abort(void);
extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((__nothrow__, __leaf__, __noreturn__));
void reach_error(void) { __assert_fail("0", "t.c", 3U, "reach_error"); }
extern int __VERIFIER_nondet_int(void);
extern float __VERIFIER_nondet_float(void);
extern double __VERIFIER_nondet_double(void);
/* a struct with float fields, initialised, copied, passed and returned by value */
struct s { int n; float f; double g[2]; };
struct s gs = { 3, 1.5f, { 0.0, -2.0 } };
struct s id(struct s x) { return x; }
int main(void) { struct s a = gs; a.f = a.f + 1.0f; struct s b = id(a); if (b.n != 3) reach_error(); return 0; }
