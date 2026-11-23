extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((__nothrow__, __leaf__, __noreturn__));
void reach_error(void) { __assert_fail("0", "d.c", 3U, "reach_error"); }
extern int __VERIFIER_nondet_int(void) __attribute__((__nothrow__)) __attribute__((__pure__));
int main(void) { int x = __VERIFIER_nondet_int(); if (x == 7) reach_error(); return 0; }
