extern void abort(void);
extern void exit(int);
extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((__nothrow__, __leaf__, __noreturn__));
void reach_error(void) { __assert_fail("0", "t.c", 3U, "reach_error"); }
extern unsigned int __VERIFIER_nondet_uint(void);
extern int __VERIFIER_nondet_int(void);
unsigned int __p2a_wrap_u32(unsigned int v) { return v; }
int __p2a_wrap_s32(int v) { return v; }
void __ptr2arr_assume(int c) { if (!c) exit(0); }
int main(void) { unsigned int u = __VERIFIER_nondet_uint(); if (u == 4294967295U) { u = __p2a_wrap_u32(u + 1U); if (u != 0U) reach_error(); } return 0; }
