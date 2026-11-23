extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((__nothrow__, __leaf__, __noreturn__));
void reach_error(void) { __assert_fail("0", "b.c", 3U, "reach_error"); }
extern unsigned short __VERIFIER_nondet_ushort(void);
extern unsigned short htons(unsigned short) __attribute__((__nothrow__, __const__));
extern unsigned short ntohs(unsigned short) __attribute__((__nothrow__, __const__));
int main(void) { unsigned short x = __VERIFIER_nondet_ushort(); if (ntohs(htons(x)) != x) reach_error(); return 0; }
