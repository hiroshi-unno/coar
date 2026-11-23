/* A __VERIFIER_nondet_T declared with a wider result still returns a T. */
extern int __VERIFIER_nondet_char(void);
extern int __VERIFIER_nondet_ushort(void);
int main(void) { int c = __VERIFIER_nondet_char(); int u = __VERIFIER_nondet_ushort(); return c + u; }
