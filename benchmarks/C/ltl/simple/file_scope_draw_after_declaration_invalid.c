// x is declared (static initialiser 0) and then drawn by a file-scope
// assignment, so it starts with any value and the branch can set y.  The
// optimiser used to read x's first initial entry, the static 0, and decide
// the branch as never taken: valid, wrongly.
// expected: -p cltl invalid
//@ ltl invariant a: [](AP(y == 0));
extern int __VERIFIER_nondet_int(void);
int x;
int y = 0;
x = __VERIFIER_nondet_int();
int main() { if (x > 0) { y = 1; } while (1) {} return 0; }
