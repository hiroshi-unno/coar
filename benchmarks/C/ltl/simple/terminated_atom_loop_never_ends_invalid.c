// __terminated is true exactly where the run has terminated (the statement
// every return from main reaches).  This loop never ends, so the run never
// terminates: LTL-VerP's reach-avoid shape F(terminated) /\ G(x >= 0) fails.
// expected: -p cltl invalid
//@ ltl invariant a: <>(AP(__terminated == 1)) && [](AP(x >= 0));
int x = 0;
int main() { while (1) { x = x + 1; } return 0; }
