// __terminated is true exactly where the run has terminated.  main returns
// with x == 5, so F(terminated) /\ G(x >= 0) holds.
// expected: -p cltl valid
//@ ltl invariant a: <>(AP(__terminated == 1)) && [](AP(x >= 0));
int x = 0;
int main() { x = 5; return 0; }
