// init() leaves r unconstrained and body() reads it once, in a branch that sets
// x to 1 when r > 0.  EG(x != 1) fails from every initial state with r > 0, so
// it does not hold of every initial state.  The single read of r is a
// parameter of the initial state, not a choice the path makes at the branch:
// read as a choice, the existential path took the else branch and the answer
// was valid.
// expected: -p cctl invalid
int r;
int x;
int __phi() { return CEG( CAP(x != 1) ); }
void init() { x = 0; }
int body() { if (r > 0) { x = 1; } while (1) { } }
int main() {}
