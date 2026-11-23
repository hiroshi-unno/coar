// body() draws x, sets b = 1, and only then branches on x: c becomes 1 when
// x > 0 and 2 otherwise.  EF(b == 1 && EF(c == 1) && EF(c == 2)) asks for a
// reachable state with b == 1 from which both outcomes are still reachable.
// Every state with b == 1 lies after the draw, which has already decided c, so
// no such state exists: invalid.  Moving the draw to the branch (the single
// read of x made a fresh choice) creates one, the state just before the
// choice, and turned the answer into valid.
// expected: -p cctl invalid
int x;
int b;
int c;
int __phi() { return CEF( CAND( CAP(b == 1), CAND( CEF( CAP(c == 1) ), CEF( CAP(c == 2) ) ) ) ); }
void init() { b = 0; c = 0; }
int body() {
  x = nondet();
  b = 1;
  if (x > 0) { c = 1; } else { c = 2; }
  while (1) { }
}
int main() {}
