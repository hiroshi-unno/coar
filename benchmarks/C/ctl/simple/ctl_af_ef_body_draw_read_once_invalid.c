// body() draws x, sets b = 1, and only then branches on x: c becomes 1 when
// x > 0 and 2 otherwise.  AF(b == 1 && EF(c == 2)) asks every path to reach a
// state with b == 1 from which c == 2 is still reachable.  On a path whose
// draw gave x > 0 every state with b == 1 lies after the draw, so c == 2 is
// unreachable from it, and the property fails: invalid.  Moving the draw to
// the branch (the single read of x made a fresh choice) leaves a state with
// b == 1 before the choice, from which c == 2 is reachable, and turned the
// answer into valid.
// expected: -p cctl invalid
int x;
int b;
int c;
int __phi() { return CAF( CAND( CAP(b == 1), CEF( CAP(c == 2) ) ) ); }
void init() { b = 0; c = 0; }
int body() {
  x = nondet();
  b = 1;
  if (x > 0) { c = 1; } else { c = 2; }
  while (1) { }
}
int main() {}
