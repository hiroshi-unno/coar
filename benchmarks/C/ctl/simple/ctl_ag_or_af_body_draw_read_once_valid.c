// body() draws x, sets b = 1, and only then branches on x: c becomes 1 when
// x > 0 and 2 otherwise.  AG(b != 1 || AF(c == 1) || AF(c == 2)) asks every
// reachable state with b == 1 to be one from which every path reaches c == 1,
// or one from which every path reaches c == 2.  Every state with b == 1 lies
// after the draw, which has already decided which of the two every path
// reaches: valid.  Moving the draw to the branch (the single read of x made a
// fresh choice) creates a state with b == 1 before the choice, from which
// neither holds of every path, and turned the answer into invalid.
// expected: -p cctl valid
int x;
int b;
int c;
int __phi() { return CAG( COR( CAP(b != 1), COR( CAF( CAP(c == 1) ), CAF( CAP(c == 2) ) ) ) ); }
void init() { b = 0; c = 0; }
int body() {
  x = nondet();
  b = 1;
  if (x > 0) { c = 1; } else { c = 2; }
  while (1) { }
}
int main() {}
