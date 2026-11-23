// The assume in body() fails at once (x == 0).  AF(x == 1): a blocked state
// has no successor, so AF holds vacuously there (the default); read as a
// stutter, the blocked state repeats and x == 1 never comes.
// expected: -p cctl valid (a blocked path is no run, the default);
//           invalid with temporal_semantics.blocked = Stutter
//           (config/solver/muval_tl_blocked_stutter.json)
int x;
int __phi() { return CAF( CAP(x == 1) ); }
void init() { x = 0; }
int body() { assume(x == 1); while (1) { } }
int main() {}
