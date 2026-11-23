// Every path is blocked by an assume that fails (x is 1 there).  Read as no
// run, the program has no run and the property holds vacuously; read as a
// stutter, the blocked state x == 1 repeats for ever and violates it.
// expected: -p cltl valid (a blocked path is no run, the default);
//           invalid with temporal_semantics.blocked = Stutter
//           (config/solver/muval_tl_blocked_stutter.json)
//@ ltl invariant a: [](AP(x == 0) || AP(x == 2));
int x = 0;
int main() { x = 1; assume(x == 2); x = 2; while (1) {} return 0; }
