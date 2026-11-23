// main returns before p.  With the final state repeated for ever, x == 1 never
// comes; with no run after the end, the only path is no run and the property
// holds vacuously.
// expected: -p cltl invalid (a terminating run stutters, the default);
//           valid with temporal_semantics.terminating = No_run
//           (config/solver/muval_tl_terminating_no_run.json)
//@ ltl invariant a: <>(AP(x == 1));
int x = 0;
int main() { x = 2; return 0; }
