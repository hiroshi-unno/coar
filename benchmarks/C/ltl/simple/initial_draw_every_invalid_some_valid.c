// The initial state draws y.  Some initial states have y > 0 for ever, others
// do not.
// expected: -p cltl invalid (every initial state, the default);
//           valid with temporal_semantics.initial_quantifier = Some_initial_state
//           (config/solver/muval_tl_some_initial_state.json)
//@ ltl invariant a: [](AP(y > 0));
extern int __VERIFIER_nondet_int(void);
int main() { int y = __VERIFIER_nondet_int(); while (1) {} return 0; }
