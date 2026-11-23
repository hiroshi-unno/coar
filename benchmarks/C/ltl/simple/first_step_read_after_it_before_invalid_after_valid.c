// The first letter of the word: the state before the first step (x == 0, the
// global's initialiser) or after it (x == 1).  main's assignment to an
// initialised global is a step, not folded into the initial state.
// expected: -p cltl invalid (atoms read before each step, the default);
//           valid with temporal_semantics.atom_read = After_step
//           (config/solver/muval_ultimate_ltl.json)
//@ ltl invariant a: [](AP(x == 1));
int x = 0;
int main() { x = 1; while (1) {} return 0; }
