// main's first step draws an initialised global.  Read before each step, the
// first letter is x == 0 and the next shows the drawn value, so a draw other
// than 0 satisfies neither invariant; read after each step, x is the drawn
// value from the first letter on and one invariant holds.
// expected: -p cltl invalid (atoms read before each step, the default);
//           valid with temporal_semantics.atom_read = After_step
//           (config/solver/muval_ultimate_ltl.json)
//@ ltl invariant a: [](AP(x == 0)) || [](AP(x != 0));
extern int __VERIFIER_nondet_int(void);
int x = 0;
int main() { x = __VERIFIER_nondet_int(); while (1) {} return 0; }
