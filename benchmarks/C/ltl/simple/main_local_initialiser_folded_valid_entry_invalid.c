// A local of main's outermost block with an initialiser: folded into the
// initial state, i is 0 in the first observed state; read from main's entry,
// i is indeterminate in the first state, before its declaration runs.
// expected: -p cltl valid (leading assignments folded, the default);
//           invalid with temporal_semantics.initial = Main_entry
//           (config/solver/muval_tl_main_entry.json)
//@ ltl invariant a: [](AP(i == 0));
int main() { int i = 0; while (1) {} return 0; }
