// An event-condition-action program in the RERS 2012 convention: calculate_output
// returns -2 on an input no rule accepts and leaves the state unchanged.  Input 2
// is rejected in the initial state, so repeating it never emits 25.
// expected: -p cltl invalid (the program as written: the loop goes on, the default);
//           valid with temporal_semantics.rejected_input = Error_no_run
//           (config/solver/muval_tl_rejected_input_error_no_run.json): the
//           rejecting step cuts the path, so every run reads 1 first
//@ ltl invariant positive: <>AP(output == 25);
extern void __VERIFIER_assume(int);
extern int __VERIFIER_nondet_int();
int a = 0;
int calculate_output(int input) {
  if (a == 0 && input == 1) { a = 1; return 25; }
  if (a == 1 && input == 2) { a = 0; return 26; }
  return -2;
}
int input, output;
int main() {
  output = -1;
  while (1) {
    input = __VERIFIER_nondet_int();
    __VERIFIER_assume(input >= 1 && input <= 2);
    output = calculate_output(input);
  }
}
