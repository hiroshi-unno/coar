/* unreach-call: the renamed input error event is not a violation; expected YES */
extern void reach_error(void);
extern void __p2a_input_reach_error_1(void);
extern int __VERIFIER_nondet_int(void);
int main(void) {
  int x = __VERIFIER_nondet_int();
  if (x == 3) __p2a_input_reach_error_1();
  return 0;
}
