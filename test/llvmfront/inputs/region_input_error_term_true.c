/* the input's own error event renamed by the new Ptr2Arr, declared only:
   it ends the execution; termination, expected YES */
extern void __p2a_input_reach_error(void);
extern int __VERIFIER_nondet_int(void);
int main(void) {
  int x = __VERIFIER_nondet_int();
  while (1) {
    if (x > 100) __p2a_input_reach_error();
    x++;
  }
  return 0;
}
