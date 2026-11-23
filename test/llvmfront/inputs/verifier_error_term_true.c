/* termination: __VERIFIER_error ends the execution; expected YES */
extern void __VERIFIER_error(void) __attribute__((__noreturn__));
extern int __VERIFIER_nondet_int(void);
int main(void) {
  int x = __VERIFIER_nondet_int();
  while (x > 0) {
    if (x == 7) __VERIFIER_error();
    x--;
  }
  return 0;
}
