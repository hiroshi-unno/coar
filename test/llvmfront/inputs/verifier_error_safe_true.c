/* unreach-call: __VERIFIER_error is not reachable; expected YES */
extern void __VERIFIER_error() __attribute__((__noreturn__));
extern int __VERIFIER_nondet_int(void);
int main(void) {
  int x = __VERIFIER_nondet_int();
  if (x > 10 && x < 11) __VERIFIER_error();
  return 0;
}
