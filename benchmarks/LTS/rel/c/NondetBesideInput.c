// The program of ../NondetBesideInput.t2 as C for -p ltsrel: input a (a global
// declared only), result the global y; the store y = a is overwritten and keeps
// a a variable of the translation.
extern int a;
int y;
extern int __VERIFIER_nondet_int(void);

int main(void) {
  y = a;
  y = __VERIFIER_nondet_int();
  return 0;
}
