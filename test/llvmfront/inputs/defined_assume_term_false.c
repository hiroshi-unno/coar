/* termination: a defined __VERIFIER_assume that exits; y >= 0 lets y be 0;
   expected NO */
#include <stdlib.h>
extern int __VERIFIER_nondet_int(void);
void __VERIFIER_assume(int cond) { if (!cond) exit(0); }
int main(void) {
  int x = __VERIFIER_nondet_int();
  int y = __VERIFIER_nondet_int();
  __VERIFIER_assume(y >= 0);
  while (x > 0) x -= y;
  return 0;
}
