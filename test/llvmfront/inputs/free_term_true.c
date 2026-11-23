/* termination after the old Ptr2Arr: free inside a loop that ends; expected YES */
#include <stdlib.h>
extern int __VERIFIER_nondet_int(void);
int memory0[100000];
int memory0_freeIndex = 1;
int allocate_memory0(int size) { int a = memory0_freeIndex; memory0_freeIndex += size; return a; }
int main(void) {
  int x = __VERIFIER_nondet_int();
  int p = allocate_memory0(1);
  while (x > 0) {
    free(p);
    x--;
  }
  return 0;
}
