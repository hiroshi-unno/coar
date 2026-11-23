/* unreach-call after the old Ptr2Arr: free(p) on an index, then a read of
   the block's value; expected YES */
#include <stdlib.h>
extern void reach_error(void);
extern int __VERIFIER_nondet_int(void);
int memory0[100000];
int memory0_freeIndex = 1;
int allocate_memory0(int size) { int a = memory0_freeIndex; memory0_freeIndex += size; return a; }
int main(void) {
  int p = allocate_memory0(1);
  memory0[p] = 4;
  free(p);
  free(0);
  if (memory0[p] != 4) reach_error();
  return 0;
}
