/* termination: a defined __VERIFIER_nondet_String, in the shape the old
   Ptr2Arr leaves it (an index into memory0); expected YES */
extern int __VERIFIER_nondet_int(void);
char memory0[100000];
int memory0_freeIndex = 1;
int allocate_memory0(int size) {
  int allocatedIndex = memory0_freeIndex;
  memory0_freeIndex = memory0_freeIndex + size;
  return allocatedIndex;
}
int __VERIFIER_nondet_String(void) {
  int length = __VERIFIER_nondet_int();
  if (length < 1 || length > 1000) length = 1;
  int s = allocate_memory0(length);
  memory0[s + length - 1] = 0;
  return s;
}
int main(void) {
  int s = __VERIFIER_nondet_String();
  int n = 0;
  while (n < 1000 && memory0[s + n] != 0) n++;
  return n;
}
