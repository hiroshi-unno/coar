/* the new Ptr2Arr's shape: a region array made arbitrary at main's head.
   A heap block read before it is written: termination, expected NO
   (read as C's zero-initialised global the loop would end: wrong YES) */
int p2a_region0[100000];
int p2a_region0_free = 0;
void __p2a_arbitrary_p2a_region0(void) { return; }
int main(void) {
  __p2a_arbitrary_p2a_region0();
  int p = p2a_region0_free; p2a_region0_free += 1;   /* p = malloc(sizeof(int)) */
  while (p2a_region0[p] != 0) { }
  return 0;
}
