/* --scalar-cells shape: a scalar global made arbitrary at the allocation,
   in a loop; unreach-call, expected NO */
extern void reach_error(void);
extern int __VERIFIER_nondet_int(void);
int p2a_cell3;
void __p2a_arbitrary_p2a_cell3(void) { return; }
int main(void) {
  int i = 0;
  while (i < 2) {
    __p2a_arbitrary_p2a_cell3();
    if (i == 1 && p2a_cell3 == 5) reach_error();
    p2a_cell3 = 0;
    i++;
  }
  return 0;
}
