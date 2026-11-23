/* unreach-call: an uninitialised heap cell may hold 7; expected NO */
extern void reach_error(void);
int p2a_region0[100000];
int p2a_region0_free = 0;
void __p2a_arbitrary_p2a_region0(void) { return; }
int main(void) {
  __p2a_arbitrary_p2a_region0();
  int p = p2a_region0_free; p2a_region0_free += 1;
  if (p2a_region0[p] == 7) reach_error();
  return 0;
}
