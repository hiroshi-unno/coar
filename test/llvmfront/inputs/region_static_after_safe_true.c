/* unreach-call: the static object written after the marker keeps its value;
   expected YES (the marker gives arbitrary contents at the call, not at the
   start) */
extern void reach_error(void);
int p2a_region0[100000];
void __p2a_arbitrary_p2a_region0(void) { return; }
int main(void) {
  __p2a_arbitrary_p2a_region0();
  p2a_region0[0] = 0;          /* static int g = 0; lives in cell 0 */
  if (p2a_region0[0] != 0) reach_error();
  return 0;
}
