/* p2a-expect: normal+check-overflow=134 */
/* No overflow, but the input's own reach_error (the unreach-call property's,
   an ordinary function under --check-overflow) is called after a block whose
   local of the same name shadows it: neither is the overflow marker. */
#include <stdlib.h>
void reach_error(void) { abort(); }
int main(void) {
  int x = 5;
  { int reach_error = 2; x = x * reach_error; }
  if (x == 10) reach_error();
  return 0;
}
