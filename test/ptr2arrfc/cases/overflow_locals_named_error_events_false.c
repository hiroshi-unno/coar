/* p2a-expect: normal+check-overflow=77 */
/* A parameter named __VERIFIER_error, the older name of the error event, and
   a local function pointer named reach_error called in the same function,
   whose multiplication overflows on every execution. */
#include <limits.h>
static void noop(void) {}
int twice(int __VERIFIER_error) {
  void (*reach_error)(void) = noop;
  reach_error();
  return __VERIFIER_error * 2;
}
int main(void) { return twice(INT_MAX) != 0; }
