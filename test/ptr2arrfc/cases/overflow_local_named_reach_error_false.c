/* p2a-expect: normal+check-overflow=77 */
/* A block-scope local named reach_error beside the extern declaration of
   the error function, an operand of an addition that overflows on every
   execution. */
#include <limits.h>
extern void reach_error(void);
int main(void) {
  int x = INT_MAX;
  { int reach_error = 1; x = x + reach_error; }
  return x < 0;
}
