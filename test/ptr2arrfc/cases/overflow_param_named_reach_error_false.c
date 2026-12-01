/* p2a-expect: normal+check-overflow=77 */
/* A parameter named reach_error, an operand of an addition that overflows
   on every execution: the overflow check placed in its function must reach
   the file-scope marker, never the parameter. */
#include <limits.h>
int add(int reach_error, int b) { return reach_error + b; }
int main(void) { return add(INT_MAX, 1) < 0; }
