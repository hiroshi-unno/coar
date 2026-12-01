/* p2a-expect: normal+check-overflow=0 */
/* The control of overflow_param_named_reach_error_false.c: the same
   parameter named reach_error, an addition that reaches INT_MAX exactly and
   does not overflow. */
#include <limits.h>
int add(int reach_error, int b) { return reach_error + b; }
int main(void) { return add(INT_MAX - 1, 1) < 0; }
