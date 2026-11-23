/* p2a-expect: normal=0 normal+check-overflow=0 normal+wrap-all=0 */
/* A fetch-and-op on a signed atomic integer wraps around (C11 7.17.7.5, and
   GCC's __atomic builtins likewise): no overflow, the value modulo 2^w. */
#include <limits.h>
#include <stdatomic.h>
atomic_int a = INT_MAX;
int b = INT_MIN;
int main(void) {
  int old = atomic_fetch_add(&a, 1);
  int before = __atomic_fetch_sub(&b, 1, __ATOMIC_SEQ_CST);
  int after = __atomic_add_fetch(&b, 2, __ATOMIC_SEQ_CST);
  return (old == INT_MAX && atomic_load(&a) == INT_MIN && before == INT_MIN && after == INT_MIN + 1) ? 0 : 1;
}
