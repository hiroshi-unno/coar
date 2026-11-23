/* p2a-expect: normal=0 memory-safety=0 assume-safety=0 */
/* The C11 generic functions of stdatomic.h, which clang's header makes the
   __c11_atomic builtins: fetch-and-op (with and without an explicit order),
   store of a load, exchange, a strong compare-exchange that succeeds and one
   that fails and stores the current value into *expected, initialisation,
   atomic_flag's test-and-set and clear (a member reached through the
   address of a variable), a fence, and an operation through a pointer held
   in a variable. */
#include <stdatomic.h>
atomic_int a = 1;
atomic_flag f = ATOMIC_FLAG_INIT;
struct s { atomic_long n; } g;
int main(void) {
  int old = atomic_fetch_add(&a, 3);                       /* a = 4 */
  atomic_store(&a, atomic_load(&a) + 1);                   /* a = 5 */
  int was = atomic_exchange(&a, 9);                        /* a = 9 */
  int e = 9;
  int ok = atomic_compare_exchange_strong(&a, &e, 10);     /* a = 10 */
  int x = 7;
  int bad = atomic_compare_exchange_strong(&a, &x, 11);    /* x = 10 */
  atomic_fetch_sub_explicit(&g.n, 2, memory_order_relaxed); /* g.n = -2 */
  long m = atomic_load(&g.n);
  atomic_init(&g.n, 5);
  int set = atomic_flag_test_and_set(&f);
  int set2 = atomic_flag_test_and_set(&f);
  atomic_flag_clear(&f);
  int set3 = atomic_flag_test_and_set(&f);
  atomic_thread_fence(memory_order_seq_cst);
  atomic_int *p = &a;
  int before = atomic_fetch_or(p, 16);                     /* a = 26 */
  return (old == 1 && was == 5 && ok == 1 && bad == 0 && x == 10 && m == -2 && g.n == 5
          && set == 0 && set2 == 1 && set3 == 0 && before == 10 && a == 26) ? 0 : 1;
}
