/* p2a-expect: normal=0 */
/* GCC's typed __atomic builtins as atomic regions (fetch-and-op, op-and-
   fetch, exchange, a strong compare-exchange that succeeds and one that
   fails and stores the current value into *expected, load and store), the
   fences and an empty assembly barrier as no step. */
long v = 1;
int main(void) {
  long old = __atomic_fetch_add(&v, 3, __ATOMIC_SEQ_CST);  /* v = 4 */
  long now = __atomic_or_fetch(&v, 8, __ATOMIC_SEQ_CST);   /* v = 12 */
  long was = __atomic_exchange_n(&v, 20, __ATOMIC_SEQ_CST); /* v = 20 */
  long e = 20;
  int ok = __atomic_compare_exchange_n(&v, &e, 30, 0, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST);
  long f = 99;
  int bad = __atomic_compare_exchange_n(&v, &f, 40, 0, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST);
  __atomic_thread_fence(__ATOMIC_SEQ_CST);
  __asm__ __volatile__("" ::: "memory");
  __atomic_store_n(&v, __atomic_load_n(&v, __ATOMIC_SEQ_CST) + 1, __ATOMIC_SEQ_CST);
  return (old == 1 && now == 12 && was == 12 && ok == 1 && bad == 0 && f == 30 && v == 31) ? 0 : 1;
}
