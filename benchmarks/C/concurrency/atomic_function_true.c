/* The increment is a __VERIFIER_atomic_* function, one atomic step by the
   competition's definition; its body is bracketed before inlining. */
#include <pthread.h>
extern void reach_error(void);
int x = 0;
void __VERIFIER_atomic_inc(void) { x = x + 1; }
void *inc(void *a) { __VERIFIER_atomic_inc(); return 0; }
int main(void) {
  pthread_t t1, t2;
  pthread_create(&t1, 0, inc, 0);
  pthread_create(&t2, 0, inc, 0);
  pthread_join(t1, 0);
  pthread_join(t2, 0);
  if (x != 2) reach_error();
  return 0;
}
