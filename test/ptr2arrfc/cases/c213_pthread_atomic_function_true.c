/* p2a-expect: normal=0 */
/* The SV-COMP pattern of a lock written as __VERIFIER_atomic_ functions
   that take the lock's address: the lock is a global object of the
   program (in a region, at a fixed index), the functions keep their names,
   and their parameter becomes an index.  reach_error is not reachable. */
#include <pthread.h>
extern void reach_error(void);
extern void __VERIFIER_assume(int);
int lock = 0;
int x = 0;
void __VERIFIER_atomic_acquire(int *l) { __VERIFIER_assume(*l == 0); *l = 1; }
void __VERIFIER_atomic_release(int *l) { *l = 0; }
void *work(void *arg) {
  __VERIFIER_atomic_acquire(&lock);
  x = x + 1;
  __VERIFIER_atomic_release(&lock);
  return 0;
}
int main(void) {
  pthread_t t1, t2;
  pthread_create(&t1, 0, work, 0);
  pthread_create(&t2, 0, work, 0);
  pthread_join(t1, 0);
  pthread_join(t2, 0);
  if (x != 2) reach_error();
  return 0;
}
