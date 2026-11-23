/* An atomic region that begins before a loop and ends after it: the
   region's owner is part of the control tuple, so the region need not lie
   in one block.  Each thread's two increments are one step, so x is 4. */
#include <pthread.h>
extern void reach_error(void);
extern void __VERIFIER_atomic_begin(void);
extern void __VERIFIER_atomic_end(void);
int x = 0;
void *inc2(void *a) {
  int i = 0;
  __VERIFIER_atomic_begin();
  while (i < 2) {
    x = x + 1;
    i = i + 1;
  }
  __VERIFIER_atomic_end();
  return 0;
}
int main(void) {
  pthread_t t1, t2;
  pthread_create(&t1, 0, inc2, 0);
  pthread_create(&t2, 0, inc2, 0);
  pthread_join(t1, 0);
  pthread_join(t2, 0);
  if (x != 4) reach_error();
  return 0;
}
