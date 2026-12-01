/* Every access to the shared globals is inside an atomic region or an
   atomic function, some under conditions CIL writes with gotos. */
#include <pthread.h>
extern void __VERIFIER_atomic_begin(void);
extern void __VERIFIER_atomic_end(void);
int x = 0;
int y = 0;
void __VERIFIER_atomic_inc(void) { x = x + 1; }
void *t(void *a) {
  __VERIFIER_atomic_begin();
  if (x == 1 && y == 0)
    y = 1;
  __VERIFIER_atomic_end();
  __VERIFIER_atomic_inc();
  return 0;
}
int main(void) {
  pthread_t h;
  pthread_create(&h, 0, t, 0);
  __VERIFIER_atomic_begin();
  x = 1;
  if (y || x == 2)
    x = 2;
  __VERIFIER_atomic_end();
  pthread_join(h, 0);
  __VERIFIER_atomic_begin();
  int r = x + y;
  __VERIFIER_atomic_end();
  return r;
}
