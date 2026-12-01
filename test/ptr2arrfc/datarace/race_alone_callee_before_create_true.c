/* init writes x only before the thread exists; the thread only reads it. */
#include <pthread.h>
extern void __VERIFIER_atomic_begin(void);
extern void __VERIFIER_atomic_end(void);
int x = 0;
int y = 0;
void init(void) { x = 5; }
void *t(void *a) {
  y = x;
  return 0;
}
int main(void) {
  pthread_t h;
  init();
  pthread_create(&h, 0, t, 0);
  pthread_join(h, 0);
  return 0;
}
