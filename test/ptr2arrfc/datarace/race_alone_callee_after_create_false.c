/* set is called before the thread exists and again beside it. */
#include <pthread.h>
extern void __VERIFIER_atomic_begin(void);
extern void __VERIFIER_atomic_end(void);
int x = 0;
int y = 0;
void set(void) { x = 1; }
void *t(void *a) {
  y = x;
  return 0;
}
int main(void) {
  pthread_t h;
  set();
  pthread_create(&h, 0, t, 0);
  set();
  pthread_join(h, 0);
  return 0;
}
