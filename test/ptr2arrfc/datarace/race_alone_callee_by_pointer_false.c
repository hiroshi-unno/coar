/* main calls set only before the thread exists, but the thread calls it
   through a pointer. */
#include <pthread.h>
extern void __VERIFIER_atomic_begin(void);
extern void __VERIFIER_atomic_end(void);
int x = 0;
void set(void) { x = 1; }
void (*fp)(void) = set;
void *t(void *a) {
  fp();
  return 0;
}
int main(void) {
  pthread_t h;
  set();
  pthread_create(&h, 0, t, 0);
  int r = x;
  pthread_join(h, 0);
  return r;
}
