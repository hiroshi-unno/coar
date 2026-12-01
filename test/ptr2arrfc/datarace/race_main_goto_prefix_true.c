/* main loops with a goto before it creates the thread; the thread only
   reads what that loop wrote. */
#include <pthread.h>
extern void __VERIFIER_atomic_begin(void);
extern void __VERIFIER_atomic_end(void);
int x = 0;
int y = 0;
void *t(void *a) {
  y = x;
  return 0;
}
int main(void) {
  pthread_t h;
  int i = 0;
L:
  x = x + 1;
  i++;
  if (i < 3)
    goto L;
  pthread_create(&h, 0, t, 0);
  pthread_join(h, 0);
  return 0;
}
