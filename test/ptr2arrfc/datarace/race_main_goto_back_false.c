/* The write comes before the create in the text, but a goto after the create
   runs it again beside the thread. */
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
  x = 1;
  pthread_create(&h, 0, t, 0);
  i++;
  if (i < 2)
    goto L;
  pthread_join(h, 0);
  return 0;
}
