/* t1 writes a global no other thread touches and then reaches
   __builtin_unreachable, so its execution stops there; main calls
   reach_error right after creating t1.  The error is reachable: main may
   run first.  A reduction that let t1 alone run at the tuple where both
   are ready would see only t1's stopped path and answer safe. */
#include <pthread.h>
extern void reach_error(void);
int y = 0;
void *stop(void *a) {
  y = 1;
  __builtin_unreachable();
  return 0;
}
int main(void) {
  pthread_t t;
  pthread_create(&t, 0, stop, 0);
  reach_error();
  return 0;
}
