/* Two threads write x = x + 1 on an atomic object: a load and a store, two
   atomic steps, so one increment can be lost.  Made one step, the loss
   would be hidden. */
#include <pthread.h>
extern void reach_error(void);
_Atomic int x = 0;
void *inc(void *arg) { x = x + 1; return 0; }
int main(void) {
  pthread_t a, b;
  pthread_create(&a, 0, inc, 0);
  pthread_create(&b, 0, inc, 0);
  pthread_join(a, 0);
  pthread_join(b, 0);
  if (x != 2) reach_error();
  return 0;
}
