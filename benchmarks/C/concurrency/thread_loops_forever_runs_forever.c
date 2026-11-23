/* The thread loops forever and main waits for it in pthread_join.  Main's
   wait is local (the thread can always move), so nothing deadlocks, but
   neither main nor the thread ever ends. */
#include <pthread.h>
void *spin(void *a) {
  while (1) {
  }
  return 0;
}
int main(void) {
  pthread_t t;
  pthread_create(&t, 0, spin, 0);
  pthread_join(t, 0);
  return 0;
}
