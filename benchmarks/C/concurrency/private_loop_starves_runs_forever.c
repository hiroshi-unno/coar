/* One thread writes once and ends; the other loops forever on a local
   variable, touching no shared state.  With no fairness assumed the loop
   may run forever while the first thread and main are never scheduled, so
   no thread is guaranteed to end; nothing deadlocks. */
#include <pthread.h>
int x = 0;
void *once(void *a) {
  x = 1;
  return 0;
}
void *spin(void *a) {
  int i = 0;
  while (1) {
    i = 1 - i;
  }
  return 0;
}
int main(void) {
  pthread_t t1, t2;
  pthread_create(&t1, 0, once, 0);
  pthread_create(&t2, 0, spin, 0);
  return 0;
}
