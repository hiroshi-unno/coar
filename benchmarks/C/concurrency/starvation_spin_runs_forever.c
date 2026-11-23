/* One thread waits in a loop for x to become 1; the other sets it once.
   With no fairness assumed the waiting thread may be the only one ever
   scheduled, reading x = 0 forever: no thread is guaranteed to end, and
   the infinite execution is not a deadlock. */
#include <pthread.h>
int x = 0;
void *wait1(void *a) {
  while (x != 1) {
  }
  return 0;
}
void *set1(void *a) {
  x = 1;
  return 0;
}
int main(void) {
  pthread_t t1, t2;
  pthread_create(&t1, 0, wait1, 0);
  pthread_create(&t2, 0, set1, 0);
  pthread_join(t1, 0);
  pthread_join(t2, 0);
  return 0;
}
