/* One thread counts x up to 10; the other resets x to 0 once.  The reset
   happens at most once, so the counting loop ends in every execution; were
   the reset an environment step that can fire any number of times, the
   loop could run forever. */
#include <pthread.h>
int x = 0;
void *count(void *a) {
  while (x < 10) {
    x = x + 1;
  }
  return 0;
}
void *reset(void *a) {
  x = 0;
  return 0;
}
int main(void) {
  pthread_t t1, t2;
  pthread_create(&t1, 0, count, 0);
  pthread_create(&t2, 0, reset, 0);
  pthread_join(t1, 0);
  pthread_join(t2, 0);
  return 0;
}
