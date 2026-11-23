/* main writes x after joining one of the two threads; the other still
   writes it. */
#include <pthread.h>
int x = 0;
void *t1(void *a) { return 0; }
void *t2(void *a) { x = 2; return 0; }
int main(void) {
  pthread_t a, b;
  pthread_create(&a, 0, t1, 0);
  pthread_create(&b, 0, t2, 0);
  pthread_join(a, 0);
  x = 1;
  pthread_join(b, 0);
  return x;
}
