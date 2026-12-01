/* The input's own static reach_error, called, beside a race. */
#include <pthread.h>
#include <stdlib.h>
static void reach_error(void) { abort(); }
int x = 0;
void *t(void *a) { x = x + 1; if (x > 100) reach_error(); return 0; }
int main(void) {
  pthread_t a, b;
  pthread_create(&a, 0, t, 0);
  pthread_create(&b, 0, t, 0);
  pthread_join(a, 0);
  pthread_join(b, 0);
  return 0;
}
