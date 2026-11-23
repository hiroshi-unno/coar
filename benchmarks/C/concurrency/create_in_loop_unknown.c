/* A create site inside a loop: the number of threads is not fixed, so the
   first version refuses the input (UNKNOWN). */
#include <pthread.h>
extern void reach_error(void);
int x = 0;
void *inc(void *a) { x = x + 1; return 0; }
int main(void) {
  pthread_t t;
  int i = 0;
  while (i < 2) {
    pthread_create(&t, 0, inc, 0);
    i = i + 1;
  }
  return 0;
}
