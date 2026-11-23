/* A read after pthread_join sees the thread's write. */
#include <pthread.h>
extern void reach_error(void);
int x = 0;
void *set(void *a) { x = 1; return 0; }
int main(void) {
  pthread_t t;
  pthread_create(&t, 0, set, 0);
  pthread_join(t, 0);
  if (x != 1) reach_error();
  return 0;
}
