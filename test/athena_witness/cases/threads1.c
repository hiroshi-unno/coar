extern void reach_error(void);
#include <pthread.h>
int x = 0;
void *check(void *a) {
  if (x == 1) reach_error();
  return 0;
}
int main(void) {
  pthread_t t;
  pthread_create(&t, 0, check, 0);
  x = 1;
  pthread_join(t, 0);
  return 0;
}
