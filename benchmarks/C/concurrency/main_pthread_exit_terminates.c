/* Main ends its own thread with pthread_exit, which leaves the process
   running until the created thread ends.  Every execution ends. */
#include <pthread.h>
int x = 0;
void *set(void *a) {
  x = 1;
  return 0;
}
int main(void) {
  pthread_t t;
  pthread_create(&t, 0, set, 0);
  pthread_exit(0);
}
