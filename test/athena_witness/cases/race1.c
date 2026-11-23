#include <pthread.h>
int x = 0;
void *writer(void *a) {
  x = 1;
  return 0;
}
int main(void) {
  pthread_t t;
  pthread_create(&t, 0, writer, 0);
  x = 2;
  pthread_join(t, 0);
  return 0;
}
