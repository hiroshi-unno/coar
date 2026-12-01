/* A local int named reach_error in the racy thread function: the race check placed there must call the file-scope marker, not the int. */
#include <pthread.h>
int x = 0;
void *t(void *a) { int reach_error = 0; x = x + 1; return (void *)(long)reach_error; }
int main(void) {
  pthread_t a, b;
  pthread_create(&a, 0, t, 0);
  pthread_create(&b, 0, t, 0);
  pthread_join(a, 0);
  pthread_join(b, 0);
  return 0;
}
