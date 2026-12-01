/* A local function pointer named reach_error in the racy thread function: the race check placed there must call the file-scope marker, not the local. */
#include <pthread.h>
int x = 0;
static void noop(void) {}
void *t(void *a) { void (*reach_error)(void) = noop; x = x + 1; reach_error(); return 0; }
int main(void) {
  pthread_t a, b;
  pthread_create(&a, 0, t, 0);
  pthread_create(&b, 0, t, 0);
  pthread_join(a, 0);
  pthread_join(b, 0);
  return 0;
}
