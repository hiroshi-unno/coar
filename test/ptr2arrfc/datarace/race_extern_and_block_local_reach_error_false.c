/* SV-COMP style: a block-scope pointer named reach_error beside the extern declaration of the error function. */
#include <pthread.h>
extern void reach_error(void);
int x = 0;
static void noop(void) {}
void *t(void *a) { { void (*reach_error)(void) = noop; x = x + 1; } return 0; }
int main(void) {
  pthread_t a, b;
  pthread_create(&a, 0, t, 0);
  pthread_create(&b, 0, t, 0);
  pthread_join(a, 0);
  pthread_join(b, 0);
  return 0;
}
