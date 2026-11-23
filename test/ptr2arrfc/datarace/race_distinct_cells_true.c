/* Two threads write different elements of one heap array: different
   locations do not race, though they lie in one region. */
#include <pthread.h>
#include <stdlib.h>
int *a;
void *t0(void *p) { a[0] = 1; return 0; }
void *t1(void *p) { a[1] = 2; return 0; }
int main(void) {
  pthread_t h0, h1;
  a = malloc(2 * sizeof(int));
  if (!a) return 0;
  pthread_create(&h0, 0, t0, 0);
  pthread_create(&h1, 0, t1, 0);
  pthread_join(h0, 0);
  pthread_join(h1, 0);
  return a[0] + a[1];
}
