/* memset writes every element of buf; the other thread writes one of them. */
#include <pthread.h>
#include <string.h>
int buf[4];
void *t0(void *a) { memset(buf, 0, sizeof buf); return 0; }
void *t1(void *a) { buf[2] = 1; return 0; }
int main(void) {
  pthread_t h0, h1;
  pthread_create(&h0, 0, t0, 0);
  pthread_create(&h1, 0, t1, 0);
  pthread_join(h0, 0);
  pthread_join(h1, 0);
  return buf[2];
}
