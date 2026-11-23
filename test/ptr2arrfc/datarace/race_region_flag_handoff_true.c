/* The writer publishes x by a flag set inside an atomic region; the reader
   reads x only after it has seen the flag inside an atomic region.  The two
   accesses to x are never next at once. */
#include <pthread.h>
extern void __VERIFIER_atomic_begin(void);
extern void __VERIFIER_atomic_end(void);
int x = 0;
int flag = 0;
int out;
void *writer(void *a) {
  x = 42;
  __VERIFIER_atomic_begin();
  flag = 1;
  __VERIFIER_atomic_end();
  return 0;
}
void *reader(void *a) {
  int seen = 0;
  while (!seen) {
    __VERIFIER_atomic_begin();
    seen = flag;
    __VERIFIER_atomic_end();
  }
  out = x;
  return 0;
}
int main(void) {
  pthread_t w, r;
  pthread_create(&w, 0, writer, 0);
  pthread_create(&r, 0, reader, 0);
  pthread_join(w, 0);
  pthread_join(r, 0);
  return 0;
}
