/* Expected: refused (exit status 2), kind concurrency (from the regions). A
   structure copied whole through a byte region in a program that creates
   threads: the copy is several scalar loads and stores, not one call, where
   the input has one step. */
#include <pthread.h>
struct pair { int a; int b; };
struct pair shared;
struct pair copy;
void *work(void *arg) { struct pair *p = &shared; copy = *p; return 0; }
int main(void) {
  pthread_t t;
  char *bytes = (char *)&shared;
  bytes[0] = 1;
  pthread_create(&t, 0, work, 0);
  pthread_join(t, 0);
  return copy.a == 1 ? 0 : 1;
}
