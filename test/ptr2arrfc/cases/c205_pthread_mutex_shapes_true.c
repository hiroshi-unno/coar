/* p2a-expect: normal=0 */
/* Mutexes in the shapes a program declares them: an element of a global
   array of mutexes, a member of a global structure beside the data it
   guards, and one initialised by PTHREAD_MUTEX_INITIALIZER.  Each stays a
   variable whose address is passed to the lock functions, and two mutexes
   stay two (the counters guarded by different mutexes are still updated
   under their own).  reach_error is not reachable. */
#include <pthread.h>
extern void reach_error(void);
pthread_mutex_t locks[2];
struct guarded { pthread_mutex_t m; int value; } g;
pthread_mutex_t init = PTHREAD_MUTEX_INITIALIZER;
int a = 0, b = 0;
void *work(void *arg) {
  pthread_mutex_lock(&locks[1]);
  a = a + 1;
  pthread_mutex_unlock(&locks[1]);
  pthread_mutex_lock(&g.m);
  g.value = g.value + 1;
  pthread_mutex_unlock(&g.m);
  pthread_mutex_lock(&init);
  b = b + 1;
  pthread_mutex_unlock(&init);
  return 0;
}
int main(void) {
  pthread_t t1, t2;
  pthread_create(&t1, 0, work, 0);
  pthread_create(&t2, 0, work, 0);
  pthread_join(t1, 0);
  pthread_join(t2, 0);
  if (a != 2 || g.value != 2 || b != 2) reach_error();
  return 0;
}
