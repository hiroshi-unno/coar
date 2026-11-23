/* A function returning a structure, called by a thread: at -m32 the result
   comes back through an sret parameter marked noalias, which inlining turns
   into alias-scope metadata on the inlined accesses. */
#include <pthread.h>
extern void reach_error(void);
struct triple { int a; int b; int c; };
int g = 0;
static struct triple make(int v) { struct triple t; t.a = v; t.b = v; t.c = v; return t; }
void *work(void *arg) { struct triple t = make(1); g = t.a + t.b + t.c; return 0; }
int main(void) {
  pthread_t th;
  pthread_create(&th, 0, work, 0);
  pthread_join(th, 0);
  if (g != 3) reach_error();
  return 0;
}
