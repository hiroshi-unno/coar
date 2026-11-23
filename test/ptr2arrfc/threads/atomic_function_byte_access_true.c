/* A byte region's access inside a __VERIFIER_atomic_ function: the access's
   own atomic region nests in the function's, and the value is 1 only inside
   the function, so the other thread never sees it unless the inner region
   ends the outer one. */
#include <pthread.h>
extern void reach_error(void);
unsigned int word = 0;
void __VERIFIER_atomic_flip(unsigned int *p) { *p = 1u; *p = 0u; }
void *writer(void *arg) { __VERIFIER_atomic_flip(&word); return 0; }
void *reader(void *arg) { unsigned int *p = &word; if (*p == 1u) reach_error(); return 0; }
int main(void) {
  pthread_t t1, t2;
  unsigned char *bytes = (unsigned char *)&word;
  pthread_create(&t1, 0, writer, 0);
  pthread_create(&t2, 0, reader, 0);
  pthread_join(t1, 0);
  pthread_join(t2, 0);
  return bytes[0];
}
