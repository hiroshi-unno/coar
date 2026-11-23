/* The control of byte_region_torn_read_true: two stores of the word are two
   steps, and a reader may see the value between them, so reach_error is
   reachable; grouping more than one access would hide it. */
#include <pthread.h>
extern void reach_error(void);
unsigned int word = 0;
void *writer(void *arg) { unsigned int *p = &word; *p = 1u; *p = 2u; return 0; }
void *reader(void *arg) { unsigned int *p = &word; if (*p == 1u) reach_error(); return 0; }
int main(void) {
  pthread_t t1, t2;
  unsigned char *bytes = (unsigned char *)&word;
  pthread_create(&t1, 0, writer, 0);
  pthread_create(&t2, 0, reader, 0);
  pthread_join(t1, 0);
  pthread_join(t2, 0);
  return bytes[0] == 2 ? 0 : 1;
}
