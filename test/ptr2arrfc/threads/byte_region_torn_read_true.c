/* A word read and written as an unsigned int while its bytes are read too
   (so it lives in a byte region, where an int access is four byte
   accesses): a reader never sees a mix of the old and the new value unless
   an access spread over bytes is not one atomic step. */
#include <pthread.h>
extern void reach_error(void);
unsigned int word = 0x01010101u;
void *writer(void *arg) { unsigned int *p = &word; *p = 0x02020202u; return 0; }
void *reader(void *arg) {
  unsigned int *p = &word;
  unsigned int v = *p;
  if (v != 0x01010101u && v != 0x02020202u) reach_error();
  return 0;
}
int main(void) {
  pthread_t t1, t2;
  unsigned char *bytes = (unsigned char *)&word;
  pthread_create(&t1, 0, writer, 0);
  pthread_create(&t2, 0, reader, 0);
  pthread_join(t1, 0);
  pthread_join(t2, 0);
  return bytes[0] == 2 ? 0 : 1;
}
