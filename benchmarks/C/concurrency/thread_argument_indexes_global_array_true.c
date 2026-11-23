/* A start function whose integer argument indexes a global array, the
   shape a pointer passed to a thread takes once rewritten as an index: the
   argument is used through a getelementptr before the store, at a segment
   boundary. */
typedef unsigned long pthread_t;
extern int pthread_create(pthread_t *, void *, int (*)(int), int);
extern int pthread_join(pthread_t, void **);
extern void reach_error(void);
int arr[10];
int set(int a) { arr[a] = 1; return 0; }
int main(void) {
  pthread_t t;
  pthread_create(&t, 0, set, 3);
  pthread_join(t, 0);
  if (arr[3] != 1) reach_error();
  return 0;
}
