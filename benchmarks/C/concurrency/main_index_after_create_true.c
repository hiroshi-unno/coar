/* main indexes a global array, after creating a thread, at an index it
   computed before: the index is used through a getelementptr placed before
   the store, at a segment boundary of the product, so it must be counted
   live there. */
typedef unsigned long pthread_t;
extern int pthread_create(pthread_t *, void *, int (*)(int), int);
extern int pthread_join(pthread_t, void **);
extern void reach_error(void);
extern int __VERIFIER_nondet_int(void);
int arr[10];
int nothing(int a) { return 0; }
int main(void) {
  pthread_t t;
  int i = __VERIFIER_nondet_int();
  if (i < 0 || i >= 10) return 0;
  arr[i] = 1;
  pthread_create(&t, 0, nothing, 0);
  pthread_join(t, 0);
  if (arr[i] != 1) reach_error();
  return 0;
}
