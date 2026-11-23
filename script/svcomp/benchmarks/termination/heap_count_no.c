extern int __VERIFIER_nondet_int(void);
extern void *malloc(unsigned long);
/* A counter on the heap that the loop never changes. */
int main(void) {
  int *p = malloc(sizeof(int));
  *p = __VERIFIER_nondet_int();
  while (*p > 0) *p = *p;
  return 0;
}
