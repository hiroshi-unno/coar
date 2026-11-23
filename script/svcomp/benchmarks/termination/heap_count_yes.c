extern int __VERIFIER_nondet_int(void);
extern void *malloc(unsigned long);
/* A counter on the heap counts down to 0. */
int main(void) {
  int *p = malloc(sizeof(int));
  *p = __VERIFIER_nondet_int();
  while (*p > 0) *p = *p - 1;
  return 0;
}
