extern void abort(void);
extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((__noreturn__));
void reach_error() { __assert_fail("0", "t.c", 3, "reach_error"); }
extern int __VERIFIER_nondet_int(void);
extern void *malloc(unsigned long);
/* A heap cell read before any write is indeterminate: the error is reachable. */
int main(void) {
  int *p = malloc(sizeof(int));
  if (*p != 0) reach_error();
  return 0;
}
