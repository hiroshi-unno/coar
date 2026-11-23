/* A char block of up to INT_MAX bytes, allocated after another block, is
   walked from its first byte to its one-past pointer.  Every execution ends,
   and none has undefined behaviour: an object may have INT_MAX bytes, and a
   pointer one past its last byte is valid (C11 6.5.6p8).  Expected:
   termination true, also when signed overflow is read as undefined, since
   the program performs no signed arithmetic that can overflow. */
typedef unsigned long size_t;
extern void *malloc(size_t size);
extern void abort(void);
extern int __VERIFIER_nondet_int(void);

int main(void) {
  int n = __VERIFIER_nondet_int();
  if (n < 1)
    n = 1;
  char *first = malloc(1);
  char *p = malloc((size_t)n);
  if (first == 0 || p == 0)
    abort();
  char *end = p + n;
  for (char *q = p; q != end; q++)
    *q = 0;
  return 0;
}
