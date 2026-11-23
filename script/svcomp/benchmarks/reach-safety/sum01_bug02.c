// Modified: Use extern declaration to ensure llvm2kittel generates assert_error
// state
extern void reach_error(void);
extern void abort(void);

void __VERIFIER_assert(int cond) {
  if (!(cond)) {
    reach_error();
    abort();
  }
  return;
}
#define a (2)
extern unsigned int __VERIFIER_nondet_uint();
int main() {
  int i, j = 10, n = __VERIFIER_nondet_uint(), sn = 0;
  if (n == 2147483647) {
    return 0;
  }
  for (i = 1; i <= n; i++) {
    if (i < j)
      sn = sn + a;
    j--;
  }
  __VERIFIER_assert(sn == ((long long)n) * a || sn == 0);
}
