extern int __VERIFIER_nondet_int(void);
int __p2a_wrap_s32(int v) { return v; }
int main(void) {
  int n = __p2a_wrap_s32(__VERIFIER_nondet_int());
  int i = 0;
  while (i < n) i = __p2a_wrap_s32(i + 1);
  int j = __p2a_wrap_s32(n - 3);
  int k = __p2a_wrap_s32(n * 2);
  return i + j + k;
}
