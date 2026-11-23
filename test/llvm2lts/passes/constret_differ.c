extern int __VERIFIER_nondet_int(void);
int A(int a) {
  if (a > 0) { A(a - 1); return 0; }
  return 1;
}
int main(void) { return A(__VERIFIER_nondet_int()); }
