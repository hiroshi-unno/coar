extern int __VERIFIER_nondet_int(void);

int main() {
  int a[2];
  int i = __VERIFIER_nondet_int();
  if (i >= 0 && i <= 2) {
    a[i] = 0;
  }
  return 0;
}
