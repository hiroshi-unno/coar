extern int __VERIFIER_nondet_int(void);
int main(void) {
  int n = __VERIFIER_nondet_int();
  float h = 0;
  while (n > 0) {
    if ((float)n > h) h = n;
    n--;
  }
  return (int)h;
}
