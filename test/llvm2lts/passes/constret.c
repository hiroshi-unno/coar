extern int __VERIFIER_nondet_int(void);
int g;
int A(int a1, int a2) {
  if (a1) A(a2, a1); else g = a2;
  return 0;
}
int main(void) {
  int x = __VERIFIER_nondet_int();
  A(x, x == 0);
  return 0;
}
