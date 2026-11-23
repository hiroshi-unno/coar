extern int __VERIFIER_nondet_int(void);
int main(void) {
  int i = 0;
  while (__VERIFIER_nondet_int() && i < 1000) {
    i++;
  }
  if (i >= 3) STUCK: goto STUCK;
  return 0;
}
