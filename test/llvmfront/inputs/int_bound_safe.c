/* tells the readings apart: an int nondet above INT_MAX; unreach-call,
   expected YES in the mathematical reading, NO in the unbounded one */
extern void reach_error(void);
extern int __VERIFIER_nondet_int(void);
int main(void) {
  int x = __VERIFIER_nondet_int();
  long long y = x;
  if (y > 2147483647LL) reach_error();
  return 0;
}
