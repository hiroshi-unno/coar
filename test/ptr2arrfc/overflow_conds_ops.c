/* Input of tests/overflow_conds.sh: every operation ptr2arr --check-overflow
   checks, at int and long long, so that the output holds each check
   function, and with --wrap-integers=arbitrary each choice function (the
   remainder has one of its own, the checks reading it with the quotient's,
   and so has a shift by each constant count). */
extern int __VERIFIER_nondet_int(void);
extern long long __VERIFIER_nondet_longlong(void);
int main(void) {
  int a = __VERIFIER_nondet_int(), b = __VERIFIER_nondet_int();
  long long x = __VERIFIER_nondet_longlong(), y = __VERIFIER_nondet_longlong();
  int r = a + b; r = a - b; r = a * b; r = -a; r = a / b; r = a << b; r = a % b;
  long long s = x + y; s = x - y; s = x * y; s = -x; s = x / y; s = x << b; s = x % y;
  r = a << 5; s = x << 33;  /* a constant count: a choice function of its own */
  return r + (int)s;
}
