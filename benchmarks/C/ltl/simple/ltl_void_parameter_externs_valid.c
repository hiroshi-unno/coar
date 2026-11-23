/* Every external declaration in C's prototype form `(void)`, the form the SV-COMP headers use,
   beside `int main(void)` and a function defined with `(void)`.  Each declares a function with no
   parameters, exactly as the empty list `()` does, and used to be a syntax error.  x starts at 0,
   is set to a drawn value made non-negative, and is only ever increased by the value 1 that step()
   returns, so it is never negative: `valid`. */
extern void __VERIFIER_error(void);
extern void __VERIFIER_assume(void);
extern void abort(void);
extern int __VERIFIER_nondet_bool(void);
extern char __VERIFIER_nondet_char(void);
extern unsigned char __VERIFIER_nondet_uchar(void);
extern short __VERIFIER_nondet_short(void);
extern unsigned short __VERIFIER_nondet_ushort(void);
extern int __VERIFIER_nondet_int(void);
extern unsigned int __VERIFIER_nondet_uint(void);
extern long __VERIFIER_nondet_long(void);
extern unsigned long __VERIFIER_nondet_ulong(void);
extern float __VERIFIER_nondet_float(void);
extern double __VERIFIER_nondet_double(void);

//@ ltl invariant positive: [](AP(x >= 0));

int x;

int step(void) {
  return 1;
}

int main(void) {
  int n = __VERIFIER_nondet_int();
  if (n < 0) {
    n = 0;
  }
  x = n;
  while (1) {
    x = x + step();
  }
  return 0;
}
