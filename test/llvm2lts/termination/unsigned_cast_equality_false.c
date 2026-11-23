/* (unsigned long)i of an int i = -5 is 2^64 - 5 in C, and so is the
   constant -5 the comparison converts: the branch is taken exactly when
   i == -5, and the loop then never ends.  The modes that read a conversion
   as the identity hold -5 in t, so the constant must be met in its signed
   reading too (clang writes it as i64 -5).  The switch is the same
   equality per case. */
extern int __VERIFIER_nondet_int(void);
int main(void) {
  int i = __VERIFIER_nondet_int();
  unsigned long t = (unsigned long)i;
  if (t == -5)
    while (1) {}
  switch (t) {
  case -7:
    while (1) {}
  default:
    break;
  }
  return 0;
}
