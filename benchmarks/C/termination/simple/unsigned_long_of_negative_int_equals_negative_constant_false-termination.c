/* (unsigned long)i of an int i = -1073741802 is 2^64 - 1073741802, and so is
   the constant -1073741802 converted for the comparison (C11 6.3.1.3,
   6.3.1.8): the loop is entered exactly when i == -1073741802, a value the
   nondeterministic int can take, and never ends.  Under mathematical integers
   with conversions read as the identity both sides are -1073741802, so the
   answer is the same: NO.  The shape of the Windows driver models'
   (unsigned long)compRetStatus == -1073741802. */
extern int __VERIFIER_nondet_int(void);
int main(void) {
  int i = __VERIFIER_nondet_int();
  unsigned long t = (unsigned long)i;
  if (t == -1073741802)
    while (1) {}
  return 0;
}
