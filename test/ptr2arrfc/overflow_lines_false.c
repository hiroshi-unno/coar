/* Two signed operations on different lines, for --check-overflow-lines: the
   addition on line 7 is checked and the subtraction on line 8 ends the
   execution when it overflows, or the other way round. */
extern int __VERIFIER_nondet_int(void);
int main(void) {
  int a = __VERIFIER_nondet_int();
  int b = a + 1;
  int c = a - 1;
  return b + c;
}
