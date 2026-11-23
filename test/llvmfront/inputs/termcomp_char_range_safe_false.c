/* termCOMP's C reading takes integers as mathematical integers, so a
   nondet char or unsigned short has no range but its sign: c > 127 is
   reachable; unreach-call, expected NO there (YES in the modulo reading) */
extern void reach_error(void);
extern char __VERIFIER_nondet_char(void);
extern unsigned short __VERIFIER_nondet_ushort(void);
int main(void) {
  char c = __VERIFIER_nondet_char();
  unsigned short s = __VERIFIER_nondet_ushort();
  if (c > 127 || s > 65535) reach_error();
  return 0;
}
