extern int __VERIFIER_nondet_int(void);
extern void logger(char, char);
extern unsigned sensor(unsigned char);
extern unsigned K;
int main(void) {
  int x = __VERIFIER_nondet_int();
  logger(1, (char)x);
  if (sensor(3) > K) x = 0;
  return x;
}
