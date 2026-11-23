/* An iN constant is read by the C type of the object it is held in: -1
   assigned to an int stays -1, 0xffffffff assigned to an unsigned int is
   4294967295, and the unsigned 0xfffffffe compared for equality with one
   is 4294967294 (clang writes them as i32 -1 and i32 -2). */
extern int __VERIFIER_nondet_int(void);
extern unsigned int __VERIFIER_nondet_uint(void);

int main(void) {
  int s = __VERIFIER_nondet_int();
  unsigned int u = __VERIFIER_nondet_uint();
  if (s > 0)
    s = -1;
  if (u > 0)
    u = 0xffffffff;
  if (u == 0xfffffffe)
    return 1;
  while (s < 0 && u > 2)
    u = u - 1;
  return 0;
}
