/* p2a-expect: normal=0 */
/* --integers=auto leaves out the reduction of a + b (both at most
   2000000000, so the sum stays below 2^32) but must not mark it
   __p2a_lowhalf_: the sum may reach 4000000000, at or above 2^31, where a
   consumer may not read it as signed.  The reduction of i + 1u, at most 10,
   is left out and marked. */
extern unsigned __VERIFIER_nondet_uint(void);
int main(void) {
    unsigned a = __VERIFIER_nondet_uint();
    unsigned b = __VERIFIER_nondet_uint();
    if (a > 2000000000u) a = 2000000000u;
    if (b > 2000000000u) b = 2000000000u;
    unsigned s = a + b;
    unsigned i = 0u;
    while (i < 10u) i = i + 1u;
    return s >= a && i == 10u ? 0 : 1;
}
