/* An unsigned constant in the upper half of its range (0xffffffff) assigned to an unsigned
   variable: the loop doubles x until it reaches 2^31 and then sets it to UINT_MAX, which no
   bound exceeds, so every execution terminates under 32-bit unsigned arithmetic.  A reading
   that took the constant as the signed value -1 found the cycle -1 -> 4294967294 -> -1
   against the bound 4294967295 and answered non-termination. */
extern unsigned int __VERIFIER_nondet_uint(void);

int main(void)
{
    unsigned int x = __VERIFIER_nondet_uint();
    unsigned int bound = __VERIFIER_nondet_uint();
    if (x == 0)
        return 0;
    while (x < bound) {
        if (x >= 0x80000000)
            x = 0xffffffff;
        else
            x *= 2;
    }
    return 0;
}
