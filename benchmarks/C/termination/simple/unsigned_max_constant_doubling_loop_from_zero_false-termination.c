/* The companion of unsigned_max_constant_ends_doubling_loop_true-termination.c without the
   test of x against 0: x = 0 stays 0 below any positive bound, so the loop runs for ever. */
extern unsigned int __VERIFIER_nondet_uint(void);

int main(void)
{
    unsigned int x = __VERIFIER_nondet_uint();
    unsigned int bound = __VERIFIER_nondet_uint();
    while (x < bound) {
        if (x >= 0x80000000)
            x = 0xffffffff;
        else
            x *= 2;
    }
    return 0;
}
