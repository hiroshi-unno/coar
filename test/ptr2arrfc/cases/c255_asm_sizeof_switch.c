/* p2a-expect: normal=0 */
/* The kernel's exchange macro: a switch on the operand's size, with one
   assembly statement per width.  Only the case of the operand's own size
   runs; the statements of the other widths do not fit the operand and are
   never reached, so they are dropped rather than refused, also when old
   CIL has lowered the switch into ifs on constants and gotos.  Linux's
   fls64 writes an int through the 64-bit name of its register. */
#include <stdio.h>
extern int __VERIFIER_nondet_int(void);
#define xchg(ptr, v)                                                              \
  ({                                                                              \
    __typeof__(*(ptr)) __ret = (v);                                               \
    switch (sizeof(*(ptr))) {                                                     \
    case 1: __asm__ volatile("xchgb %b0, %1\n" : "+q"(__ret), "+m"(*(ptr)) : : "memory", "cc"); break; \
    case 2: __asm__ volatile("xchgw %w0, %1\n" : "+r"(__ret), "+m"(*(ptr)) : : "memory", "cc"); break; \
    case 4: __asm__ volatile("xchgl %0, %1\n" : "+r"(__ret), "+m"(*(ptr)) : : "memory", "cc"); break; \
    case 8: __asm__ volatile("xchgq %q0, %1\n" : "+r"(__ret), "+m"(*(ptr)) : : "memory", "cc"); break; \
    }                                                                             \
    __ret;                                                                        \
  })
/* the exchange as old CIL prints it: the switch lowered */
static long xchg_lowered(long *ptr, long v) {
  long __ret = v;
  if (8UL == 1UL) goto case_1;
  if (8UL == 4UL) goto case_4;
  if (8UL == 8UL) goto case_8;
  goto out;
case_1:
  __asm__ volatile("xchgb %b0, %1\n" : "+q"(__ret), "+m"(*ptr) : : "memory", "cc");
  goto out;
case_4:
  __asm__ volatile("xchgl %0, %1\n" : "+r"(__ret), "+m"(*ptr) : : "memory", "cc");
  goto out;
case_8:
  __asm__ volatile("xchgq %q0, %1\n" : "+r"(__ret), "+m"(*ptr) : : "memory", "cc");
out:
  return __ret;
}
static int fls64(unsigned long x) {
  int bitpos = -1;
  __asm__("bsrq %1,%q0" : "+r"(bitpos) : "rm"(x));
  return bitpos + 1;
}
int state;
unsigned char flag;
int main(void) {
  int k = __VERIFIER_nondet_int();
  state = 5;
  int old = xchg(&state, k);
  unsigned char f = xchg(&flag, (unsigned char)1);
  printf("%d %d %d %d\n", old, state, (int)f, (int)flag);
  long cell = 3;
  long prev = xchg_lowered(&cell, (long)k);
  printf("%ld %ld %d %d %d\n", prev, cell, fls64(0), fls64((unsigned long)k), fls64(1UL << 40));
  return 0;
}
