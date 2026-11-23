/* p2a-expect: normal=0 */
/* Inline assembly with a C reading: each statement below is rewritten into
   the instruction's effect on its operands, so the program carries no
   assembly into the transformation.  The forms are those of the Linux
   kernel's bit operations, atomics, byte order and checksum helpers, run
   here in user space; the differential run compares the reading with the
   processor. */
#include <stdio.h>
extern int __VERIFIER_nondet_int(void);
extern unsigned int __VERIFIER_nondet_uint(void);

static unsigned long bitmap[3];

static void set_bit(long nr, volatile unsigned long *addr) {
  __asm__ volatile(".pushsection .smp_locks,\"a\"\n.balign 4\n.long 671f - .\n.popsection\n671:\n\tlock; bts %1,%0"
                   : "+m"(*(volatile long *)addr)
                   : "Ir"(nr)
                   : "memory");
}

static void clear_bit(long nr, volatile unsigned long *addr) {
  __asm__ volatile("lock; btr %1,%0" : "+m"(*(volatile long *)addr) : "Ir"(nr));
}

static int test_and_set_bit(long nr, volatile unsigned long *addr) {
  int oldbit;
  __asm__ volatile("lock; bts %2,%1\n\tsbb %0,%0" : "=r"(oldbit), "+m"(*(volatile long *)addr) : "Ir"(nr) : "memory");
  return oldbit;
}

static int variable_test_bit(long nr, volatile const unsigned long *addr) {
  int oldbit;
  __asm__ volatile("bt %2,%1\n\tsbb %0,%0" : "=r"(oldbit) : "m"(*(unsigned long *)addr), "Ir"(nr));
  return oldbit;
}

static unsigned int swab32(unsigned int x) {
  __asm__("bswapl %0" : "=r"(x) : "0"(x));
  return x;
}

static unsigned long swab64(unsigned long x) {
  __asm__("bswapq %0" : "=r"(x) : "0"(x));
  return x;
}

static unsigned short swab16(unsigned short x) {
  __asm__("rorw $8, %w0" : "+r"(x));
  return x;
}

static int fls(int x) {
  int r;
  __asm__("bsrl %1,%0" : "=r"(r) : "rm"(x), "0"(-1));
  return r + 1;
}

static unsigned long ffs_word(unsigned long word) {
  __asm__("rep; bsf %1,%0" : "=r"(word) : "rm"(word));
  return word;
}

static int atomic_add_return(int i, int *counter) {
  int old = i;
  __asm__ volatile("lock; xaddl %0, %1\n" : "+r"(i), "+m"(*counter) : : "memory", "cc");
  return old + i;
}

static int cmpxchg(int *ptr, int old, int new) {
  int ret;
  __asm__ volatile("lock; cmpxchgl %2,%1" : "=a"(ret), "+m"(*ptr) : "r"(new), "0"(old) : "memory");
  return ret;
}

static long xchg(long *ptr, long v) {
  __asm__ volatile("xchgq %q0, %1\n" : "+r"(v), "+m"(*ptr) : : "memory", "cc");
  return v;
}

static unsigned short csum_fold(unsigned int sum) {
  __asm__(" addl %1,%0\n adcl $0xffff,%0" : "=r"(sum) : "r"(sum << 16), "0"(sum & 0xffff0000));
  return (unsigned short)(~sum >> 16);
}

static int dec_and_test(int *v) {
  unsigned char c;
  __asm__ volatile("lock; decl %0; sete %1" : "+m"(*v), "=qm"(c) : : "memory");
  return c != 0;
}

static unsigned long hide(unsigned long index) {
  __asm__ __volatile__("" : "+r"(index));
  __asm__ __volatile__("mfence" ::: "memory");
  return index;
}

int main(void) {
  long n = __VERIFIER_nondet_int() % 150;
  if (n < 0) n = -n;
  unsigned int u = __VERIFIER_nondet_uint();
  int k = __VERIFIER_nondet_int();
  set_bit(n, bitmap);
  set_bit(5, bitmap);
  printf("%lx %lx %lx\n", bitmap[0], bitmap[1], bitmap[2]);
  int t1 = test_and_set_bit(n, bitmap);
  int t2 = test_and_set_bit(n + 1, bitmap);
  printf("%d %d\n", t1, t2);
  printf("%d %d\n", variable_test_bit(n, bitmap), variable_test_bit(7, bitmap));
  clear_bit(n, bitmap);
  printf("%lx %lx %lx\n", bitmap[0], bitmap[1], bitmap[2]);
  printf("%x %lx %x\n", swab32(u), swab64(((unsigned long)u << 32) | 0x01020304UL), (unsigned)swab16((unsigned short)u));
  printf("%d %d %d\n", fls(0), fls(k), fls(1));
  printf("%lu %lu\n", ffs_word(u), ffs_word(0));
  int counter = k;
  int added = atomic_add_return(3, &counter);
  printf("%d %d\n", added, counter);
  int slot = k & 3;
  int seen = cmpxchg(&slot, 3, 9);
  printf("%d %d\n", seen, slot);
  long cell = 4;
  long before = xchg(&cell, (long)k);
  printf("%ld %ld\n", before, cell);
  printf("%u\n", (unsigned)csum_fold(u));
  int refs = 2;
  printf("%d", dec_and_test(&refs));
  printf("%d\n", dec_and_test(&refs));
  printf("%lu\n", hide(u));
  return 0;
}
