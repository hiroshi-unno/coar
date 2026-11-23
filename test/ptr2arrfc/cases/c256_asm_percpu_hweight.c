/* p2a-expect: normal=0 */
/* The kernel's per-CPU accesses and its software population count, read as
   C.  A per-CPU object read or updated through the segment register
   (this_cpu_read, preempt_count_add) is read as the variable itself, as on
   one processor; in user space the segment base is 0, so the processor
   reads the variable too.  The call to __sw_hweight32, which boot-time
   alternatives may replace by popcnt, is read as the population count of
   its argument.  A per-CPU pointer (current_task) is not read. */
#include <stdio.h>
extern unsigned int __VERIFIER_nondet_uint(void);
int cpu_number = 3;
int __preempt_count;

/* the kernel's out-of-line count, with its register convention */
unsigned int __sw_hweight32(unsigned int w) {
  unsigned int n = 0;
  while (w) { n += w & 1u; w >>= 1; }
  return n;
}

static int smp_processor_id(void) {
  int ret;
  /* the kernel's other spelling, "p"(&cpu_number) with %P1, needs an
     absolute address, which a position-independent test cannot link */
  __asm__("movl %%gs:%1,%0" : "=r"(ret) : "m"(cpu_number));
  return ret;
}

static void preempt_add(int v) {
  __asm__ volatile("addl %1, %%gs:%0" : "+m"(__preempt_count) : "ri"(v));
  __asm__ volatile("incl %%gs:%0" : "+m"(__preempt_count));
}

static unsigned int hweight32(unsigned int w) {
  unsigned int res = 0U;
  __asm__("661:\n\tcall __sw_hweight32\n662:\n.pushsection .altinstructions,\"a\"\n .long 661b - .\n .long 6631f - .\n .word (4*32+23)\n .byte 662b-661b\n .byte 6641f-6631f\n.popsection\n.pushsection .discard,\"aw\",@progbits\n .byte 0xff + (6641f-6631f) - (662b-661b)\n.popsection\n.pushsection .altinstr_replacement, \"ax\"\n6631:\n\t.byte 0xf3,0x40,0x0f,0xb8,0xc7\n6641:\n\t.popsection"
          : "=a"(res)
          : "D"(w)
          : "rcx", "rdx", "rsi", "r8", "r9", "r10", "r11", "memory", "cc");
  return res;
}

int main(void) {
  unsigned int u = __VERIFIER_nondet_uint();
  int k = (int)(u % 100u);
  printf("%d\n", smp_processor_id());
  preempt_add(k);
  printf("%d\n", __preempt_count);
  printf("%u %u %u\n", hweight32(u), hweight32(0u), hweight32(0xffffffffu));
  return 0;
}
