/* As asm_copy_user_true.c, and a copy to the user may succeed: reach_error
   is reachable.  Expected verdict (unreach-call): false. */
extern void reach_error(void);
extern unsigned long __VERIFIER_nondet_ulong(void);
extern unsigned long copy_user_generic_unrolled(void *to, const void *from, unsigned len);
extern unsigned long copy_user_generic_string(void *to, const void *from, unsigned len);
extern unsigned long copy_user_enhanced_fast_string(void *to, const void *from, unsigned len);
static unsigned long copy_user_generic(void *to, const void *from, unsigned len) {
  unsigned ret;
  __asm__ volatile ("661:\n\tcall %P4\n662:\n.pushsection .altinstructions,\"a\"\n .long 661b - .\n .long 6631f - .\n .word (3*32+16)\n .byte 662b-661b\n .byte 6641f-6631f\n.popsection\n.pushsection .altinstr_replacement, \"ax\"\n6631:\n\tcall %P5\n6641:\n\t6632:\n\tcall %P6\n6642:\n\t.popsection"
                    : "=a" (ret), "=D" (to), "=S" (from), "=d" (len)
                    : [old] "i" (&copy_user_generic_unrolled), [new1] "i" (&copy_user_generic_string),
                      [new2] "i" (&copy_user_enhanced_fast_string), "1" (to), "2" (from), "3" (len)
                    : "memory", "rcx", "r8", "r9", "r10", "r11");
  return ret;
}
static unsigned long copy_from_user(void *to, unsigned long from, unsigned n) {
  return copy_user_generic(to, (const void *)from, n);
}
static unsigned long copy_to_user(unsigned long to, const void *from, unsigned n) {
  return copy_user_generic((void *)to, from, n);
}
static void prefetchw(const void *x) {
  __asm__ volatile ("661:\n\tprefetcht0 (%1)\n662:\n.pushsection .altinstructions,\"a\"\n .long 661b - .\n .long 6631f - .\n .word (1*32+31)\n .byte 662b-661b\n .byte 6641f-6631f\n.popsection\n.pushsection .altinstr_replacement, \"ax\"\n6631:\n\tprefetchw (%1)\n6641:\n\t.popsection" : : "i" (0), "r" (x));
}
int main(void) {
  int guard = 7;
  int kbuf[2] = {1, 2};
  prefetchw(kbuf);
  unsigned long r = copy_from_user(kbuf, __VERIFIER_nondet_ulong(), sizeof kbuf);
  if (r != 0 && r != sizeof kbuf) reach_error();
  if (r != 0 && (kbuf[0] != 1 || kbuf[1] != 2)) reach_error();
  int out[2] = {3, 4};
  r = copy_to_user(__VERIFIER_nondet_ulong(), out, sizeof out);
  if (r != 0 && r != sizeof out) reach_error();
  if (out[0] != 3 || out[1] != 4 || guard != 7) reach_error();
  if (r == 0) reach_error();
  return 0;
}
