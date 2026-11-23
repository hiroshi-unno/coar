/* Expected: refused (exit status 2), kind asm.  Inline assembly the C
   reading does not cover stays and is refused where it is reached: a read
   through the segment register of a per-CPU pointer other than the
   kernel's current_task (a per-CPU integer is read as the variable, and
   current_task as the address of one task object; any other pointer has
   no model), and a 32-bit move into a 64-bit
   output, whose reading the operand sizes do not fit; and a kernel WARN,
   whose bug table entry has flags, which returns from the trap and is not
   an end of the execution as BUG is. */
struct task { int pid; };
extern struct task *current_irq_task;
static unsigned long this_cpu(void) {
  struct task *r;
  __asm__("movq %%gs:%P1,%0" : "=r"(r) : "p"(&current_irq_task));
  return (unsigned long)r->pid;
}
static unsigned long load32(unsigned int *p) {
  unsigned long r;
  __asm__ volatile("movl %1,%0" : "=r"(r) : "m"(*p) : "memory");
  return r;
}
static void warn_on(void) {
  __asm__ volatile("1:\tud2\n.pushsection __bug_table,\"aw\"\n2:\t.long 1b - 2b\n\t.word %c0, %c1\n.popsection"
                   : : "i"(12), "i"(1 << 1));
}
int main(void) {
  unsigned int x = 7;
  if (x == 0) warn_on();
  return (int)(this_cpu() + load32(&x));
}
