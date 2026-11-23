/* The kernel's get_user, put_user and current task through inline assembly,
   read as C in the normal mode: a user access through a pointer of the
   program either succeeds (the value read or written, result 0) or fails
   (-EFAULT, and get_user gives 0); through a pointer made from a number,
   whose class holds no object of the program, it fails; the per-CPU read of
   current_task gives the address of one task object.  Expected verdict
   (unreach-call): true. */
extern void reach_error(void);
extern int __VERIFIER_nondet_int(void);
extern unsigned long __VERIFIER_nondet_ulong(void);
struct task_struct { int pid; long state; };
extern struct task_struct *current_task;
static struct task_struct *get_current(void) {
  struct task_struct *pfo_ret__;
  switch (8UL) {
  case 4UL: __asm__("movl %%gs:%P1,%0" : "=r"(pfo_ret__) : "p"(&current_task)); break;
  case 8UL: __asm__("movq %%gs:%P1,%0" : "=r"(pfo_ret__) : "p"(&current_task)); break;
  }
  return pfo_ret__;
}
static int my_get(unsigned int *buf, unsigned int *value) {
  int __ret_gu; unsigned long __val_gu;
  __asm__ volatile("call __get_user_%P3" : "=a"(__ret_gu), "=r"(__val_gu) : "0"(buf), "i"(4UL));
  *value = (unsigned int)__val_gu;
  return __ret_gu;
}
static int get_from_number(unsigned long a, unsigned int *value) {
  int __ret_gu; unsigned long __val_gu;
  __asm__ volatile("call __get_user_%P3" : "=a"(__ret_gu), "=r"(__val_gu) : "0"((unsigned int *)a), "i"(4UL));
  *value = (unsigned int)__val_gu;
  return __ret_gu;
}
static int my_put(unsigned int *buf, unsigned int v) {
  int __ret_pu; unsigned int __pu_val = v;
  __asm__ volatile("call __put_user_4" : "=a"(__ret_pu) : "0"(__pu_val), "c"(buf) : "ebx");
  return __ret_pu;
}
int main(void) {
  unsigned int x = 5, y = 1;
  int r = my_put(&x, 7);
  if (r == 0) { if (x != 7) reach_error(); } else { if (r != -14 || x != 5) reach_error(); }
  r = my_get(&x, &y);
  if (r == 0) { if (y != x) reach_error(); } else { if (r != -14 || y != 0) reach_error(); }
  unsigned long a = __VERIFIER_nondet_ulong();
  unsigned int z = 3;
  r = get_from_number(a, &z);
  if (r != -14 || z != 0) reach_error();
  struct task_struct *t = get_current();
  if (t == 0 || t != get_current()) reach_error();
  t->state = 2;
  if (get_current()->state != 2) reach_error();
  return 0;
}
