extern int __VERIFIER_nondet_int(void);
extern void *malloc(unsigned long);
/* A heap cell read before any write may hold any value, including a positive one, so the loop may not
   end.  Without the region marker it would be read as 0 and the answer would be a wrong YES. */
int main(void) {
  int *p = malloc(sizeof(int));
  while (*p > 0) { }
  return 0;
}
