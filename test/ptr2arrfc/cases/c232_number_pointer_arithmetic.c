/* Pointer arithmetic on a pointer made from an integer: the number steps
   by the bytes of the type pointed to, as an address does (the address
   model).  Refused in a safety mode (kind int-pointer-cast). */
int main(void) {
  int *p = (int *)8;
  p = p + 1;
  if ((int)(long)p != 12) return 1;
  char *c = (char *)100;
  c += 5;
  c -= 2;
  if ((long)c != 103) return 2;
  long *l = (long *)(sizeof(long) * 4);
  if (l - (long *)0 != 4) return 3;
  return 0;
}
