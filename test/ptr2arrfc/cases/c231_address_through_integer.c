/* The address of an object kept in an integer and made a pointer again,
   which is dereferenced: the pointer holds the address (the address
   model).  Refused in a safety mode (kind int-pointer-cast). */
int main(void) {
  int x = 3;
  long n = (long)&x;
  int *p = (int *)n;
  return *p - 3;
}
