/* p2a-expect: normal=5 */
/* Expected: transformed. An ordered comparison of a pointer with the
   integer constant 0 (0 < p, p >= 0) violates a constraint of C11 6.5.8p2;
   GCC and Clang accept it as an extension, converting the 0 to a null
   pointer, and the front end refuses it while typing. The parse-tree pass
   writes the 0 as (void *)0 where the other operand is an identifier
   declared only as a pointer, so the program is read as the compilers read
   it: a non-null pointer is above 0, the null pointer is not. */
int main(void) {
  char buf[2];
  char *p = buf;
  char *q = 0;
  int r = 0;
  if (0 < p) r += 1;
  if (q > 0) r += 2;
  if (p >= 0) r += 4;
  return r;
}
