/* Expected: refused (exit status 2), kind int-pointer-cast. An integer
   that carries an object's address is passed to a function the program
   does not define, which could make a pointer of it again. */
extern void sink(unsigned long);
int main(void) {
  int x = 3;
  unsigned long a = (unsigned long)&x;
  sink(a);
  int *p = (int *)a;
  return *p - 3;
}
