/* p2a-expect: normal=0 assume-safety=0 normal+check-overflow=0 */
/* An enumeration constant has type int (C11 6.4.4.3), whatever the
   enumeration's underlying type: with an int operand the comparison and the
   subtraction are signed, so a negative operand is below the constant.  An
   enumeration whose values do not fit in int, or that this reader cannot
   evaluate, keeps the front end's typing. */
enum { N = 3, M };
enum Big { B1 = 1, B2 = 0x100000000LL };
enum E { A = 1 << 4, Bx = A | 1, C = (Bx > 16) ? -2 : 2 };
int main(void) {
  int x = -1;
  int r = 0;
  if (!(x < N)) r = 1;
  if (!(x - M < 0)) r = 2;
  if (!(x < Bx)) r = 3;
  if (C != -2) r = 4;
  enum E e = A;
  if (e != 16) r = 5;
  if (B2 >> 32 != 1) r = 6;
  return r;
}
