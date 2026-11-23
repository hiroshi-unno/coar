/* p2a-expect: normal+check-overflow=77 */
/* An enumeration constant with no negative value is still an int: an int
   multiplied by it is a signed multiplication, whose overflow is checked. */
enum { SIZE = 1000000000 };
extern int __VERIFIER_nondet_int(void);
int main(void) {
  int x = __VERIFIER_nondet_int();
  if (x < 0) x = -x;
  if (x < 3) x = 3;
  int y = x * SIZE;
  return y == 0;
}
