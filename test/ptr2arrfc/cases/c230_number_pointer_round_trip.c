/* p2a-expect: normal=0 memory-safety=0 memory-safety+reach-error=0 memory-cleanup=0 assume-safety=0 */
/* Pointers that only carry integers: an integer packed into a pointer and
   read back is the integer (negative ones included, sign-extended into a
   wider integer), sentinels compare by their numbers, and a number is
   never NULL unless it is 0. No such pointer is dereferenced. */
static void *pack(int n) { return (void *)n; }
static int unpack(void *p) { return (int)(long)p; }
struct box { void *tag; int v; };
int main(void) {
  void *a = pack(7);
  void *b = pack(-3);
  void *s = (void *)1;
  void *z = pack(0);
  struct box bx;
  bx.tag = pack(42);
  bx.v = 5;
  if (unpack(a) != 7) return 1;
  if (unpack(b) != -3) return 2;
  if ((long long)b != -3LL) return 3;
  if ((unsigned char)(long)pack(263) != 7) return 4;
  if (s != (void *)1) return 5;
  if (s == (void *)0) return 6;
  if (z != (void *)0) return 7;
  if (a == b) return 8;
  if (unpack(bx.tag) + bx.v != 47) return 9;
  return 0;
}
