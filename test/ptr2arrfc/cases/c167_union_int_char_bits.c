/* p2a-expect: normal=0 memory-safety=0 assume-safety=0 */
/* A union read through a member of another type than the one written
   reinterprets the bytes: it becomes a structure of its bits. */
int main(void) {
  union { int a; char b; } u;
  u.a = 0x41;
  return u.b == 0x41 ? 0 : 1;
}
