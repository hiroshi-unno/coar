/* A pointer converted to an integer that main reads before returning: the
   value is observed, so it is not made nondeterministic as a pointer that
   is only main's result is.  The address model gives it the address (it
   is not NULL); a safety mode refuses it (kind int-pointer-cast). */
static char buf[4];
int main(void) {
  int r = (int) (buf + 1);
  if (r == 0) return 1;
  return r != (int) (buf + 1);
}
