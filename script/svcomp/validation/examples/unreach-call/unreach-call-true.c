extern void abort(void);
extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__ ((__nothrow__ , __leaf__)) __attribute__ ((__noreturn__));
void reach_error() { __assert_fail("0", "unreach-call-true.c", 3, "reach_error"); }

int main() {
  int x = 0;
  while (x < 10) {
    x = x + 1;
  }
  if (x != 10) {
    reach_error();
  }
  return 0;
}
