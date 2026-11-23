// Arithmetic reasoning test (SAFE)
// x * 0 is always 0, so reach_error is unreachable
extern void reach_error();
extern int input();

int main() {
  int x = input();
  int y = x * 0;

  if (y != 0) {
    reach_error(); // Unreachable! -> SAFE
  }

  return 0;
}
