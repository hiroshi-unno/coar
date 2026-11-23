// Simple SAFE test case
// Modified: Use extern declaration to ensure llvm2kittel generates assert_error
// state
extern void reach_error(void);

int main() {
  int x = 10;
  int y = 20;

  if (x == y) {
    reach_error(); // Unreachable! -> SAFE
  }

  return 0;
}
