// Simple UNSAFE test case
// Modified: Use extern declaration to ensure llvm2kittel generates assert_error
// state
extern void reach_error(void);

int main() {
  int x = 10;
  int y = 10;

  if (x == y) {
    reach_error(); // Reachable! -> UNSAFE
  }

  return 0;
}
