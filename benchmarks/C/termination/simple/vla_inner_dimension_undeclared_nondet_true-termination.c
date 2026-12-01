// A two-dimensional array with a variable-length inner dimension, in a
// program that calls __VERIFIER_nondet_int without declaring it (as many
// upstream benchmarks do).  clang 16 and later refuse the undeclared call by
// default, and Frama-C refuses a variable inner dimension, so the program is
// answered only when the flattening of the array reads the program in spite of
// the missing declaration.  Every loop is bounded: the program terminates.
int main() {
  int rows = __VERIFIER_nondet_int();
  int cols = __VERIFIER_nondet_int();
  if (rows <= 0 || cols <= 0 || rows > 100 || cols > 100)
    return 0;
  int a[rows][cols];
  for (int i = 0; i < rows; i++)
    for (int j = 0; j < cols; j++)
      a[i][j] = i + j;
  int s = 0;
  for (int i = 0; i < rows; i++)
    s += a[i][cols - 1];
  return s;
}
