extern void reach_error(void);
extern int outside[4];
int main(void) {
  int a = outside[2];
  outside[1] = 3;
  if (outside[1] != 3 || outside[2] != a) reach_error();
  return 0;
}
