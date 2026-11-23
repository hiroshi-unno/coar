extern void reach_error(void);
extern int outside;
int main(void) {
  int a = outside;
  int b = outside;
  if (a != b) reach_error();
  outside = 7;
  if (outside != 7) reach_error();
  return 0;
}
