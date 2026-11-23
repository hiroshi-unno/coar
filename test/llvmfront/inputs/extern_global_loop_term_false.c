extern int outside;
int main(void) {
  int i = 0;
  while (outside > 0) i = 1 - i;
  return i;
}
