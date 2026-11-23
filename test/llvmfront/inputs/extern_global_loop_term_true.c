extern int outside;
int main(void) {
  int i = 0;
  while (i < outside) i += 1;
  return 0;
}
