int main(void) {
  int i = 0;
  while (1) {
    int j = 0;
    while (j < 2) {
      j++;
    }
    i++;
    if (i > 2)
      i = 0;
  }
  return 0;
}
