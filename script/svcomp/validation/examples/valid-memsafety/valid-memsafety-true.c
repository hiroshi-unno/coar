extern void *malloc(unsigned int size);
extern void free(void *ptr);

int main() {
  int *p = malloc(sizeof(int));
  if (p == 0) {
    return 0;
  }
  *p = 1;
  free(p);
  return 0;
}
