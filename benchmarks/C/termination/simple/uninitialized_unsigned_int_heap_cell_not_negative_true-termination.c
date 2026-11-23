// An indeterminate unsigned int widened to long is never negative.
extern void *malloc(unsigned long);
int main(void) { unsigned int *p = malloc(4); long v = *p; if (v < 0) { while (1) { } } return 0; }
