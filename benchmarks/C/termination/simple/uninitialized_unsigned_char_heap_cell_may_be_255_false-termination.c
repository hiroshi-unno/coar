// The opposite direction: an indeterminate unsigned char may hold 255, so the loop may be entered.
extern void *malloc(unsigned long);
int main(void) { unsigned char *p = malloc(1); if (*p == 255) { while (1) { } } return 0; }
