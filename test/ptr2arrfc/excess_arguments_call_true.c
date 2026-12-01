/* A function written with no parameters, called through a pointer that
   passes one argument, as lazy-cseq's sequentialised programs start their
   threads.  The call is undefined in C (the types are not compatible); with
   --drop-excess-arguments it is read as a call of thr1 with the argument
   dropped, so thr1 runs and g is 1 at the end. */
int g;
void *thr1() { g = 1; return 0; }
void *(*tab[1])(void *);
int main(void) {
  tab[0] = thr1;
  tab[0](0);
  return g;
}
