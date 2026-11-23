/* p2a-expect: normal=0 memory-safety=0 memory-cleanup=0 assume-safety=0 */
/* strncat (with n shorter and longer than the source), strcspn, puts,
   and the file functions: fopen gives NULL or a FILE the program never
   looks into, and what is read from it is arbitrary but within what C
   allows (fgetc gives EOF or an unsigned char, fread at most n elements,
   writing only that many). */
#include <stdio.h>
#include <string.h>
int main(void) {
  char d[16] = "ab";
  char s[8] = "cdefg";
  int r = 0;
  strncat(d, s, 2);
  if (strcmp(d, "abcd") != 0) r = 1;
  strncat(d, "xy", 10);
  if (strcmp(d, "abcdxy") != 0) r = 2;
  if (strcspn(d, "dz") != 3 || strcspn(d, "q") != 6 || strcspn("", "a") != 0) r = 3;
  if (puts("hello") < -1) r = 4;
  FILE *f = fopen("/nonexistent/p2a", "r");
  if (f != NULL) {
    int c = fgetc(f);
    if (c < -1 || c > 255) r = 5;
    char buf[4];
    size_t k = fread(buf, 1, sizeof buf, f);
    if (k > sizeof buf) r = 6;
    if (fseek(f, 0, SEEK_SET) != 0 && ftell(f) < -1) r = 7;
    (void)feof(f);
    fclose(f);
  }
  return r;
}
