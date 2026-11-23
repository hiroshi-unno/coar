/* p2a-expect: normal=0 memory-safety=0 memory-cleanup=0 assume-safety=0 */
/* sprintf and snprintf with the conversions the exact model writes: text,
   %%, %s with and without a precision and a width, %c, and the integer
   conversions with widths, the flags 0 and -, length modifiers, and the
   extremes of their types.  The output is compared character by
   character, so the model must produce what the C library does. */
#include <limits.h>
#include <stdio.h>
#include <string.h>
int main(void) {
  char b[96];
  char name[8] = "abc";
  int r = 0;
  int n = sprintf(b, "%s -D=%d %s", "cpp", 7, name);
  if (n != 12 || strcmp(b, "cpp -D=7 abc") != 0) r = 1;
  n = sprintf(b, "%s.pp", name);
  if (n != 6 || strcmp(b, "abc.pp") != 0) r = 2;
  n = sprintf(b, "[%5s|%-5s|%.2s|%c%%]", name, name, name, 'z');
  if (n != 19 || strcmp(b, "[  abc|abc  |ab|z%]") != 0) r = 3;
  n = sprintf(b, "%04x:%04X %o %u", 0x1aU, 0xbeefU, 8U, 4294967295U);
  if (n != 23 || strcmp(b, "001a:BEEF 10 4294967295") != 0) r = 4;
  n = sprintf(b, "%d %d %-4d| %05d %ld %lld", INT_MIN, 0, -3, -42, LONG_MAX, LLONG_MIN);
  if (strcmp(b, "-2147483648 0 -3  | -0042 9223372036854775807 -9223372036854775808") != 0 || n != 66) r = 5;
  n = sprintf(b, "%hhu %hd %hhx", 300, 70000, 511);
  if (n != 10 || strcmp(b, "44 4464 ff") != 0) r = 6;
  n = snprintf(b, 4, "usb-%s-%s", name, name);
  if (n != 11 || strcmp(b, "usb") != 0) r = 7;
  n = snprintf(b, 0, "%d", 12345);
  if (n != 5 || b[0] != 'u') r = 8;
  n = snprintf(b, 96, "USB Touchscreen %04x:%04x", 0x0eef, 1);
  if (n != 25 || strcmp(b, "USB Touchscreen 0eef:0001") != 0) r = 9;
  return r;
}
