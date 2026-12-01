/* Ask the kernel to send SIGKILL to the calling process when its parent dies
   (Linux prctl(PR_SET_PDEATHSIG)).  Returns true when the request was taken;
   false where the call fails or the platform has no such request. */
#include <caml/mlvalues.h>
#ifdef __linux__
#include <signal.h>
#include <sys/prctl.h>
#endif

value coar_set_pdeathsig_kill(value unit)
{
  (void)unit;
#ifdef __linux__
  return Val_bool(prctl(PR_SET_PDEATHSIG, SIGKILL) == 0);
#else
  return Val_false;
#endif
}

/* Set the calling thread's name, the one /proc/<pid>/comm shows (Linux
   prctl(PR_SET_NAME), at most 15 bytes kept).  An exec'd image is named
   after the file it ran; a process that re-executes itself through
   /proc/self/exe puts its former name back with this.  Returns true when
   the name was taken. */
#include <caml/memory.h>
#include <caml/alloc.h>
#include <string.h>
value coar_set_comm(value name)
{
#ifdef __linux__
  char buf[16];
  strncpy(buf, String_val(name), sizeof buf - 1);
  buf[sizeof buf - 1] = '\0';
  return Val_bool(prctl(PR_SET_NAME, (unsigned long)buf, 0, 0, 0) == 0);
#else
  (void)name;
  return Val_false;
#endif
}
