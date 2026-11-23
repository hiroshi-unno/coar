/* Whether the process runs with address-space layout randomisation, and
   switching it off for the next exec (Linux personality ADDR_NO_RANDOMIZE,
   what `setarch -R` does).  Elsewhere both report that nothing can be done. */
#include <caml/mlvalues.h>
#ifdef __linux__
#include <sys/personality.h>
#endif

/* true when this process was started with randomisation off, or when it
   cannot be switched off here */
value coar_layout_fixed(value unit)
{
  (void)unit;
#ifdef __linux__
  int p = personality(0xffffffff);
  if (p == -1) return Val_true;
  return Val_bool((p & ADDR_NO_RANDOMIZE) != 0);
#else
  return Val_true;
#endif
}

/* sets ADDR_NO_RANDOMIZE for the next exec of this process; true on success */
value coar_fix_layout_for_exec(value unit)
{
  (void)unit;
#ifdef __linux__
  int p = personality(0xffffffff);
  if (p == -1) return Val_false;
  return Val_bool(personality(p | ADDR_NO_RANDOMIZE) != -1);
#else
  return Val_false;
#endif
}
