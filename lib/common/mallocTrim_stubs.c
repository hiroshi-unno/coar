/* glibc's malloc_trim(0): returns to the operating system every whole free
   page of the heap, including pages inside it (glibc 2.8 and later), not only
   the free memory at its top that M_TRIM_THRESHOLD governs.  A process whose
   native library frees much memory in many small blocks (Z3's contexts,
   released by OCaml finalizers) otherwise keeps it resident.  Elsewhere than
   glibc it does nothing and returns false. */
#include <caml/mlvalues.h>
#ifdef __GLIBC__
#include <malloc.h>
#endif

value coar_malloc_trim(value unit)
{
  (void)unit;
#ifdef __GLIBC__
  return Val_bool(malloc_trim(0));
#else
  return Val_false;
#endif
}
