(* [trim ()]: glibc's [malloc_trim 0], which returns every whole free page of
   the C heap to the operating system and says whether any was returned;
   [false] and nothing done on a C library without it.  It changes no value
   any program reads, only the resident set. *)
external trim : unit -> bool = "coar_malloc_trim"
