/* The memory layout of the Z3 OCaml bindings' custom blocks, restated in one
   place for this library's stubs (z3Released_stubs.c, z3Lifetime_stubs.c).

   From the bindings' z3native_stubs.c.pre (MK_PLUS_OBJ, MK_PLUS_OBJ_NO_REF,
   Z3_ast_plus and Z3_context_plus_data), unchanged from Z3 4.8 to 5.1:
   - every object value (AST -- terms, sorts, function declarations --,
     solver, model, params, goal, tactic, apply_result, fixedpoint, optimize,
     ...) is a custom block holding a struct { Z3_context_plus cp; T p; };
   - cp points to one struct per context, { Z3_context ctx; _Atomic unsigned
     long obj_count; }, malloc'd by the bindings' mk_context, where obj_count
     counts the custom blocks that point to it (the context's own block
     included); a finalizer decrements it and deletes the context (and frees
     the struct) when it reads zero.
   A change of this layout is caught by the property tests that use these
   stubs (test/z3_lock_release.exe compares every released call with the
   bindings' own; test/z3_gc_model.exe asks whether a held context still
   recycles identifiers). */
#ifndef COAR_Z3_BINDINGS_LAYOUT_H
#define COAR_Z3_BINDINGS_LAYOUT_H

#include <stdatomic.h>

typedef struct _Z3_context *Z3_context;

typedef struct {
  Z3_context ctx;
  _Atomic(unsigned long) obj_count;
} coar_z3_context_plus_data;

typedef struct {
  coar_z3_context_plus_data *cp;
  void *p;
} coar_z3_plus;

#endif
