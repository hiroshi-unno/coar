/* Z3 objects kept alive until their context is deleted, instead of being
   released when the OCaml collector finalizes their handles.

   The bindings' finalizer of every reference-counted object (z3native_stubs.c.pre,
   Z3_ast_finalize and MK_PLUS_OBJ's Z3_X_finalize) does two things: it calls
   the object's Z3 decrement (Z3_dec_ref, Z3_solver_dec_ref, ...) and it
   decrements the context's count of handles, deleting the context when that
   count reaches zero.  The first is what makes Z3's term identifiers depend on
   the collector: a node whose last reference goes is deleted, its identifier
   goes to a free list the next new node takes it from, and Z3 orders terms by
   identifier in its rewriter, its equality orientation and its model finder,
   so the answer to a later question depends on when the collector ran.

   coar_z3_finalize_held is the bindings' finalizer without the Z3 decrement.
   Installed in place of a kind's finalizer (the function pointer of the
   kind's custom_operations, which the bindings define as a writable static
   struct, one per kind), it makes every handle of that kind hold its Z3
   reference until the context is deleted, so that no node referenced from
   OCaml is ever freed inside a live context: the identifiers a context hands
   out are then a function of the calls made in it, whatever the collector
   does.  The context itself is still deleted, with everything in it, when its
   last handle is finalized, exactly as before; Z3_del_context frees objects
   whatever their reference counts.  The cost is memory: a context keeps every
   object an OCaml handle ever referenced until it is deleted.  Most of it is
   terms (measured: holding only the other kinds costs nothing visible), so a
   term handle's decrement is not dropped but deferred: the AST kind's
   finalizer queues it on its context, and coar_z3_flush_domain applies the
   queued decrements of the calling domain's contexts at a point the program
   chooses, right after a full collection (Z3Lifetime.flush), in the order of
   Z3's identifiers.  Which handles are queued then is decided by what the
   program still refers to at that point, not by when the collector ran, and
   the order is a function of the identifiers, so the nodes freed and the
   order their identifiers return to Z3's free list are a function of the
   program too.

   The layout used (one place): z3_bindings_layout.h.  The deletion is the
   bindings' try_to_delete_context, restated because it is not exported in a
   way a library linked before the bindings can rely on: decrement the count,
   and delete the context and free its struct when the count reaches zero.
   The decrement and the test are one atomic operation here, where the
   bindings make them two; a context's handles are finalized by the domain
   that made them (Z3interface keeps each context in one domain), so the
   difference does not arise there.

   Contract:
   - The queue of a context is owned by the domain whose finalizer first
     queued on it (the domain that made the context's handles: Z3interface
     keeps a context in one domain); it is emptied only by that domain's flush
     and discarded, without any decrement, when the context is deleted.
   - flush(): applies, in the order of Z3_get_ast_id within each context, the
     queued decrements of the contexts the calling domain owns, and returns
     their number.  Precondition: called by OCaml code of that domain, not
     from a finalizer, with no Z3 call of that domain in progress; for the
     determinism above, right after Gc.full_major with nothing allocated in
     between.  The identifiers are read for the whole context before the
     first decrement, while every queued node is still referenced (and the
     decrements are only queued by Z3 itself, its contexts being made with
     concurrent decrements, and applied in this order at the context's next
     call that makes an object).
   - install(sample): if sample is a live custom block of one of the
     bindings' per-context kinds (all_kinds below), replaces that kind's
     finalizer by the held one (for the context kind, the same accounting on
     its own layout), process-wide, remembers the original and returns 1 (0
     if it was already replaced); returns -1 for a block that is no
     per-context kind of the bindings (its finalizer never touches a context)
     and -2 for a per-context kind this file does not know.  Must be called before any other domain or thread runs OCaml code
     (a finalizer pointer is read by the collector without a lock).
   - enable_deferral(): when the context's and the AST's kinds are installed,
     switches the AST kind to the deferred finalizer and returns true;
     otherwise changes nothing and returns false.  Its caller has to know that
     no other finalizer can delete a context (Z3Lifetime.install).  The same precondition as install.
   - uninstall(): puts every remembered original back and discards every
     queue (their nodes then stay until their contexts are deleted).  The same
     precondition.
     A handle finalized after this releases its reference as the bindings do;
     one finalized before it never released its reference, and its object
     lives until its context is deleted.
   - kinds(): the identifiers of the kinds currently held. */
#include <stdlib.h>
#include <string.h>
#include <caml/mlvalues.h>
#include <caml/memory.h>
#include <caml/alloc.h>
#include <caml/custom.h>
#include <caml/fail.h>

#include <stdint.h>
#include <pthread.h>
#include <caml/domain_state.h>

#include "z3_bindings_layout.h"

extern void Z3_del_context(Z3_context c);
extern void Z3_dec_ref(Z3_context c, void *a);
extern unsigned Z3_get_ast_id(Z3_context c, void *a);

/* the deferred term decrements, one queue per context, in a hash table keyed
   by the bindings' per-context struct; every access under qlock (finalizers
   of several domains, and a flush, may reach it at once) */
typedef struct coar_ctxq {
  coar_z3_context_plus_data *cp;
  int owner;                    /* the domain whose flush empties it */
  size_t n, cap;
  void **asts;
  struct coar_ctxq *next;
} coar_ctxq;

#define COAR_Z3_BUCKETS 1024
static coar_ctxq *buckets[COAR_Z3_BUCKETS];
static pthread_mutex_t qlock = PTHREAD_MUTEX_INITIALIZER;

static size_t bucket_of(coar_z3_context_plus_data *cp)
{
  return ((uintptr_t)cp >> 4) % COAR_Z3_BUCKETS;
}

/* qlock held.  The queue of cp, made (owned by the calling domain) when
   [create]; NULL if absent and not made, or if memory is short. */
static coar_ctxq *queue_of(coar_z3_context_plus_data *cp, int create)
{
  coar_ctxq *q;
  size_t b = bucket_of(cp);
  for (q = buckets[b]; q != NULL; q = q->next)
    if (q->cp == cp) return q;
  if (!create) return NULL;
  q = (coar_ctxq *)calloc(1, sizeof(coar_ctxq));
  if (q == NULL) return NULL;
  q->cp = cp;
  q->owner = Caml_state->id;
  q->next = buckets[b];
  buckets[b] = q;
  return q;
}

/* qlock held.  Forgets cp's queue (its context is being deleted, which frees
   every node whatever its count). */
static void drop_queue(coar_z3_context_plus_data *cp)
{
  coar_ctxq **pq = &buckets[bucket_of(cp)];
  while (*pq != NULL) {
    if ((*pq)->cp == cp) {
      coar_ctxq *q = *pq;
      *pq = q->next;
      free(q->asts);
      free(q);
      return;
    }
    pq = &(*pq)->next;
  }
}

/* the bindings' accounting of a handle that goes: the context is deleted
   (its queue first) when its last handle is finalized */
static void release_handle_count(coar_z3_context_plus_data *cp)
{
  if (atomic_fetch_sub(&cp->obj_count, 1) == 1) {
    pthread_mutex_lock(&qlock);
    drop_queue(cp);
    pthread_mutex_unlock(&qlock);
    Z3_del_context(cp->ctx);
    free(cp);
  }
}

/* the bindings' finalizer, minus the object's Z3 decrement (for the four
   kinds Z3 keeps no reference count of, symbol, constructor,
   constructor_list and rcf_num, it is the bindings' finalizer itself) */
static void coar_z3_finalize_held(value v)
{
  release_handle_count(((coar_z3_plus *)Data_custom_val(v))->cp);
}

/* the bindings' finalizer of a context's own handle, whose block holds the
   per-context struct's pointer alone */
static void coar_z3_finalize_context(value v)
{
  release_handle_count(*(coar_z3_context_plus_data **)Data_custom_val(v));
}

/* the bindings' finalizer of a term handle, with its Z3 decrement queued on
   the context instead of applied (held for good if memory is short) */
static void coar_z3_finalize_ast_deferred(value v)
{
  coar_z3_plus *pp = (coar_z3_plus *)Data_custom_val(v);
  coar_z3_context_plus_data *cp = pp->cp;
  if (pp->p != NULL) {
    coar_ctxq *q;
    pthread_mutex_lock(&qlock);
    q = queue_of(cp, 1);
    if (q != NULL && q->n == q->cap) {
      size_t cap = q->cap == 0 ? 256 : 2 * q->cap;
      void **a = (void **)realloc(q->asts, cap * sizeof(void *));
      if (a != NULL) { q->asts = a; q->cap = cap; }
    }
    if (q != NULL && q->n < q->cap) q->asts[q->n++] = pp->p;
    pthread_mutex_unlock(&qlock);
  }
  release_handle_count(cp);
}

typedef struct { unsigned id; void *a; } coar_id_ast;

static int by_id(const void *x, const void *y)
{
  unsigned i = ((const coar_id_ast *)x)->id, j = ((const coar_id_ast *)y)->id;
  return i < j ? -1 : i > j ? 1 : 0;
}

value coar_z3_flush_domain(value unit)
{
  CAMLparam1(unit);
  int d = Caml_state->id;
  long total = 0;
  size_t b, k;
  coar_ctxq *q;
  pthread_mutex_lock(&qlock);
  for (b = 0; b < COAR_Z3_BUCKETS; b++)
    for (q = buckets[b]; q != NULL; q = q->next) {
      coar_id_ast *v;
      if (q->owner != d || q->n == 0) continue;
      v = (coar_id_ast *)malloc(q->n * sizeof(coar_id_ast));
      if (v == NULL) continue; /* stays queued: held until the next flush */
      for (k = 0; k < q->n; k++) {
        v[k].a = q->asts[k];
        v[k].id = Z3_get_ast_id(q->cp->ctx, q->asts[k]);
      }
      qsort(v, q->n, sizeof(coar_id_ast), by_id);
      for (k = 0; k < q->n; k++) Z3_dec_ref(q->cp->ctx, v[k].a);
      total += (long)q->n;
      q->n = 0;
      free(v);
    }
  pthread_mutex_unlock(&qlock);
  CAMLreturn(Val_long(total));
}

#define COAR_Z3_MAX_KINDS 32
static struct custom_operations *held_ops[COAR_Z3_MAX_KINDS];
static void (*original_finalize[COAR_Z3_MAX_KINDS])(value);
static int held_count = 0;

/* every kind of the bindings (z3native_stubs.c.pre: the context, the AST,
   MK_PLUS_OBJ_NO_REF's four and MK_PLUS_OBJ's seventeen): each finalizer can
   be the one that deletes a context, so a queue can be dropped at every
   deletion only if every kind's finalizer is replaced */
static const char *const all_kinds[] = {
  "Z3_context ops", "Z3_ast ops", "Z3_symbol ops", "Z3_constructor ops",
  "Z3_constructor_list ops", "Z3_rcf_num ops", "Z3_params ops",
  "Z3_param_descrs ops", "Z3_parser_context ops", "Z3_model ops",
  "Z3_func_interp ops", "Z3_func_entry ops", "Z3_goal ops", "Z3_tactic ops",
  "Z3_simplifier ops", "Z3_probe ops", "Z3_apply_result ops",
  "Z3_solver ops", "Z3_stats ops", "Z3_ast_map ops", "Z3_ast_vector ops",
  "Z3_fixedpoint ops", "Z3_optimize ops", NULL
};

static int is_ours(void (*f)(value))
{
  return f == coar_z3_finalize_held || f == coar_z3_finalize_ast_deferred
         || f == coar_z3_finalize_context;
}

/* every queue discarded (no decrement: those nodes stay until their
   contexts are deleted) */
static void drop_all_queues(void)
{
  size_t b;
  pthread_mutex_lock(&qlock);
  for (b = 0; b < COAR_Z3_BUCKETS; b++)
    while (buckets[b] != NULL) {
      coar_ctxq *q = buckets[b];
      buckets[b] = q->next;
      free(q->asts);
      free(q);
    }
  pthread_mutex_unlock(&qlock);
}

value coar_z3_hold_install(value sample)
{
  CAMLparam1(sample);
  struct custom_operations *ops;
  const char *id;
  size_t n;
  int i;
  if (Is_long(sample) || Tag_val(sample) != Custom_tag) CAMLreturn(Val_int(-1));
  /* the bindings' structs are not const; the pointer in the block is
     declared const by the runtime only because most are */
  ops = (struct custom_operations *)Custom_ops_val(sample);
  id = ops->identifier;
  n = strlen(id);
  /* not one of the bindings' per-context blocks (a kind the bindings allocate
     with a generic custom block): its finalizer never touches a context */
  if (n < 8 || strncmp(id, "Z3_", 3) != 0 || strcmp(id + n - 4, " ops") != 0)
    CAMLreturn(Val_int(-1));
  for (i = 0; all_kinds[i] != NULL; i++)
    if (strcmp(id, all_kinds[i]) == 0) break;
  /* a per-context kind this file does not know: its layout is not known */
  if (all_kinds[i] == NULL) CAMLreturn(Val_int(-2));
  if (is_ours(ops->finalize)) CAMLreturn(Val_int(0));
  for (i = 0; i < held_count; i++)
    if (held_ops[i] == ops) break;
  if (i == held_count) {
    if (held_count == COAR_Z3_MAX_KINDS)
      caml_failwith("Z3Lifetime.install: too many kinds");
    held_ops[held_count] = ops;
    original_finalize[held_count] = ops->finalize;
    held_count++;
  }
  ops->finalize = strcmp(id, "Z3_context ops") == 0 ? coar_z3_finalize_context
                                                     : coar_z3_finalize_held;
  CAMLreturn(Val_int(1));
}

/* Switches the AST kind from held to deferred.  The caller (Z3Lifetime.install)
   calls it only when a sample of every kind was installed or found not to be
   a per-context block (otherwise a context could be deleted by a bindings'
   finalizer with its queue left behind, and a flush would then reach a freed
   context); here the context's and the AST's kinds must be installed.
   Returns whether the AST kind is now deferred. */
value coar_z3_hold_enable_deferral(value unit)
{
  CAMLparam1(unit);
  int k, ast = -1, context = -1;
  for (k = 0; k < held_count; k++) {
    if (!is_ours(held_ops[k]->finalize)) continue;
    if (strcmp(held_ops[k]->identifier, "Z3_ast ops") == 0) ast = k;
    if (strcmp(held_ops[k]->identifier, "Z3_context ops") == 0) context = k;
  }
  if (ast < 0 || context < 0) CAMLreturn(Val_false);
  held_ops[ast]->finalize = coar_z3_finalize_ast_deferred;
  CAMLreturn(Val_true);
}

value coar_z3_hold_uninstall(value unit)
{
  CAMLparam1(unit);
  int i;
  for (i = 0; i < held_count; i++)
    held_ops[i]->finalize = original_finalize[i];
  drop_all_queues();
  CAMLreturn(Val_unit);
}

value coar_z3_hold_kinds(value unit)
{
  CAMLparam1(unit);
  CAMLlocal3(list, cell, s);
  int i;
  list = Val_emptylist;
  for (i = held_count - 1; i >= 0; i--) {
    if (!is_ours(held_ops[i]->finalize)) continue;
    s = caml_copy_string(held_ops[i]->identifier);
    cell = caml_alloc_small(2, 0);
    Field(cell, 0) = s;
    Field(cell, 1) = list;
    list = cell;
  }
  CAMLreturn(list);
}
