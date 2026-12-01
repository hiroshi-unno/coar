// Getters that need LLVM's C++ API (the C API has no counterpart).  Values
// cross the boundary in the OCaml bindings' encoding, as in llvmbind_stubs.c.

#include <llvm-c/Core.h>
#include <llvm/ADT/SmallVector.h>
#include <llvm/BinaryFormat/Dwarf.h>
#include <llvm/IR/DebugInfo.h>
#include <llvm/IR/DebugInfoMetadata.h>
#include <llvm/IR/Function.h>
#include <llvm/IR/GlobalVariable.h>
#include <llvm/IR/Instruction.h>
#include <llvm/IR/Instructions.h>
#include <llvm/IR/IntrinsicInst.h>
#include <llvm/IR/LLVMContext.h>
#include <llvm/IR/Metadata.h>
#include <array>
#include <vector>

extern "C" {
#include <caml/alloc.h>
#include <caml/memory.h>
#include <caml/mlvalues.h>
void *from_val(value v);
value to_val(void *ptr);
value llvmbind_declared_arg(value call);
value llvmbind_dbg_variable(value call);
value llvmbind_dbg_value_operand(value call);
value llvmbind_global_dbg_variable(value global);
value llvmbind_loop_start(value term);
value llvmbind_debug_inlined(value instr);
value llvmbind_outer_debug_loc(value instr);
value llvmbind_loop_inlined(value term);
value llvmbind_debug_chain(value instr);
value llvmbind_held_int_kind(value v);
value llvmbind_function_result_kind(value fn);
value llvmbind_int_leaves(value v);
}

static llvm::Value *unwrap_value(value v) {
  return llvm::unwrap(static_cast<LLVMValueRef>(from_val(v)));
}

// llvalue (a call) -> int: for a debug intrinsic describing a variable, the
// position of the parameter the variable is (1 for the first), or 0 when it
// is not a parameter; 0 for any other call.
value llvmbind_declared_arg(value call) {
  llvm::Value *v = llvm::unwrap(static_cast<LLVMValueRef>(from_val(call)));
  if (auto *d = llvm::dyn_cast<llvm::DbgVariableIntrinsic>(v))
    return Val_int(d->getVariable()->getArg());
  return Val_int(0);
}

// How a C type reads as an integer, after typedefs and qualifiers: 0 signed,
// 1 unsigned, 2 _Bool, -1 not an integer type (a pointer, an enumeration, a
// struct, an array, a floating type); [bits] is then its width.
static int int_kind(llvm::DIType *t, uint64_t *bits) {
  while (auto *d = llvm::dyn_cast_or_null<llvm::DIDerivedType>(t)) {
    unsigned tag = d->getTag();
    if (tag != llvm::dwarf::DW_TAG_typedef && tag != llvm::dwarf::DW_TAG_const_type &&
        tag != llvm::dwarf::DW_TAG_volatile_type)
      return -1;
    t = d->getBaseType();
  }
  auto *b = llvm::dyn_cast_or_null<llvm::DIBasicType>(t);
  if (!b)
    return -1;
  *bits = b->getSizeInBits();
  switch (b->getEncoding()) {
  case llvm::dwarf::DW_ATE_signed:
  case llvm::dwarf::DW_ATE_signed_char:
    return 0;
  case llvm::dwarf::DW_ATE_unsigned:
  case llvm::dwarf::DW_ATE_unsigned_char:
    return 1;
  case llvm::dwarf::DW_ATE_boolean:
    return 2;
  default:
    return -1;
  }
}

// Folds one described C variable into the agreement (kind, bits) so far:
// [*kind] -2 before the first, -1 once two disagree or one is not an integer
// read plainly (its location expression computes the value from the operand).
static void agree(int *kind, uint64_t *bits, llvm::DIVariable *var, bool plain) {
  uint64_t b = 0;
  int k = plain ? int_kind(var->getType(), &b) : -1;
  if (*kind == -2) {
    *kind = k;
    *bits = b;
  } else if (*kind != k || *bits != b)
    *kind = -1;
}

// llvalue -> (int * int) option: the C integer type of the variables the
// debug information says hold [v], as (kind, bits) with kind as int_kind
// gives it, when there is at least one and all agree; None otherwise.  For
// an SSA value, the llvm.dbg.value intrinsics of [v]; for an alloca, its
// llvm.dbg.declare; for a global, its variable; for a load, those of the
// address it reads (an alloca or a global).  The IR's integers carry no
// signedness, and this is where clang -g records the C type of the object a
// value is held in.
value llvmbind_held_int_kind(value v) {
  CAMLparam1(v);
  CAMLlocal1(pair);
  llvm::Value *x = unwrap_value(v);
  if (auto *load = llvm::dyn_cast<llvm::LoadInst>(x))
    x = load->getPointerOperand();
  int kind = -2;
  uint64_t bits = 0;
  if (auto *g = llvm::dyn_cast<llvm::GlobalVariable>(x)) {
    llvm::SmallVector<llvm::DIGlobalVariableExpression *, 1> gvs;
    g->getDebugInfo(gvs);
    for (auto *gv : gvs) {
      llvm::DIExpression *e = gv->getExpression();
      agree(&kind, &bits, gv->getVariable(), e == nullptr || e->getNumElements() == 0);
    }
  } else if (llvm::isa<llvm::AllocaInst>(x)) {
    for (auto *d : llvm::findDbgDeclares(x))
      agree(&kind, &bits, d->getVariable(), d->getExpression()->getNumElements() == 0);
  } else if (llvm::isa<llvm::Instruction>(x) || llvm::isa<llvm::Argument>(x)) {
    llvm::SmallVector<llvm::DbgValueInst *, 4> values;
    llvm::findDbgValues(values, x);
    for (auto *d : values)
      agree(&kind, &bits, d->getVariable(),
            !d->hasArgList() && d->getExpression()->getNumElements() == 0);
  }
  if (kind < 0)
    CAMLreturn(Val_none);
  pair = caml_alloc_tuple(2);
  Store_field(pair, 0, Val_int(kind));
  Store_field(pair, 1, Val_int(static_cast<long>(bits)));
  CAMLreturn(caml_alloc_some(pair));
}

// llvalue (a function) -> (int * int) option: the C integer type of the
// function's result as its debug information gives it, (kind, bits) with kind
// as int_kind gives it; None when the function carries no subprogram, returns
// void or a type that is not an integer.  clang attaches a subprogram to a
// declaration only when it compiles with optimisation (the call-site
// information it is emitted for), so at -O0 a declared-only function has none.
value llvmbind_function_result_kind(value fn) {
  CAMLparam1(fn);
  CAMLlocal1(pair);
  if (auto *f = llvm::dyn_cast<llvm::Function>(unwrap_value(fn)))
    if (llvm::DISubprogram *sp = f->getSubprogram())
      if (llvm::DISubroutineType *ty = sp->getType()) {
        llvm::DITypeRefArray types = ty->getTypeArray();
        if (types.size() > 0) {
          uint64_t bits = 0;
          int kind = int_kind(types[0], &bits);
          if (kind >= 0) {
            pair = caml_alloc_tuple(2);
            Store_field(pair, 0, Val_int(kind));
            Store_field(pair, 1, Val_int(static_cast<long>(bits)));
            CAMLreturn(caml_alloc_some(pair));
          }
        }
      }
  CAMLreturn(Val_none);
}

// Appends to [out] the integer leaves of the C type [t] placed at bit
// [offset]: (offset, kind, bits) with kind as int_kind gives it, through
// typedefs and qualifiers, the first element of an array (every element has
// the same type) and the members of a struct at their offsets.  A union, a
// bit-field or any other type makes the description incomplete: returns
// false, and the caller then gives no leaves at all.
static bool int_leaves(llvm::DIType *t, uint64_t offset,
                       std::vector<std::array<int64_t, 3>> &out) {
  while (auto *d = llvm::dyn_cast_or_null<llvm::DIDerivedType>(t)) {
    unsigned tag = d->getTag();
    if (tag != llvm::dwarf::DW_TAG_typedef && tag != llvm::dwarf::DW_TAG_const_type &&
        tag != llvm::dwarf::DW_TAG_volatile_type)
      break;
    t = d->getBaseType();
  }
  if (auto *b = llvm::dyn_cast_or_null<llvm::DIBasicType>(t)) {
    uint64_t bits = 0;
    int k = int_kind(b, &bits);
    out.push_back({static_cast<int64_t>(offset), k, static_cast<int64_t>(b->getSizeInBits())});
    return true;
  }
  if (auto *d = llvm::dyn_cast_or_null<llvm::DIDerivedType>(t)) {
    // a pointer: not an integer, but a leaf of known place
    if (d->getTag() == llvm::dwarf::DW_TAG_pointer_type) {
      out.push_back({static_cast<int64_t>(offset), -1, static_cast<int64_t>(d->getSizeInBits())});
      return true;
    }
    return false;
  }
  auto *c = llvm::dyn_cast_or_null<llvm::DICompositeType>(t);
  if (!c)
    return false;
  switch (c->getTag()) {
  case llvm::dwarf::DW_TAG_array_type:
    return int_leaves(c->getBaseType(), offset, out);
  case llvm::dwarf::DW_TAG_structure_type:
    for (llvm::DINode *e : c->getElements()) {
      auto *m = llvm::dyn_cast_or_null<llvm::DIDerivedType>(e);
      if (!m || m->getTag() != llvm::dwarf::DW_TAG_member)
        continue;
      if (m->isBitField() || !int_leaves(m->getBaseType(), offset + m->getOffsetInBits(), out))
        return false;
    }
    return true;
  default:
    return false;
  }
}

// llvalue (a global variable or an alloca) -> (int * int * int) list: the
// integer leaves of the C type of the object the debug information describes
// (a global's variable, an alloca's llvm.dbg.declare), as int_leaves gives
// them: the place in bits within the object's first element (arrays read
// through to their elements), the kind (as int_kind) and the width.  Empty
// when no variable, or more than one type, describes the object, or its type
// is not fully described.  The IR's integers carry no signedness; this is the
// C type of a memory cell, which a value drawn for the cell (indeterminate
// contents) must lie in the range of.
value llvmbind_int_leaves(value v) {
  CAMLparam1(v);
  CAMLlocal3(list, cell, triple);
  llvm::Value *x = unwrap_value(v);
  llvm::DIType *type = nullptr;
  bool many = false;
  auto note = [&](llvm::DIType *t) {
    if (type == nullptr)
      type = t;
    else if (type != t)
      many = true;
  };
  if (auto *g = llvm::dyn_cast<llvm::GlobalVariable>(x)) {
    llvm::SmallVector<llvm::DIGlobalVariableExpression *, 1> gvs;
    g->getDebugInfo(gvs);
    for (auto *gv : gvs)
      note(gv->getVariable()->getType());
  } else if (llvm::isa<llvm::AllocaInst>(x)) {
    for (auto *d : llvm::findDbgDeclares(x))
      note(d->getVariable()->getType());
  }
  std::vector<std::array<int64_t, 3>> leaves;
  list = Val_emptylist;
  if (type == nullptr || many || !int_leaves(type, 0, leaves))
    CAMLreturn(list);
  for (auto it = leaves.rbegin(); it != leaves.rend(); ++it) {
    triple = caml_alloc_tuple(3);
    Store_field(triple, 0, Val_long((*it)[0]));
    Store_field(triple, 1, Val_long((*it)[1]));
    Store_field(triple, 2, Val_long((*it)[2]));
    cell = caml_alloc(2, 0);
    Store_field(cell, 0, triple);
    Store_field(cell, 1, list);
    list = cell;
  }
  CAMLreturn(list);
}

// Some (name, kind, bits, plain) for a variable, kind and bits as int_kind
// gives them, plain saying the location expression is empty (the value
// described is the operand itself, not computed from it).
static value variable_info(llvm::DIVariable *var, bool plain) {
  CAMLparam0();
  CAMLlocal2(name, tuple);
  uint64_t bits = 0;
  int kind = int_kind(var->getType(), &bits);
  name = caml_copy_string(var->getName().str().c_str());
  tuple = caml_alloc_tuple(4);
  Store_field(tuple, 0, name);
  Store_field(tuple, 1, Val_int(kind));
  Store_field(tuple, 2, Val_int(static_cast<long>(bits)));
  Store_field(tuple, 3, Val_bool(plain));
  CAMLreturn(caml_alloc_some(tuple));
}

// llvalue (a call) -> (string * int * int * bool) option: for a debug
// intrinsic describing a variable, the variable as variable_info gives it;
// None for any other call.
value llvmbind_dbg_variable(value call) {
  CAMLparam1(call);
  if (auto *d = llvm::dyn_cast<llvm::DbgVariableIntrinsic>(unwrap_value(call))) {
    bool plain = !d->hasArgList() && d->getExpression()->getNumElements() == 0;
    CAMLreturn(variable_info(d->getVariable(), plain));
  }
  CAMLreturn(Val_none);
}

// llvalue (a call) -> llvalue option: for an llvm.dbg.value with one
// location operand that is not a kill location, that operand (the value the
// variable holds from the call on); None otherwise.
value llvmbind_dbg_value_operand(value call) {
  CAMLparam1(call);
  if (auto *d = llvm::dyn_cast<llvm::DbgValueInst>(unwrap_value(call)))
    if (!d->hasArgList() && !d->isKillLocation())
      if (llvm::Value *v = d->getValue(0))
        CAMLreturn(caml_alloc_some(to_val(llvm::wrap(v))));
  CAMLreturn(Val_none);
}

// llvalue (a global variable) -> (string * int * int * bool) option: the C
// variable its debug information describes, as variable_info gives it, when
// there is exactly one; None otherwise.
value llvmbind_global_dbg_variable(value global) {
  CAMLparam1(global);
  if (auto *g = llvm::dyn_cast<llvm::GlobalVariable>(unwrap_value(global))) {
    llvm::SmallVector<llvm::DIGlobalVariableExpression *, 1> gvs;
    g->getDebugInfo(gvs);
    if (gvs.size() == 1) {
      llvm::DIExpression *e = gvs[0]->getExpression();
      CAMLreturn(variable_info(gvs[0]->getVariable(), e == nullptr || e->getNumElements() == 0));
    }
  }
  CAMLreturn(Val_none);
}

// llvalue (a terminator) -> (int * int) option: the line and column of the
// loop's start that its llvm.loop metadata carries (clang -g attaches it to
// every branch back to a loop's header and writes the loop statement's first
// character there), None when it carries none.
value llvmbind_loop_start(value term) {
  CAMLparam1(term);
  CAMLlocal1(pair);
  if (auto *i = llvm::dyn_cast<llvm::Instruction>(unwrap_value(term)))
    if (llvm::MDNode *loop = i->getMetadata(llvm::LLVMContext::MD_loop))
      for (unsigned k = 1; k < loop->getNumOperands(); ++k)
        if (auto *loc = llvm::dyn_cast_or_null<llvm::DILocation>(loop->getOperand(k).get())) {
          pair = caml_alloc_tuple(2);
          Store_field(pair, 0, Val_int(loc->getLine()));
          Store_field(pair, 1, Val_int(loc->getColumn()));
          CAMLreturn(caml_alloc_some(pair));
        }
  CAMLreturn(Val_none);
}

// llvalue (an instruction) -> bool: whether its debug location lies in code
// the inliner copied in from another function (the location carries an
// inlinedAt).  LLVM 19's inliner gives every copied instruction, debug
// intrinsics included, such a location.
value llvmbind_debug_inlined(value instr) {
  if (auto *i = llvm::dyn_cast<llvm::Instruction>(unwrap_value(instr)))
    if (llvm::DILocation *loc = i->getDebugLoc().get())
      return Val_bool(loc->getInlinedAt() != nullptr);
  return Val_false;
}

// llvalue (an instruction) -> (int * int) option: the line and column of its
// debug location in the function that holds it now: for code the inliner
// copied in, the location of the outermost call it was copied in for (the
// end of its inlinedAt chain); None when it has no location or line 0.
value llvmbind_outer_debug_loc(value instr) {
  CAMLparam1(instr);
  CAMLlocal1(pair);
  if (auto *i = llvm::dyn_cast<llvm::Instruction>(unwrap_value(instr)))
    if (llvm::DILocation *loc = i->getDebugLoc().get()) {
      while (llvm::DILocation *at = loc->getInlinedAt())
        loc = at;
      if (loc->getLine() != 0) {
        pair = caml_alloc_tuple(2);
        Store_field(pair, 0, Val_int(loc->getLine()));
        Store_field(pair, 1, Val_int(loc->getColumn()));
        CAMLreturn(caml_alloc_some(pair));
      }
    }
  CAMLreturn(Val_none);
}

// llvalue (an instruction) -> (int * int) list: the line and column of its
// debug location and of every call it was inlined for, innermost first (the
// location, then its inlinedAt, then that one's, up to the function that
// holds it now); [] when it has no location.
value llvmbind_debug_chain(value instr) {
  CAMLparam1(instr);
  CAMLlocal3(list, pair, cell);
  list = Val_emptylist;
  std::vector<llvm::DILocation *> chain;
  if (auto *i = llvm::dyn_cast<llvm::Instruction>(unwrap_value(instr)))
    for (llvm::DILocation *loc = i->getDebugLoc().get(); loc; loc = loc->getInlinedAt())
      chain.push_back(loc);
  for (auto it = chain.rbegin(); it != chain.rend(); ++it) {
    pair = caml_alloc_tuple(2);
    Store_field(pair, 0, Val_int((*it)->getLine()));
    Store_field(pair, 1, Val_int((*it)->getColumn()));
    cell = caml_alloc(2, 0);
    Store_field(cell, 0, pair);
    Store_field(cell, 1, list);
    list = cell;
  }
  CAMLreturn(list);
}

// llvalue (a terminator) -> bool: whether the loop its llvm.loop metadata
// describes was copied in by the inliner (the loop's start location carries
// an inlinedAt, which LLVM 19's inliner adds to the metadata's locations).
value llvmbind_loop_inlined(value term) {
  if (auto *i = llvm::dyn_cast<llvm::Instruction>(unwrap_value(term)))
    if (llvm::MDNode *loop = i->getMetadata(llvm::LLVMContext::MD_loop))
      for (unsigned k = 1; k < loop->getNumOperands(); ++k)
        if (auto *loc = llvm::dyn_cast_or_null<llvm::DILocation>(loop->getOperand(k).get()))
          return Val_bool(loc->getInlinedAt() != nullptr);
  return Val_false;
}
