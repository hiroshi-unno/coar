(* Types compared up to typedefs, qualifiers and attributes.

   [normal t] is [t] with its typedefs unrolled and its attributes dropped at
   every level a type is written at: under pointers and arrays, and in the
   result and the parameters of a function type (their own attributes too).
   The members of a structure or union are not entered: such a type is
   compared by its identity.

   It is [Cil.typeDeepDropAllAttributes (Ast_types.unroll_deep t)], computed
   without the kernel's visitor: that function builds a copying visitor for
   every call, about twenty hash tables, and the passes here compare a type
   at every expression they visit, which made these tables most of the
   words the whole run allocated on a large program.  The result is
   structurally the same type; a type the kernel's visitor would treat in a
   way not written out here (an array length, which it copies, or a typedef
   name left in place) is given to it as before. *)

open Cil_types

exception Use_visitor

let rec drop t =
  let node =
    match t.tnode with
    | (TVoid | TInt _ | TFloat _ | TComp _ | TEnum _ | TBuiltin_va_list) as n -> n
    | TPtr t' -> TPtr (drop t')
    | TArray (t', None) -> TArray (drop t', None)
    | TFun (r, args, va) ->
        TFun
          ( drop r,
            Option.map (List.map (fun (name, t', _) -> (name, drop t', []))) args,
            va )
    | TArray (_, Some _) | TNamed _ -> raise Use_visitor
  in
  { tnode = node; tattr = [] }

let drop_attributes t = try drop t with Use_visitor -> Cil.typeDeepDropAllAttributes t
let normal t = drop_attributes (Ast_types.unroll_deep t)

(* Whether two types are the same up to typedefs, qualifiers and attributes. *)
let same a b = Cil_datatype.Typ.equal (normal a) (normal b)
