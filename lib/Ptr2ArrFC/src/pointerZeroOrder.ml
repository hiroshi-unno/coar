(* An ordered comparison of a pointer with the integer constant 0
   ([0 < p], [p >= 0]), which GCC and Clang accept as an extension and the
   front end (Frama-C 33) refuses while typing ("operator '<' on types
   'int' and 'char *'").

   ISO C admits an ordered comparison only between two pointers (C11
   6.5.8p2), so the program violates a constraint.  GCC and Clang convert
   the 0, a null pointer constant, to the pointer's type and compare two
   pointers; this pass makes that conversion explicit before typing, the 0
   becoming [(void * )0], and the front end, which compares pointers to
   different object types through [void *], then types the comparison as
   GCC does.  The rewriting then reads it as a comparison with the null
   constant, as any other.

   The pass runs on the parse tree, before any type is known, so it
   rewrites only where the other operand is an identifier that the program
   declares as a pointer and as nothing else: every declaration of that
   name in the file, at file scope, as a parameter or in a block, has a
   declarator made of [*]s only ([T *x], [T **x]).  A name declared once
   with another type (an [int x] in another function, an array, a pointer
   through a typedef) is left alone, so an input this pass touches would
   otherwise have been refused for the same comparison, and no input the
   front end accepted is changed: an identifier whose every declaration is
   a pointer cannot be an arithmetic operand.

   Contract: [transform] is applied by the front end to every parsed file
   when [enabled ()] holds; it changes only the integer constant 0 of an
   ordered comparison whose other operand is such an identifier. *)

module C = Cabs

let enabled = ref (fun () -> false)

let rec strip e = match e.C.expr_node with C.PAREN e' -> strip e' | _ -> e

let is_zero e =
  match (strip e).C.expr_node with C.CONSTANT (C.CONST_INT "0") -> true | _ -> false

(* [*]s down to the name: [T *x], [T **x]; not an array, a function or a
   name in parentheses *)
let is_pointer_declarator d =
  let rec stars = function C.JUSTBASE -> true | C.PTR (_, d) -> stars d | _ -> false in
  match d with C.PTR (_, d) -> stars d | _ -> false

(* For each declared name, whether every declaration of it is a pointer. *)
let pointer_names file =
  let kinds : (string, bool) Hashtbl.t = Hashtbl.create 64 in
  let v =
    object
      inherit Cabsvisit.nopCabsVisitor

      method! vname _kind _spec (n, d, _, _) =
        let p = is_pointer_declarator d in
        (match Hashtbl.find_opt kinds n with
         | Some q -> Hashtbl.replace kinds n (p && q)
         | None -> Hashtbl.replace kinds n p);
        Cil.DoChildren
    end
  in
  ignore (Cabsvisit.visitCabsFile v file);
  kinds

let void_null loc =
  { C.expr_loc = loc;
    expr_node =
      C.CAST
        ( ([ C.SpecType C.Tvoid ], C.PTR ([], C.JUSTBASE)),
          C.SINGLE_INIT { C.expr_loc = loc; expr_node = C.CONSTANT (C.CONST_INT "0") } ) }

let transform (file : C.file) =
  if not (!enabled ()) then file
  else
    let kinds = pointer_names file in
    let is_pointer e =
      match (strip e).C.expr_node with
      | C.VARIABLE n -> Hashtbl.find_opt kinds n = Some true
      | _ -> false
    in
    let v =
      object
        inherit Cabsvisit.nopCabsVisitor

        method! vexpr e =
          match e.C.expr_node with
          | C.BINARY (((C.LT | C.GT | C.LE | C.GE) as op), a, b) when is_zero a && is_pointer b ->
              Cil.ChangeDoChildrenPost
                ({ e with expr_node = C.BINARY (op, void_null a.C.expr_loc, b) }, Fun.id)
          | C.BINARY (((C.LT | C.GT | C.LE | C.GE) as op), a, b) when is_pointer a && is_zero b ->
              Cil.ChangeDoChildrenPost
                ({ e with expr_node = C.BINARY (op, a, void_null b.C.expr_loc) }, Fun.id)
          | _ -> Cil.DoChildren
      end
    in
    Cabsvisit.visitCabsFile v file

let () = Frontc.add_syntactic_transformation transform
