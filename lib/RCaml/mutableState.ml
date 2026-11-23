(* Whether a program may allocate, or be handed, mutable state: some
   expression of it has a type that mentions a mutable type.

   What reads it: the generalisation of a non-recursive binding of function
   sort whose bound expression is not a syntactic value ([Cgen.cgen_let]).
   That rule types the bound expression once per use, at copies of the
   predicates internal to it, and argues that the one value its single
   evaluation returns has every copy's type.  The argument holds for a value
   whose behaviour is determined by its code and the values it captures, and
   fails for a closure over a mutable location: the location's content
   invariant is a predicate of the typing of the bound expression (the type
   of [r] in [let f = let r = ref 0 in fun ...]), hence copied per use, while
   the location is one, so a write through one use's copy is read through
   another use's copy that never saw it.  A program that stores a large
   input through the first use and reads it back through the second was
   answered safe that way.  When no expression of the program has a type
   mentioning a mutable type, no evaluation in it allocates, reaches or
   receives a mutable location (an allocation is an expression of such a
   type, and so is a parameter or a library value through which a location
   could arrive), so every value is immutable and the argument applies.

   What is mutable here, program-wide and syntactically from the types the
   OCaml type checker gave the expressions:
   - a record type with a [mutable] field, which includes [ref] (a record
     with the mutable field [contents]), and a variant with an inline record
     with one;
   - the built-in [array], [floatarray] and [bytes];
   - [lazy_t] (a forced suspension is memoised: its body runs once, at the
     first force, whichever closure forces it);
   - the abstract types of the standard library's stateful modules
     ([Hashtbl], [Queue], [Stack], [Buffer], [Atomic], [Weak], [Ephemeron],
     [Bigarray], [Random.State], [Mutex], [Condition], [Semaphore],
     [Domain], [In_channel], [Out_channel], [Format], [Scanf]) and the
     channel types;
   - any of these behind a type abbreviation, a type argument, a tuple or an
     arrow (a function that returns or takes a location counts).
   Not counted: an effect handler's continuation, which OCaml resumes at
   most once but which RCaml reads, as the typing it implements does, as a
   multi-shot continuation, a value that re-runs the rest of the computation
   each time it is resumed; a state kept by a handler is in the handler's
   typing, outside the bound expression, and shared by every use.
   The RCaml generator itself models one source of mutable state, [ref] with
   [!] and [:=]: it refuses a library value with no refinement type, and
   records other than handler records, arrays, field updates, objects and
   [lazy] are outside its expression language.  The rest of the list makes
   the check independent of what the generator models next.

   Contract: [true] when some expression's type mentions a mutable type in
   the sense above, and when the check cannot read a type (conservative);
   [false] means none does. *)

open Core
open Typedtree

let stateful_stdlib_prefixes =
  [
    "Stdlib.Hashtbl.";
    "Stdlib.Queue.";
    "Stdlib.Stack.";
    "Stdlib.Buffer.";
    "Stdlib.Atomic.";
    "Stdlib.Weak.";
    "Stdlib.Ephemeron.";
    "Stdlib.Bigarray.";
    "Stdlib.Random.State.";
    "Stdlib.Mutex.";
    "Stdlib.Condition.";
    "Stdlib.Semaphore.";
    "Stdlib.Domain.";
    "Stdlib.In_channel.";
    "Stdlib.Out_channel.";
    "Stdlib.Lazy.";
    "Stdlib.Bytes.";
    "Stdlib.Array.";
    "Stdlib.Float.Array.";
    "Stdlib.Format.";
    "Stdlib.Scanf.";
  ]

let stateful_stdlib_names = [ "Stdlib.in_channel"; "Stdlib.out_channel" ]

let has_mutable_label (lbls : Types.label_declaration list) =
  List.exists lbls ~f:(fun (l : Types.label_declaration) ->
      match l.ld_mutable with Asttypes.Mutable -> true | Immutable -> false)

exception Found

(* raises [Found] when [ty] mentions a mutable type; [seen] holds the ids of
   the type nodes already visited, which include those of every declaration
   unfolded, so a recursive type terminates *)
let rec visit env seen ty =
  let id = Types.get_id ty in
  if not (Hash_set.mem seen id) then (
    Hash_set.add seen id;
    (match Types.get_desc ty with
    | Tconstr (p, _, _) -> visit_path env seen p
    | _ -> ());
    Btype.iter_type_expr (visit env seen) ty)

and visit_path env seen p =
  let name = Path.name p in
  if
    Path.same p Predef.path_array
    || Path.same p Predef.path_floatarray
    || Path.same p Predef.path_bytes
    || Path.same p Predef.path_lazy_t
    || List.mem stateful_stdlib_names name ~equal:String.equal
    || List.exists stateful_stdlib_prefixes ~f:(fun prefix ->
        String.is_prefix name ~prefix)
  then raise Found;
  match Env.find_type p env with
  | decl -> (
      (match decl.type_kind with
      | Type_record (lbls, _) ->
          if has_mutable_label lbls then raise Found;
          List.iter lbls ~f:(fun (l : Types.label_declaration) ->
              visit env seen l.ld_type)
      | Type_variant (cstrs, _) ->
          List.iter cstrs ~f:(fun (c : Types.constructor_declaration) ->
              match c.cd_args with
              | Cstr_record lbls ->
                  if has_mutable_label lbls then raise Found;
                  List.iter lbls ~f:(fun (l : Types.label_declaration) ->
                      visit env seen l.ld_type)
              | Cstr_tuple tys -> List.iter tys ~f:(visit env seen))
      | Type_abstract _ | Type_open -> ());
      match decl.type_manifest with
      | Some ty -> visit env seen ty
      | None -> ())
  | exception exn_ when not (Common.Timer.is_async exn_) ->
      (* a declaration the environment cannot give: say mutable *)
      raise Found

let may_have_mutable_state (ts : structure) =
  let seen = Hash_set.create (module Int) in
  let expr self (e : expression) =
    visit e.exp_env seen e.exp_type;
    Tast_iterator.default_iterator.expr self e
  in
  let it = { Tast_iterator.default_iterator with expr } in
  match it.structure it ts with
  | () -> false
  | exception Found -> true
