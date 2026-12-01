(* Vectors in QFL and pGCL terms: a vector [[e1; ...; en]] (pGCL writes
   [(e1, ..., en)]) makes the problem it occurs in a list of problems, one
   per index.  The shape of a problem is the tree its vectors form (a
   vector's elements may be vectors in turn); two vectors met at the same
   place of the tree must have the same length, and a scalar stands for
   itself at every index below it.  The index set is the set of paths from
   the root of the tree to its leaves, in lexicographic order; at index
   [i1 i2 ...] every vector is replaced by its element [i1], that element's
   vectors by their element [i2], and so on.  So a post-expectation [[f1;
   f2]] with the bound [[[a1; a2; a3]; [b1; b2]]] is the five bound queries
   [f1 R a1], [f1 R a2], [f1 R a3], [f2 R b1], [f2 R b2], in that order.  A
   vector inside a condition is refused. *)
open Core
open Ast.LogicOld

type shape = Leaf | Node of shape list

let rec merge_shape a b =
  match (a, b) with
  | Leaf, s | s, Leaf -> s
  | Node xs, Node ys ->
      if List.length xs <> List.length ys then
        Common.Refusal.refuse "a vector of length %d meets one of length %d"
          (List.length xs) (List.length ys)
      else Node (List.map2_exn xs ys ~f:merge_shape)

let rec shape_of_term t =
  if T_tuple.is_tuple_cons t then
    let _, elems, _ = T_tuple.let_tuple_cons t in
    Node (List.map elems ~f:shape_of_term)
  else
    match t with
    | Term.Var _ -> Leaf
    | FunApp (T_bool.Formula phi, [], _) ->
        (match shape_of_formula phi with
        | Leaf -> ()
        | Node _ ->
            Common.Refusal.refuse "a vector in the condition %s"
              (Formula.str_of phi));
        Leaf
    | FunApp (_, ts, _) ->
        List.fold ts ~init:Leaf ~f:(fun acc t -> merge_shape acc (shape_of_term t))
    | LetTerm (_, _, def, body, _) ->
        merge_shape (shape_of_term def) (shape_of_term body)

and shape_of_formula phi =
  Set.fold (Formula.terms_of phi) ~init:Leaf ~f:(fun acc t ->
      merge_shape acc (shape_of_term t))

let rec index_paths = function
  | Leaf -> [ [] ]
  | Node xs ->
      List.concat_mapi xs ~f:(fun i s ->
          List.map (index_paths s) ~f:(fun p -> i :: p))

(* [select path t]: [t] at the index [path] of the file's shape; requires
   [path] to be a path to a leaf of a shape that [t]'s shape merges into *)
let rec select path t =
  if T_tuple.is_tuple_cons t then
    let _, elems, _ = T_tuple.let_tuple_cons t in
    match path with
    | i :: rest -> select rest (List.nth_exn elems i)
    | [] -> assert false (* the path reaches a leaf of a shape covering [t] *)
  else
    match t with
    | Term.Var _ | FunApp (T_bool.Formula _, [], _) -> t
    | FunApp (sym, ts, info) -> Term.mk_fsym_app ~info sym (List.map ts ~f:(select path))
    | LetTerm (x, s, def, body, info) ->
        Term.mk_let_term ~info x s (select path def) (select path body)

