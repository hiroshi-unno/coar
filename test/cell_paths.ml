(* Which arrays a predicate can REACH, and the sorts at each one.

   A cell group is one per array reachable from the predicate's parameters --
   through the selectors of single-constructor datatypes -- and not one per
   array-sorted parameter.  The difference is the corpus this mechanism exists
   for: a Rust function's arguments arrive as a tuple, so an input derived from
   one declares its unknowns over a datatype holding the array and never over
   the array, and a rule counting array-sorted parameters gives such a predicate
   no cells at all.  The mechanism then runs, is called, and produces nothing --
   which is what happened, and what no verdict could report.

   This is a contract between two sides that never meet: the template generates
   a cell group per path and takes its column sorts FROM the path, and the
   example expansion appends one (index, value) pair per path and takes the
   appended sorts from the same place.  If the two disagree on which arrays
   there are, in what order, or at what sorts, an ill-sorted query is built and
   the failure surfaces in the solver interface, far away from either.

   No benchmark states any of this: an input records a problem, not the shape of
   the hypothesis space derived from it.  So it is a test.
     dune build test/cell_paths.exe && ./_build/default/test/cell_paths.exe *)
open Core
open Ast
open Ast.LogicOld
module C = PCSatCommon.CellQual

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    print_endline ("VIOLATION " ^ name))

let int = T_int.SInt
let real = T_real.SReal
let arr k v = T_array.mk_array_sort k v

(* A datatype with the given constructors, each a (name, fields) pair.  One
   constructor is a tuple, a record or a reference wrapper; two or more is the
   case a selector is partial in. *)
let datatype name conses =
  let dt = Datatype.mk_dt name [] in
  let conses =
    List.map conses ~f:(fun (cname, fields) ->
        Datatype.mk_cons
          ~sels:(List.map fields ~f:(fun (f, s) -> Datatype.mk_sel f s))
          cname)
  in
  Datatype.update_conses (Datatype.make name [ dt ] Datatype.FDt) conses

let sdt name conses = T_dt.SDT (datatype name conses)

(* --- 1. a plain array parameter is one path with no selectors --- *)
let () =
  match C.array_paths [ int; arr int int ] with
  | [ p ] ->
      check "plain array: starts at parameter 1" (p.C.param = 1);
      check "plain array: no selectors" (List.is_empty p.C.selectors);
      check "plain array: index sorts" (Stdlib.(p.C.index_sorts = [ int ]));
      check "plain array: width is index plus value" (C.cell_width p = 2);
      check "plain array: elem sort" (Stdlib.(p.C.elem_sort = int))
  | ps -> check "plain array: exactly one path" (List.length ps = 1)

(* --- 2. no array anywhere is no path, not a path with an empty chain --- *)
let () = check "no array: no path" (List.is_empty (C.array_paths [ int; real ]))

(* --- 3. an array inside a single-constructor datatype IS reached --- *)
let () =
  let boxed = sdt "Box" [ ("mk", [ ("unbox", arr int int); ("len", int) ]) ] in
  match C.array_paths [ boxed ] with
  | [ p ] ->
      check "boxed: one selector" (List.length p.C.selectors = 1);
      check "boxed: the selector is the array field"
        (String.equal (snd (List.hd_exn p.C.selectors)) "unbox");
      check "boxed: elem sort" (Stdlib.(p.C.elem_sort = int))
  | ps ->
      check "boxed: exactly one path (a count over array-SORTED parameters gives 0)"
        (List.length ps = 1)

(* --- 4. a multi-constructor datatype is NOT followed, whichever constructor
       holds the array.

   Both orders are here because the first version of this test had only the
   second, and a mutation that follows EVERY constructor rather than the single
   one -- [cons :: _] for [[ cons ]] -- passed it: the walk took the first
   constructor, which was the empty one, and found nothing for the wrong
   reason.  A test that a rule holds must put the thing the rule excludes where
   a broken rule would look. *)
let () =
  let array_first =
    sdt "OptA" [ ("some", [ ("get", arr int int) ]); ("none", []) ]
  in
  let array_second =
    sdt "OptB" [ ("none", []); ("some", [ ("get", arr int int) ]) ]
  in
  check
    "multi-constructor, array in the FIRST constructor: not followed, because \
     the selector is partial and an example built on it would denote nothing"
    (List.is_empty (C.array_paths [ array_first ]));
  check "multi-constructor, array in a later constructor: not followed"
    (List.is_empty (C.array_paths [ array_second ]))

(* --- 5. the ELEMENT SORT is carried, and it need not be Int --- *)
let () =
  let svar = Sort.mk_fresh_svar () in
  (match C.array_paths [ arr int real ] with
  | [ p ] -> check "real elements: elem sort is Real" (Stdlib.(p.C.elem_sort = real))
  | _ -> check "real elements: one path" false);
  match C.array_paths [ arr int svar ] with
  | [ p ] ->
      check "sort-variable elements: elem sort is the variable"
        (Stdlib.(p.C.elem_sort = svar));
      check "sort-variable elements: index sort is still Int"
        (Stdlib.(p.C.index_sorts = [ int ]))
  | _ -> check "sort-variable elements: one path" false

(* --- 5a. which arrays a cell can be built for, and that reporting one fewer is
       not the same as refusing the atom that carries it.

   An INDEX must be a sort the example side can offer candidates at: an
   integer, by counting; a sort variable or an uninterpreted sort, from what the
   array stores and what the atom's arguments reach.  A boolean or a real index
   has neither and is refused.  The VALUE may be anything the template can hold
   in an ordinary parameter -- but not a function, since a cell column of that
   sort is a higher-order parameter and the candidate built over it does not
   survive conversion back to a first-order formula.

   Until 2026-09-23 a sort-variable index was refused too, and an array of
   arrays was refused as an array-valued element.  Both appear together in one
   real input: a data array over a quantified sort, beside a trait predicate
   that this tree encodes as an array of arrays INDEXED by that sort.  Refusing
   the atom on the second lost the first, which is why the rule lives here and
   reports per array. *)
let () =
  let svar = Sort.mk_fresh_svar () in
  (* a boolean index is a two-element enumeration: the predicate-polymorphism
     encodings instantiate a universal predicate as an array over Bool *)
  check "boolean index: reported, with true and false as its elements"
    (List.length (C.array_paths [ arr T_bool.SBool int ]) = 1
    && (match C.enum_elements T_bool.SBool with Some es -> List.length es = 2 | None -> false));
  check "real index: not reported"
    (List.is_empty (C.array_paths [ arr real int ]));
  (match C.array_paths [ arr svar int ] with
  | [ p ] ->
      check "sort-variable index: reported, with that sort as its one level"
        (Stdlib.(p.C.index_sorts = [ svar ]))
  | _ -> check "sort-variable index: one path" false);
  check "a datatype element is cellable"
    (List.length (C.array_paths [ arr int (sdt "D" [ ("mk", [ ("f", int) ]) ]) ])
     = 1);
  (* the finite instantiation replaces a quantified sort by an enumeration, so an
     array indexed by one is what a trait predicate becomes under it; its
     elements are the complete candidate set *)
  let fin2 = sdt "#fin2_a" [ ("#fin2_a_0", []); ("#fin2_a_1", []) ] in
  check "enumeration index: reported"
    (List.length (C.array_paths [ arr fin2 int ]) = 1);
  check "enumeration index: its elements are the two constructors"
    (match C.enum_elements fin2 with Some es -> List.length es = 2 | None -> false);
  check "a datatype with a field is not an enumeration and not an index"
    (List.is_empty (C.array_paths [ arr (sdt "D2" [ ("mk", [ ("f", int) ]) ]) int ]));
  check "a boolean element is cellable"
    (List.length (C.array_paths [ arr int T_bool.SBool ]) = 1)

(* --- 5b. a CURRIED array is one path with a tuple index, not an array whose
       elements are arrays.

   A universal function of several arguments is encoded here as an array of
   arrays, so a trait predicate [q_p : a -> a -> Int -> Bool] is
   [Array a (Array a (Array Int Bool))].  Its cell is the index triple and the
   boolean at the end of the chain -- which is what an invariant of the form
   [forall b. q_p(cur x, b, v)] is a statement about -- and its width is four
   columns.  The sort rebuilt from the levels must be the one taken apart. *)
let () =
  let svar = Sort.mk_fresh_svar () in
  let trait = arr svar (arr svar (arr int T_bool.SBool)) in
  (match C.array_paths [ int; trait ] with
  | [ p ] ->
      check "curried: three levels, outermost first"
        (Stdlib.(p.C.index_sorts = [ svar; svar; int ]));
      check "curried: the element is the sort at the end of the chain"
        (Stdlib.(p.C.elem_sort = T_bool.SBool));
      check "curried: width is three indices plus the value" (C.cell_width p = 4);
      check "curried: the sort rebuilt from the levels is the original"
        (String.equal (Term.str_of_sort (C.curried_sort p)) (Term.str_of_sort trait))
  | ps -> check "curried: exactly one path" (List.length ps = 1));
  (match C.array_paths [ arr int (arr int int) ] with
  | [ p ] ->
      check "two-dimensional integer array: one path with two integer levels"
        (Stdlib.(p.C.index_sorts = [ int; int ]) && Stdlib.(p.C.elem_sort = int))
  | _ -> check "two-dimensional: one path" false);
  check "the total width sums the paths' widths"
    (C.total_cell_width (C.array_paths [ arr int int; trait ]) = 6)

(* --- 5c. the terms of a sort that the arguments reach, for the equalities a
       non-integer index column is compared by.

   [forall b. q_p(cur x, b, v)] pins the first index to [cur x], a projection of
   a single-constructor argument, and the third to the integer argument [v]; a
   candidate can state neither unless the columns can be compared with those
   terms, and the example side needs the same terms as candidate indices, since
   a level of a quantified sort has nothing to count. *)
let () =
  let svar = Sort.mk_fresh_svar () in
  let mut = sdt "Mut" [ ("mut", [ ("cur", svar); ("fin", svar) ]) ] in
  let x = Term.mk_var (Ident.Tvar "x") mut and v = Term.mk_var (Ident.Tvar "v") int in
  let reached = C.terms_of_sort svar [ (x, mut); (v, int) ] in
  check "reaches both projections of the reference and nothing else"
    (List.length reached = 2
    && List.for_all reached ~f:(fun t ->
           let s = Term.str_of t in
           String.is_substring s ~substring:"cur"
           || String.is_substring s ~substring:"fin"));
  check "the integer argument is reached at the integer sort and not at the other"
    (List.length (C.terms_of_sort int [ (x, mut); (v, int) ]) = 1
    && List.is_empty (C.terms_of_sort T_bool.SBool [ (x, mut); (v, int) ]))

(* --- 6. several arrays give several paths, in parameter order --- *)
let () =
  let boxed = sdt "Box2" [ ("mk", [ ("unbox", arr int real) ]) ] in
  match C.array_paths [ arr int int; boxed ] with
  | [ p0; p1 ] ->
      check "two arrays: first is parameter 0" (p0.C.param = 0);
      check "two arrays: second is parameter 1" (p1.C.param = 1);
      check "two arrays: the order follows the parameters, which is what the \
             template and the example expansion both slice by"
        (Stdlib.(p0.C.elem_sort = int) && Stdlib.(p1.C.elem_sort = real))
  | ps -> check "two arrays: exactly two paths" (List.length ps = 2)

(* --- 7. two arrays under ONE parameter are two paths and must not share a
       column name, which is what name_of_path is for --- *)
let () =
  let pair =
    sdt "Pair"
      [ ("mk", [ ("fst", arr int int); ("snd", arr int int) ]) ]
  in
  match C.array_paths [ pair ] with
  | [ p0; p1 ] ->
      let base = Ident.Tvar "x1" in
      let n0 = C.name_of_path p0 base and n1 = C.name_of_path p1 base in
      check "two arrays in one parameter: two paths" true;
      check "two arrays in one parameter: distinct column names"
        (not (String.equal n0 n1))
  | ps -> check "two arrays in one parameter: exactly two paths" (List.length ps = 2)

(* --- 8. a recursive datatype terminates, because the search is depth-bounded;
       without the bound this call does not return --- *)
let () =
  let lst = Datatype.mk_dt "Lst" [] in
  let t = Datatype.make "Lst" [ lst ] Datatype.FDt in
  let self = T_dt.SDT t in
  let t =
    Datatype.update_conses t
      [
        Datatype.mk_cons
          ~sels:
            [ Datatype.mk_sel "hd" int; Datatype.mk_sel "tl" self ]
          "cons";
      ]
  in
  let paths = C.array_paths [ T_dt.SDT t ] in
  check "recursive datatype: terminates and finds no array"
    (List.is_empty paths)

(* --- 9. the placeholder round trip: a column name splits back into the
       parameter it starts at and the selectors after it --- *)
let () =
  let base = Ident.Tvar "x1" in
  let boxed = sdt "Box3" [ ("mk", [ ("unbox", arr int int) ]) ] in
  match C.array_paths [ boxed ] with
  | [ p ] -> (
      let name = C.name_of_path p base in
      let col = C.idx_of (Ident.Tvar name) in
      check "placeholder: recognised as one" (C.is_placeholder col);
      match C.split_placeholder col with
      | Some (is_idx, b, sels) ->
          check "placeholder: it is the index column" is_idx;
          check "placeholder: base recovered" (Stdlib.(b = base));
          check "placeholder: selectors recovered"
            (List.equal String.equal sels [ "unbox" ])
      | None -> check "placeholder: splits" false)
  | _ -> check "placeholder: one path" false

(* --- 10. an ordinary variable is not a placeholder --- *)
let () =
  check "ordinary variable: not a placeholder"
    (not (C.is_placeholder (Ident.Tvar "x1")))

let () =
  printf "cell paths: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
