(* The array template's [opaque_clause_shapes_only]: a reached term of an
 * opaque sort enters the pairwise equalities over its sort only when it is a
 * parameter or its shape (variables abstracted, selectors of
 * single-constructor datatypes erased) is the shape of a term of that sort the
 * clauses write, a constructor application of a datatype with several
 * constructors counting as writing the selector reads of its opaque fields
 * ([Ast.OpaqueShapes]).  What is held, on a hand-written problem that has the
 * shape of a loop yielding the elements of a generic slice -- a sequence over
 * an uninterpreted sort, an [Option] of its element, the element itself:
 *
 *   shapes:   the clause shapes are exactly the read at a variable index and
 *             the payload selector of the [Option] (which no clause applies:
 *             it comes from the constructor application [some s[i]]), and a
 *             selector of a single-constructor datatype is erased;
 *   survive:  the equalities an invariant of the loop states -- the element
 *             is the read at the index, the payload is the read, the payload
 *             is the element -- are offered with the filter;
 *   removed:  the reads the term map adds at length terms and of suffixes are
 *             not, and the filter removes something;
 *   subset:   the family with the filter is a subset of the family without
 *             it, and absent the filter the family is the one built without
 *             the argument;
 *   terms:    a variable is always kept, and with no clause shapes only the
 *             variables are.
 *
 * Build and run with
 *   dune build test/opaque_shapes.exe && ./_build/default/test/opaque_shapes.exe
 * Expected output ends with "opaque_shapes: N ok, 0 failed". *)

open Core
open Ast
open Ast.LogicOld
open Common.Ext

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    printf "FAIL %s\n%!" name)

let parse_text text =
  let file = Filename_unix.temp_file "opaque_shapes" ".smt2" in
  Out_channel.write_all file ~data:text;
  let res =
    PCSP.Problem.to_cnf
    @@ PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true file
  in
  Sys_unix.remove file;
  res

let clauses_of pcsp =
  match PCSP.Problem.clauses_of_opt pcsp with
  | None -> []
  | Some cls ->
      Set.to_list @@ ClauseSet.to_old_clause_set (PCSP.Problem.senv_of pcsp) cls

(* a loop over a generic slice: [inv s i o x] holds after reading the element
   at [i] into [x] and into the payload of [o]; the goal asks that [o] carry
   [x].  No clause applies the payload selector [val]. *)
let problem =
  {|(set-logic HORN)
(declare-sort T 0)
(declare-datatypes ((Opt 0)) (((some (val T)) (none))))
(declare-datatypes ((Box 0)) (((box (unbox T)))))
(declare-fun inv ((Seq T) Int Opt T) Bool)
(assert (forall ((s (Seq T)) (i Int))
  (=> (and (<= 0 i) (< i (seq.len s)))
      (inv s i (some (seq.nth s i)) (seq.nth s i)))))
(assert (forall ((s (Seq T)) (i Int) (o Opt) (x T) (b Box))
  (=> (and (inv s i o x) (= b (box x)) (not (= o (some (unbox b))))) false)))
(check-sat)
|}

let () =
  let pcsp = parse_text problem in
  let clauses = clauses_of pcsp in
  let shapes = OpaqueShapes.of_clauses clauses in
  let shape_strs = Set.Poly.map shapes ~f:snd in
  printf "clause shapes: %s\n" (String.concat ~sep:" " (Set.to_list shape_strs));
  check "shapes: the read at a variable index"
    (Set.mem shape_strs "seq.nth(_,_)");
  check "shapes: the payload selector, from the constructor application"
    (Set.mem shape_strs "val(_)");
  check "shapes: a single-constructor selector is erased"
    (not (Set.exists shape_strs ~f:(String.is_substring ~substring:"unbox")));
  check "shapes: nothing else but the variable shape"
    (Set.equal
       (Set.remove shape_strs "_")
       (Set.Poly.of_list [ "seq.nth(_,_)"; "val(_)" ]));
  let sorts =
    match Map.Poly.to_alist (PCSP.Problem.senv_of pcsp) with
    | [ (_, s) ] -> List.map (Logic.Sort.args_of s) ~f:Logic.ExtTerm.to_old_sort
    | _ -> failwith "one unknown expected"
  in
  let params =
    List.zip_exn
      (List.map [ "s"; "i"; "o"; "x" ] ~f:(fun n -> Ident.Tvar n))
      sorts
  in
  let s_sort = List.nth_exn sorts 0 and t_sort = List.nth_exn sorts 3 in
  let se = match s_sort with T_seq.SSeq se -> se | _ -> assert false in
  let s = Term.mk_var (Ident.Tvar "s") s_sort
  and i = Term.mk_var (Ident.Tvar "i") T_int.SInt in
  (* the suffix terms the array template adds for a sequence parameter, which
     the term map then reads at every integer term *)
  let suffix = T_seq.mk_extract se s i (T_int.mk_sub (T_seq.mk_len se s) i) in
  let other ?keep_opaque_term () =
    let fam = ref Set.Poly.empty in
    ignore
      (HypSpace.qualifiers_of ?keep_opaque_term
         ~on_family:(fun n b _ -> if String.equal n "other" then fam := b)
         ~fenv:Map.Poly.empty 1
         {
           HypSpace.depth = 1;
           params;
           consts = Set.Poly.empty;
           terms = Set.Poly.singleton suffix;
           quals = Set.Poly.empty;
           qdeps = Map.Poly.empty;
         });
    !fam
  in
  let sides fam =
    Set.concat_map fam ~f:(function
      | Formula.Atom (Atom.App (_, [ t1; t2 ], _), _) ->
          Set.Poly.of_list [ t1; t2 ]
      | _ -> Set.Poly.empty)
  in
  let pair_strs fam =
    Set.Poly.map fam ~f:(function
      | Formula.Atom (Atom.App (_, [ t1; t2 ], _), _) ->
          List.sort ~compare:String.compare [ Term.str_of t1; Term.str_of t2 ]
      | phi -> [ Formula.str_of phi ])
  in
  let unfiltered = other () in
  let filtered = other ~keep_opaque_term:(OpaqueShapes.keep_term shapes) () in
  let read = Term.str_of (T_seq.mk_nth se s i) in
  let x = "x" in
  let payload =
    match
      Set.find (sides filtered) ~f:(fun t ->
          String.is_substring (Term.str_of t) ~substring:"val")
    with
    | Some t -> Term.str_of t
    | None -> "<no payload term>"
  in
  printf "kept terms: %s\n"
    (String.concat ~sep:" | "
       (List.map (Set.to_list (sides filtered)) ~f:Term.str_of));
  let has fam a b =
    Set.mem (pair_strs fam) (List.sort ~compare:String.compare [ a; b ])
  in
  check "survive: the element is the read" (has filtered x read);
  check "survive: the payload is the read" (has filtered payload read);
  check "survive: the payload is the element" (has filtered payload x);
  let reads_bad t =
    let str = Term.str_of t in
    String.is_substring str ~substring:"seq.len"
    || String.is_substring str ~substring:"seq.extract"
  in
  check "removed: the unfiltered family reads at lengths and suffixes"
    (Set.exists (sides unfiltered) ~f:reads_bad);
  check "removed: no read at a length or of a suffix is kept"
    (not (Set.exists (sides filtered) ~f:reads_bad));
  check "removed: the filter drops something"
    (Set.length filtered < Set.length unfiltered);
  check "subset: filtered within unfiltered"
    (Set.is_subset filtered ~of_:unfiltered);
  check "subset: no filter is the unfiltered family"
    (Set.equal unfiltered (other ?keep_opaque_term:None ()));
  printf "other family: %d unfiltered, %d filtered\n" (Set.length unfiltered)
    (Set.length filtered);
  (* the term test alone *)
  let xv = Term.mk_var (Ident.Tvar "x") t_sort in
  check "terms: a variable is kept with no shapes"
    (OpaqueShapes.keep_term Set.Poly.empty xv);
  check "terms: a read is not kept with no shapes"
    (not (OpaqueShapes.keep_term Set.Poly.empty (T_seq.mk_nth se s i)));
  check "terms: a read at a variable index is kept with the clause shapes"
    (OpaqueShapes.keep_term shapes
       (T_seq.mk_nth se
          (Term.mk_var (Ident.Tvar "u") s_sort)
          (Term.mk_var (Ident.Tvar "j") T_int.SInt)));
  check "terms: a read at a length is not"
    (not
       (OpaqueShapes.keep_term shapes (T_seq.mk_nth se s (T_seq.mk_len se s))));
  check "terms: a read of a suffix is not"
    (not (OpaqueShapes.keep_term shapes (T_seq.mk_nth se suffix i)));
  check "terms: the shape of a variable"
    (String.equal (OpaqueShapes.shape_of xv) "_");
  check "terms: the opaque sort is opaque, Int and a sequence are not"
    (OpaqueShapes.is_opaque_sort t_sort
    && (not (OpaqueShapes.is_opaque_sort T_int.SInt))
    && not (OpaqueShapes.is_opaque_sort s_sort));
  printf "opaque_shapes: %d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
