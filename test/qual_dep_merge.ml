(* One qualifier derived twice, with two different dependencies.

   A qualifier carries the condition under which a candidate may use it:
   `is_cons (tl x)` is meaningful only where `is_cons x` holds, and for a
   selector on the wrong constructor that condition is `false`.  The qualifier
   is normalized before it becomes the key of the dependency map while the
   condition is not, so one key can arrive with two different conditions -- and
   all three places that build such a map used to REFUSE that rather than
   combine it, ending the process with a backtrace and nothing on stdout.

   The corpus cannot state this property.  The collision needs two derivations
   of one qualifier in a single hypothesis space, which no input asks for
   directly; it showed up only under a qualifier-learning flag that is off by
   default, and then as an uncaught exception four levels away from the map.
   So the term sets are built here.

   What is checked is the combination as well as the absence of a crash,
   because "does not raise" is met by any choice and only one of them is
   behaviour-preserving: the consumer builds a single constraint by conjoining
   every value in the map, so the merged entry must be the conjunction of what
   two entries under distinct keys would have contributed.

   Build and run with
     dune build test/qual_dep_merge.exe && ./_build/default/test/qual_dep_merge.exe *)

open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

let check_no_raise name f =
  match f () with
  | v ->
      incr ok;
      printf "ok   %s\n" name;
      Some v
  | exception exn ->
      incr bad;
      printf "FAIL %s (raised %s)\n" name (Exn.to_string exn);
      None

(* a list datatype over one uninterpreted element sort *)
let elem = T_dt.SUS ("X", [])

let list_dt =
  let dt = Datatype.make "List" [ Datatype.mk_dt "List" [] ] Datatype.FDt in
  let nil = Datatype.mk_cons "nil" in
  let cons =
    Datatype.mk_cons "cons"
      ~sels:
        [ Datatype.mk_sel "hd" elem; Datatype.mk_insel "tl" "List" [] ]
  in
  Datatype.add_cons (Datatype.add_cons dt nil) cons

let list_sort = T_dt.SDT list_dt
let nil = T_dt.mk_cons list_dt "nil" []
let xs = Term.mk_var (Ident.Tvar "xs") list_sort
let ys = Term.mk_var (Ident.Tvar "ys") list_sort

(* two conditions that are not each other, so a merge cannot hide behind
   `d1 = d2` *)
let cond_a = Formula.mk_atom @@ T_dt.mk_is_cons list_dt "cons" xs
let cond_b = Formula.mk_atom @@ T_dt.mk_is_cons list_dt "nil" xs

let () =
  (* QualDep.merge_dep itself: the unconditional dependency is the unit, an
     equal pair collapses, and two different ones are conjoined rather than one
     of them being picked. *)
  let d_true = QualDep.mk_atom QualDep.LTrue in
  let dep_of conds = snd @@ QualDep.qual_and_deps_of cond_a conds in
  let d1 = dep_of [ cond_a ] in
  let d2 = dep_of [ cond_b ] in
  check "unconditional dependency is the unit on the left"
    (Stdlib.(QualDep.merge_dep d_true d1 = d1));
  check "unconditional dependency is the unit on the right"
    (Stdlib.(QualDep.merge_dep d1 d_true = d1));
  check "an equal pair collapses to itself"
    (Stdlib.(QualDep.merge_dep d1 d1 = d1));
  check "two different dependencies are conjoined, not chosen between"
    (let m = QualDep.merge_dep d1 d2 in
     Stdlib.(m <> d1) && Stdlib.(m <> d2)
     && String.is_substring (QualDep.str_of m) ~substring:"/\\");

  (* The datatype qualifiers: one term arriving twice under different
     conditions is exactly the shape that killed the run.  It is a Set of
     (term, conditions), so two entries sharing a term are two elements. *)
  let terms =
    Set.Poly.of_list [ (xs, []); (xs, [ cond_a ]); (ys, [ cond_b ]) ]
  in
  let res =
    check_no_raise "a repeated term does not kill QualDT.qualifiers_of"
      (fun () -> QualDT.qualifiers_of list_sort terms)
  in
  (match res with
  | None -> ()
  | Some (quals, qdeps) ->
      check "every qualifier of the map is a key of it"
        (Set.equal quals (Map.Poly.key_set qdeps));
      check "the repeated term still contributes its testers"
        (Set.exists quals ~f:(fun phi ->
             String.is_substring (Formula.str_of phi) ~substring:"xs"));
      (* the merged entry must mention the condition that the second
         derivation brought, which picking the first would have dropped *)
      check "the merged dependency keeps both derivations' conditions"
        (Map.Poly.exists qdeps ~f:(fun d ->
             let s = QualDep.str_of d in
             String.is_substring s ~substring:"/\\"
             || String.is_substring s ~substring:"=>")));

  (* The hypothesis space, driven the way a template drives it.  `nil` and a
     list variable at depth 2 are what produced the real collision: the selector
     expansion gives `tl nil` with the condition `is_cons nil`, which is
     `false`, beside the same qualifier derived with no condition at all. *)
  let x1 = Term.mk_var (Ident.Tvar "x1") list_sort in
  (* `qdeps` is an input field, carried from the previous round, so a
     dependency already in the space meeting one the pass derives now is the
     ordinary situation rather than a contrived one.  Seed it with a
     NON-TRIVIAL dependency for a qualifier the datatype pass will derive
     unconditionally: that is the collision, and the merge at this site used to
     refuse it. *)
  let seeded_qual =
    Normalizer.normalize @@ Evaluator.simplify @@ Formula.mk_atom
    @@ T_dt.mk_is_cons list_dt "cons" x1
  in
  let hspace : HypSpace.hspace =
    {
      depth = 0;
      params = [ (Ident.Tvar "x1", list_sort) ];
      consts = Set.Poly.empty;
      terms = Set.Poly.of_list [ nil; x1 ];
      quals = Set.Poly.empty;
      qdeps =
        Map.Poly.singleton seeded_qual (snd
        @@ QualDep.qual_and_deps_of seeded_qual [ cond_b ]);
    }
  in
  let res2 =
    check_no_raise "a selector on the wrong constructor does not kill the space"
      (fun () -> HypSpace.qualifiers_of ~fenv:Map.Poly.empty 2 hspace)
  in
  (match res2 with
  | None -> ()
  | Some hs ->
      check "the space is not empty" (not @@ Set.is_empty hs.quals);
      check "the seeded dependency is still in the merged space"
        (Map.Poly.mem hs.qdeps seeded_qual);
      check "the seeded dependency was combined, not replaced by the new one"
        (match Map.Poly.find hs.qdeps seeded_qual with
        | None -> false
        | Some d -> Stdlib.(d <> QualDep.mk_atom QualDep.LTrue)));

  printf "\n%d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
