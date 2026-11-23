(* The name a solving instance hands to Z3 carries the instance id as a suffix,
   and three separate readers used to undo that suffix, each in its own way and
   each wrongly.  The property that says they are one format is

     decode ~sort (encode ~id ~sort n) = n

   and nothing in the benchmark tree can state it: no shipped input declares a
   name containing the separator, and the sorts whose short name would break a
   greedy reading are not in the corpus either.  So this is a test, not a
   benchmark.

   Build and run with
     dune build test/z3_name_codec.exe && ./_build/default/test/z3_name_codec.exe *)

open Core
open Ast
open Ast.LogicOld
module N = Z3Smt.Z3interface.InstanceName

let ok = ref 0
let violations = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr violations;
    print_endline @@ "FAIL " ^ name)

(* every sort whose short name a solving run can produce for an ordinary
   declaration, plus the two shapes that a greedy reading gets wrong: a short
   name that is empty, and one that begins with a digit *)
let sorts =
  let dt_named s =
    (* a datatype whose name is what an SMT-LIB quoted symbol allows *)
    T_dt.SDT (Datatype.mk_uninterpreted_datatype ~numeral:0 s)
  in
  [
    ("bool", T_bool.SBool);
    ("int", T_int.SInt);
    ("real", T_real.SReal);
    ("bv", T_bv.SBV (Some 32));
    ("string", T_string.SString);
    ("regex", T_regex.SRegEx);
    ("seq of int", T_seq.SSeq T_int.SInt);
    ("array int -> int", T_array.SArray (T_int.SInt, T_int.SInt));
    ("uninterpreted", T_dt.SUS ("S", []));
    ("empty tuple, whose short name is empty", T_tuple.STuple []);
    ("datatype whose name starts with a digit", dt_named "9k");
    ("datatype whose name is all digits", dt_named "42");
  ]

(* names a declaration can carry, including the ones the separator makes
   ambiguous under a split-and-take-the-first reading *)
let names =
  [
    "x";
    "some_long_name";
    "x__separator__y";
    "__separator__";
    "x__separator__y__separator__z";
    "x7";
    "9";
    "";
  ]

let () =
  List.iter sorts ~f:(fun (sort_name, sort) ->
      List.iter names ~f:(fun name ->
          List.iter [ 0; 1; 7; 42; 1000 ] ~f:(fun id ->
              let round = N.decode ~sort (N.encode ~id ~sort name) in
              check
                (sprintf "%s : %s at id %d survives a round trip (got %S)"
                   (if String.is_empty name then "<empty>" else name)
                   sort_name id round)
                (String.equal round name))));

  (* a name that was never encoded must come back whole: this is what the three
     readers each got wrong, and what a model with two entries for one name
     looked like *)
  List.iter
    [
      ("x", T_int.SInt);
      ("x__separator__y", T_int.SInt);
      ("x__separator__y", T_bool.SBool);
      ("__separator__", T_int.SInt);
      ("plain", T_real.SReal);
      ("i", T_int.SInt);
      ("x__separator__i", T_int.SInt);
      ("x__separator__abc7i", T_int.SInt);
    ]
    ~f:(fun (name, sort) ->
      check
        (sprintf "unencoded %S is kept whole (got %S)" name
           (N.decode ~sort name))
        (String.equal (N.decode ~sort name) name));

  (* decoding is answered against the declaration's own sort, so the suffix of
     another sort is not a suffix to remove *)
  check "a suffix for another sort is not removed"
    (String.equal
       (N.decode ~sort:T_bool.SBool (N.encode ~id:3 ~sort:T_int.SInt "x"))
       "x__separator__3i");

  (* the one ambiguity the format admits, recorded so that a later change to the
     encoder can be measured against it rather than discovered by a wrong model *)
  let ambiguous = "x__separator__7i" in
  check "a declared name that already looks encoded is a known ambiguity"
    (String.equal (N.decode ~sort:T_int.SInt ambiguous) "x");

  (* A sort's short name is not injective -- a datatype's is its first
     character -- so it cannot name anything that must tell sorts apart.  The
     per-parameter dummy constant of a sequence parameter did: two examples'
     [$1] at [Seq Apple] and [Seq Axe] were both [dummy_sqA_$1], and the
     conversion back from the higher-order representation, which finds a
     dummy's sort by its name, gave the second the first one's sort.  The
     constant must be injective in the sort for a fixed parameter, survive
     that conversion with its own sort, and keep its old name where the short
     name was already injective. *)
  let dt s = T_dt.SDT (Datatype.mk_uninterpreted_datatype ~numeral:0 s) in
  let seq s = T_seq.SSeq s in
  let seq_sorts =
    [
      ("seq of Apple", seq (dt "Apple"));
      ("seq of Axe", seq (dt "Axe"));
      ("seq of S_4", seq (dt "S_4"));
      ("seq of S_24", seq (dt "S_24"));
      ("seq of 9k", seq (dt "9k"));
      ("seq of 9", seq (dt "9"));
      ("seq of datatype i", seq (dt "i"));
      ("seq of int", seq T_int.SInt);
      ("seq of seq of int", seq (seq T_int.SInt));
      ("seq of tuple (int, (int, int))",
        seq (T_tuple.STuple [ T_int.SInt; T_tuple.STuple [ T_int.SInt; T_int.SInt ] ]));
      ("seq of tuple ((int, int), int)",
        seq (T_tuple.STuple [ T_tuple.STuple [ T_int.SInt; T_int.SInt ]; T_int.SInt ]));
      ("seq of bv8", seq (T_bv.SBV (Some 8)));
      ("seq of bv16", seq (T_bv.SBV (Some 16)));
      ("seq of S", seq (T_dt.SUS ("S", [])));
      ("seq of S int", seq (T_dt.SUS ("S", [ T_int.SInt ])));
      ("seq of S bool", seq (T_dt.SUS ("S", [ T_bool.SBool ])));
    ]
  in
  let parameterized = seq (T_dt.SUS ("S", [ T_int.SInt ])) in
  let parameterized_tag =
    Ident.name_of_tvar
      (Option.value_exn
         (T_dt.dummy_name_for (Ident.Tvar "$1") parameterized))
  in
  let spoofed_name =
    String.chop_suffix_exn
      (String.chop_prefix_exn parameterized_tag ~prefix:"dummy_squs_")
      ~suffix:"_$1"
  in
  let seq_sorts =
    seq_sorts
    @ [ ("seq of user sort resembling an encoded tag",
         seq (T_dt.SUS (spoofed_name, []))) ]
  in
  let param = Ident.Tvar "$1" in
  let named =
    List.map seq_sorts ~f:(fun (label, sort) ->
        (label, sort, Option.value_exn (T_dt.dummy_name_for param sort)))
  in
  List.iteri named ~f:(fun i (l1, _, n1) ->
      List.iteri named ~f:(fun j (l2, _, n2) ->
          if i < j then
            check
              (sprintf "the dummies of %s and %s differ (both %s)" l1 l2
                 (Ident.name_of_tvar n1))
              (not (Ident.tvar_equal n1 n2))));
  check "a sequence of int keeps its dummy's name"
    (String.equal "dummy_sqi_$1"
       (Ident.name_of_tvar
          (Option.value_exn (T_dt.dummy_name_for param (seq T_int.SInt)))));
  List.iter named ~f:(fun (_, sort, _) ->
      ignore (T_dt.mk_dummy_for param sort : Term.t));
  List.iter named ~f:(fun (label, sort, _) ->
      let d = T_dt.mk_dummy_for param sort in
      let c = Ident.Tvar "c" in
      let phi = Formula.eq d (Term.mk_var c sort) in
      let uni = Map.Poly.singleton c (Ast.Logic.ExtTerm.of_old_sort sort) in
      let back =
        Ast.Logic.ExtTerm.to_old_fml Map.Poly.empty uni
          (Ast.Logic.ExtTerm.of_old_formula phi)
      in
      check
        (sprintf "the dummy of %s keeps its sort through the conversion" label)
        (Set.for_all (Formula.term_sort_env_of back) ~f:(fun (_, s) ->
             Stdlib.(s = sort))));

  let svar n = Sort.SVar (Ident.Svar n) in
  let defaults =
    [ ("parameterised S int", T_dt.SUS ("S", [ T_int.SInt ]));
      ("parameterised S real", T_dt.SUS ("S", [ T_real.SReal ]));
      ("sort variable S", svar "S");
      ("unparameterised S", T_dt.SUS ("S", []));
      ("default X_$1", svar "X_$1");
      ("arrow int", Sort.mk_fun [ T_int.SInt; T_int.SInt ]);
      ("arrow user int", Sort.mk_fun [ T_dt.SUS ("int", []); T_int.SInt ]) ]
  in
  let parameterised =
    [ ("parameter X", Ident.Tvar "$1", svar "X");
      ("parameter sqi", Ident.Tvar "$1", svar "sqi");
      ("sequence int", Ident.Tvar "$1", seq T_int.SInt);
      ("split name left", Ident.Tvar "B_C", svar "A");
      ("split name right", Ident.Tvar "C", svar "A_B") ]
  in
  let terms =
    List.map defaults ~f:(fun (label, sort) -> (label, sort, Term.mk_dummy sort))
    @ List.map parameterised ~f:(fun (label, param, sort) ->
          (label, sort, T_dt.mk_dummy_for param sort))
  in
  List.iteri terms ~f:(fun i (label, _, term) ->
      List.iteri terms ~f:(fun j (other, _, term') ->
          if i < j then
            check ("default/parameter names differ: " ^ label ^ "/" ^ other)
              (not (Ident.tvar_equal (fst (fst (Term.let_var term)))
                      (fst (fst (Term.let_var term')))))));
  List.iter defaults ~f:(fun (label, sort) ->
      let old = Term.mk_dummy sort in
      let higher = Ast.Logic.ExtTerm.mk_dummy (Ast.Logic.ExtTerm.of_old_sort sort) in
      let back = Ast.Logic.ExtTerm.to_old_trm Map.Poly.empty Map.Poly.empty higher in
      check ("old and higher default agree: " ^ label)
        (Ident.tvar_equal (fst (fst (Term.let_var old)))
           (fst (fst (Term.let_var back)))
         && Stdlib.(Term.sort_of back = sort)));
  List.iter terms ~f:(fun (label, sort, term) ->
      let c = Ident.Tvar "dummy_roundtrip_control" in
      let phi = Formula.eq term (Term.mk_var c sort) in
      let uni = Map.Poly.singleton c (Ast.Logic.ExtTerm.of_old_sort sort) in
      let back = Ast.Logic.ExtTerm.to_old_fml Map.Poly.empty uni
          (Ast.Logic.ExtTerm.of_old_formula phi) in
      check ("default/parameter sort survives: " ^ label)
        (Set.for_all (Formula.term_sort_env_of back) ~f:(fun (_, actual) ->
             Stdlib.(actual = sort))));
  (* More sorts whose one dummy ([Term.mk_dummy]) is found by name: nested and
     multi-parameter uninterpreted sorts, arrows whose display strings agree,
     curried arrows nested either way, an unparameterised sort named like
     another's encoded key, and an arrow over the unrefined integer of the
     OCaml frontends, whose structural key the name is built from. *)
  let us name params = T_dt.SUS (name, params) in
  let arrow a b = Sort.mk_arrow a b in
  let s_int = us "S" [ T_int.SInt ] in
  let int_arrow = arrow T_int.SInt T_int.SInt in
  let name_of t = fst (fst (Term.let_var t)) in
  let spoof =
    String.chop_prefix_exn
      (Ident.name_of_tvar (name_of (Term.mk_dummy s_int)))
      ~prefix:"dummy_default_"
  in
  let more =
    [
      ("S int", s_int);
      ("S bool", us "S" [ T_bool.SBool ]);
      ("S (S int)", us "S" [ s_int ]);
      ("S int bool", us "S" [ T_int.SInt; T_bool.SBool ]);
      ("T", us "T" []);
      ("an unparameterised sort named like S int's key", us spoof []);
      ("int -> int", int_arrow);
      ("int -> bool", arrow T_int.SInt T_bool.SBool);
      ("uninterpreted int -> int", arrow (us "int" []) T_int.SInt);
      ("S int -> int", arrow s_int T_int.SInt);
      ("S bool -> int", arrow (us "S" [ T_bool.SBool ]) T_int.SInt);
      ("(int -> int) -> int", arrow int_arrow T_int.SInt);
      ("int -> (int -> int)", arrow T_int.SInt int_arrow);
      ("unrefined int -> int", arrow T_int.SUnrefInt T_int.SInt);
    ]
  in
  let named =
    List.filter_map more ~f:(fun (label, sort) ->
        match Term.mk_dummy sort with
        | d -> Some (label, sort, name_of d)
        | exception exn ->
            check (sprintf "the dummy of %s is built (%s)" label (Exn.to_string exn))
              false;
            None)
  in
  List.iteri named ~f:(fun i (l1, _, n1) ->
      List.iteri named ~f:(fun j (l2, _, n2) ->
          if i < j then
            check
              (sprintf "the dummies of %s and %s differ (both %s)" l1 l2
                 (Ident.name_of_tvar n1))
              (not (Ident.tvar_equal n1 n2))));
  (* the unrefined integer has no higher-order sort, so it takes part in the
     distinctness checks only *)
  let convertible =
    List.filter named ~f:(fun (_, sort, _) ->
        match sort with
        | Sort.SArrow (T_int.SUnrefInt, _) -> false
        | _ -> true)
  in
  List.iter convertible ~f:(fun (label, sort, name) ->
      (match
         Ast.Logic.ExtTerm.mk_dummy (Ast.Logic.ExtTerm.of_old_sort sort)
       with
      | Ast.Logic.Var (x, _) ->
          check (sprintf "the higher-order dummy of %s is the same constant" label)
            (Ident.tvar_equal x name)
      | _ -> check (sprintf "the higher-order dummy of %s is a constant" label) false);
      let c = Ident.Tvar "c" in
      let phi = Formula.eq (Term.mk_dummy sort) (Term.mk_var c sort) in
      let uni = Map.Poly.singleton c (Ast.Logic.ExtTerm.of_old_sort sort) in
      match
        Ast.Logic.ExtTerm.to_old_fml Map.Poly.empty uni
          (Ast.Logic.ExtTerm.of_old_formula phi)
      with
      | back ->
          check
            (sprintf "the dummy of %s keeps its sort through the conversion" label)
            (Set.for_all (Formula.term_sort_env_of back) ~f:(fun (_, s) ->
                 Stdlib.(s = sort)))
      | exception exn ->
          check
            (sprintf "the dummy of %s converts back (%s)" label (Exn.to_string exn))
            false);

  printf "%d ok, %d violations\n" !ok !violations;
  if !violations > 0 then exit 1
