(* Does every unsat-core variant of the array template that learns atoms keep
   the qualifiers over a datatype-sorted parameter, and the variant that learns
   a whole disjunction of qualifiers keep only Bool ones?

   The array template answers a failed candidate search by asking five variant
   templates ("unsat-core arms") the same question, and the unsat core of the
   last one decides which predicate's shape grows.  A variant builds its
   disjuncts from affine atoms over numeric parameters and terms, and takes
   from the qualifiers only those an affine atom cannot say.  A parameter of an
   algebraic datatype sort has no affine atom at all, so if its qualifiers are
   not taken, the variant cannot tell [Nil] from a cons cell: every hole reads
   [true] at every example, and the variant's core blames whichever predicate
   holds the datatype at every round.  That was observed on a program using one
   list type at two element types, where about 160 rounds widened the same
   predicate and no answer came in 400 s.  The variant whose disjunction of
   qualifiers is learned whole as one new qualifier ([only_bools]) must not
   take them: over a list it found a new disjunction of old qualifiers at every
   round, each nesting the last, and the shape never grew (a sorted-list
   insertion stopped answering).

   Taking the datatype qualifiers is optional (the template's configuration
   field [datatype_qualifiers_in_core_variants], off by default, because the
   extra qualifiers slow CEGIS on some datatype inputs); (a), (b) and (d) are
   stated with it on, (e) with it at its default.

   Properties, on a predicate [P(l : ilst, b : bool, n : int)] with qualifiers
   over [l] alone, over [b] alone, over [n] alone, over [l] and [n] together,
   and the closed qualifier [false]:
     (a) every variant shape ([PCSat]'s five: (shape, eq_atom, only_bools))
         carries each qualifier over [b] alone, and each over [l] alone
         exactly when it is not [only_bools];
     (b) no variant carries a qualifier that mentions [n]: those are the affine
         atoms' to say;
     (c) the plain template carries every qualifier;
     (d) [ucore_arm_keeps_qualifier ~datatypes:true ~only_bools] is [true] exactly on the
         qualifiers whose variables are all Bool-sorted, or -- without
         [only_bools] -- Bool- or datatype-sorted; with [~datatypes:false],
         exactly on the Bool-only ones, whatever [only_bools] is;
     (e) with the field at its default, every variant carries the qualifier
         over [b] alone and none over [l] or [n].
   No benchmark states this: a run shows the consequence (a lost answer), not
   the template's vocabulary.
     dune build test/ucore_arm_datatype_quals.exe \
       && ./_build/default/test/ucore_arm_datatype_quals.exe *)
open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    print_endline ("VIOLATION " ^ name))

let config_of json =
  match
    Template.PredicateArrays.Config.of_yojson @@ Yojson.Safe.from_string json
  with
  | Ok c -> c
  | Error e -> failwith ("config: " ^ e)

(* the field on, and the default (off) *)
let config = config_of {|{"datatype_qualifiers_in_core_variants": true}|}
let config_off = config_of "{}"

(* [type ilst = Nil | Cons of int * ilst], monomorphic *)
let dt =
  let dt = Datatype.make "ilst" [ Datatype.mk_dt "ilst" [] ] Datatype.FDt in
  let dt = Datatype.add_cons dt (Datatype.mk_cons "Nil") in
  Datatype.add_cons dt
    (Datatype.mk_cons "Cons"
       ~sels:
         [
           Datatype.mk_sel "Cons#0" T_int.SInt;
           Datatype.mk_insel "Cons#1" "ilst" [];
         ])

let ilst = T_dt.SDT dt
let l = Ident.Tvar "x1"
let b = Ident.Tvar "x2"
let n = Ident.Tvar "x3"
let params = [ (l, ilst); (b, T_bool.SBool); (n, T_int.SInt) ]
let lv = Term.mk_var l ilst
let nv = Term.mk_var n T_int.SInt
let is_cons = Formula.mk_atom (T_dt.mk_is_cons dt "Cons" lv)
let is_nil = Formula.eq lv (T_dt.mk_cons dt "Nil" [])

let tail_nil =
  Formula.eq (T_dt.mk_sel dt "Cons#1" lv) (T_dt.mk_cons dt "Nil" [])

let b_q = Formula.of_bool_var b
let n_q = Formula.eq nv (T_int.zero ())

let ln_q =
  Formula.and_of [ is_cons; Formula.geq (T_dt.mk_sel dt "Cons#0" lv) nv ]

let datatype_quals = [ is_cons; is_nil; tail_nil ]
let numeric_quals = [ n_q; ln_q ]
let all_quals = datatype_quals @ [ b_q ] @ numeric_quals

module Arg = struct
  let name = Ident.Tvar "P"
  let sorts = List.map ~f:snd params
  let fenv = FunEnv.mk_empty ()
  let sol_space = Map.Poly.empty
  let id = None
  let problem_int_consts = lazy []
  let problem_formulas = lazy []
  let declared_atoms = lazy []
  let problem_clauses = lazy []
  let problem_has_wf = lazy false
  let sequence_cells = true
  let sequence_sentinel_cell = true
  let hidden_positions () = []
end

module FT =
  Template.PredicateArrays.Make
    (struct
      let config = config
    end)
    (Arg)

module FT_off =
  Template.PredicateArrays.Make
    (struct
      let config = config_off
    end)
    (Arg)

let hspace : HypSpace.hspace =
  {
    depth = 0;
    params;
    consts = Set.Poly.empty;
    terms = Set.Poly.singleton nv;
    quals = Set.Poly.of_list (Formula.mk_false () :: all_quals);
    qdeps = Map.Poly.empty;
  }

(* every qualifier the template's holes carry *)
let hole_quals (_, _, _, holes) =
  List.concat_map holes ~f:(fun (_, qs) ->
      List.map qs ~f:(fun (_, (_, q)) -> q))

let carries t q = List.exists (hole_quals t) ~f:(Stdlib.( = ) q)

(* the five variant shapes the synthesizer asks, as (shape, eq_atom, only_bools) *)
let variants =
  [
    ("ucore1", ([ 1 ], false, false, true));
    ("ucore2", ([ 1; 1; 1; 1; 1; 1; 1; 1 ], false, true, true));
    ("ucore3", ([ 1; 1 ], false, false, true));
    ("ucore4", ([ 2; 2 ], false, false, true));
    ("ucore5", ([ 1; 1; 1; 1; 1; 1; 1; 1 ], false, false, false));
  ]

let () =
  List.iter variants ~f:(fun (name, ((_, _, only_bools, _) as ucore)) ->
      let t = FT.gen_template ~ucore:(Some ucore) hspace in
      check
        (sprintf "(a) %s carries %s" name (Formula.str_of b_q))
        (carries t b_q);
      List.iter datatype_quals ~f:(fun q ->
          check
            (sprintf "(a) %s %s %s" name
               (if only_bools then "leaves" else "carries")
               (Formula.str_of q))
            (Bool.equal (carries t q) (not only_bools)));
      List.iter numeric_quals ~f:(fun q ->
          check
            (sprintf "(b) %s leaves %s to the affine atoms" name
               (Formula.str_of q))
            (not (carries t q))))

(* (e) off by default: every variant carries the Bool qualifier and no
   datatype qualifier, as before the field existed *)
let () =
  assert (not config_off.datatype_qualifiers_in_core_variants);
  List.iter variants ~f:(fun (name, ucore) ->
      let t = FT_off.gen_template ~ucore:(Some ucore) hspace in
      check
        (sprintf "(e) %s off carries %s" name (Formula.str_of b_q))
        (carries t b_q);
      List.iter (datatype_quals @ numeric_quals) ~f:(fun q ->
          check
            (sprintf "(e) %s off leaves %s" name (Formula.str_of q))
            (not (carries t q))))

let () =
  let t = FT.gen_template ~ucore:None hspace in
  List.iter all_quals ~f:(fun q ->
      check
        (sprintf "(c) the plain template carries %s" (Formula.str_of q))
        (carries t q))

let () =
  let keeps =
    Template.PredicateArrays.ucore_arm_keeps_qualifier ~datatypes:true
  in
  let keeps_off =
    Template.PredicateArrays.ucore_arm_keeps_qualifier ~datatypes:false
  in
  List.iter all_quals ~f:(fun q ->
      check
        (sprintf "(d) without datatypes keeps %s iff Bool-only"
           (Formula.str_of q))
        (Bool.equal
           (keeps_off ~only_bools:false q)
           (keeps_off ~only_bools:true q)
        && Bool.equal (keeps_off ~only_bools:false q) (Stdlib.( = ) q b_q)));
  List.iter [ false; true ] ~f:(fun only_bools ->
      List.iter
        [ b_q; Formula.mk_false () ]
        ~f:(fun q ->
          check
            (sprintf "(d) only_bools=%b keeps %s" only_bools (Formula.str_of q))
            (keeps ~only_bools q));
      List.iter datatype_quals ~f:(fun q ->
          check
            (sprintf "(d) only_bools=%b %s %s" only_bools
               (if only_bools then "leaves" else "keeps")
               (Formula.str_of q))
            (Bool.equal (keeps ~only_bools q) (not only_bools)));
      List.iter numeric_quals ~f:(fun q ->
          check
            (sprintf "(d) only_bools=%b leaves %s" only_bools (Formula.str_of q))
            (not (keeps ~only_bools q))))

let () =
  printf "ucore arm datatype qualifiers: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
