(* Does a predicate's truth table keep its one parameter list, and does it
   decide exactly the qualifiers that list can decide?

   A truth table caches "what is this qualifier's value at this atom".  The
   two are related by substituting the atom's arguments for the table's
   parameter list, so a table holds ONE list and every qualifier column in it
   is read against that list.  Two things follow and both are pinned here:

     (1) the list is set once.  [set_params] on a fresh table sets it, the
         same list again (same names, same sorts) is accepted silently, and a
         different one is refused with an exception naming both lists.  If a
         second list were accepted, the qualifiers built over the first would
         keep their variables free under the second -- a silent loss, since an
         undecided cell is a legal value that nothing downstream reports.
     (2) a qualifier over the list's variables is decided at a ground atom,
         whichever of the qualifier and the atom enters the table first; a
         qualifier mentioning a variable the list does not name is recorded
         undecided, never as a decided value, since nothing fixes that
         variable.  A parametric atom whose guard settles the qualifier is
         decided too, and one whose guard does not is undecided.

   It also pins the other writer of the list, [update_map_with_qualifiers]:
   giving it the list already set, or setting the list it installed again, is
   accepted, and giving it a DIFFERENT list -- another name, length, sort or
   order -- is refused exactly as [set_params] refuses, with the list, and the
   columns, left as they were.  That writer used to assign the list directly,
   which re-pointed every existing column at the new names without a word;
   the cases below fail if it goes back to doing so.

   No benchmark can state any of this: an input records a problem, not the
   table a run builds from it, and the refusal fires only when two templates
   disagree on their column names, which no correct run does.
     dune build test/truth_table_params.exe && ./_build/default/test/truth_table_params.exe *)
open Core
open Ast
open Ast.LogicOld
module TT = PCSatCommon.TruthTable

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    print_endline ("VIOLATION " ^ name))

let print _ = ()
let id = None
let fenv = FunEnv.mk_empty ()
let qdeps = Map.Poly.empty
let int = T_int.SInt
let x1 = Ident.Tvar "x1"
let x2 = Ident.Tvar "x2"
let y = Ident.Tvar "y"
let p = Ident.Tvar "p"
let params = [ (x1, int); (x2, int) ]
let v x = Term.mk_var x int
let n k = T_int.from_int k
let pvar = Ident.Pvar "P"
let sorts = [ int; int ]
let gt a b = Formula.mk_atom (T_int.mk_gt a b)

(* x1 > 0, x1 > x2: over the list; y > 0, x1 > y: mention a variable the list
   does not name *)
let q_x1 = gt (v x1) (n 0)
let q_x1x2 = gt (v x1) (v x2)
let q_y = gt (v y) (n 0)
let q_x1y = gt (v x1) (v y)

(* P(3, 5): x1 > 0 true, x1 > x2 false *)
let ground = ExAtom.mk_papp pvar sorts [ n 3; n 5 ]

(* p > 5 => P(p, 0): x1 > 0 true for every such p, x1 > x2 as well *)
let guarded_settled =
  ExAtom.mk_ppapp
    (Map.Poly.singleton p int, gt (v p) (n 5))
    pvar sorts
    [ v p; n 0 ]

(* p > -5 => P(p, 0): x1 > 0 holds for some such p and not others *)
let guarded_open =
  ExAtom.mk_ppapp
    (Map.Poly.singleton p int, gt (v p) (n (-5)))
    pvar sorts
    [ v p; n 0 ]

let raises f =
  match f () with
  | () -> None
  | exception Failure msg -> Some msg
  | exception _ -> Some ""

let has_sub s sub = String.is_substring s ~substring:sub

let cell table qual atom =
  let qi = TT.index_of_qual ~print ~id table fenv qdeps qual in
  let ai = TT.index_of_atom ~print ~id table fenv qdeps atom in
  let r = table.TT.cells.{qi, ai} in
  if r = TT.res_valid then Some true
  else if r = TT.res_invalid then Some false
  else None

let show = function Some true -> "T" | Some false -> "F" | None -> "_"

let expect name table qual atom want =
  let got = cell table qual atom in
  check
    (sprintf "%s: %s at %s is %s, expected %s" name (Formula.str_of qual)
       (ExAtom.str_of atom) (show got) (show want))
    (Stdlib.( = ) got want)

(* (1) the list is set once *)
let () =
  let t = TT.create_table () in
  check "a fresh table has no list" (List.is_empty t.TT.params);
  check "the first setting is accepted"
    (Option.is_none (raises (fun () -> TT.set_params t params)));
  check "the first setting is installed"
    (Stdlib.( = ) (List.map ~f:fst t.TT.params) [ x1; x2 ]);
  check "the identical list again is accepted"
    (Option.is_none (raises (fun () -> TT.set_params t params)));
  check "a structurally equal list built afresh is accepted"
    (Option.is_none
       (raises (fun () ->
            TT.set_params t [ (Ident.Tvar "x1", int); (Ident.Tvar "x2", int) ])));
  let other = [ (x1, int); (y, int) ] in
  (match raises (fun () -> TT.set_params t other) with
  | None -> check "a different list is refused" false
  | Some msg ->
      check "a different list is refused" true;
      check "the refusal names the table's list"
        (has_sub msg "x1" && has_sub msg "x2");
      check "the refusal names the list asked for" (has_sub msg "y"));
  check "a refused setting leaves the list unchanged"
    (Stdlib.( = ) (List.map ~f:fst t.TT.params) [ x1; x2 ]);
  check "a list of another length is refused"
    (Option.is_some (raises (fun () -> TT.set_params t [ (x1, int) ])));
  check "the same names at another sort are refused"
    (Option.is_some
       (raises (fun () ->
            TT.set_params t [ (x1, T_real.SReal); (x2, int) ])));
  check "the same names in another order are refused"
    (Option.is_some (raises (fun () -> TT.set_params t [ (x2, int); (x1, int) ])))

(* (2) what is decided: qualifiers first, then atoms *)
let () =
  let t = TT.create_table () in
  TT.set_params t params;
  List.iter [ q_x1; q_x1x2; q_y; q_x1y ] ~f:(fun q ->
      ignore (TT.index_of_qual ~print ~id t fenv qdeps q : int));
  List.iter [ ground; guarded_settled; guarded_open ] ~f:(fun a ->
      ignore (TT.index_of_atom ~print ~id t fenv qdeps a : int));
  expect "quals first" t q_x1 ground (Some true);
  expect "quals first" t q_x1x2 ground (Some false);
  expect "quals first" t q_y ground None;
  expect "quals first" t q_x1y ground None;
  expect "quals first" t q_x1 guarded_settled (Some true);
  expect "quals first" t q_x1x2 guarded_settled (Some true);
  expect "quals first" t q_x1 guarded_open None;
  expect "quals first" t q_y guarded_settled None;
  check "no row was added twice" (TT.length_of_atoms t = 3);
  check "no column was added twice" (TT.length_of_quals t = 4)

(* the same, atoms first: the column is then filled by the qualifier path *)
let () =
  let t = TT.create_table () in
  TT.set_params t params;
  List.iter [ ground; guarded_settled ] ~f:(fun a ->
      ignore (TT.index_of_atom ~print ~id t fenv qdeps a : int));
  expect "atoms first" t q_x1 ground (Some true);
  expect "atoms first" t q_x1x2 ground (Some false);
  expect "atoms first" t q_y ground None;
  expect "atoms first" t q_x1y ground None;
  expect "atoms first" t q_x1x2 guarded_settled (Some true)

(* a qualifier decided under one list is decided under the list it was built
   for, and a table whose list names y instead decides the y-qualifier: the
   verdict is a function of the list, which is why the list may not change *)
let () =
  let t = TT.create_table () in
  TT.set_params t [ (x1, int); (y, int) ];
  expect "list x1 y" t q_y ground (Some true);
  expect "list x1 y" t q_x1y ground (Some false);
  expect "list x1 y" t q_x1x2 ground None

(* the other writer of the list, where both of its behaviours agree *)
let () =
  let tbl = TT.create () in
  TT.update_map_with_qualifiers ~print ~id tbl fenv qdeps pvar
    (params, Set.Poly.of_list [ q_x1 ]);
  let t = TT.get_table tbl pvar in
  check "update_map_with_qualifiers installs its list"
    (Stdlib.( = ) (List.map ~f:fst t.TT.params) [ x1; x2 ]);
  check "set_params accepts the list update_map_with_qualifiers installed"
    (Option.is_none (raises (fun () -> TT.set_params t params)));
  check "update_map_with_qualifiers accepts the list already set"
    (Option.is_none
       (raises (fun () ->
            TT.update_map_with_qualifiers ~print ~id tbl fenv qdeps pvar
              (params, Set.Poly.of_list [ q_x1x2 ]))));
  expect "via update_map_with_qualifiers" t q_x1 ground (Some true);
  expect "via update_map_with_qualifiers" t q_x1x2 ground (Some false)

(* the other writer of the list refuses a different list as set_params does:
   the refusal comes from set_params itself (its message is tagged with its
   name), it names both lists, and neither the list nor the columns change --
   the qualifiers of a refused call must not be added either, since they were
   built over the list that was refused *)
let () =
  let tbl = TT.create () in
  TT.update_map_with_qualifiers ~print ~id tbl fenv qdeps pvar
    (params, Set.Poly.of_list [ q_x1 ]);
  let t = TT.get_table tbl pvar in
  let nquals = TT.length_of_quals t in
  let refused name other =
    let before = List.map ~f:fst t.TT.params in
    (match
       raises (fun () ->
           TT.update_map_with_qualifiers ~print ~id tbl fenv qdeps pvar
             (other, Set.Poly.of_list [ q_x1x2 ]))
     with
    | None -> check (name ^ ": update_map_with_qualifiers refuses it") false
    | Some msg ->
        check (name ^ ": update_map_with_qualifiers refuses it") true;
        check (name ^ ": the refusal is set_params's")
          (has_sub msg "[TruthTable.set_params]");
        check (name ^ ": the refusal names the table's list")
          (has_sub msg "x1" && has_sub msg "x2"));
    check (name ^ ": the list is left unchanged")
      (Stdlib.( = ) (List.map ~f:fst t.TT.params) before
      && Stdlib.( = ) before [ x1; x2 ]);
    check (name ^ ": no column is added by the refused call")
      (TT.length_of_quals t = nquals)
  in
  refused "another name" [ (x1, int); (y, int) ];
  refused "another length" [ (x1, int) ];
  refused "another sort" [ (x1, T_real.SReal); (x2, int) ];
  refused "another order" [ (x2, int); (x1, int) ];
  (* and the columns it holds still read the list it installed *)
  expect "after the refusals" t q_x1 ground (Some true)

(* the same refusal when the list was installed by set_params first *)
let () =
  let tbl = TT.create () in
  let t = TT.get_table tbl pvar in
  TT.set_params t params;
  check "update_map_with_qualifiers refuses a list set_params did not install"
    (Option.is_some
       (raises (fun () ->
            TT.update_map_with_qualifiers ~print ~id tbl fenv qdeps pvar
              ([ (x1, int); (y, int) ], Set.Poly.of_list [ q_y ]))));
  check "and leaves set_params's list in place"
    (Stdlib.( = ) (List.map ~f:fst t.TT.params) [ x1; x2 ]);
  check "and adds none of its columns" (TT.length_of_quals t = 0)

let () =
  printf "truth table params: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
