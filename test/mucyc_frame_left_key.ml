open Core
open Ast.LogicOld

let passed = ref 0
let failed = ref 0

let check label b =
  if b then incr passed
  else (
    incr failed;
    eprintf "FAIL %s\n%!" label)

let tv name = Ast.Ident.Tvar name
let int_s = T_int.SInt
let var name = Term.mk_var (tv name) int_s
let int n = T_int.mk_int (Z.of_int n)
let eq x y = Formula.eq x y

let quantified_name = function
  | Formula.Bind (_, [ (x, _) ], _, _) -> Ast.Ident.name_of_tvar x
  | _ -> failwith "expected one quantified variable"

let collision binder free =
  Formula.mk_exists
    [ (tv binder, int_s) ]
    (Formula.and_of [ eq (var binder) (int 0); eq (var free) (int 1) ])

let () =
  let canonicalize = MuCyc.FrameSearch.canonicalize_kept_left in
  let no_right = Formula.mk_true () in
  let captured_before = collision "x" "#pfv1" in
  let captured_after = canonicalize ~right:no_right captured_before in
  check "a free #pfv1 is preserved"
    (Set.mem (Formula.tvs_of captured_after) (tv "#pfv1"));
  check "a binder skips the free #pfv1"
    (String.equal (quantified_name captured_after) "#pfv2");
  let alpha1 = canonicalize ~right:no_right (collision "x" "free") in
  let alpha2 = canonicalize ~right:no_right (collision "y" "free") in
  check "alpha variants have the same kept-left key"
    (String.equal (Formula.str_of alpha1) (Formula.str_of alpha2));
  let right = eq (var "#pfv1") (int 2) in
  let right_safe = canonicalize ~right (collision "x" "free") in
  check "a name free on the right is skipped"
    (String.equal (quantified_name right_safe) "#pfv2");
  let preferred = canonicalize ~right:no_right (collision "x" "free") in
  check "the no-collision spelling remains #pfv1"
    (String.equal (quantified_name preferred) "#pfv1");
  printf "MuCyc kept-left alpha key: %d passed, %d failed\n%!" !passed !failed;
  if !failed <> 0 then exit 1
