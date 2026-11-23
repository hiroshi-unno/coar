(* A positive example's head at the index its own refutation named, against the
   example.

   A candidate [phi] over one cell column is read back as
   [I(a, i, mv) := forall j. phi(i, mv, j, a[j])], so a positive example
   [I(ta, iv, mv)] means
     EX:  forall j. phi(iv, mv, j, ta[j])
   and the synthesis constraint that stands for it is the conjunction
     C_S: /\ over j in S of phi(iv, mv, j, ta[j])
   for the set S of cells the head expansion offers.  The validator's
   [record_head_witnesses] files, beside the example, the index at which the
   refuted candidate was false in the head ([GoalReads.record_head_witnesses]),
   and the head expansion ([cells.head_at_witnesses]) adds those indices to S
   through [CellArray.add_at_int_levels].

   Pinned here, with Z3 deciding each formula (free variables universal):
   - the table: empty before anything is recorded; an atom's indices are
     deduplicated and sorted, a second record adds only what is new, the key
     of the atom's normal form is the atom's key, another atom gets nothing,
     an empty list records nothing, and the goal-read records are untouched;
   - the offer: over a constant array the default integer level is [0 .. 5],
     and with the recorded indices passed as extra candidates they join it;
   - EX implies C_S for every candidate and both cell sets, so an added head
     cell never excludes a solution;
   - the livelock the switch removes: a candidate true at [j >= -1] and false
     below meets C_S at the default cells and at [-1] (the neighbour offer of a
     stored 0), so the validator can refute it at [-2] round after round; with
     [-2] recorded and offered, C_S rejects it;
   - the intended invariant at the fact point ([i = 1]),
     [j < 0 \/ j >= 3i - 3 \/ a[j] >= mv \/ a[j] = 0], meets C_S with the
     witness cell as without it.
     dune build test/head_witnesses.exe && ./_build/default/test/head_witnesses.exe *)
open Core
open Ast
open Ast.LogicOld
module A = PCSatCommon.CellArray
module Q = PCSatCommon.CellQual
module G = PCSatCommon.GoalReads

let ok = ref 0
let bad = ref 0
let state = G.create ()

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    print_endline ("VIOLATION " ^ name))

let int = T_int.SInt
let arr = T_array.mk_array_sort int int
let i n = T_int.mk_int (Z.of_int n)
let valid phi = Z3Smt.Z3interface.is_valid ~id:None Map.Poly.empty phi
let const v = T_array.mk_const_array int int (i v)
let cells t = A.eval_array_expr ~params:Map.Poly.empty (Logic.ExtTerm.of_old_term t)
let to_old t = Logic.ExtTerm.to_old_trm Map.Poly.empty Map.Poly.empty t
let pI = Ident.Pvar "I"
let sortsI = [ arr; int; int ]

(* the fact point the chc-lia-lin-arr-0033 runs refuted again and again: a constant array,
   the counter at 1 and the minimum at 3 *)
let ta = const 8
let example_atom = ExAtom.PApp ((pI, sortsI), [ ta; i 1; i 3 ])
let other_atom = ExAtom.PApp ((pI, sortsI), [ ta; i 1; i 4 ])
let z = Z.of_int
let zs l = List.map l ~f:Z.to_int

(* --- the table -------------------------------------------------------------- *)
let () =
  G.clear state;
  G.clear_head_witnesses state;
  check "nothing found before anything is recorded"
    (List.is_empty (G.head_witnesses_of_atom state example_atom));
  check "an empty list records nothing"
    (G.record_head_witnesses state [ example_atom ] [] = 0);
  check "and files nothing"
    (List.is_empty (G.head_witnesses_of_atom state example_atom));
  check "one atom keyed"
    (G.record_head_witnesses state [ example_atom ] [ z (-1); z (-3); z (-1) ] = 1);
  check "deduplicated and sorted"
    (Stdlib.( = ) (zs (G.head_witnesses_of_atom state example_atom)) [ -3; -1 ]);
  ignore (G.record_head_witnesses state [ example_atom ] [ z (-1); z 7 ]);
  check "a second record adds only what is new"
    (Stdlib.( = ) (zs (G.head_witnesses_of_atom state example_atom)) [ -3; -1; 7 ]);
  check "the normal form's key is the atom's key"
    (Stdlib.( = )
       (zs (G.head_witnesses_of_atom state (ExAtom.normalize example_atom)))
       [ -3; -1; 7 ]);
  check "another atom gets nothing"
    (List.is_empty (G.head_witnesses_of_atom state other_atom));
  check "the goal-read records are untouched" (G.size state = 0);
  check "and the example atom has no goal-read record"
    (List.is_empty (G.records_of_atom state example_atom));
  let other_state = G.create () in
  check "a fresh state cannot see another state's head witnesses"
    (List.is_empty (G.head_witnesses_of_atom other_state example_atom));
  check "recording head witnesses into a fresh state succeeds independently"
    (G.record_head_witnesses other_state [ example_atom ] [ z 11 ] = 1);
  G.clear_head_witnesses other_state;
  check "clearing one state leaves the other state's head witnesses intact"
    (Stdlib.( = )
       (zs (G.head_witnesses_of_atom state example_atom))
       [ -3; -1; 7 ])

(* --- the offer -------------------------------------------------------------- *)
let path = List.hd_exn (Q.array_paths sortsI)

let offer ws =
  let extra = A.add_at_int_levels ~path [] (List.map ws ~f:Logic.IntTerm.mk_int) in
  A.cell_tuples ~path (cells ta)
    (A.level_candidates ~path ~extra ~from_array:true ~witnesses:[] (cells ta))

let index_values tuples =
  List.sort ~compare:Int.compare
  @@ List.filter_map tuples ~f:(function
       | [ j ], _ -> (
           match T_int.let_int (to_old j) with
           | v -> Some (Z.to_int v)
           | exception _ -> None)
       | _ -> None)

let default_cells = offer []
let witness_cells = offer [ z (-2) ]

let () =
  check "a constant array offers 0..5 by default"
    (Stdlib.( = ) (index_values default_cells) [ 0; 1; 2; 3; 4; 5 ]);
  check "the recorded index joins the offer"
    (Stdlib.( = ) (index_values witness_cells) [ -2; 0; 1; 2; 3; 4; 5 ])

(* --- the constraint against the example ------------------------------------- *)
(* candidates over (i, mv, j, v) *)
let intended ~iv ~mv j v =
  Formula.or_of
    [
      Formula.lt j (T_int.zero ());
      Formula.geq j (T_int.mk_sub (T_int.mk_mul (i 3) iv) (i 3));
      Formula.geq v mv;
      Formula.eq v (T_int.zero ());
    ]

(* the shape the chc-lia-lin-arr-0033 candidates took: true from -1 upwards, false below *)
let from_minus_one ~iv:_ ~mv:_ j _ = Formula.geq j (i (-1))
let bounded_values ~iv:_ ~mv:_ _ v = Formula.leq v (i 7)
let nonneg_index ~iv:_ ~mv:_ j _ = Formula.geq j (T_int.zero ())

let candidates =
  [
    ("intended", intended);
    ("true from -1", from_minus_one);
    ("bounded values", bounded_values);
    ("non-negative index", nonneg_index);
  ]

(* C_S: the candidate at every offered cell; the [-1] cell of a stored 0 is
   added by hand, since the constant array here stores nothing *)
let constraint_of cand tuples =
  Formula.and_of
    (List.filter_map tuples ~f:(function
      | [ j ], v -> Some (cand ~iv:(i 1) ~mv:(i 3) (to_old j) (to_old v))
      | _ -> None)
    @ [ cand ~iv:(i 1) ~mv:(i 3) (i (-1)) (i 8) ])

(* EX: forall j. phi(1, 3, j, 8) *)
let example_of cand =
  let j = Ident.Tvar "j" in
  Formula.forall [ (j, int) ] (cand ~iv:(i 1) ~mv:(i 3) (Term.mk_var j int) (i 8))

let () =
  List.iter candidates ~f:(fun (name, cand) ->
      List.iter
        [ ("default", default_cells); ("with witness", witness_cells) ]
        ~f:(fun (cname, tuples) ->
          check
            (sprintf "EX implies C_S (%s, %s cells)" name cname)
            (valid (Formula.mk_imply (example_of cand) (constraint_of cand tuples)))));
  check "the candidate true from -1 meets the default cells"
    (valid (constraint_of from_minus_one default_cells));
  check "and violates the example"
    (not (valid (example_of from_minus_one)));
  check "with -2 offered, the constraint rejects it"
    (valid (Formula.mk_neg (constraint_of from_minus_one witness_cells)));
  check "the intended invariant meets the example at the fact point"
    (valid (example_of intended));
  check "and the constraint with the witness cell"
    (valid (constraint_of intended witness_cells))

let () =
  printf "head_witnesses: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
