(* How the cell expansion treats an example clause's BODY atom over an OPEN
   sequence -- one whose elements the term does not state, such as a
   parameter or a dummy constant concatenated with literals.

   A celled body atom [P(t)] makes the clause demand [not P(t)], and the
   expansion states it as the negation of [phi] conjoined over the offered
   cells.  An open sequence offers only the sentinel, so that negation is
   stronger than the demand and can reject the intended solution.
   [CellArray.ground_open_body_sequences] replaces it by an instance of the
   clause whose body sequences are literals, or drops the clause from the
   celled query.  What is pinned:

   - a dummy or a parameter inside an open body sequence is grounded at the
     empty sequence in the whole clause, and the body sequence becomes the
     literal of its stated elements; a grounded parameter leaves the atom's
     parameter map;
   - a parameter its condition mentions is not grounded, and the clause is
     dropped; so is one whose open part is a variable the clause does not bind;
   - a clause is unchanged when its open sequence is only in the head, when
     its body sequences are literals, and when the predicate is not celled.
     dune build test/open_body_sequence.exe && ./_build/default/test/open_body_sequence.exe *)
open Core
open Ast
open Ast.LogicOld
module A = PCSatCommon.CellArray

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    print_endline ("VIOLATION " ^ name))

let int = T_int.SInt
let sq = T_seq.SSeq int
let i n = T_int.mk_int (Z.of_int n)
let unit_ e = T_seq.mk_unit int e
let cat a b = T_seq.mk_concat int a b
let p = Ident.Pvar "P"
let q = Ident.Pvar "Q"
let atom pv t = ExAtom.mk_papp pv [ sq; int ] [ t; i 4 ]

let clause ?(pos = []) ?(neg = []) () =
  ExClause.canon
    { ExClause.positive = Set.Poly.of_list pos; negative = Set.Poly.of_list neg }

let celled_p a =
  match ExAtom.pvar_of a with Some v -> Ident.pvar_equal v p | None -> false

let ground c = A.ground_open_body_sequences ~celled:celled_p c

(* the stated elements of the first sequence argument of the clause's body *)
let body_elements = function
  | A.Grounded c -> (
      match Set.to_list c.ExClause.negative with
      | [ a ] -> (
          match ExAtom.args_of a with
          | Some (t :: _) -> Option.map (A.seq_elements_old t) ~f:(List.map ~f:Term.str_of)
          | _ -> None)
      | _ -> None)
  | _ -> None

let is_unchanged = function A.Unchanged -> true | _ -> false
let is_dropped = function A.Dropped -> true | _ -> false

let () =
  let d = Ident.Tvar "dummy_open_body_seq" in
  add_dummy_term d sq;
  let dv = Term.mk_var d sq in
  let open_t = cat dv (cat (unit_ (i 0)) (unit_ (i (-1)))) in
  (* 1. a dummy in an open body sequence: grounded at the empty sequence *)
  let r = ground (clause ~neg:[ atom p open_t ] ()) in
  check "dummy: grounded to the stated elements"
    (Stdlib.( = ) (body_elements r) (Some [ Term.str_of (i 0); Term.str_of (i (-1)) ]));
  (* 2. a parameter: grounded, and it leaves the parameter map *)
  let x = Ident.Tvar "x" in
  let xv = Term.mk_var x sq in
  let pp t cond =
    ExAtom.mk_ppapp (Map.Poly.singleton x sq, cond) p [ sq; int ] [ t; i 4 ]
  in
  let r = ground (clause ~neg:[ pp (cat xv (unit_ (i 7))) (Formula.mk_true ()) ] ()) in
  check "parameter: grounded"
    (Stdlib.( = ) (body_elements r) (Some [ Term.str_of (i 7) ]));
  (match r with
  | A.Grounded c ->
      check "parameter: no parameter left" (Map.Poly.is_empty (ExClause.params_of c))
  | _ -> check "parameter: no parameter left" false);
  (* 3. a parameter its condition mentions: dropped *)
  let cond = Formula.mk_atom (T_int.mk_gt (T_seq.mk_len int xv) (i 1)) in
  check "parameter in the condition: dropped"
    (is_dropped (ground (clause ~neg:[ pp (cat xv (unit_ (i 7))) cond ] ())));
  (* 4. a variable the clause does not bind: dropped *)
  let y = Term.mk_var (Ident.Tvar "unbound_y") sq in
  check "unbound open part: dropped"
    (is_dropped (ground (clause ~neg:[ atom p (cat y (unit_ (i 1))) ] ())));
  (* 5. open only in the head: unchanged (a head may be weakened) *)
  check "open head: unchanged" (is_unchanged (ground (clause ~pos:[ atom p open_t ] ())));
  (* 6. a literal body sequence: unchanged *)
  check "literal body: unchanged"
    (is_unchanged (ground (clause ~neg:[ atom p (cat (unit_ (i 1)) (unit_ (i 2))) ] ())));
  (* 7. a predicate without cells: unchanged *)
  check "uncelled predicate: unchanged"
    (is_unchanged (ground (clause ~neg:[ atom q open_t ] ())));
  (* 8. the dummy is grounded in the head too, so the result is an instance *)
  (match ground (clause ~pos:[ atom q open_t ] ~neg:[ atom p open_t ] ()) with
  | A.Grounded c ->
      check "instance: the head is grounded with the body"
        (Set.for_all c.ExClause.positive ~f:(fun a ->
             match ExAtom.args_of a with
             | Some (t :: _) -> Option.is_some (A.seq_elements_old t)
             | _ -> false))
  | _ -> check "instance: the head is grounded with the body" false);
  printf "open body sequence: %d ok, %d violations\n" !ok !bad;
  exit (if !bad = 0 then 0 else 1)
