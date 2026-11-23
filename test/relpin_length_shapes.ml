(* Does the relation pin's length-vector shape search (coordinator field
 * zero_unknown.early_stage.pins (Early_pins relation.length_shapes), RelationPin.shapes
 * ~by_length_vectors) keep its contract?
 *
 * The contract: at each length sum, the vectors the relaxation's length-only
 * conjuncts leave ([RelationPin.length_vectors]) are a superset of the
 * vectors any model of the relaxation has at that sum, and a sum left with
 * none asks nothing; each candidate is confirmed by a question with every
 * sequence a literal of its length ([RelationPin.relaxed_at]), satisfiable
 * exactly when the relaxation has a model with those lengths; every shape
 * found is a model's lengths, and where a sum has at most three such vectors
 * the shapes found are the per-sum guesses' (as sets).  The pin built on it
 * still refutes a refutable clause and does not refute its valid twin.
 * Checked below, with Z3 answering every question:
 *   - [vectors k n]: every vector has k entries at most [max_length] summing
 *     to n, they are distinct, in lexicographic order, and as many as a
 *     brute-force count; [count_vectors] bounds that count;
 *   - lengths tied as on a Rust-derived input (len c = len a + len b,
 *     len d = len b, len e = len a): sums 1, 2, 4, 5 have no candidate, sum 3
 *     has the two vectors that satisfy the ties, sum 6 three;
 *   - on that relaxation and on two others (no length-only conjunct; a
 *     content conjunct beside a tie), every vector a sum excludes has no model
 *     (Z3, relaxation with the lengths fixed), and [relaxed_at] is satisfiable
 *     exactly when the relaxation with the lengths fixed is;
 *   - [shapes ~by_length_vectors:true] returns only models' lengths, asks no
 *     question at a sum with no candidate, asks fewer questions than without
 *     on the tied relaxation, and finds the same shapes as a set;
 *   - with no length-only conjunct, the sums with at most six vectors (0 and
 *     1 here) are confirmed vector by vector and the others guessed as
 *     without the switch: as many shapes at every sum, each a model's
 *     lengths, and no more questions;
 *   - [mentions_relation]: true for a clause with a Boolean-valued array free,
 *     false otherwise;
 *   - [refute ~by_length_vectors:true] refutes the iterator obligation (as in
 *     test/pin_applicable.ml) and does not refute its valid twin.
 *
 * Build and run with
 *   dune build test/relpin_length_shapes.exe && ./_build/default/test/relpin_length_shapes.exe *)

open Core
open Ast
open Ast.LogicOld
module RP = PCSatCommon.RelationPin

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

let isrt = T_int.SInt
let ssrt = T_seq.SSeq T_int.SInt
let int n = T_int.mk_int (Z.of_int n)
let v name s = Term.mk_var (Ident.Tvar name) s
let fenv = Map.Poly.empty
let timeout = Some 5000

let sat_model phi =
  match
    Z3Smt.Z3interface.check_sat ~timeout ~fresh_solver:true ~id:None fenv
      [ phi ]
  with
  | `Sat m -> Some m
  | _ -> None

let is_unsat phi =
  match
    Z3Smt.Z3interface.check_sat ~timeout ~fresh_solver:true ~id:None fenv
      [ phi ]
  with
  | `Unsat -> true
  | _ -> false

let questions = ref 0

let guess phi =
  incr questions;
  sat_model phi

(* the relaxation with each sequence's length fixed *)
let at_lengths relaxed seqs vec =
  Formula.and_of
    (relaxed
    :: List.map2_exn seqs vec ~f:(fun (s, se) k ->
        Formula.eq (T_seq.mk_len se (Term.mk_var s (T_seq.SSeq se))) (int k)))

let names = [ "a"; "b"; "c"; "d"; "e" ]
let seqs = List.map names ~f:(fun n -> (Ident.Tvar n, T_int.SInt))
let sv n = v n ssrt
let len n = T_seq.mk_len T_int.SInt (sv n)

(* the ties of the Rust-derived input: c = a ++ b in length, d like b, e like a *)
let ties =
  [
    Formula.eq (len "c") (T_int.mk_add (len "a") (len "b"));
    Formula.eq (len "d") (len "b");
    Formula.eq (len "e") (len "a");
  ]

let tied = Formula.and_of ties

(* a content conjunct beside a tie: the first element of a is 7 *)
let with_content =
  Formula.and_of
    [
      List.hd_exn ties;
      Formula.geq (len "a") (int 1);
      Formula.eq (T_seq.mk_nth T_int.SInt (sv "a") (int 0)) (int 7);
    ]

(* no length-only conjunct: a read of a, which also mentions an integer *)
let untied =
  Formula.or_of
    [
      Formula.eq (T_seq.mk_nth T_int.SInt (sv "a") (int 0)) (v "x" isrt);
      Formula.geq (v "x" isrt) (int 0);
    ]

let sum = List.fold ~init:0 ~f:( + )

(* the relation pin's iterator obligation (as in test/relation_pin.ml): its
   states, items and outputs are uninterpreted sorts *)
let st = T_dt.SUS ("St", [])
let it = T_dt.SUS ("It", [])
let ou = T_dt.SUS ("Ou", [])
let sit = T_seq.SSeq it
let sou = T_seq.SSeq ou
let arr a b = T_array.SArray (a, b)
let produces = v "produces" (arr st (arr sit (arr st T_bool.SBool)))
let post = v "post" (arr it (arr ou T_bool.SBool))
let app r args = Formula.of_bool_term (T_array.mk_select_app r args)
let len_i s = T_seq.mk_len it s
let len_o s = T_seq.mk_len ou s

let pointwise ~k0 s os =
  let k = Ident.Tvar "k" in
  let kv = Term.mk_var k isrt in
  Formula.forall
    [ (k, isrt) ]
    (Formula.mk_imply
       (Formula.and_of [ Formula.geq kv (int 0); Formula.lt kv (len_o os) ])
       (app post [ T_seq.mk_nth it s (k0 kv); T_seq.mk_nth ou os kv ]))

let obligation ~k0 =
  let a = v "a" st and b = v "b" st and c = v "c" st in
  let s0 = v "s0" sit and s1 = v "s1" sit in
  let o0 = v "o0" sou and o1 = v "o1" sou and o = v "o" sou in
  let p = v "p" st and q = v "q" st and w = v "w" st in
  let u = v "u" sit and vv = v "vv" sit and t = v "t" sit in
  Formula.mk_imply
    (Formula.and_of
       [
         app produces [ a; s0; b ];
         app produces [ b; s1; c ];
         Formula.forall
           [ (Ident.Tvar "p", st) ]
           (app produces [ p; T_seq.mk_empty it; p ]);
         Formula.forall
           [
             (Ident.Tvar "p", st);
             (Ident.Tvar "u", sit);
             (Ident.Tvar "q", st);
             (Ident.Tvar "vv", sit);
             (Ident.Tvar "w", st);
           ]
           (Formula.mk_imply
              (Formula.and_of
                 [ app produces [ p; u; q ]; app produces [ q; vv; w ] ])
              (app produces [ p; T_seq.mk_concat it u vv; w ]));
         pointwise ~k0 s0 o0;
         pointwise ~k0 s1 o1;
         Formula.eq (len_o o0) (len_i s0);
         Formula.eq (len_o o1) (len_i s1);
         Formula.eq o (T_seq.mk_concat ou o0 o1);
       ])
    (Formula.exists
       [ (Ident.Tvar "t", sit) ]
       (Formula.and_of
          [
            Formula.eq (len_i t) (len_o o);
            app produces [ a; t; c ];
            pointwise ~k0 t o;
          ]))

let mutated = obligation ~k0:(fun _ -> int 0)
let twin = obligation ~k0:Fn.id

let () =
  print_endline "=== vectors";
  List.iter [ (1, 3); (3, 4); (5, 6); (2, 9) ] ~f:(fun (k, n) ->
      let vs = RP.vectors k n in
      let brute =
        (* all vectors in [0, max_length]^k with sum n *)
        let rec all k =
          if k = 0 then [ [] ]
          else
            List.concat_map (all (k - 1)) ~f:(fun t ->
                List.init (RP.max_length + 1) ~f:(fun h -> h :: t))
        in
        List.count (all k) ~f:(fun w -> sum w = n)
      in
      check
        (sprintf "vectors %d %d: shape, distinct, sorted, %d of them" k n brute)
        (List.for_all vs ~f:(fun w ->
             List.length w = k && sum w = n
             && List.for_all w ~f:(fun h -> h >= 0 && h <= RP.max_length))
        && List.length vs = brute
        && List.is_sorted_strictly vs ~compare:(List.compare Int.compare)
        && RP.count_vectors k n >= brute));

  print_endline "=== length_vectors on the tied relaxation";
  (match RP.length_vectors ~relaxed:tied seqs with
  | None -> check "tied: enumerated" false
  | Some at ->
      check "sums 1, 2, 4, 5: no candidate"
        (List.for_all [ 1; 2; 4; 5 ] ~f:(fun s ->
             match at s with Some [] -> true | _ -> false));
      check "sum 3: (0,1,1,1,0) and (1,0,1,0,1)"
        (match at 3 with
        | Some [ [ 0; 1; 1; 1; 0 ]; [ 1; 0; 1; 0; 1 ] ] -> true
        | _ -> false);
      check "sum 6: three candidates"
        (match at 6 with Some l -> List.length l = 3 | None -> false));

  print_endline "=== exclusions and confirmations agree with Z3";
  List.iter
    [ ("tied", tied); ("content", with_content); ("untied", untied) ]
    ~f:(fun (name, relaxed) ->
      match RP.length_vectors ~relaxed seqs with
      | None -> check (name ^ ": enumerated") false
      | Some at ->
          let excluded_ok = ref true and confirm_ok = ref true in
          List.iter (List.init 5 ~f:Fn.id) ~f:(fun s ->
              let cands = at s in
              List.iter (RP.vectors 5 s) ~f:(fun w ->
                  let kept =
                    match cands with
                    | None -> true
                    | Some l -> List.mem l w ~equal:(List.equal Int.equal)
                  in
                  let has_model =
                    not (is_unsat (at_lengths relaxed seqs w))
                  in
                  if (not kept) && has_model then excluded_ok := false;
                  if kept && s <= 3 then
                    let pinned =
                      Option.is_some (sat_model (RP.relaxed_at ~relaxed seqs w))
                    in
                    if not (Bool.equal pinned has_model) then
                      confirm_ok := false));
          check (name ^ ": every excluded vector has no model") !excluded_ok;
          check (name ^ ": relaxed_at is satisfiable exactly when a model has those lengths")
            !confirm_ok);

  print_endline "=== shapes";
  let shapes ~by relaxed =
    questions := 0;
    let r = RP.shapes ~by_length_vectors:by ~guess ~relaxed seqs in
    (r, !questions)
  in
  let off, q_off = shapes ~by:false tied in
  let on, q_on = shapes ~by:true tied in
  let as_set l = Set.Poly.of_list l in
  check "tied: the same shapes as a set" (Set.equal (as_set off) (as_set on));
  check
    (sprintf "tied: fewer questions (%d against %d)" q_on q_off)
    (q_on < q_off);
  check "tied: every shape is a model's lengths"
    (List.for_all on ~f:(fun w -> not (is_unsat (at_lengths tied seqs w))));
  let off, q_off = shapes ~by:false untied in
  let on, q_on = shapes ~by:true untied in
  let per_sum l s = List.count l ~f:(fun w -> sum w = s) in
  check
    (sprintf
       "untied: as many shapes at every sum, no more questions (%d against %d)"
       q_on q_off)
    (q_on <= q_off
    && List.for_all (List.init (RP.max_length_sum + 1) ~f:Fn.id) ~f:(fun s ->
           per_sum on s = per_sum off s));
  check "untied: every shape is a model's lengths"
    (List.for_all on ~f:(fun w -> not (is_unsat (at_lengths untied seqs w))));

  print_endline "=== mentions_relation";
  let r = v "r" (T_array.SArray (isrt, T_bool.SBool)) in
  check "a Boolean-valued array free: yes"
    (RP.mentions_relation
       (Formula.of_bool_term (T_array.mk_select_app r [ v "i" isrt ])));
  check "integers only: no" (not (RP.mentions_relation (Formula.geq (v "i" isrt) (int 0))));

  print_endline "=== refute";
  let rel by cs =
    RP.refute ~by_length_vectors:by ~enabled:true
      ~already_valid:(fun _ -> false)
      ~guess
      ~ask:(fun phi ->
        match sat_model phi with Some m -> `Sat m | None -> `Undecided)
      cs
  in
  check "the iterator obligation: refuted with the switch"
    (Option.is_some (rel true [ mutated ]));
  check "and without it" (Option.is_some (rel false [ mutated ]));
  check "its valid twin: not refuted with the switch"
    (Option.is_none (rel true [ twin ]));

  printf "relpin_length_shapes: %d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
