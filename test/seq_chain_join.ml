(* Do the chain-join and last-index candidates of the matched-instance forms
   keep their contract?
   (SeqInstantiation.chain_join_candidates_for, switch
   zero_unknown.matched_instances.chain_join, and
   SeqInstantiation.last_index_candidates_for, switch
   zero_unknown.matched_instances.last_index.)
 *
 * Held here, on two pieces in the shape the Thrust queries have:
 *   - a chain of states over two halves sharing their middle state
 *     ([fab[la] = b = fbc[0]], the goal [exists fs. fs[0] = a /\
 *     fs[la + lb] = c /\ len fs = la + lb + 1]): the candidates are
 *     [fab ++ extract fbc 1 (len fbc - 1)] and [extract fab 0 la ++ fbc],
 *     both closed in the piece; with the switch on its chain-join form is
 *     valid and implies the piece and is asked after the two matched forms,
 *     the plain matched form unchanged; off, no chain-join form is asked and
 *     the matched form is not valid; a piece without a shared element gets
 *     no candidate and no form, and a read under another binder is never a
 *     candidate source;
 *     a disjunct [la < 0 <=> lb < 0] changes neither the candidates nor
 *     the form (and collecting the piece's atoms does not fail on it);
 *   - [Formula.atoms_of] puts each side of an equivalence or an exclusive
 *     or in both polarities;
 *   - a premise stated for every index ([exists k. 0 <= k < len v /\
 *     w[k + 1] != k + 1] in the piece) and a goal at the end ([w[len v] =
 *     len v]): the candidate is [len v - 1]; on, the form is valid and
 *     implies the piece; off, it is not valid.
 * Build and run with
 *   dune build test/seq_chain_join.exe && ./_build/default/test/seq_chain_join.exe *)
open Core
open Ast
open Ast.LogicOld
module Inst = Coordination.Coordinator.NoUnknownSeqInst

let fenv = Map.Poly.empty
let ok = ref 0
let bad = ref 0

let undecided = ref 0

let check what cond =
  if cond then incr ok
  else (
    incr bad;
    printf "VIOLATION: %s\n" what)

let valid phi =
  match
    Z3Smt.Z3interface.check_sat ~timeout:(Some 10000) ~id:None fenv
      [ Formula.mk_neg phi ]
  with
  | `Unsat -> Some true
  | `Sat _ -> Some false
  | _ -> None

(* an implication the solver leaves undecided is counted apart, not as a
   violation; one it refutes is a violation *)
let implies what form piece =
  match valid (Formula.mk_imply form piece) with
  | Some true -> incr ok
  | Some false ->
      incr bad;
      printf "VIOLATION: %s\n" what
  | None -> incr undecided

let int = T_int.SInt
let si = T_seq.SSeq int
let v n s = Term.mk_var (Ident.Tvar n) s
let i n = T_int.mk_int (Z.of_int n)
let nth s k = T_seq.mk_nth int s k
let len s = T_seq.mk_len int s
let neq a b = Formula.neq a b
let eq a b = Formula.eq a b
let fab = v "fab" si
let fbc = v "fbc" si
let la = v "la" int
let lb = v "lb" int
let a = v "a" int
let b = v "b" int
let c = v "c" int
let fs = Ident.Tvar "fs"
let vfs = Term.mk_var fs si

let goal =
  Formula.exists [ (fs, si) ]
    (Formula.and_of
       [
         eq (nth vfs (i 0)) a;
         eq (nth vfs (T_int.mk_add la lb)) c;
         eq (len vfs) (T_int.mk_add (T_int.mk_add la lb) (i 1));
       ])

let premises ~shared =
  [
    neq (nth fab la) b;
    neq (nth fbc (i 0)) (if shared then b else c);
    neq (nth fab (i 0)) a;
    neq (nth fbc lb) c;
    neq (len fab) (T_int.mk_add la (i 1));
    neq (len fbc) (T_int.mk_add lb (i 1));
    Formula.lt la (i 0);
    Formula.lt lb (i 0);
  ]

let chain_piece = Formula.or_of (premises ~shared:true @ [ goal ])

let set_flags ~join ~last =
  Inst.matched_instance_chain_join_candidates := join;
  Inst.matched_instance_last_index_candidates := last

let () =
  (* candidates *)
  let bound = Set.Poly.singleton fs in
  let body = match goal with Formula.Bind (_, _, body, _) -> body | _ -> assert false in
  let cands = Inst.chain_join_candidates_for ~whole:chain_piece ~bound fs int body in
  let j1 =
    T_seq.mk_concat int fab (T_seq.mk_extract int fbc (i 1) (T_int.mk_sub (len fbc) (i 1)))
  and j2 = T_seq.mk_concat int (T_seq.mk_extract int fab (i 0) la) fbc in
  check "the two joins are offered, the shared state's end first"
    (List.equal Stdlib.( = ) cands [ j1; j2 ]);
  let free = Formula.tvs_of chain_piece in
  check "every candidate is closed in the piece"
    (List.for_all cands ~f:(fun t -> Set.is_subset (Term.tvs_of t) ~of_:free));
  let no_share = Formula.or_of (premises ~shared:false @ [ goal ]) in
  check "no shared element, no candidate"
    (List.is_empty (Inst.chain_join_candidates_for ~whole:no_share ~bound fs int body));
  (* a read under another binder is not a candidate source *)
  let kv = Ident.Tvar "k" in
  let under =
    Formula.or_of
      [
        Formula.exists [ (kv, int) ] (neq (nth fab (Term.mk_var kv int)) b);
        neq (nth fbc (i 0)) b;
        goal;
      ]
  in
  check "a read whose index is another binder offers nothing"
    (List.is_empty (Inst.chain_join_candidates_for ~whole:under ~bound fs int body));
  (* forms *)
  set_flags ~join:false ~last:false;
  let off = Inst.matched_instance_form chain_piece in
  let off' = Inst.matched_instance_form chain_piece in
  check "off: the form is a function of the piece" (Stdlib.( = ) off off');
  check "off: the form does not prove the piece" (Stdlib.( <> ) (valid off) (Some true));
  set_flags ~join:true ~last:false;
  (match Inst.chain_join_forms_of chain_piece with
  | [] -> check "on: a chain-join form is built" false
  | f :: _ ->
      let f = Lazy.force f in
      check "on: the chain-join form is valid" (Stdlib.( = ) (valid f) (Some true));
      implies "on: the chain-join form implies the piece" f chain_piece);
  check "on: the plain matched form is the switch-off form"
    (Stdlib.( = ) (Inst.matched_instance_form chain_piece) off);
  check "on, no shared element: no chain-join form"
    (List.is_empty (Inst.chain_join_forms_of no_share));
  (* a piece with an equivalence among its disjuncts (a boolean-valued
     equation of the source becomes one): the atoms are collected without
     regard to polarity, so the equivalence changes neither the candidates
     nor the form, and collecting them must not fail *)
  let iff_piece =
    Formula.or_of
      (Formula.mk_iff (Formula.lt la (i 0)) (Formula.lt lb (i 0))
      :: premises ~shared:true
      @ [ goal ])
  in
  check "an equivalence in the piece: the same two joins"
    (List.equal Stdlib.( = )
       (Inst.chain_join_candidates_for ~whole:iff_piece ~bound fs int body)
       [ j1; j2 ]);
  (match Inst.chain_join_forms_of iff_piece with
  | [] -> check "an equivalence in the piece: a chain-join form is built" false
  | f :: _ ->
      let f = Lazy.force f in
      check "an equivalence in the piece: the chain-join form is valid"
        (Stdlib.( = ) (valid f) (Some true));
      implies "an equivalence in the piece: the form implies the piece" f
        iff_piece);
  set_flags ~join:false ~last:false;
  check "off: matched_forms asks no chain-join form"
    (List.length (Inst.matched_forms ~earlier:[] chain_piece) = 2);
  set_flags ~join:true ~last:false;
  check "on: matched_forms asks the chain-join form after the matched ones"
    (List.length (Inst.matched_forms ~earlier:[] chain_piece) = 3);
  set_flags ~join:false ~last:false;
  (* last index *)
  let w = v "w" si and vv = v "vv" si in
  let k = Ident.Tvar "k" in
  let vk = Term.mk_var k int in
  let premise =
    Formula.exists [ (k, int) ]
      (Formula.and_of
         [
           Formula.leq (i 0) vk;
           Formula.lt vk (len vv);
           neq (nth w (T_int.mk_add vk (i 1))) (T_int.mk_add vk (i 1));
         ])
  in
  let last_piece =
    Formula.or_of [ premise; Formula.leq (len vv) (i 0); eq (nth w (len vv)) (len vv) ]
  in
  let pbody = match premise with Formula.Bind (_, _, body, _) -> body | _ -> assert false in
  check "the last index of the bounding sequence is offered"
    (List.equal Stdlib.( = )
       (Inst.last_index_candidates_for ~bound:(Set.Poly.singleton k) k pbody)
       [ T_int.mk_sub (len vv) (i 1) ]);
  set_flags ~join:false ~last:false;
  let off = Inst.matched_instance_form last_piece in
  check "off: the last-index piece is not proved" (Stdlib.( <> ) (valid off) (Some true));
  set_flags ~join:false ~last:true;
  let on = Inst.matched_instance_form last_piece in
  check "on: the last-index form is valid" (Stdlib.( = ) (valid on) (Some true));
  implies "on: the last-index form implies the piece" on last_piece;
  set_flags ~join:false ~last:false;
  (* [Formula.atoms_of] under an equivalence and an exclusive or: each side
     occurs in both polarities, under a negation too *)
  let p = Formula.lt la (i 0) and q = Formula.lt lb (i 0) in
  let atom_of = function Formula.Atom (a, _) -> a | _ -> assert false in
  let both = Set.Poly.of_list [ atom_of p; atom_of q ] in
  List.iter
    [
      ("<=>", Formula.mk_iff p q);
      ("xor", Formula.mk_binop Formula.Xor p q);
      ("not <=>", Formula.mk_neg (Formula.mk_iff p q));
      ("<=> under =>", Formula.mk_imply (Formula.mk_iff p q) (eq a b));
    ]
    ~f:(fun (what, phi) ->
      List.iter [ false; true ] ~f:(fun nrec ->
          let pos, neg = Formula.atoms_of ~nrec phi in
          check
            (sprintf "atoms_of (%s, nrec %b): each side in both polarities" what
               nrec)
            (Set.is_subset both ~of_:pos && Set.is_subset both ~of_:neg)));
  printf "seq_chain_join: %d ok, %d violations, %d undecided\n" !ok !bad !undecided;
  if !bad > 0 then exit 1
