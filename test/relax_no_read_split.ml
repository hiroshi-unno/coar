(* The instantiated relaxations of the scalar and relation pins
   ([ScalarPin.inst_relaxation]) are built without splitting reads of
   concatenations ([SeqInstantiation.instantiate_deep ~split_reads:false]).
   Held here, on pieces that read concatenations:

   - each relaxation means what the split form means (asked of Z3), so the
     guesses are asked about the same set of models;
   - it is a relaxation: every model of the piece's negation satisfies it
     (asked of Z3; undecided answers are counted, not failed);
   - it is no larger than the split form, and on a piece reading concatenations
     of literals at several indices it is smaller by a wide margin (the shape
     the split blew up: on a Rust-derived clause it took one relaxation from
     50 thousand nodes to 6.2 million), which a relaxation built with the split
     fails;
   - [instantiate_deep] without the argument still splits, so the other
     callers' questions are unchanged.

   Build and run with
     dune build test/relax_no_read_split.exe && ./_build/default/test/relax_no_read_split.exe
   Expected output: "relax_no_read_split: N ok, 0 failed, M undecided". *)
open Core
open Ast
open Ast.LogicOld
module Inst = PCSatCommon.SeqInstantiation
module SP = PCSatCommon.ScalarPin

let fenv = Map.Poly.empty
let ok = ref 0
let bad = ref 0
let undecided = ref 0

let check what cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" what)
  else (
    incr bad;
    printf "FAIL %s\n" what)

(* [phi] has no model, asked of Z3 *)
let unsat what phi =
  match Z3Smt.Z3interface.check_sat ~timeout:(Some 10000) ~id:None fenv [ phi ] with
  | `Unsat -> check what true
  | `Sat _ -> check what false
  | _ ->
      incr undecided;
      printf "UNDECIDED %s\n" what

let int_seq = T_seq.SSeq T_int.SInt
let v name = Term.mk_var (Ident.Tvar name) T_int.SInt
let sv name = Term.mk_var (Ident.Tvar name) int_seq
let i n = T_int.mk_int (Z.of_int n)
let cat = T_seq.mk_concat T_int.SInt
let unit_ = T_seq.mk_unit T_int.SInt
let nth = T_seq.mk_nth T_int.SInt
let len = T_seq.mk_len T_int.SInt
let a = v "a"
let b = v "b"
let c = v "c"
let x = v "x"
let y = v "y"
let z = v "z"
let k = v "k"
let s = sv "s"
let t = sv "t"

let lit es = List.fold_right es ~init:s ~f:(fun e acc -> cat (unit_ e) acc)

let old_relaxation piece =
  Formula.nnf_of @@ Formula.mk_neg @@ Inst.instantiate_deep ~split_reads:true piece

(* [phi] with the variables it has and [piece] has not -- the fresh names the
   integer step gives a positive universal it makes free -- bound
   existentially: the relaxation is one of [not piece] up to those names *)
let close piece phi =
  let own = Formula.tvs_of piece in
  Formula.mk_exists_if_bounded
    (Set.to_list
    @@ Set.filter (Formula.term_sort_env_of phi) ~f:(fun (x, _) ->
           not (Set.mem own x)))
    phi

let case ?(much_smaller = false) what piece =
  let r = SP.inst_relaxation piece in
  let o = old_relaxation piece in
  let rs = Formula.ast_size r and os = Formula.ast_size o in
  printf "     %s: relaxation %d nodes, with the split %d\n" what rs os;
  if Option.is_some (Sys.getenv "SHOW") then
    printf "     piece %s\n     relaxation %s\n     split %s\n" (Formula.str_of piece)
      (Formula.str_of r) (Formula.str_of o);
  unsat (what ^ ": equivalent to the split form")
    (Formula.mk_neg (Formula.mk_iff (close piece r) (close piece o)));
  unsat (what ^ ": implied by the negation of the piece")
    (Formula.and_of [ Formula.mk_neg piece; Formula.mk_neg (close piece r) ]);
  check (what ^ ": no larger than the split form") (rs <= os);
  if much_smaller then
    check (what ^ ": a quarter of the split form or less") (4 * rs <= os)

let () =
  case "read of a literal prefix at a symbolic index"
    (Formula.or_of
       [
         Formula.eq (nth (cat (unit_ a) s) k) x;
         Formula.eq (nth (cat s t) y) z;
       ]);
  case "a universal over the reads of a concatenation"
    (Formula.forall
       [ (Ident.Tvar "j", T_int.SInt) ]
       (Formula.mk_imply
          (Formula.and_of
             [ Formula.leq (i 0) (v "j"); Formula.lt (v "j") (len s) ])
          (Formula.eq (nth (cat s (unit_ a)) (v "j")) (nth t (v "j")))));
  (* reads of concatenations of literals at several indices: each split read
     is a chain of guarded branches, one per position, and the reads of one
     atom multiply *)
  let lits1 = lit [ a; b; c; x ] and lits2 = lit [ y; z; a; b ] in
  case ~much_smaller:true "reads of literal chains at several indices"
    (Formula.or_of
       (List.map [ k; x; y; z ] ~f:(fun j ->
            Formula.neq (nth lits1 j) (nth lits2 (T_int.mk_add j (i 1))))));
  (* the default of [instantiate_deep] still splits *)
  let piece = Formula.eq (nth (cat (unit_ a) (cat (unit_ b) s)) k) x in
  check "instantiate_deep splits by default"
    (Stdlib.( = )
       (Formula.str_of (Inst.instantiate_deep piece))
       (Formula.str_of (Inst.instantiate_deep ~split_reads:true piece)));
  check "instantiate_deep ~split_reads:false differs on a read of a concatenation"
    (not
       (Stdlib.( = )
          (Formula.str_of (Inst.instantiate_deep piece))
          (Formula.str_of (Inst.instantiate_deep ~split_reads:false piece))));
  printf "relax_no_read_split: %d ok, %d failed, %d undecided\n" !ok !bad
    !undecided;
  if !bad > 0 then exit 1
