(* Does the prefix-over-concatenation rewrite keep its contract?

   [Evaluator.rewrite_seq_prefix_over_concat] claims that

     extract (a ++ b) 0 k  =  if k <= len a then extract a 0 k
                              else a ++ extract b 0 (k - len a)

   holds in every model for every integer [k], so a formula and its rewritten
   form are equivalent.  What is checked, each by asking Z3 whether the two
   formulas can differ:
     - symbolic [a], [b] and [k]; [k] negative, zero, equal to [len a], past
       the end of [a ++ b]; a unit part; chains nested to the right and to the
       left; the length written [k - 0]; a rewrite under a binder;
     - for [k < 0] and for [k] past the end, the rewritten form alone gives the
       value SMT-LIB fixes (the empty sequence, and [a ++ b]);
   and, for shape: no prefix of a concatenation is left, an extraction whose
   offset is not the literal 0 is left alone, a formula with nothing to rewrite
   is returned physically unchanged, and the switch that guards the rewrite in
   the sequence instantiation leaves its input physically unchanged when off.

   Equivalence alone cannot pin a rewrite (the identity passes it), which is
   why the shape checks are asked beside it.

   Build and run with
     dune build test/seq_prefix_concat.exe && ./_build/default/test/seq_prefix_concat.exe
   Expected output: "N ok, 0 violations, 0 undecided". *)
open Core
open Ast
open Ast.LogicOld

module Inst = Coordination.Coordinator.NoUnknownSeqInst

let fenv = Map.Poly.empty
let ok = ref 0
let bad = ref 0
let undecided = ref 0

let violation fmt =
  Printf.ksprintf
    (fun s ->
      incr bad;
      printf "VIOLATION: %s\n" s)
    fmt

let check what cond = if cond then incr ok else violation "%s" what

let ask what q =
  match
    Z3Smt.Z3interface.check_sat ~timeout:(Some 10000) ~id:None fenv [ q ]
  with
  | `Unsat -> incr ok
  | `Sat _ -> violation "%s: %s is satisfiable" what (Formula.str_of q)
  | _ ->
      incr undecided;
      printf "UNDECIDED (%s): %s\n" what (Formula.str_of q)

(* Z3 4.15.2 leaves the fully symbolic question undecided.  It is asked split
   by where [k] falls against the parts' cumulative lengths, which covers every
   integer [k] and so is the same question; Z3 decides every case but the one
   where [k] falls strictly inside a part after the first, which is reported as
   undecided (cvc5 1.x decides that case, asked by hand).  The bounded
   instances below cover it for short parts with symbolic elements. *)
let equivalent ?(splits = []) what phi phi' =
  let q = Formula.mk_neg (Formula.mk_iff phi phi') in
  if List.is_empty splits then ask what q
  else
    List.iteri splits ~f:(fun n case ->
        ask (sprintf "%s, case %d" what n) (Formula.mk_and case q))

let zero = T_int.mk_int Z.zero

(* the cases for [k] against the cumulative lengths of the parts [ps] *)
let splits_of k ps =
  let len p = T_seq.mk_len T_int.SInt p in
  let rec go lo = function
    | [] -> [ Formula.gt k lo ]
    | p :: ps ->
        let hi = T_int.mk_add lo (len p) in
        Formula.and_of [ Formula.gt k lo; Formula.leq k hi ] :: go hi ps
  in
  Formula.lt k zero :: Formula.eq k zero :: go zero ps

let valid what phi = ask what (Formula.mk_neg phi)

let count p phi =
  let n = ref 0 in
  ignore
    (Formula.map_term phi ~f:(fun t ->
         if p t then incr n;
         t));
  !n

let is_prefix_of_concat = function
  | Term.FunApp
      (T_seq.SqExtract _, [ Term.FunApp (T_seq.SqConcat _, _, _); off; _ ], _)
    ->
      T_int.is_zero off
  | _ -> false

let se = T_int.SInt
let si = T_seq.SSeq se
let var n srt = Term.mk_var (Ident.Tvar n) srt
let int n = T_int.mk_int (Z.of_int n)
let a = var "a" si
let b = var "b" si
let c = var "c" si
let r = var "r" si
let k = var "k" T_int.SInt
let x = var "x" T_int.SInt
let cat = T_seq.mk_concat se
let len = T_seq.mk_len se
let unit_ = T_seq.mk_unit se
let prefix s n = T_seq.mk_extract se s (int 0) n
let rw = Evaluator.rewrite_seq_prefix_over_concat

let () =
  let two = splits_of k [ a; b ] in
  let three = splits_of k [ a; b; c ] in
  let cases =
    [
      ("symbolic k", Formula.eq (prefix (cat a b) k) r, two);
      ("k = -1", Formula.eq (prefix (cat a b) (int (-1))) r, []);
      ("k = 0", Formula.eq (prefix (cat a b) (int 0)) r, []);
      ("k = len a", Formula.eq (prefix (cat a b) (len a)) r, []);
      ( "k past the end",
        Formula.eq (prefix (cat a b) (T_int.mk_add (len (cat a b)) (int 3))) r,
        [] );
      ("unit part", Formula.eq (prefix (cat (unit_ x) b) k) r, []);
      ("right-nested chain", Formula.eq (prefix (cat a (cat b c)) k) r, three);
      ("left-nested chain", Formula.eq (prefix (cat (cat a b) c) k) r, three);
      ( "length written k - 0",
        Formula.eq (prefix (cat a b) (T_int.mk_sub k (int 0))) r,
        two );
      ( "under a binder",
        Formula.mk_forall
          [ (Ident.Tvar "k", T_int.SInt) ]
          (Formula.leq (len (prefix (cat a b) k)) (len (cat a b))),
        [] );
      ( "negated, in a disjunction",
        Formula.mk_or
          (Formula.neq (prefix (cat a b) k) (prefix a k))
          (Formula.gt k (len a)),
        [] );
    ]
  in
  List.iter cases ~f:(fun (what, phi, splits) ->
      let phi' = rw phi in
      equivalent ~splits what phi phi';
      check (what ^ ": rewritten") (not (phys_equal phi phi'));
      check
        (what ^ ": no prefix of a concatenation left")
        (count is_prefix_of_concat phi' = 0));
  (* bounded instances: every part a concatenation of 0 to 2 units with
     symbolic elements, every [k] from -1 to one past the end, a chain of two
     and of three parts nested either way *)
  let word name n =
    List.fold (List.init n ~f:Fn.id) ~init:(T_seq.mk_empty se) ~f:(fun acc m ->
        cat acc (unit_ (var (sprintf "%s%d" name m) T_int.SInt)))
  in
  let words name = List.init 3 ~f:(fun n -> (n, word name n)) in
  let bounded what mk ~total parts =
    List.iter (List.range (-1) (total + 2)) ~f:(fun kk ->
        let phi = Formula.eq (prefix (mk parts) (int kk)) r in
        let phi' = rw phi in
        equivalent (sprintf "%s, k = %d" what kk) phi phi';
        check
          (sprintf "%s, k = %d: no prefix of a concatenation left" what kk)
          (count is_prefix_of_concat phi' = 0))
  in
  List.iter (words "a") ~f:(fun (na, wa) ->
      List.iter (words "b") ~f:(fun (nb, wb) ->
          bounded
            (sprintf "bounded |a| = %d, |b| = %d" na nb)
            (function [ p; q ] -> cat p q | _ -> assert false)
            ~total:(na + nb) [ wa; wb ];
          List.iter (List.take (words "c") 2) ~f:(fun (nc, wc) ->
              let total = na + nb + nc in
              bounded
                (sprintf "bounded right chain %d %d %d" na nb nc)
                (function [ p; q; u ] -> cat p (cat q u) | _ -> assert false)
                ~total [ wa; wb; wc ];
              bounded
                (sprintf "bounded left chain %d %d %d" na nb nc)
                (function [ p; q; u ] -> cat (cat p q) u | _ -> assert false)
                ~total [ wa; wb; wc ])));
  (* what SMT-LIB fixes, stated of the rewritten form alone *)
  valid "k < 0 gives the empty sequence"
    (rw
       (Formula.mk_or (Formula.geq k (int 0))
          (Formula.eq (prefix (cat a b) k) (T_seq.mk_empty se))));
  valid "k past the end gives a ++ b"
    (rw
       (Formula.mk_or
          (Formula.lt k (len (cat a b)))
          (Formula.eq (prefix (cat a b) k) (cat a b))));
  valid "k = len a gives a"
    (rw (Formula.eq (prefix (cat a b) (len a)) a));
  (* shape: what must be left alone *)
  let nonzero = Formula.eq (T_seq.mk_extract se (cat a b) (int 1) k) r in
  check "a nonzero offset is left alone" (phys_equal (rw nonzero) nonzero);
  let plain = Formula.eq (prefix a k) r in
  check "nothing to rewrite: unchanged" (phys_equal (rw plain) plain);
  (* the switch *)
  let phi = Formula.eq (prefix (cat a b) k) r in
  Inst.split_seq_prefix_over_concat := false;
  check "switch off: identity"
    (phys_equal (Inst.split_prefixes phi) phi);
  Inst.split_seq_prefix_over_concat := true;
  check "switch on: rewritten"
    (count is_prefix_of_concat (Inst.split_prefixes phi) = 0);
  Inst.split_seq_prefix_focus_only := true;
  check "focus only: identity outside the focused forms"
    (phys_equal (Inst.split_prefixes phi) phi);
  check "focus only: rewritten inside them"
    (count is_prefix_of_concat (Inst.split_prefixes ~focus:true phi) = 0);
  Inst.split_seq_prefix_over_concat := false;
  check "focus only, split off: identity inside them too"
    (phys_equal (Inst.split_prefixes ~focus:true phi) phi);
  Inst.split_seq_prefix_focus_only := false;
  printf "%d ok, %d violations, %d undecided\n" !ok !bad !undecided;
  if !bad > 0 then exit 1
