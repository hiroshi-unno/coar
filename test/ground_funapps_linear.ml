(* Does the one-pass collection of a formula's ground function applications
   ([SeqInstantiation.ground_funapps_one_pass], behind
   [zero_unknown.seq_instantiation.ground_funapps_linear]) return exactly the list the
   earlier collection ([ground_funapps_quadratic]: [Formula.filtered_terms_of]
   with a [Term.tvs_of] test at every application) returns, and in linear
   time?

   (a) Hand cases, each naming the binder or node kind it is about: a
       quantifier shadowing a free variable's name, an array lambda (its
       binder lives in the symbol; the lambda is collected when closed, its
       body never), a let term and a let formula, an embedded formula, an
       uninterpreted function variable, a recursive fixpoint predicate, reads
       of a concatenation (the second pass over the read-split form).
   (b) 3,000 random formulas over integers, integer sequences and integer
       arrays, with every binder kind and names drawn from a small pool so
       that bound and free names collide; the lists must be equal element by
       element (structural equality) and of the same length.
   (c) Chains: a term nested 600 deep under one binder, where the one pass
       must be faster than the reference, and one nested 3,000 deep, where the
       collection itself must take under a second.  What is still quadratic
       there is not the collection but ordering the result: [Set.Poly] sorts
       by polymorphic comparison, which walks two nested terms down to their
       first difference, and the result's order is part of the contract (the
       matching takes candidates in it).  The breakdown is printed.

   Build and run with
     dune build test/ground_funapps_linear.exe && \
     ./_build/default/test/ground_funapps_linear.exe *)
open Core
open Ast
open Ast.LogicOld
module Inst = PCSatCommon.SeqInstantiation

let ok = ref 0
let bad = ref 0

let check name b =
  if b then incr ok
  else (
    incr bad;
    printf "VIOLATION: %s\n%!" name)

let same name phi =
  let r = Inst.ground_funapps_quadratic phi in
  let n = Inst.ground_funapps_one_pass phi in
  let eq = List.length r = List.length n && List.equal Stdlib.( = ) r n in
  if not eq then
    printf "  formula: %s\n  quadratic (%d): %s\n  one pass (%d): %s\n"
      (Formula.str_of phi) (List.length r)
      (String.concat ~sep:" | " (List.map r ~f:Term.str_of))
      (List.length n)
      (String.concat ~sep:" | " (List.map n ~f:Term.str_of));
  check name eq;
  r

let int = T_int.SInt
let si = T_seq.SSeq int
let ai = T_array.SArray (int, int)
let tv n = Ident.Tvar n
let v n s = Term.mk_var (tv n) s
let i n = T_int.mk_int (Z.of_int n)
let ( + ) a b = T_int.mk_add a b
let ( ++ ) a b = T_seq.mk_concat int a b
let nth s k = T_seq.mk_nth int s k
let eq a b = Formula.eq a b
let f_app args = Term.mk_fvar_app (tv "f") (List.map args ~f:(fun _ -> int)) int args

let hand () =
  let x = v "x" int and y = v "y" int and s = v "s" si and t = v "t" si in
  (* a quantifier shadowing a free name: [x + 1] under [forall x] passes the
     test, since the test compares names with the formula's free ones *)
  let phi =
    Formula.mk_and
      (eq (x + i 1) y)
      (Formula.mk_forall [ (tv "x", int); (tv "z", int) ]
         (eq (x + i 1) (v "z" int + y)))
  in
  check "shadowing: x + 1 collected"
    (List.mem (same "shadowing" phi) (x + i 1) ~equal:Stdlib.( = ));
  (* an array lambda: closed is collected, its body is never entered *)
  let lam = T_array.mk_lambda (tv "k", int) int (v "k" int + y) in
  let open_lam = T_array.mk_lambda (tv "k", int) int (v "k" int + v "w" int) in
  let phi =
    Formula.mk_and
      (eq (T_array.mk_select int int lam x) y)
      (Formula.mk_exists [ (tv "w", int) ]
         (eq (T_array.mk_select int int open_lam x) (v "w" int)))
  in
  let r = same "lambda" phi in
  check "lambda: closed lambda collected" (List.mem r lam ~equal:Stdlib.( = ));
  check "lambda: body not entered"
    (not (List.mem r (v "k" int + y) ~equal:Stdlib.( = )));
  check "lambda: open lambda not collected"
    (not (List.mem r open_lam ~equal:Stdlib.( = )));
  (* let term, let formula, embedded formula *)
  let lt = Term.mk_let_term (tv "a") int (x + i 2) (v "a" int + y) in
  let emb = T_bool.of_formula (eq (x + i 3) y) in
  let phi =
    Formula.mk_and
      (eq lt (i 0))
      (Formula.mk_let_formula (tv "b") int (y + i 4)
         (Formula.mk_and
            (eq (v "b" int + x) (i 1))
            (eq (T_bool.mk_if_then_else emb x y) (i 5))))
  in
  ignore (same "let and embedded formula" phi : Term.t list);
  (* a let formula whose body is [t = true]: [T_bool.of_formula] returns [t] *)
  let bvar = v "p" T_bool.SBool in
  let phi =
    Formula.mk_let_formula (tv "q") int (x + i 6)
      (eq (T_bool.mk_if_then_else (T_bool.of_formula (eq (v "q" int) x)) bvar bvar)
         (T_bool.mk_true ()))
  in
  ignore (same "let formula over t = true" phi : Term.t list);
  (* an uninterpreted function variable *)
  let phi =
    Formula.mk_and
      (eq (f_app [ x ]) y)
      (Formula.mk_forall [ (tv "u", int) ] (eq (f_app [ v "u" int ]) (f_app [ x + v "u" int ])))
  in
  ignore (same "function variable" phi : Term.t list);
  (* reads of a concatenation: the second pass *)
  let phi =
    Formula.mk_or
      (eq (nth (s ++ t) x) y)
      (Formula.mk_forall [ (tv "j", int) ] (eq (nth (s ++ T_seq.mk_unit int y) (v "j" int)) x))
  in
  ignore (same "concatenation reads" phi : Term.t list)

(* random formulas; names from small pools, so bound and free names meet *)
let ivars = [| "x"; "y"; "z"; "k" |]
let svars = [| "s"; "t"; "u" |]
let avars = [| "a"; "b" |]
let rnd = Random.State.make [| 20261006 |]
let pick a = a.(Random.State.int rnd (Array.length a))
let coin p = Float.(Random.State.float rnd 1. < p)

let rec rint d =
  if d <= 0 || coin 0.25 then
    if coin 0.7 then v (pick ivars) int else i (Random.State.int rnd 5)
  else
    match Random.State.int rnd 9 with
    | 0 | 1 -> rint (d - 1) + rint (d - 1)
    | 2 -> f_app [ rint (d - 1) ]
    | 3 -> nth (rseq (d - 1)) (rint (d - 1))
    | 4 -> T_seq.mk_len int (rseq (d - 1))
    | 5 -> T_array.mk_select int int (rarr (d - 1)) (rint (d - 1))
    | 6 ->
        let x = pick ivars in
        Term.mk_let_term (tv x) int (rint (d - 1)) (rint (d - 1))
    | 7 -> T_bool.mk_if_then_else (T_bool.of_formula (rfor (d - 1))) (rint (d - 1)) (rint (d - 1))
    | _ -> T_int.mk_mul (rint (d - 1)) (rint (d - 1))

and rseq d =
  if d <= 0 || coin 0.3 then v (pick svars) si
  else
    match Random.State.int rnd 3 with
    | 0 -> rseq (d - 1) ++ rseq (d - 1)
    | 1 -> T_seq.mk_unit int (rint (d - 1))
    | _ -> rseq (d - 1) ++ T_seq.mk_unit int (rint (d - 1))

and rarr d =
  if d <= 0 || coin 0.3 then v (pick avars) ai
  else
    match Random.State.int rnd 2 with
    | 0 ->
        let k = pick ivars in
        T_array.mk_lambda (tv k, int) int (rint (d - 1))
    | _ -> T_array.mk_store int int (rarr (d - 1)) (rint (d - 1)) (rint (d - 1))

and rfor d =
  if d <= 0 || coin 0.2 then
    if coin 0.5 then eq (rint d) (rint d) else Formula.leq (rint d) (rint d)
  else
    match Random.State.int rnd 8 with
    | 0 -> Formula.mk_and (rfor (d - 1)) (rfor (d - 1))
    | 1 -> Formula.mk_or (rfor (d - 1)) (rfor (d - 1))
    | 2 -> Formula.mk_neg (rfor (d - 1))
    | 3 -> Formula.mk_imply (rfor (d - 1)) (rfor (d - 1))
    | 4 -> Formula.mk_forall [ (tv (pick ivars), int) ] (rfor (d - 1))
    | 5 ->
        Formula.mk_exists
          [ (tv (pick svars), si); (tv (pick ivars), int) ]
          (rfor (d - 1))
    | 6 ->
        Formula.mk_let_formula (tv (pick ivars)) int (rint (d - 1)) (rfor (d - 1))
    | _ -> eq (rseq (d - 1)) (rseq (d - 1))

let random () =
  for n = 1 to 3000 do
    let phi = rfor (Int.( + ) 1 (n mod 6)) in
    ignore (same (sprintf "random %d" n) phi : Term.t list)
  done

let chain depth =
  let rec go k acc = if k = 0 then acc else go (k - 1) (f_app [ acc + v "x" int ]) in
  Formula.mk_forall [ (tv "w", int) ] (eq (go depth (v "w" int)) (go depth (v "y" int)))

let timing () =
  let time f =
    let t0 = Stdlib.Sys.time () in
    let r = f () in
    (r, Stdlib.Sys.time () -. t0)
  in
  let phi = chain 600 in
  let r, tq = time (fun () -> Inst.ground_funapps_quadratic phi) in
  let n, tl = time (fun () -> Inst.ground_funapps_one_pass phi) in
  check "chain 600 same" (List.equal Stdlib.( = ) r n);
  check "chain 600: one pass faster" Float.(tl < tq);
  printf "chain 600: quadratic %.3f s, one pass %.3f s, %d applications\n" tq tl
    (List.length n);
  let phi = chain 3000 in
  (* where the one pass spends its time: the free variables, the read
     split, the collection, and the sorting into a set *)
  let free, t1 = time (fun () -> Formula.tvs_of phi) in
  let split, t2 = time (fun () -> Evaluator.rewrite_seq_read_over_concat phi) in
  let acc = ref [] in
  let (), t3 =
    time (fun () ->
        Inst.ground_collect ~free ~acc phi;
        Inst.ground_collect ~free ~acc split)
  in
  printf "chain 3000 parts: free %.3f s, read split %.3f s, collect %.3f s (%d occurrences)\n"
    t1 t2 t3 (List.length !acc);
  check "chain 3000: collection under a second" Float.(t1 +. t2 +. t3 < 1.);
  check "chain 3000 collects the ground side twice (two applications per level, two passes)"
    (List.length !acc = 12000);
  (* the ordering, timed at depth 1,000 only (about a ninth of the 3,000
     chain's 39 s on the machine it was written on) *)
  let phi = chain 1000 in
  let free = Formula.tvs_of phi in
  let acc = ref [] in
  Inst.ground_collect ~free ~acc phi;
  let _, t4 = time (fun () -> Set.Poly.of_list !acc) in
  printf "chain 1000: ordering %d occurrences into a set %.3f s\n" (List.length !acc) t4

let () =
  hand ();
  random ();
  timing ();
  printf "ground_funapps_linear: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
