(* [Evaluator.eliminate_guarded_length_only_sequences] replaces an integer
   sequence that a validity question observes only through its length and
   through element guards by a non-negative integer.  The claim is that the
   rewritten question is valid iff the original is.  Checked:
   - an overflow refutation over the length (the shape whose original question
     no solver decides: it needs a sequence of length 2^64 - 1) is rewritten,
     and the rewritten question is refuted, as a universal guard and as the
     existential the negation normal form makes of it;
   - a valid question stays valid;
   - on small bounds, where Z3 decides the original, the original and the
     rewritten question get the same answer;
   - it declines (the sequence stays) where the rewrite would not be exact: a
     guard no element satisfies, a guard in the conclusion, a read at another
     index, a guard mentioning another free variable, a guard that reads
     outside the sequence. *)
open Core
open Ast
open Ast.LogicOld

let passed = ref 0
let failed = ref 0

let check label c =
  if c then incr passed
  else (
    incr failed;
    eprintf "FAIL: %s\n%!" label)

let answer phi =
  match
    Z3Smt.Z3interface.check_valid ~timeout:(Some 5000) ~fresh_solver:true
      ~id:None Map.Poly.empty phi
  with
  | `Valid -> `Valid
  | `Invalid _ -> `Invalid
  | _ -> `Undecided

let valid phi = Stdlib.( = ) (answer phi) `Valid
let rw = Evaluator.eliminate_guarded_length_only_sequences ~valid
let int = T_int.SInt
let seq = T_seq.SSeq int
let s = Ident.Tvar "glo_s"
let st = Term.mk_var s seq
let c = Term.mk_var (Ident.Tvar "glo_c") int
let m = Term.mk_var (Ident.Tvar "glo_m") int
let q = Ident.Tvar "glo_q"
let qt = Term.mk_var q int
let len = T_seq.mk_len int st
let nth i = T_seq.mk_nth int st i
let i k = T_int.mk_int (Z.of_string k)
let ( &&& ) a b = Formula.and_of [ a; b ]

(* [forall q. 0 <= q < hi_q => body(s[q])] *)
let guard ?(hi_q = Formula.lt qt len) body =
  Formula.mk_forall [ (q, int) ]
    (Formula.mk_imply (Formula.geq qt (T_int.zero ()) &&& hi_q) (body (nth qt)))

let range lo hi e = Formula.geq e (i lo) &&& Formula.lt e (i hi)
let mentions_s phi = Set.mem (Formula.tvs_of phi) s
let two64 = "18446744073709551616"

let () =
  (* the overflow refutation *)
  let overflow =
    Formula.mk_imply
      (Formula.and_of
         [ guard (range "0" "4294967296"); Formula.eq c len;
           Formula.geq c (T_int.zero ()); Formula.lt c (i two64) ])
      (Formula.lt (T_int.mk_add c (i "1")) (i two64))
  in
  let r = rw overflow in
  check "overflow: the sequence is eliminated" (not (mentions_s r));
  check "overflow: the rewritten question is refuted"
    (Stdlib.( = ) (answer r) `Invalid);
  (* the same after negation normal form: an existential at positive polarity *)
  let nnf = Formula.nnf_of overflow in
  let r = rw nnf in
  check "overflow, nnf: the sequence is eliminated" (not (mentions_s r));
  check "overflow, nnf: refuted" (Stdlib.( = ) (answer r) `Invalid);
  (* under an outer universal prefix *)
  let r = rw (Formula.mk_forall [ (s, seq) ] overflow) in
  check "overflow, bound by the prefix: eliminated" (not (mentions_s r));
  check "overflow, bound by the prefix: refuted"
    (Stdlib.( = ) (answer r) `Invalid);
  (* a valid question *)
  let v =
    Formula.mk_imply
      (guard (range "0" "10") &&& Formula.eq c len)
      (Formula.geq c (T_int.zero ()))
  in
  let r = rw v in
  check "valid: eliminated" (not (mentions_s r));
  check "valid: stays valid" (valid r);
  (* small bounds: the original is decided too, and the answers agree *)
  List.iter [ ("0", "3"); ("-2", "1"); ("7", "8") ] ~f:(fun (lo, hi) ->
      for k = 0 to 4 do
        let phi =
          Formula.mk_imply
            (guard (range lo hi) &&& Formula.mk_atom (T_int.mk_leq len (i "3")))
            (Formula.mk_atom (T_int.mk_leq len (i (Int.to_string k))))
        in
        let r = rw phi in
        check (sprintf "small [%s,%s) k=%d: eliminated" lo hi k)
          (not (mentions_s r));
        let a = answer phi and b = answer r in
        check (sprintf "small [%s,%s) k=%d: same answer" lo hi k)
          (Stdlib.( <> ) a `Undecided && Stdlib.( = ) a b)
      done);
  (* declines *)
  let empty_guard =
    Formula.mk_imply (guard (range "5" "5")) (Formula.eq len (T_int.zero ()))
  in
  check "no element satisfies the guard: declined"
    (phys_equal (rw empty_guard) empty_guard);
  check "no element satisfies the guard: the original is valid"
    (valid empty_guard);
  let in_head =
    Formula.mk_imply (Formula.geq len (T_int.zero ())) (guard (range "0" "10"))
  in
  check "a guard in the conclusion: declined" (phys_equal (rw in_head) in_head);
  let other_index =
    Formula.mk_imply
      (Formula.mk_forall [ (q, int) ]
         (Formula.mk_imply
            (Formula.geq qt (T_int.zero ())
            &&& Formula.lt qt (T_int.mk_sub len (i "1")))
            (Formula.mk_atom
               (T_int.mk_leq (nth qt) (nth (T_int.mk_add qt (i "1")))))))
      (Formula.geq len (T_int.zero ()))
  in
  check "a read at another index: declined"
    (phys_equal (rw other_index) other_index);
  let other_var =
    Formula.mk_imply
      (guard (fun e -> Formula.lt e m) &&& Formula.eq c len)
      (Formula.geq c (T_int.zero ()))
  in
  check "a guard over another free variable: declined"
    (phys_equal (rw other_var) other_var);
  let outside =
    Formula.mk_imply
      (guard
         ~hi_q:(Formula.mk_atom (T_int.mk_leq qt len))
         (range "0" "10"))
      (Formula.mk_false ())
  in
  check "a guard reading one past the end: declined"
    (phys_equal (rw outside) outside);
  printf "guarded_length_only: %d ok, %d failed\n" !passed !failed;
  if !failed > 0 then exit 1
