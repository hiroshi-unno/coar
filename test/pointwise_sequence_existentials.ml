(* [Evaluator.eliminate_pointwise_defined_sequences] replaces an existential
   sequence read only through its length and through one guarded pointwise
   condition by an existential over its length.  The claim is that the result
   is equivalent to the input in every model.  Checked:
   - the loop-exit shape [exists s. len s = c /\ forall q. 0 <= q < len s =>
     s[q] = a + q] is rewritten with no element part left, and the rewritten
     question has the answer the original must have (valid under [c >= 0],
     refuted without it), as an implication, after negation normal form and
     with an inner existential whose variable the condition reads;
   - a condition that does not define the element ([s[q] > q]) is rewritten
     too, and the rewritten valid question is not refuted;
   - at literal lengths the rewritten question gets the answer worked out by
     hand, and the original, where Z3 decides it, the same;
   - it declines (the sequence stays, the formula is returned physically) where
     the rewrite would not be exact: two conditions on the elements that no one
     element meets, a read outside any guard, a guard reading one past the end,
     a read at another index, the existential at negative polarity, and an
     element read outside the universal. *)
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
let rw phi = Evaluator.eliminate_pointwise_defined_sequences ~valid phi
let int = T_int.SInt
let seq = T_seq.SSeq int
let s = Ident.Tvar "pw_s"
let st = Term.mk_var s seq
let c = Term.mk_var (Ident.Tvar "pw_c") int
let a = Term.mk_var (Ident.Tvar "pw_a") int
let q = Ident.Tvar "pw_q"
let qt = Term.mk_var q int
let len = T_seq.mk_len int st
let nth i = T_seq.mk_nth int st i
let i k = T_int.mk_int (Z.of_int k)
let ( &&& ) x y = Formula.and_of [ x; y ]
let mentions_s phi = Set.mem (Formula.tvs_of phi) s

let mentions_nth phi =
  Set.exists (Formula.funsyms_of phi) ~f:(function
    | T_seq.SqNth _ -> true
    | _ -> false)

(* [forall q. lo_q /\ hi_q => body(s[q])] *)
let guard ?(hi_q = Formula.lt qt len) ?(idx = qt) body =
  Formula.mk_forall
    [ (q, int) ]
    (Formula.mk_imply
       (Formula.geq qt (T_int.zero ()) &&& hi_q)
       (body (nth idx)))

let ex body = Formula.mk_exists [ (s, seq) ] body
let defn e = Formula.eq e (T_int.mk_add a qt)

let () =
  (* the loop-exit shape *)
  let exit_ = ex (Formula.eq c len &&& guard defn) in
  let goal = Formula.mk_imply (Formula.geq c (T_int.zero ())) exit_ in
  let r, k = rw goal in
  check "exit: one elimination" (k = 1);
  check "exit: the sequence is eliminated" (not (mentions_s r));
  check "exit: no element read is left" (not (mentions_nth r));
  check "exit: the rewritten question is valid" (valid r);
  let r, k = rw exit_ in
  check "exit, unconditioned: eliminated" (k = 1 && not (mentions_s r));
  check "exit, unconditioned: refuted" (Stdlib.( = ) (answer r) `Invalid);
  let nnf = Formula.nnf_of goal in
  let r, k = rw nnf in
  check "exit, nnf: eliminated" (k = 1 && not (mentions_s r));
  check "exit, nnf: valid" (valid r);
  (* an inner existential between the sequence and its condition, whose
     variable the condition reads (Thrust's nested binders) *)
  let t = Ident.Tvar "pw_t" in
  let tt = Term.mk_var t int in
  let nested =
    Formula.mk_imply
      (Formula.geq c (T_int.zero ()))
      (ex
         (Formula.mk_exists
            [ (t, int) ]
            (Formula.eq tt a &&& Formula.eq c len
            &&& guard (fun e -> Formula.eq e (T_int.mk_add tt qt)))))
  in
  let r, k = rw nested in
  check "inner existential: eliminated" (k = 1 && not (mentions_s r));
  check "inner existential: no element read is left" (not (mentions_nth r));
  check "inner existential: valid" (valid r);
  (* a condition that does not define the element *)
  let gt e = Formula.gt e qt in
  let goal =
    Formula.mk_imply
      (Formula.geq c (T_int.zero ()))
      (ex (Formula.eq c len &&& guard gt))
  in
  let r, k = rw goal in
  check "s[q] > q: eliminated" (k = 1 && not (mentions_s r));
  check "s[q] > q: not refuted" (Stdlib.( <> ) (answer r) `Invalid);
  (* literal lengths: the original is decided too, and the answers agree *)
  List.iter [ 0; 1; 2; 3 ] ~f:(fun k ->
      let phi =
        Formula.mk_imply
          (Formula.eq a (i 7))
          (ex
             (Formula.eq len (i k)
             &&& guard (fun e ->
                 Formula.eq e (T_int.mk_add a qt)
                 &&& Formula.geq e (i (7 + k - 1)))))
      in
      let r, n = rw phi in
      check
        (sprintf "literal length %d: eliminated" k)
        (n = 1 && not (mentions_s r));
      (* by hand: the elements are 7, 8, ..., and all are >= 7 + k - 1 only
         when k <= 1 *)
      let expected = if k <= 1 then `Valid else `Invalid in
      let x = answer phi and y = answer r in
      check
        (sprintf "literal length %d: the rewritten answer" k)
        (Stdlib.( = ) y expected);
      check
        (sprintf "literal length %d: the original does not disagree" k)
        (Stdlib.( = ) x `Undecided || Stdlib.( = ) x expected));
  (* declines *)
  let declined label phi =
    let r, n = rw phi in
    check (label ^ ": declined") (n = 0 && phys_equal r phi)
  in
  declined "two conditions no one element meets"
    (ex
       (Formula.eq len (i 1)
       &&& guard (fun e -> Formula.eq e (i 0))
       &&& guard (fun e -> Formula.eq e (i 1))));
  declined "a read outside any guard"
    (ex
       (Formula.eq len (i 0)
       &&& Formula.mk_forall [ (q, int) ] (Formula.eq (nth qt) (i 5))));
  declined "a guard reading one past the end"
    (ex
       (Formula.eq len c
       &&& guard ~hi_q:(Formula.mk_atom (T_int.mk_leq qt len)) defn));
  declined "a read at another index"
    (ex (Formula.eq len c &&& guard ~idx:(T_int.mk_add qt (i 1)) defn));
  declined "negative polarity"
    (Formula.mk_imply
       (ex (Formula.eq c len &&& guard defn))
       (Formula.geq c (T_int.zero ())));
  declined "an element read outside the universal"
    (ex (Formula.eq c len &&& guard defn &&& Formula.eq (nth (i 0)) a));
  (* Each local witness belongs to a different conjunct. Merging the reads
     must keep both witnesses in scope and must preserve truth and falsity. *)
  List.iter
    [ (0, true); (1, false) ]
    ~f:(fun (right, expected) ->
      let av = Ident.Tvar "pw_branch_a" in
      let bv = Ident.Tvar "pw_branch_b" in
      let witness v value =
        let vt = Term.mk_var v int in
        Formula.mk_exists
          [ (v, int) ]
          (Formula.eq vt (i value) &&& guard (fun e -> Formula.eq e vt))
      in
      let phi =
        ex (Formula.eq len (i 1) &&& witness av 0 &&& witness bv right)
      in
      let r, k =
        Evaluator.eliminate_pointwise_defined_sequences ~merge_universals:true
          ~valid phi
      in
      let label = sprintf "sibling witness %d" right in
      check (label ^ ": eliminated") (k = 1 && not (mentions_s r));
      check (label ^ ": stays closed") (Set.is_empty (Formula.tvs_of r));
      check
        (label ^ ": truth preserved")
        (valid (if expected then r else Formula.negate r)));
  let av = Ident.Tvar "pw_shared_a" and bv = Ident.Tvar "pw_shared_b" in
  let at = Term.mk_var av int and bt = Term.mk_var bv int in
  let shared =
    ex
      (Formula.mk_exists
         [ (av, int); (bv, int) ]
         (Formula.eq len (i 1)
         &&& Formula.eq at (i 0)
         &&& Formula.eq bt (i 0)
         &&& guard (fun e -> Formula.eq e at)
         &&& guard (fun e -> Formula.eq e bt)))
  in
  let r, k =
    Evaluator.eliminate_pointwise_defined_sequences ~merge_universals:true
      ~valid shared
  in
  check "shared witnesses: eliminated" (k = 1 && not (mentions_s r));
  check "shared witnesses: stays closed" (Set.is_empty (Formula.tvs_of r));
  check "shared witnesses: valid" (valid r);
  let shadow =
    ex
      (Formula.eq len (i 1)
      &&& Formula.mk_exists
            [ (Ident.Tvar "pw_a", int) ]
            (Formula.eq a (i 0) &&& guard (fun e -> Formula.eq e a))
      &&& guard (fun e -> Formula.eq e a))
  in
  let r, k =
    Evaluator.eliminate_pointwise_defined_sequences ~merge_universals:true
      ~valid shadow
  in
  check "shadowed witness: eliminated" (k = 1 && not (mentions_s r));
  check "shadowed witness: no new free names"
    (Set.is_subset (Formula.tvs_of r) ~of_:(Formula.tvs_of shadow));
  check "shadowed witness: preserves the free parameter"
    (valid (Formula.mk_iff r (Formula.eq a (i 0))));
  printf "pointwise_sequence_existentials: %d ok, %d failed\n" !passed !failed;
  if !failed > 0 then exit 1
