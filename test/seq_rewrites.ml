(* The sequence rewrites of [Evaluator], each held to two properties: the output
   means the same as the input (asked of Z3), and the output has the SHAPE the
   rewrite promises -- a folded read is gone, a read that must not fold is still
   there, a normalised store is in the expected order.

   Equivalence alone cannot pin a rewrite: the identity function is equivalent
   to its input and folds nothing, so a rewrite switched off passes every
   equivalence check.  The shape checks are what fail then.  And shape alone
   cannot pin one either: folding an out-of-range read to the neighbouring
   element removes the read and is wrong.  So both are asked of every case.

   What an out-of-range [seq.nth] is decides most of this: the theory leaves
   it open, and both z3 and cvc5 give it a value per (sequence, index), so a
   rewrite that replaces one out-of-range read by another, or by an element,
   differs from the original in some model.  No benchmark can state any of this
   -- an input records a problem, not the terms a simplification builds from
   it -- so the formulas are built directly.

   Build and run with
     dune build test/seq_rewrites.exe && ./_build/default/test/seq_rewrites.exe
   Expected output: "N ok, 0 violations, M undecided". *)
open Core
open Ast
open Ast.LogicOld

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

(* the two formulas agree in every model *)
let equivalent what phi phi' =
  match
    Z3Smt.Z3interface.check_sat ~timeout:(Some 5000) ~id:None fenv
      [ Formula.mk_neg (Formula.mk_iff phi phi') ]
  with
  | `Unsat -> incr ok
  | `Sat _ ->
      violation "%s: not equivalent\n  %s\n  became %s" what
        (Formula.str_of phi) (Formula.str_of phi')
  | _ ->
      incr undecided;
      printf "UNDECIDED (%s): %s\n" what (Formula.str_of phi)

(* how many subterms (embedded formulas included) satisfy [p] *)
let count p phi =
  let n = ref 0 in
  ignore
    (Formula.map_term phi ~f:(fun t ->
         if p t then incr n;
         t));
  !n

let is_nth = function Term.FunApp (T_seq.SqNth _, _, _) -> true | _ -> false

let is_store = function
  | Term.FunApp (T_seq.SqStore _, _, _) -> true
  | _ -> false

let is_extract = function
  | Term.FunApp (T_seq.SqExtract _, _, _) -> true
  | _ -> false

let is_nth_of_store = function
  | Term.FunApp (T_seq.SqNth _, [ Term.FunApp (T_seq.SqStore _, _, _); _ ], _)
    ->
      true
  | _ -> false

let is_nth_of_concat = function
  | Term.FunApp (T_seq.SqNth _, [ Term.FunApp (T_seq.SqConcat _, _, _); _ ], _)
    ->
      true
  | _ -> false

(* does a sequence-sorted equality or disequality remain? *)
let seq_eqs phi =
  let pos, neg = Formula.atoms_of phi in
  Set.count (Set.union pos neg) ~f:(function
    | Atom.App (Predicate.Psym T_bool.(Eq | Neq), [ t1; _ ], _) -> (
        match Term.sort_of t1 with T_seq.SSeq _ -> true | _ -> false)
    | _ -> false)

let int_seq = T_seq.SSeq T_int.SInt
let v name = Term.mk_var (Ident.Tvar name) T_int.SInt
let sv name = Term.mk_var (Ident.Tvar name) int_seq
let i n = T_int.mk_int (Z.of_int n)
let a = v "a"
let b = v "b"
let c = v "c"
let x = v "x"
let y = v "y"
let z = v "z"
let k = v "k"
let s = sv "s"
let t = sv "t"
let cat = T_seq.mk_concat T_int.SInt
let unit_ = T_seq.mk_unit T_int.SInt
let nth = T_seq.mk_nth T_int.SInt
let len = T_seq.mk_len T_int.SInt
let store = T_seq.mk_store T_int.SInt
let extract = T_seq.mk_extract T_int.SInt
let lit3 = cat (unit_ a) (cat (unit_ b) (unit_ c))
let lit3l = cat (cat (unit_ a) (unit_ b)) (unit_ c)

(* [simplify] on [phi]: equivalent, and [shape] holds of the result *)
let simplifies what phi shape =
  let phi' = Evaluator.simplify phi in
  equivalent what phi phi';
  check
    (sprintf "%s: shape\n  %s\n  became %s" what (Formula.str_of phi)
       (Formula.str_of phi'))
    (shape phi')

let no_nth phi = count is_nth phi = 0
let has_nth phi = count is_nth phi > 0

let literal_reads () =
  simplifies "in-range read of a right-nested literal"
    (Formula.eq (nth lit3 (i 1)) x)
    no_nth;
  simplifies "in-range read of a left-nested literal"
    (Formula.eq (nth lit3l (i 2)) x)
    no_nth;
  simplifies "read inside a literal prefix, symbolic tail"
    (Formula.eq (nth (cat (unit_ a) s) (i 0)) x)
    no_nth;
  simplifies "read of a store at a literal index into a literal"
    (Formula.eq (nth (store lit3 (i 1) y) (i 1)) x)
    (fun phi -> no_nth phi && count is_store phi = 0);
  simplifies "read of a store at a symbolic index, literal prefix"
    (Formula.eq (nth (store (cat (unit_ a) s) y z) (i 0)) x)
    no_nth;
  simplifies "in-range literal read under a binder"
    (Formula.forall
       [ (Ident.Tvar "a", T_int.SInt) ]
       (Formula.eq (nth (cat (unit_ a) (unit_ b)) (i 0)) a))
    no_nth;
  (* must not fold *)
  simplifies "read one past the end of a literal"
    (Formula.eq (nth lit3 (i 3)) x)
    has_nth;
  simplifies "read before the start of a literal"
    (Formula.eq (nth lit3 (i (-1))) x)
    has_nth;
  simplifies "read of a unit past its end"
    (Formula.eq (nth (unit_ a) (i 1)) x)
    has_nth;
  simplifies "read behind a symbolic-length prefix"
    (Formula.eq (nth (cat s (unit_ a)) (i 0)) x)
    has_nth;
  simplifies "read at a bound index"
    (Formula.forall
       [ (Ident.Tvar "k", T_int.SInt) ]
       (Formula.mk_imply
          (Formula.and_of [ Formula.leq (i 0) k; Formula.lt k (i 3) ])
          (Formula.geq (nth lit3 k) x)))
    has_nth;
  simplifies "length of a literal"
    (Formula.eq (len lit3) x)
    (fun phi ->
      count
        (function Term.FunApp (T_seq.SqLen _, _, _) -> true | _ -> false)
        phi
      = 0)

let literal_slices () =
  let no_extract phi = count is_extract phi = 0 in
  simplifies "slice truncated at the end"
    (Formula.eq (extract lit3 (i 1) (i 5)) t)
    no_extract;
  simplifies "slice from the start"
    (Formula.eq (extract lit3 (i 0) (i 2)) t)
    no_extract;
  simplifies "slice at the end offset is empty"
    (Formula.eq (extract lit3 (i 3) (i 1)) t)
    no_extract;
  simplifies "slice at a negative offset is empty"
    (Formula.eq (extract lit3 (i (-1)) (i 2)) t)
    no_extract;
  simplifies "slice of a variable is left alone"
    (Formula.eq (extract s (i 0) (i 2)) t)
    (fun phi -> count is_extract phi = 1)

let store_normalisation () =
  let stores n phi = count is_store phi = n in
  simplifies "literal store pushed into a literal"
    (Formula.eq (store lit3 (i 1) x) t)
    (stores 0);
  simplifies "literal store past the end is the identity"
    (Formula.eq (store lit3 (i 5) x) t)
    (stores 0);
  simplifies "literal store before the start is the identity"
    (Formula.eq (store lit3 (i (-1)) x) t)
    (stores 0);
  simplifies "literal store past a literal prefix lands in the tail"
    (Formula.eq (store (cat (unit_ a) s) (i 2) x) t)
    (fun phi ->
      stores 1 phi
      && count
           (function
             | Term.FunApp
                 ( T_seq.SqStore _,
                   [
                     Term.Var (Ident.Tvar "s", _, _);
                     Term.FunApp (T_int.Int m, [], _);
                     _;
                   ],
                   _ ) ->
                 Z.equal m Z.one
             | _ -> false)
           phi
         = 1);
  simplifies "store over a store at the same literal index"
    (Formula.eq (store (store s (i 1) x) (i 1) y) t)
    (stores 1);
  simplifies "store over a store at the same symbolic index"
    (Formula.eq (store (store s k x) k y) t)
    (stores 1);
  simplifies "storing back a position's own element"
    (Formula.eq (store s k (nth s k)) t)
    (stores 0);
  simplifies "storing another sequence's element is left alone"
    (Formula.eq (store s k (nth t k)) (sv "u"))
    (stores 1);
  simplifies "stores at distinct literal indices ordered"
    (Formula.eq (store (store s (i 2) x) (i 1) y) t)
    (fun phi ->
      Stdlib.( = ) phi (Formula.eq (store (store s (i 1) y) (i 2) x) t));
  simplifies "stores at distinct symbolic indices are left alone"
    (Formula.eq (store (store s k x) y z) t)
    (stores 2)

let literal_equality () =
  simplifies "unit equality is element equality"
    (Formula.eq (unit_ a) (unit_ b))
    (fun phi -> seq_eqs phi = 0 && no_nth phi);
  simplifies "unit disequality is element disequality"
    (Formula.neq (unit_ a) (unit_ b))
    (fun phi -> seq_eqs phi = 0);
  simplifies "literals of different lengths are unequal"
    (Formula.eq lit3 (cat (unit_ a) (unit_ b)))
    Formula.is_false;
  simplifies "literals of different lengths are distinct"
    (Formula.neq lit3 (cat (unit_ a) (unit_ b)))
    Formula.is_true;
  simplifies "equal-length literals decompose"
    (Formula.eq (cat (unit_ a) (unit_ b)) (cat (unit_ c) (unit_ x)))
    (fun phi -> seq_eqs phi = 0);
  simplifies "a literal equals its reassociation" (Formula.eq lit3 lit3l)
    Formula.is_true;
  simplifies "lengths differ through a symbolic store"
    (Formula.eq (store lit3 k x) (unit_ a))
    Formula.is_false;
  simplifies "a variable against a literal is left alone"
    (Formula.eq s (unit_ a))
    (fun phi -> seq_eqs phi = 1)

(* [seq_len_of] computes a length only from a sequence's own structure *)
let seq_len () =
  let is n t = Option.equal Z.equal (Evaluator.seq_len_of t) n in
  check "length of empty" (is (Some Z.zero) (T_seq.mk_empty T_int.SInt));
  check "length of a literal" (is (Some (Z.of_int 3)) lit3);
  check "length of a store keeps the base's"
    (is (Some (Z.of_int 3)) (store lit3 k x));
  check "length of a variable is unknown" (is None s);
  check "length of a concat with a variable is unknown"
    (is None (cat (unit_ a) s));
  check "length of an extract is unknown" (is None (extract lit3 (i 0) (i 1)))

(* Read over write under the clause's own hypotheses.  [entails] is asked of
   Z3, as the preprocessor does. *)
let read_over_write () =
  let entails assumptions goal =
    match
      Z3Smt.Z3interface.check_valid ~timeout:(Some 5000) ~id:None fenv
        (Formula.mk_imply assumptions goal)
    with
    | `Valid -> true
    | _ -> false
  in
  let rw = Evaluator.rewrite_seq_read_over_write ~entails in
  (* the range is stated by the other disjuncts *)
  let phi =
    Formula.or_of
      [
        Formula.lt k (i 0);
        Formula.geq k (len s);
        Formula.eq (nth (store s y x) k) z;
      ]
  in
  let phi' = rw phi in
  equivalent "read over write, range in the clause" phi phi';
  check "read over write, range in the clause: the redex is gone"
    (count is_nth_of_store phi' = 0);
  (* no range hypothesis: left alone *)
  (* [rw] rebuilds the formula even when it rewrites nothing, so "left alone"
     is asked as: the redex is still there *)
  let phi = Formula.eq (nth (store s y x) k) z in
  check "read over write, no range: redex kept"
    (count is_nth_of_store (rw phi) = 1);
  (* the hypothesis is outside a binder over the read index: left alone *)
  let phi =
    Formula.or_of
      [
        Formula.lt k (i 0);
        Formula.geq k (len s);
        Formula.exists
          [ (Ident.Tvar "k", T_int.SInt) ]
          (Formula.eq (nth (store s y x) k) z);
      ]
  in
  check "read over write, read under a binder: redex kept"
    (count is_nth_of_store (rw phi) = 1)

(* Read over concatenation: exact, one application, the out-of-range read kept
   as the third branch *)
let read_over_concat () =
  let rw = Evaluator.rewrite_seq_read_over_concat in
  List.iter
    [
      ("two variables", Formula.eq (nth (cat s t) y) x, 1);
      ("variable and unit", Formula.eq (nth (cat s (unit_ z)) y) z, 1);
      ("nested", Formula.eq (nth (cat (cat s t) (unit_ z)) y) x, 2);
    ]
    ~f:(fun (what, phi, kept) ->
      let phi' = rw phi in
      equivalent ("read over concat, " ^ what) phi phi';
      (* the reads of a concatenation left are the kept out-of-range branches,
         one per concatenation the split went through *)
      check
        (sprintf "read over concat, %s: %d kept read(s), found %d" what kept
           (count is_nth_of_concat phi'))
        (count is_nth_of_concat phi' = kept))

(* An existential over a sequence read only through its length becomes one
   over an integer *)
let seq_existentials () =
  let seq_binders phi =
    let rec go = function
      | Formula.Bind (_, senv, phi1, _) ->
          List.count senv ~f:(fun (_, s) ->
              match s with T_seq.SSeq _ -> true | _ -> false)
          + go phi1
      | Formula.UnaryOp (_, phi1, _) -> go phi1
      | Formula.BinaryOp (_, p1, p2, _) -> go p1 + go p2
      | _ -> 0
    in
    go phi
  in
  let bound = sv "w" in
  let ex body = Formula.exists [ (Ident.Tvar "w", int_seq) ] body in
  let phi = ex (Formula.eq (len bound) (T_int.mk_add x (i 1))) in
  let phi' = Evaluator.elim_seq_existentials phi in
  equivalent "sequence existential, length only" phi phi';
  check "sequence existential, length only: binder gone" (seq_binders phi' = 0);
  let phi =
    ex
      (Formula.and_of
         [
           Formula.geq (len bound) (i 1);
           Formula.eq (nth bound (T_int.mk_sub (len bound) (i 1))) y;
         ])
  in
  let phi' = Evaluator.elim_seq_existentials phi in
  equivalent "sequence existential, last element, non-empty" phi phi';
  check "sequence existential, last element: binder gone" (seq_binders phi' = 0);
  (* at length 0 the last read is the open [nth empty (-1)], one value per
     model: eliminating it as a free choice is not exact, and z3 decides this
     instance *)
  let phi =
    ex
      (Formula.and_of
         [
           Formula.eq (len bound) (i 0);
           Formula.eq (nth bound (T_int.mk_sub (len bound) (i 1))) y;
         ])
  in
  let phi' = Evaluator.elim_seq_existentials phi in
  equivalent "sequence existential, last element, empty" phi phi';
  check "sequence existential, last element, empty: binder gone"
    (seq_binders phi' = 0);
  (* a read at an arbitrary index says more than the length: left alone *)
  let phi = ex (Formula.eq (nth bound (i 0)) y) in
  check "sequence existential, arbitrary read: unchanged"
    (Stdlib.( == ) (Evaluator.elim_seq_existentials phi) phi
    || seq_binders (Evaluator.elim_seq_existentials phi) = 1)

let sequence_scope_checks () =
  let answer phi =
    match
      Z3Smt.Z3interface.check_sat ~timeout:(Some 5000) ~id:None fenv [ phi ]
    with
    | `Sat _ -> `Sat
    | `Unsat -> `Unsat
    | _ -> `Undecided
  in
  let scope = "#sequence_length_collision_" in
  let free = Ident.Tvar (scope ^ "0") in
  let value = Term.mk_var free T_int.SInt in
  let seq = Ident.Tvar "scope_length_sequence" in
  let sequence = Term.mk_var seq int_seq in
  let original =
    Formula.exists [ (seq, int_seq) ] (Formula.eq (len sequence) value)
  in
  let rewrite phi =
    Ident.with_replayed_fresh_names ~scope (fun () ->
        Evaluator.elim_seq_existentials phi)
  in
  let repaired = rewrite original in
  let negative phi = Formula.subst (Map.Poly.singleton free (i (-1))) phi in
  check "sequence length scope: negative original is impossible"
    (Poly.equal (answer (negative original)) `Unsat);
  check "sequence length scope: repaired negative remains impossible"
    (Poly.equal (answer (negative repaired)) `Unsat);
  let mutant =
    Formula.exists
      [ (free, T_int.SInt) ]
      (Formula.and_of [ Formula.geq value (i 0); Formula.eq value value ])
  in
  check "sequence length scope: captured mutation accepts negative free input"
    (Poly.equal (answer (negative mutant)) `Sat);
  equivalent "sequence length scope: arithmetic oracle" repaired
    (Formula.geq value (i 0));
  check "sequence length scope: free input remains free"
    (Set.mem (Formula.fvs_of repaired) free);
  let independent = Ident.Tvar "scope_length_independent" in
  let clean =
    Formula.subst
      (Map.Poly.singleton free (Term.mk_var independent T_int.SInt))
      original
  in
  let clean_output = rewrite clean in
  check "sequence length scope: ordinary first draw retained"
    (match clean_output with
    | Formula.Bind (Formula.Exists, (n, _) :: _, _, _) ->
        Ident.tvar_equal n free
    | _ -> false);
  equivalent "sequence length scope: ordinary arithmetic oracle" clean_output
    (Formula.geq (Term.mk_var independent T_int.SInt) (i 0));
  let last_scope = "#sequence_last_collision_" in
  let last_input = Ident.Tvar (last_scope ^ "1") in
  let last_value = Term.mk_var last_input T_int.SInt in
  let body =
    Formula.and_of
      [
        Formula.eq (len sequence) (i 1);
        Formula.eq (nth sequence (T_int.mk_sub (len sequence) (i 1))) last_value;
        Formula.lt last_value (i 0);
      ]
  in
  let last_original = Formula.exists [ (seq, int_seq) ] body in
  let last_repaired =
    Ident.with_replayed_fresh_names ~scope:last_scope (fun () ->
        Evaluator.elim_seq_existentials last_original)
  in
  equivalent "sequence last scope: independent sign oracle" last_repaired
    (Formula.lt last_value (i 0));
  check "sequence last scope: last input remains free"
    (Set.mem (Formula.fvs_of last_repaired) last_input);
  check "sequence last scope: explicit negative singleton witness"
    (Poly.equal
       (answer
          (Formula.subst
             (Map.Poly.of_alist_exn
                [ (seq, unit_ (i (-1))); (last_input, i (-1)) ])
             body))
       `Sat);
  let nested_index = Ident.Tvar "scope_nested_index" in
  let nested =
    Formula.forall
      [ (nested_index, T_int.SInt) ]
      (Formula.or_of
         [
           Formula.neq (Term.mk_var nested_index T_int.SInt) (i 0);
           Formula.eq (len sequence) value;
         ])
  in
  let nested_original = Formula.exists [ (seq, int_seq) ] nested in
  let nested_repaired = rewrite nested_original in
  check "sequence nested scope: original existential retained"
    (Poly.equal nested_original nested_repaired);
  check "sequence nested scope: sequence does not escape as a free variable"
    (not (Set.mem (Formula.fvs_of nested_repaired) seq));
  let zero_witness =
    Formula.subst
      (Map.Poly.of_alist_exn [ (seq, T_seq.mk_empty T_int.SInt); (free, i 0) ])
      nested
  in
  check "sequence nested scope: explicit empty witness at zero"
    (Poly.equal (answer (Formula.mk_neg zero_witness)) `Unsat);
  let n = Ident.Tvar "scope_old_nested_length" in
  let old_mutant =
    Formula.exists
      [ (n, T_int.SInt) ]
      (Formula.and_of [ Formula.geq (Term.mk_var n T_int.SInt) (i 0); nested ])
  in
  let bad_instance =
    Formula.subst
      (Map.Poly.of_alist_exn [ (seq, unit_ (i 1)); (free, i 0) ])
      old_mutant
  in
  check "sequence nested scope: old mutation rejects a valid outer witness"
    (Poly.equal (answer bad_instance) `Unsat);
  let empty = T_seq.mk_empty T_int.SInt in
  let shadow_case label body =
    (* Keep the explicit outer binder so this fixture reaches the sequence
       pass even though its only same-named reads are locally shadowed. *)
    let original = Formula.mk_exists [ (seq, int_seq) ] body in
    let repaired = rewrite original in
    (* Lower lets only after the sequence pass being tested: the native
       encoder rejects LetTerm, while this lowering respects its binder. *)
    check
      (label ^ ": original is impossible")
      (Poly.equal (answer (Formula.elim_let original)) `Unsat);
    check
      (label ^ ": repaired remains impossible")
      (Poly.equal (answer (Formula.elim_let repaired)) `Unsat);
    check
      (label ^ ": shadowed read stays in its original scope")
      (match repaired with
      | Formula.Bind (Formula.Exists, _, body', _) ->
          List.exists (Formula.conjuncts_list_of body') ~f:(Poly.equal body)
      | _ -> false)
  in
  let shadow_lambda =
    T_array.mk_lambda (seq, int_seq) T_int.SInt (len sequence)
  in
  shadow_case "sequence lambda shadow"
    (Formula.eq
       (T_array.mk_select int_seq T_int.SInt shadow_lambda empty)
       (i 1));
  let shadow_let = Term.mk_let_term seq int_seq empty (len sequence) in
  shadow_case "sequence let shadow below an application"
    (Formula.eq (T_int.mk_add shadow_let (i 0)) (i 1));
  let n = Ident.Tvar "scope_old_shadowed_length" in
  let nt = Term.mk_var n T_int.SInt in
  let shadow_mutant =
    Formula.exists
      [ (n, T_int.SInt) ]
      (Formula.and_of [ Formula.geq nt (i 0); Formula.eq nt (i 1) ])
  in
  check "sequence shadow: consumed inner read creates a false witness"
    (Poly.equal (answer shadow_mutant) `Sat)

let () =
  if Array.exists (Sys.get_argv ()) ~f:(String.equal "--scope-only") then (
    sequence_scope_checks ();
    printf "%d ok, %d violations, %d undecided\n" !ok !bad !undecided;
    exit (if !bad = 0 && !undecided = 0 then 0 else 1));
  sequence_scope_checks ();
  literal_reads ();
  literal_slices ();
  store_normalisation ();
  literal_equality ();
  seq_len ();
  read_over_write ();
  read_over_concat ();
  seq_existentials ();
  printf "%d ok, %d violations, %d undecided\n" !ok !bad !undecided;
  if !bad > 0 then exit 1
