(* [Evaluator.abstract_out_of_range_reads]: a read of a sequence whose length
   its structure fixes, at a literal index outside it, replaced by a fresh
   variable of the element sort.  Held to:
   - exactness: on formulas whose original Z3 decides (small indices), the
     original and the rewrite have the same satisfiability and the same
     validity;
   - shape: the rewrite leaves no read, and the formula is returned
     unchanged (physically) where a condition fails -- a read with a symbolic
     argument, an in-range read, two different sequences read at one index,
     a binder;
   - the motivating question, [len (nth (unit (unit a)) 2241) > 2241]'s
     negation, which Z3 does not return on within 30 s when asked as it is,
     is decided by the rewrite within the budget;
   - a mutant that gives every read the same variable is caught by the
     exactness check, so the check can fail.

   [Evaluator.abstract_out_of_range_reads_guarded], the same rewrite for a
   formula with binders, is held to validity agreement against the original
   on small indices (a bound index meeting the replaced point included).
   Its optional length reduction introduces a nonnegative-length premise,
   preserving validity rather than satisfiability; a negative-length control
   distinguishes the two contracts. It is also held to leaving no
   read of a replaced sequence at its literal index, to declining where its conditions fail, to
   deciding the captured shape at index 15215, and to catching a mutant that
   drops the guards.

   Build and run with
     dune build test/oor_reads.exe && ./_build/default/test/oor_reads.exe
   Expected output ends with "N ok, 0 violations". *)
open Core
open Ast
open Ast.LogicOld

(* As in the tool, Z3's [unsat] on a question over sequences of sequences is
   read only when cvc5 confirms it (Z3's sequence theory has answered [unsat]
   to satisfiable such questions); referencing [Cvc5Validity] links it, and
   its initialisation installs that confirmer.  Without it every such [unsat]
   is undecided here though the tool decides it. *)
let () = ignore (Cvc5.Cvc5Validity.nested_seq_ms : int)

let fenv = Map.Poly.empty
let ok = ref 0
let bad = ref 0

let check what cond =
  if cond then incr ok
  else (
    incr bad;
    printf "VIOLATION: %s\n%!" what)

let isort = T_int.SInt
let sisort = T_seq.SSeq T_int.SInt
let v name = Term.mk_var (Ident.Tvar name) isort
let i n = T_int.mk_int (Z.of_int n)
let a = v "a"
let b = v "b"
let x = v "x"
let j = v "j"
let s = Term.mk_var (Ident.Tvar "s") sisort
let unit_ = T_seq.mk_unit isort
let nth = T_seq.mk_nth isort
let nth_s = T_seq.mk_nth sisort
let len_i = T_seq.mk_len isort
let unit_s = T_seq.mk_unit sisort

let sat_of phi =
  match Z3Smt.Z3interface.check_sat ~timeout:(Some 5000) ~id:None fenv [ phi ] with
  | `Sat _ -> Some true
  | `Unsat -> Some false
  | _ -> None

(* satisfiability of [phi] and of its negation agree with [phi']'s, wherever
   Z3 decides the original *)
let agrees what phi phi' =
  List.iter
    [ ("sat", Fn.id); ("valid", fun p -> Formula.mk_neg p) ]
    ~f:(fun (tag, f) ->
      match (sat_of (f phi), sat_of (f phi')) with
      | Some r, Some r' ->
          check
            (sprintf "%s (%s): original %b, rewrite %b\n  %s\n  %s" what tag r r'
               (Formula.str_of phi) (Formula.str_of phi'))
            (Bool.equal r r')
      | None, _ -> printf "UNDECIDED original (%s %s)\n" what tag
      | Some _, None ->
          check (sprintf "%s (%s): rewrite undecided" what tag) false)

let count_nth phi =
  let n = ref 0 in
  ignore
    (Formula.map_term phi ~f:(fun t ->
         (match t with Term.FunApp (T_seq.SqNth _, _, _) -> incr n | _ -> ());
         t));
  !n

let rewritten what phi =
  let phi' = Evaluator.abstract_out_of_range_reads phi in
  check (sprintf "%s: no read left in %s" what (Formula.str_of phi')) (count_nth phi' = 0);
  agrees what phi phi'

let unchanged what phi =
  check
    (sprintf "%s: left as it is" what)
    (phys_equal (Evaluator.abstract_out_of_range_reads phi) phi)

let r1 = nth (unit_ a) (i 5)
let r2 = nth (unit_ a) (i 7)

let cases () =
  (* A Boolean scalar may be spelled as a nullary predicate. The old
     term-only freshness gate gave its spelling to the read variable and
     turned this invalid question into a tautology. *)
  let occupied = Ident.Tvar "#oor0_0" in
  let alias =
    Formula.mk_atom (Atom.mk_pvar_app (Ident.tvar_to_pvar occupied) [] [])
  in
  let read = T_seq.mk_nth T_bool.SBool (T_seq.mk_empty T_bool.SBool) (i 0) in
  let original = Formula.mk_iff (Formula.of_bool_term read) alias in
  let mutant =
    Formula.mk_iff (Formula.of_bool_term (Term.mk_var occupied T_bool.SBool)) alias
  in
  let is_invalid phi =
    match Z3Smt.Z3interface.check_valid ~timeout:(Some 5000)
            ~fresh_solver:true ~id:None fenv phi with
    | `Invalid _ -> true | _ -> false
  in
  check "Bool alias collision original is invalid" (is_invalid original);
  check "Bool alias collision old mutant is valid"
    (match Z3Smt.Z3interface.check_valid ~timeout:(Some 5000)
             ~fresh_solver:true ~id:None fenv mutant with
     | `Valid -> true | _ -> false);
  let repaired = Evaluator.abstract_out_of_range_reads original in
  check "Bool alias collision abstraction reserves occupied spelling"
    (Set.mem (Formula.tvs_of repaired) (Ident.Tvar "#oor0_0_1"));
  check "Bool alias collision repaired form remains invalid" (is_invalid repaired);
  check "Bool alias collision read is still abstracted" (count_nth repaired = 0);
  rewritten "two reads, distinct indices, equal" (Formula.eq r1 r2);
  rewritten "one read compared with itself" (Formula.eq r1 r1);
  rewritten "a read against a variable" (Formula.eq r1 x);
  rewritten "a read at a negative index" (Formula.eq (nth (unit_ a) (i (-1))) (i 3));
  rewritten "a read past a two-element literal and a bound"
    (Formula.mk_and
       (Formula.geq (nth (T_seq.mk_concat isort (unit_ a) (unit_ b)) (i 2)) (i 0))
       (Formula.leq r2 (i 9)));
  let nested k =
    Formula.gt (i 0)
      (T_int.mk_sub (i k) (len_i (nth_s (unit_s (unit_ a)) (i k))))
  in
  rewritten "length of a nested read, small index" (nested 7);
  rewritten "length of a nested read is never negative"
    (Formula.geq (len_i (nth_s (unit_s (unit_ a)) (i 9))) (i 0));
  (* the motivating question, asked as validity with a 5 s budget *)
  let phi = Evaluator.abstract_out_of_range_reads (nested 2241) in
  let t0 = Time_float.now () in
  let r = Z3Smt.Z3interface.check_valid ~timeout:(Some 5000) ~id:None fenv phi in
  let secs = Time_float.Span.to_sec (Time_float.diff (Time_float.now ()) t0) in
  check
    (sprintf "index 2241: decided not valid within 3 s (%.2f s)" secs)
    ((match r with `Invalid _ -> true | _ -> false) && Float.(secs < 3.0));
  unchanged "an in-range read" (Formula.eq (nth (unit_ a) (i 0)) x);
  unchanged "a symbolic read beside" (Formula.eq r1 (nth s j));
  unchanged "two sequences at one index"
    (Formula.eq r1 (nth (unit_ b) (i 5)));
  unchanged "a read under a binder"
    (Formula.mk_forall [ (Ident.Tvar "a", isort) ] (Formula.eq r1 x));
  unchanged "no read" (Formula.eq a x);
  (* the mutant: every read the same variable *)
  let merged =
    Formula.map_term (Formula.eq r1 r2) ~f:(function
      | Term.FunApp (T_seq.SqNth _, _, _) -> Term.mk_var (Ident.Tvar "m") isort
      | t -> t)
  in
  let saved_bad = !bad in
  agrees "mutant, all reads merged (a disagreement here is expected)" (Formula.eq r1 r2) merged;
  let caught = !bad > saved_bad in
  bad := saved_bad;
  check "the merging mutant is caught" caught

(* [Evaluator.abstract_length_only_sequences]: validity agrees, the variable is
   gone, and a variable read otherwise is kept *)
let t_ = Term.mk_var (Ident.Tvar "t") sisort

let valid_of phi = Option.map (sat_of (Formula.mk_neg phi)) ~f:not

let agrees_valid what phi phi' =
  match (valid_of phi, valid_of phi') with
  | Some r, Some r' ->
      check
        (sprintf "%s: valid %b, rewrite %b\n  %s\n  %s" what r r'
           (Formula.str_of phi) (Formula.str_of phi'))
        (Bool.equal r r')
  | None, _ -> printf "UNDECIDED original (%s)\n" what
  | Some _, None -> check (sprintf "%s: rewrite undecided" what) false

let seq_gone phi =
  not (Set.exists (Formula.tvs_of phi) ~f:(fun (Ident.Tvar n) ->
      String.equal n "s" || String.equal n "t"))

let length_only () =
  let lens = len_i s and lent = len_i t_ in
  (* Reserving only input names is insufficient: these two candidates both
     used to allocate #len_s_1, merging independent sequence lengths. *)
  let s1 = Term.mk_var (Ident.Tvar "s_1") sisort in
  let u = v "#len_s" in
  let original =
    Formula.mk_imply (Formula.geq u (i 0)) (Formula.eq lens (len_i s1))
  in
  let shared = v "#len_s_1" in
  let mutant =
    Formula.mk_imply (Formula.geq shared (i 0))
      (Formula.mk_imply (Formula.geq u (i 0)) (Formula.eq shared shared))
  in
  check "length allocation collision original is invalid"
    (Option.equal Bool.equal (valid_of original) (Some false));
  check "length allocation collision old mutant is valid"
    (Option.equal Bool.equal (valid_of mutant) (Some true));
  let repaired = Evaluator.abstract_length_only_sequences original in
  check "length allocation collision repaired form remains invalid"
    (Option.equal Bool.equal (valid_of repaired) (Some false));
  check "length allocation reserves earlier generated names"
    (let names = Formula.tvs_of repaired in
     Set.mem names (Ident.Tvar "#len_s_1")
     && Set.mem names (Ident.Tvar "#len_s_1_1"));
  List.iter
    [ ("len s >= 0", Formula.geq lens (i 0));
      ("len s > 5", Formula.gt lens (i 5));
      ("len s = len t + 1 or len s <= len t",
        Formula.mk_or (Formula.eq lens (T_int.mk_add lent (i 1))) (Formula.leq lens lent));
      ("len s + len t >= 0 and x = x", Formula.mk_and (Formula.geq (T_int.mk_add lens lent) (i 0)) (Formula.eq x x)) ]
    ~f:(fun (what, phi) ->
      let phi' = Evaluator.abstract_length_only_sequences phi in
      check (sprintf "%s: sequences gone in %s" what (Formula.str_of phi')) (seq_gone phi');
      agrees_valid what phi phi');
  let kept = Formula.mk_and (Formula.gt lens (i 0)) (Formula.eq (nth s (i 0)) x) in
  check "a sequence also read is kept"
    (phys_equal (Evaluator.abstract_length_only_sequences kept) kept);
  (* the second motivating question: a free sequence longer than 20976 *)
  let big = Formula.gt lens (i 20976) in
  let phi = Evaluator.abstract_length_only_sequences big in
  let t0 = Time_float.now () in
  let r = Z3Smt.Z3interface.check_valid ~timeout:(Some 5000) ~id:None fenv phi in
  let secs = Time_float.Span.to_sec (Time_float.diff (Time_float.now ()) t0) in
  check (sprintf "len s > 20976: decided not valid within 3 s (%.2f s)" secs)
    ((match r with `Invalid _ -> true | _ -> false) && Float.(secs < 3.0));
  (* both rewrites in the order the evaluator applies them, large index *)
  let nested =
    Formula.gt (i 0) (T_int.mk_sub (i 20976) (len_i (nth_s (unit_s (unit_ a)) (i 20976))))
  in
  let phi =
    Evaluator.abstract_length_only_sequences (Evaluator.abstract_out_of_range_reads nested)
  in
  let t0 = Time_float.now () in
  let r = Z3Smt.Z3interface.check_valid ~timeout:(Some 5000) ~id:None fenv phi in
  let secs = Time_float.Span.to_sec (Time_float.diff (Time_float.now ()) t0) in
  check (sprintf "nested read at 20976: decided not valid within 3 s (%.2f s)" secs)
    ((match r with `Invalid _ -> true | _ -> false) && Float.(secs < 3.0));
  (* the mutant: no non-negativity premise *)
  let mutant =
    Formula.map_term (Formula.geq lens (i 0)) ~f:(function
      | Term.FunApp (T_seq.SqLen _, _, _) -> Term.mk_var (Ident.Tvar "n") isort
      | t -> t)
  in
  let saved_bad = !bad in
  agrees_valid "mutant without the premise (a disagreement here is expected)"
    (Formula.geq lens (i 0)) mutant;
  let caught = !bad > saved_bad in
  bad := saved_bad;
  check "the premise-dropping mutant is caught" caught

(* [Evaluator.abstract_out_of_range_reads_guarded]: a formula with binders *)
let guarded () =
  Atomic.set Evaluator.abstract_out_of_range_reads_under_binders true;
  let g = Evaluator.abstract_out_of_range_reads_guarded in
  let occupied = Ident.Tvar "#oorg0_0" in
  let alias =
    Formula.mk_atom (Atom.mk_pvar_app (Ident.tvar_to_pvar occupied) [] [])
  in
  let read = T_seq.mk_nth T_bool.SBool (T_seq.mk_empty T_bool.SBool) (i 0) in
  let bind body = Formula.mk_exists [Ident.Tvar "guarded_unused", isort] body in
  let original = bind (Formula.mk_iff (Formula.of_bool_term read) alias) in
  let mutant =
    bind (Formula.mk_iff
            (Formula.of_bool_term (Term.mk_var occupied T_bool.SBool)) alias)
  in
  check "guarded Bool alias collision original is invalid"
    (Option.equal Bool.equal (valid_of original) (Some false));
  check "guarded Bool alias collision old mutant is valid"
    (Option.equal Bool.equal (valid_of mutant) (Some true));
  let repaired = g original in
  check "guarded Bool alias reserves occupied spelling"
    (Set.mem (Formula.tvs_of repaired) (Ident.Tvar "#oorg0_0_1"));
  check "guarded Bool alias repaired form remains invalid"
    (Option.equal Bool.equal (valid_of repaired) (Some false));
  (* The replaced sequence must denote one point for the whole quantifier,
     including when its bound element uses a nullary Boolean alias. *)
  let bx = Ident.Tvar "guarded_source_bool" in
  let bound_alias = Formula.mk_atom (Atom.mk_pvar_app (Ident.tvar_to_pvar bx) [] []) in
  let bt = T_bool.of_formula bound_alias in
  let varying =
    Formula.mk_exists [bx, T_bool.SBool]
      (Formula.eq (T_seq.mk_nth T_bool.SBool (T_seq.mk_unit T_bool.SBool bt) (i 1)) bt)
  in
  let fixed_point_mutant =
    Formula.mk_exists [bx, T_bool.SBool]
      (Formula.eq (Term.mk_var (Ident.Tvar "guarded_fixed_point") T_bool.SBool) bt)
  in
  check "guarded bound Bool source original is invalid"
    (Option.equal Bool.equal (valid_of varying) (Some false));
  check "guarded bound Bool source fixed-point mutant is valid"
    (Option.equal Bool.equal (valid_of fixed_point_mutant) (Some true));
  check "guarded bound Bool source is not abstracted"
    (phys_equal (g varying) varying);
  let u = unit_ a and ub = unit_ b in
  let uu = unit_s (unit_ a) in
  let jv = Ident.Tvar "j" in
  let ex body = Formula.mk_exists [ (jv, isort) ] body in
  let fa body = Formula.mk_forall [ (jv, isort) ] body in
  (* A length premise outside the formula makes negative abstract lengths
     vacuous. This is a validity transformation, not an equisatisfiable one. *)
  let negative_length =
    fa (Formula.lt (len_i (nth_s (unit_s (unit_ (i 0))) (i 2))) (i 0))
  in
  let abstract_negative_length = g negative_length in
  check "guarded length original is unsatisfiable"
    (Option.equal Bool.equal (sat_of negative_length) (Some false));
  check "guarded length premise permits a vacuous satisfying assignment"
    (Option.equal Bool.equal (sat_of abstract_negative_length) (Some true));
  check "guarded length original is invalid"
    (Option.equal Bool.equal (valid_of negative_length) (Some false));
  check "guarded length rewrite is invalid"
    (Option.equal Bool.equal (valid_of abstract_negative_length) (Some false));
  let oor_literal_left phi =
    let left = ref false in
    Formula.iter_term phi ~f:(function
      | Term.FunApp (T_seq.SqNth _, [ sq; Term.FunApp (T_int.Int k, [], _) ], _)
        -> (
          (* the replaced sequences only: an instance may read another
             sequence at the literal, in a branch its guard selects only when
             the two sequences differ *)
          match Evaluator.seq_len_of sq with
          | Some n
            when Z.(Compare.(k < zero) || Compare.(k >= n))
                 && (Stdlib.( = ) sq u || Stdlib.( = ) sq uu) ->
              left := true
          | _ -> ())
      | _ -> ());
    !left
  in
  let rewritten_g what phi =
    let phi' = g phi in
    check (sprintf "%s: rewritten" what) (not (phys_equal phi phi'));
    check
      (sprintf "%s: no out-of-range literal read left in %s" what (Formula.str_of phi'))
      (not (oor_literal_left phi'));
    agrees what phi phi'
  in
  let unchanged_g what phi = check (sprintf "%s: left as it is" what) (phys_equal (g phi) phi) in
  let r5 = nth u (i 5) in
  let nested_len k t = len_i (nth_s uu t) |> fun l -> Formula.leq (i 0) (T_int.mk_sub k l) in
  let cases =
    [ ("a bound index meeting the replaced point",
        ex (Formula.mk_and (Formula.eq j (i 5)) (Formula.neq (nth u j) r5)));
      ("a universal over the index, valid",
        fa (Formula.mk_or (Formula.eq (nth u j) r5) (Formula.neq j (i 5))));
      ("a bound index elsewhere", ex (Formula.neq (nth u j) r5));
      ("another sequence equal to the read one",
        ex (Formula.mk_and (Formula.eq a b)
              (Formula.mk_and (Formula.eq j (i 5)) (Formula.neq (nth ub j) r5))));
      ("the captured shape at index 7",
        Formula.mk_or (nested_len (i 7) (i 7))
          (ex (Formula.mk_and (Formula.geq j (i 0))
                 (Formula.gt (len_i (nth_s uu j)) j))));
      ("the length at a bound index meeting 7",
        Formula.mk_or (nested_len (i 7) (i 7))
          (ex (Formula.mk_and (Formula.eq j (i 7))
                 (Formula.gt (len_i (nth_s uu j)) (i 7))))) ]
  in
  List.iter cases ~f:(fun (what, phi) -> rewritten_g what phi);
  (* the captured question's shape at a model's large integer *)
  let big k =
    Formula.mk_or (nested_len (i k) (i k))
      (ex (Formula.mk_and (Formula.geq j (i 0))
             (Formula.gt (len_i (nth_s uu j)) j)))
  in
  let answer k =
    let phi = g (big k) in
    let t0 = Time_float.now () in
    let r = Z3Smt.Z3interface.check_valid ~timeout:(Some 5000) ~id:None fenv phi in
    let secs = Time_float.Span.to_sec (Time_float.diff (Time_float.now ()) t0) in
    ((match r with `Valid -> Some true | `Invalid _ -> Some false | _ -> None), secs)
  in
  let r7, _ = answer 7 and rbig, secs = answer 15215 in
  check
    (sprintf "index 15215 with a binder: decided as at 7 within 3 s (%.2f s)" secs)
    (Option.is_some rbig && Option.equal Bool.equal r7 rbig && Float.(secs < 3.0));
  unchanged_g "quantifier-free (the plain rewrite's case)" (Formula.eq r5 x);
  unchanged_g "a sequence mentioning a bound variable"
    (fa (Formula.eq (nth (unit_ j) (i 5)) x));
  unchanged_g "two sequences read at one index"
    (ex (Formula.mk_and (Formula.eq r5 (nth ub (i 5))) (Formula.eq j x)));
  unchanged_g "no out-of-range read" (ex (Formula.eq (nth u (i 0)) j));
  Atomic.set Evaluator.abstract_out_of_range_reads_under_binders false;
  let phi = ex (Formula.neq (nth u j) r5) in
  check "switch off: left as it is" (phys_equal (g phi) phi);
  Atomic.set Evaluator.abstract_out_of_range_reads_under_binders true;
  (* the mutant: the replaced read only, no guard on the bound one *)
  let phi = List.Assoc.find_exn cases ~equal:String.equal "a bound index meeting the replaced point" in
  let mutant =
    Formula.map_term phi ~f:(fun t ->
        if Stdlib.( = ) t r5 then Term.mk_var (Ident.Tvar "c") isort else t)
  in
  let saved_bad = !bad in
  agrees "mutant without guards (a disagreement here is expected)" phi mutant;
  let caught = !bad > saved_bad in
  bad := saved_bad;
  check "the guard-dropping mutant is caught" caught;
  Atomic.set Evaluator.abstract_out_of_range_reads_under_binders false

let () =
  cases ();
  length_only ();
  guarded ();
  printf "%d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
