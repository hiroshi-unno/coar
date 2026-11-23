(* [Evaluator.merge_concatenated_sequence_existentials] replaces two
   existential sequences [p], [x] read only as [len p], [len x] and [p ++ x]
   by one sequence [y] (for [p ++ x]) and one integer [a] (for [len p]),
   with [0 <= a <= len y].  The claim is that the result is equivalent to the
   input in every model.  Checked:
   - on 400 generated instances, [exists p x. F] (one block) and
     [exists x. A \/ exists p. B] (the inner existential on the spine, lifted
     first), with [F], [A], [B] random quantifier-free combinations of linear
     atoms over [len p], [len x], [len (p ++ x)], a free [c] and literals and
     of element atoms [nth (p ++ x) k = e]: exactly one pair is merged, the
     result mentions neither [p] nor [x], and both halves of the proof hold
     as quantifier-free validity questions Z3 decides -- the body at
     [y := p ++ x, a := len p] follows from [F], and [F] at
     [p := extract y 0 a, x := extract y a (len y - a)] follows from
     [0 <= a <= len y] and the body;
   - the equivalence [phi <=> result] itself, where Z3 decides it, is never
     refuted;
   - a chain [r ++ (q ++ x)] is merged twice, into one block whose body
     implies the answer worked out by hand, and whose converse is not
     refuted;
   - the nested-adapter shape it exists for ([exists s. len s > n /\
     exists q. len q = m /\ forall i. 0 <= i < len (q ++ s) =>
     nth (q ++ s) i = c + i]) is merged, then
     [eliminate_pointwise_defined_sequences] leaves no sequence binder, and
     the result has the answer worked out by hand;
   - it declines (count 0, the formula returned physically) on a pair read in
     both orders, a pair one of whose sequences is also read at an index, a
     pair at negative polarity, a free sequence, and a pair under a
     universal. *)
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

let answer ?(ms = 5000) phi =
  match
    Z3Smt.Z3interface.check_valid ~timeout:(Some ms) ~fresh_solver:true ~id:None
      Map.Poly.empty phi
  with
  | `Valid -> `Valid
  | `Invalid _ -> `Invalid
  | _ -> `Undecided

let valid phi = Stdlib.( = ) (answer phi) `Valid
let merge = Evaluator.merge_concatenated_sequence_existentials
let int = T_int.SInt
let seq = T_seq.SSeq int
let v name = Ident.Tvar name
let p = v "mc_p"
let x = v "mc_x"
let pt = Term.mk_var p seq
let xt = Term.mk_var x seq
let c = Term.mk_var (v "mc_c") int
let i k = T_int.mk_int (Z.of_int k)
let len t = T_seq.mk_len int t
let cat a b = T_seq.mk_concat int a b
let nth t k = T_seq.mk_nth int t k
let mentions var phi = Set.mem (Formula.tvs_of phi) var

(* a random quantifier-free formula over [terms] and element atoms on
   [cat_t] (when given) *)
let rec gen rs depth ~terms ~cat_t =
  let pick l = List.nth_exn l (Random.State.int rs (List.length l)) in
  if depth = 0 || Random.State.int rs 3 = 0 then
    match cat_t with
    | Some ct when Random.State.int rs 3 = 0 ->
        Formula.eq (nth ct (i (Random.State.int rs 3))) (pick [ c; i 0; i 1 ])
    | _ ->
        let l = pick terms and r = pick terms in
        (pick [ Formula.eq; Formula.leq; Formula.lt ]) l r
  else
    let a = gen rs (depth - 1) ~terms ~cat_t
    and b = gen rs (depth - 1) ~terms ~cat_t in
    match Random.State.int rs 3 with
    | 0 -> Formula.and_of [ a; b ]
    | 1 -> Formula.or_of [ a; b ]
    | _ -> Formula.mk_neg a

let lits = [ i 0; i 1; i 2; i 3; c ]
let all_terms = [ len pt; len xt; len (cat pt xt) ] @ lits

(* the binders and body of a rewritten block *)
let split_block r =
  match r with
  | Formula.Bind (Formula.Exists, vs, body, _) -> (
      let ys =
        List.filter vs ~f:(fun (_, s) ->
            match s with T_seq.SSeq _ -> true | _ -> false)
      and as_ = List.filter vs ~f:(fun (_, s) -> Stdlib.( = ) s int) in
      match (ys, as_, List.length vs) with
      | [ (y, _) ], [ (a, _) ], 2 -> Some (y, a, body)
      | _ -> None)
  | _ -> None

let undecided = ref 0

(* [f] is the original block's body with every existential moved out (so it
   mentions [p] and [x] free) *)
let check_instance label phi f =
  let r, k = merge phi in
  check (label ^ ": one pair merged") (k = 1);
  check (label ^ ": p and x are gone") (not (mentions p r || mentions x r));
  match split_block r with
  | None -> check (label ^ ": the result is one block over y and a") false
  | Some (y, a, body) -> (
      let yt = Term.mk_var y seq and at = Term.mk_var a int in
      let sub m = Formula.subst (Map.Poly.of_alist_exn m) in
      (* (=>) y := p ++ x, a := len p *)
      let fwd = Formula.mk_imply f (sub [ (y, cat pt xt); (a, len pt) ] body) in
      check (label ^ ": the body at y = p ++ x follows") (valid fwd);
      (* (<=) p, x := the two parts of y *)
      let bwd =
        Formula.mk_imply
          (Formula.and_of
             [ Formula.leq (i 0) at; Formula.leq at (len yt); body ])
          (sub
             [
               (p, T_seq.mk_extract int yt (i 0) at);
               (x, T_seq.mk_extract int yt at (T_int.mk_sub (len yt) at));
             ]
             f)
      in
      check (label ^ ": F at the parts of y follows") (valid bwd);
      match answer ~ms:2000 (Formula.mk_iff phi r) with
      | `Invalid -> check (label ^ ": the equivalence is not refuted") false
      | `Valid -> incr passed
      | `Undecided -> incr undecided)

let () =
  let rs = Random.State.make [| 20261107 |] in
  for n = 1 to 200 do
    let f = gen rs 3 ~terms:all_terms ~cat_t:(Some (cat pt xt)) in
    let f =
      (* the pair must occur at least once *)
      Formula.and_of [ f; Formula.leq (i 0) (len (cat pt xt)) ]
    in
    check_instance (sprintf "block %d" n)
      (Formula.mk_exists [ (p, seq); (x, seq) ] f)
      f
  done;
  for n = 1 to 200 do
    let a = gen rs 2 ~terms:([ len xt ] @ lits) ~cat_t:None in
    let b = gen rs 2 ~terms:all_terms ~cat_t:(Some (cat pt xt)) in
    let b = Formula.and_of [ b; Formula.leq (i 0) (len (cat pt xt)) ] in
    check_instance (sprintf "spine %d" n)
      (Formula.mk_exists
         [ (x, seq) ]
         (Formula.or_of [ a; Formula.mk_exists [ (p, seq) ] b ]))
      (Formula.or_of [ a; b ])
  done;
  (* a chain r ++ (q ++ x) *)
  let r_ = v "mc_r" in
  let rt = Term.mk_var r_ seq in
  let chain =
    Formula.mk_exists
      [ (x, seq) ]
      (Formula.and_of
         [
           Formula.lt (i 0) (len xt);
           Formula.mk_exists
             [ (p, seq) ]
             (Formula.and_of
                [
                  Formula.eq (len pt) (i 1);
                  Formula.mk_exists
                    [ (r_, seq) ]
                    (Formula.and_of
                       [
                         Formula.eq (len rt) (i 2);
                         Formula.eq (len (cat rt (cat pt xt))) c;
                       ]);
                ]);
         ])
  in
  let r, k = merge chain in
  check "chain: two pairs merged" (k = 2);
  check "chain: no original sequence left"
    (not (mentions p r || mentions x r || mentions r_ r));
  (* the merged form is one existential block over a quantifier-free body:
     the body implying [c >= 4] is a question Z3 decides; the converse
     quantifies over sequences, so it fails only when refuted *)
  (match r with
  | Formula.Bind (Formula.Exists, _, body, _) ->
      check "chain: the merged body implies c >= 4"
        (valid (Formula.mk_imply body (Formula.leq (i 4) c)))
  | _ -> check "chain: the result is one existential block" false);
  (match answer ~ms:5000 (Formula.mk_imply (Formula.leq (i 4) c) r) with
  | `Invalid -> check "chain: c >= 4 implies the merged form" false
  | `Valid -> incr passed
  | `Undecided -> incr undecided);
  (* the nested-adapter shape, then the pointwise elimination *)
  let s = v "mc_s" and q = v "mc_q" and ix = v "mc_i" in
  let st = Term.mk_var s seq and qt = Term.mk_var q seq in
  let it = Term.mk_var ix int in
  let adapter ~m ~n =
    Formula.mk_exists
      [ (s, seq) ]
      (Formula.and_of
         [
           Formula.lt (i n) (len st);
           Formula.mk_exists
             [ (q, seq) ]
             (Formula.and_of
                [
                  Formula.eq (len qt) (i m);
                  Formula.eq (len (cat qt st)) (T_int.mk_sub (i 100) c);
                  Formula.mk_forall
                    [ (ix, int) ]
                    (Formula.mk_imply
                       (Formula.and_of
                          [
                            Formula.leq (i 0) it;
                            Formula.lt it (len (cat qt st));
                          ])
                       (Formula.eq (nth (cat qt st) it) (T_int.mk_add c it)));
                ]);
         ])
  in
  let has_seq_binder phi =
    Set.exists (Formula.quantified_sort_env_of phi) ~f:(fun (_, srt) ->
        match srt with T_seq.SSeq _ -> true | _ -> false)
  in
  let pointwise phi =
    fst (Evaluator.eliminate_pointwise_defined_sequences ~valid phi)
  in
  let ad = adapter ~m:1 ~n:0 in
  let r, k = merge ad in
  check "adapter: one pair merged" (k = 1);
  let r2 = pointwise r in
  check "adapter: no sequence binder after the pointwise elimination"
    (not (has_seq_binder r2));
  check "adapter, without the merge: the pointwise elimination keeps a binder"
    (has_seq_binder (pointwise ad));
  (* by hand: some s, q exist iff 100 - c >= 2 (len q = 1, len s > 0) *)
  check "adapter: the result holds iff c <= 98"
    (valid (Formula.mk_iff r2 (Formula.leq c (i 98))));
  (* declines *)
  let declined label phi =
    let r, n = merge phi in
    check (label ^ ": declined") (n = 0 && phys_equal r phi)
  in
  declined "both orders"
    (Formula.mk_exists
       [ (p, seq); (x, seq) ]
       (Formula.and_of
          [ Formula.eq (len (cat pt xt)) c; Formula.eq (len (cat xt pt)) c ]));
  declined "a variable read bare"
    (Formula.mk_exists
       [ (p, seq); (x, seq) ]
       (Formula.and_of
          [ Formula.eq (len (cat pt xt)) c; Formula.eq (nth xt (i 0)) c ]));
  declined "negative polarity"
    (Formula.mk_imply
       (Formula.mk_exists
          [ (p, seq); (x, seq) ]
          (Formula.eq (len (cat pt xt)) c))
       (Formula.leq (i 0) c));
  declined "a free sequence"
    (Formula.mk_exists [ (x, seq) ] (Formula.eq (len (cat pt xt)) c));
  declined "a pair under a universal"
    (Formula.mk_exists
       [ (x, seq) ]
       (Formula.mk_forall [ (p, seq) ] (Formula.eq (len (cat pt xt)) c)));
  printf
    "merge_concatenated_sequences: %d ok, %d failed, %d equivalences undecided\n"
    !passed !failed !undecided;
  if !failed > 0 then exit 1
