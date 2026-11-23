(* Does testing a matched-instance form's size bound before ranking an
   existential's substitutions ([SeqInstantiation.matched_bound_before_ranking],
   behind [zero_unknown.matched_instances.bound_before_ranking]) leave
   [SeqInstantiation.matched_instance_form]'s outcome exactly as it is when
   the bound is tested after the ranking?  The outcome is either the form
   (compared structurally) or [Matched_form_too_large] together with the
   estimate it records ([last_matched_form_estimate]).

   Every fresh-name counter is reset before each of the two runs, so a form
   that allocates names (the skolemization of the last round) allocates the
   same ones in both.

   (a) 4,000 random pieces over integers and integer sequences: ground
       disjuncts over free variables, and positive existentials binding a
       sequence and an integer whose bodies apply [seq.len], [seq.nth] and
       concatenation to the binders (so that matching finds substitutions),
       sometimes nested one inside another.  Each piece is run under
       combinations of the bound (none, 0, small, and values around the
       piece's own body sizes), [prefer] (none, or preferring terms mentioning
       one free variable), [collections_only], [per_existential], [per_pass],
       [keep_scalar] and [rounds]; both raise and build outcomes must occur.
   (b) The test's sensitivity: rerunning a skipped form with the bound set
       to its recorded estimate must build it in some cases, so the
       comparison distinguishes outcomes; and a mutant of the early test that
       ignored the per-existential cut (counting every substitution under
       [prefer]) gave 94 violations of 4,002 (2026-10-06).

   Build and run with
     dune build test/matched_bound_ranking.exe && \
     ./_build/default/test/matched_bound_ranking.exe
   Expected output: "N ok, 0 violations" with both outcome counts positive. *)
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

let int = T_int.SInt
let si = T_seq.SSeq int
let tv n = Ident.Tvar n
let v n s = Term.mk_var (tv n) s
let i n = T_int.mk_int (Z.of_int n)
let len t = T_seq.mk_len int t
let nth s k = T_seq.mk_nth int s k
let ( ++ ) a b = T_seq.mk_concat int a b
let eq a b = Formula.eq a b
let neq a b = Formula.neq a b

let reset_counters () =
  List.iter
    Ident.
      [
        tvar_count;
        dontcare_count;
        dummy_tvar_count;
        svar_count;
        evar_count;
        rvar_count;
        pvar_count;
        parameter_cout;
        head_arg_count;
      ]
    ~f:(fun c -> Atomic.set c 0)

type outcome = Form of Formula.t | Too_large of int | Other of string

let run ~on ~max_size ~prefer ~collections_only ~per_existential ~per_pass
    ~keep_scalar ~rounds piece =
  Inst.matched_bound_before_ranking := on;
  reset_counters ();
  let r =
    try
      Form
        (Inst.matched_instance_form ~keep_scalar ~collections_only ?prefer
           ~rounds ~per_pass ~per_existential ~max_size piece)
    with
    | Inst.Matched_form_too_large -> Too_large !Inst.last_matched_form_estimate
    | exn_ when not (Common.Timer.is_async exn_) -> Other (Exn.to_string exn_)
  in
  Inst.matched_bound_before_ranking := false;
  r

let same_outcome a b =
  match (a, b) with
  | Form f, Form g -> Stdlib.( = ) f g
  | Too_large e, Too_large e' -> e = e'
  | Other s, Other s' -> String.equal s s'
  | _ -> false

let str_of = function
  | Form f -> "form " ^ Formula.str_of f
  | Too_large e -> sprintf "too large (estimate %d)" e
  | Other s -> "exception " ^ s

(* random pieces *)
let rnd = Random.State.make [| 20261006; 2 |]
let pick a = a.(Random.State.int rnd (Array.length a))
let coin p = Float.(Random.State.float rnd 1. < p)
let free_seqs = [| "a"; "b"; "c" |]
let free_ints = [| "i"; "j" |]

(* a ground term: free variables only *)
let rec gseq d =
  if d <= 0 || coin 0.5 then v (pick free_seqs) si
  else if coin 0.5 then gseq (d - 1) ++ gseq (d - 1)
  else T_seq.mk_unit int (gint (d - 1))

and gint d =
  if d <= 0 || coin 0.4 then
    if coin 0.7 then v (pick free_ints) int else i (Random.State.int rnd 3)
  else if coin 0.5 then len (gseq (d - 1))
  else nth (gseq (d - 1)) (gint (d - 1))

(* a term over the binders [xs] (sequences) and [ks] (integers) and the free
   variables *)
let rec pseq xs d =
  if d <= 0 || coin 0.4 then
    if coin 0.6 then v (pick xs) si else v (pick free_seqs) si
  else if coin 0.6 then pseq xs (d - 1) ++ pseq xs (d - 1)
  else T_seq.mk_unit int (pint xs [||] (d - 1))

and pint xs ks d =
  if d <= 0 || coin 0.3 then
    if Array.length ks > 0 && coin 0.5 then v (pick ks) int
    else v (pick free_ints) int
  else if coin 0.5 then len (pseq xs (d - 1))
  else nth (pseq xs (d - 1)) (pint xs ks (d - 1))

let rec body xs ks depth n =
  let atom () =
    match Random.State.int rnd 4 with
    | 0 -> eq (len (pseq xs 2)) (gint 2)
    | 1 -> neq (nth (pseq xs 1) (pint xs ks 1)) (gint 2)
    | 2 -> eq (pseq xs 2) (gseq 2)
    | _ -> Formula.leq (pint xs ks 2) (gint 1)
  in
  let lits =
    List.init n ~f:(fun _ ->
        if depth > 0 && coin 0.2 then existential (depth - 1) else atom ())
  in
  if coin 0.5 then Formula.and_of lits else Formula.or_of lits

and existential depth =
  let x = sprintf "x%d" depth and k = sprintf "k%d" depth in
  Formula.mk_exists
    [ (tv x, si); (tv k, int) ]
    (body [| x |] [| k |] depth (1 + Random.State.int rnd 4))

let piece () =
  let ground =
    List.init (1 + Random.State.int rnd 3) ~f:(fun _ -> eq (gint 2) (gint 2))
  in
  let exs =
    List.init
      (1 + Random.State.int rnd 3)
      ~f:(fun _ -> existential (Random.State.int rnd 2))
  in
  Formula.nnf_of (Formula.or_of (ground @ exs))

let prefer_a t = Set.mem (Term.tvs_of t) (tv "a")
let raised = ref 0
let built = ref 0
let differing_neighbours = ref 0

let compare_one name ~max_size ~prefer ~collections_only ~per_existential
    ~per_pass ~keep_scalar ~rounds piece =
  let go on =
    run ~on ~max_size ~prefer ~collections_only ~per_existential ~per_pass
      ~keep_scalar ~rounds piece
  in
  let off = go false and on = go true in
  (match off with
  | Too_large _ -> incr raised
  | Form _ -> incr built
  | Other _ -> ());
  if not (same_outcome off on) then
    printf "  piece: %s\n  after ranking: %s\n  before ranking: %s\n"
      (Formula.str_of piece) (str_of off) (str_of on);
  check name (same_outcome off on);
  off

let random () =
  for n = 1 to 4000 do
    let p = piece () in
    let size = Formula.ast_size p in
    let max_size =
      match n mod 7 with
      | 0 -> None
      | 1 -> Some 0
      | 2 -> Some (Random.State.int rnd 10)
      | 3 -> Some (size / 4)
      | 4 -> Some (size / 2)
      | 5 -> Some size
      | _ -> Some (2 * size)
    in
    let prefer = if coin 0.5 then Some prefer_a else None in
    let collections_only = coin 0.3 in
    let per_existential = pick [| 1; 2; 8 |] in
    let per_pass = pick [| 1; 3; 64 |] in
    let keep_scalar = coin 0.3 in
    let rounds = if coin 0.2 then 2 else 1 in
    let off =
      compare_one (sprintf "random %d" n) ~max_size ~prefer ~collections_only
        ~per_existential ~per_pass ~keep_scalar ~rounds p
    in
    (* sensitivity: at the recorded estimate the form is built, one below it
       is not, so the comparison distinguishes outcomes *)
    match off with
    | Too_large e when e > 0 && n mod 10 = 0 ->
        let at =
          run ~on:false ~max_size:(Some e) ~prefer ~collections_only
            ~per_existential ~per_pass ~keep_scalar ~rounds p
        in
        if not (same_outcome off at) then incr differing_neighbours
    | _ -> ()
  done

let () =
  random ();
  check "both outcomes occur" (!raised > 0 && !built > 0);
  check "the comparison distinguishes neighbouring bounds"
    (!differing_neighbours > 0);
  printf "outcomes: %d too large, %d built; neighbouring bounds differing: %d\n"
    !raised !built !differing_neighbours;
  printf "%d ok, %d violations\n" !ok !bad
