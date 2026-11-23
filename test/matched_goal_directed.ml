(* Does the goal-directed choice of a matched-instance form's instances
   ([SeqInstantiation.goal_directed_instances], behind
   [zero_unknown.matched_instances.goal_directed]) deal the per-pass budget out
   as its contract says, anchor a binder at the goal's matching literal, and
   change nothing where the budget does not bind and [prefer] ranks?

   Every existential of a generated piece binds variables of its own names
   ([x<n>] a sequence, [k<n>] an integer), so the census hook
   ([SeqInstantiation.census], called once per existential the form meets with
   the number of instances it took) tells the existentials apart.  Fresh-name
   counters are reset before each run.

   (a) 3,000 random pieces with nested existentials, each run first come first
       served and fair under the same arguments ([per_pass] 1, 3, 8 or 64,
       [per_existential], [collections_only], [keep_scalar], [rounds],
       [skip_spent_budget_searches]) and a [prefer]: where the first come
       first served run took fewer instances in all than [per_pass] (the
       budget never bound, one round), the two forms are structurally equal.
       With [prefer] both policies search the same substitutions and rank
       them the same way; without it the fair policy searches further and
       ranks by ground agreement, so the forms may differ in which instances
       they take, which (b) covers by counts.
   (b) 3,000 random pieces with no nesting, one round: the fair run takes at
       most [per_pass] instances in all, exactly the smaller of [per_pass] and
       the instances available (each existential's count in a fair run whose budget
       cannot bind), never more than an existential has, and no existential
       left short of what it has holds two fewer than another (every one
       receives its [r]-th instance before any receives its [r + 1]-th).
   (c) Sensitivity: first come first served violates (b)'s fairness on some
       of those pieces, so (b) distinguishes the two policies; and on the hand
       case below (three premises each matching five terms, budget 3) the fair
       form instantiates each premise once and the first come first served one
       leaves one of them [false].

   (d) A literal anchor: one premise [exists k. a[k] = 7 /\ c[k] <> 0], the
       goal's literal [a[len b] = 7] among six other reads of [a], budget 1:
       the fair form's one instance is at [k := len b] (it writes
       [c[len b]]), the first come first served one's is not.

   Soundness is not tested here: either policy only chooses which matched
   instances to take, and each instance implies its existential (the module's
   comment on [goal_directed_instances]).

   Build and run with
     dune build test/matched_goal_directed.exe && \
     ./_build/default/test/matched_goal_directed.exe
   Expected output: "N ok, 0 violations", with a positive count of pieces on
   which first come first served was unfair. *)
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

(* the form and, per existential (named by its first binder), the instances
   it took, in the order the form met them *)
let run ~fair ~skip ~prefer ~collections_only ~per_existential ~per_pass
    ~keep_scalar ~rounds piece =
  Inst.goal_directed_instances := fair;
  Inst.skip_spent_budget_searches := skip;
  let taken = ref [] in
  Inst.census :=
    Some
      (fun step choices _ ->
        if String.equal step "matched-instance" then
          match choices with
          | (x, n) :: _ -> taken := (Ident.name_of_tvar x, n) :: !taken
          | [] -> ());
  reset_counters ();
  let r =
    try
      Ok
        (Inst.matched_instance_form ~keep_scalar ~collections_only ?prefer
           ~rounds ~per_pass ~per_existential ~max_size:None piece)
    with exn_ when not (Common.Timer.is_async exn_) -> Error (Exn.to_string exn_)
  in
  Inst.census := None;
  Inst.goal_directed_instances := false;
  Inst.skip_spent_budget_searches := false;
  (r, List.rev !taken)

let rnd = Random.State.make [| 20261026; 6 |]
let pick a = a.(Random.State.int rnd (Array.length a))
let coin p = Float.(Random.State.float rnd 1. < p)
let free_seqs = [| "a"; "b"; "c" |]
let free_ints = [| "i"; "j" |]
let fresh = ref 0

let rec gseq d =
  if d <= 0 || coin 0.5 then v (pick free_seqs) si
  else if coin 0.5 then gseq (d - 1) ++ gseq (d - 1)
  else T_seq.mk_unit int (gint (d - 1))

and gint d =
  if d <= 0 || coin 0.4 then
    if coin 0.7 then v (pick free_ints) int else i (Random.State.int rnd 3)
  else if coin 0.5 then len (gseq (d - 1))
  else nth (gseq (d - 1)) (gint (d - 1))

let rec pseq x d =
  if d <= 0 || coin 0.4 then
    if coin 0.6 then v x si else v (pick free_seqs) si
  else if coin 0.6 then pseq x (d - 1) ++ pseq x (d - 1)
  else T_seq.mk_unit int (pint x None (d - 1))

and pint x k d =
  if d <= 0 || coin 0.3 then
    match k with
    | Some k when coin 0.5 -> v k int
    | _ -> v (pick free_ints) int
  else if coin 0.5 then len (pseq x (d - 1))
  else nth (pseq x (d - 1)) (pint x k (d - 1))

let rec existential depth =
  incr fresh;
  let x = sprintf "x%d" !fresh and k = sprintf "k%d" !fresh in
  let atom () =
    match Random.State.int rnd 4 with
    | 0 -> eq (len (pseq x 2)) (gint 2)
    | 1 -> neq (nth (pseq x 1) (pint x (Some k) 1)) (gint 2)
    | 2 -> eq (pseq x 2) (gseq 2)
    | _ -> Formula.leq (pint x (Some k) 2) (gint 1)
  in
  let lits =
    List.init
      (1 + Random.State.int rnd 4)
      ~f:(fun _ ->
        if depth > 0 && coin 0.2 then existential (depth - 1) else atom ())
  in
  Formula.mk_exists
    [ (tv x, si); (tv k, int) ]
    (if coin 0.5 then Formula.and_of lits else Formula.or_of lits)

let piece ~nested =
  fresh := 0;
  let ground =
    List.init (1 + Random.State.int rnd 4) ~f:(fun _ -> eq (gint 2) (gint 2))
  in
  let exs =
    List.init
      (1 + Random.State.int rnd 6)
      ~f:(fun _ -> existential (if nested then Random.State.int rnd 2 else 0))
  in
  Formula.nnf_of (Formula.or_of (ground @ exs))

let prefer_a t = Set.mem (Term.tvs_of t) (tv "a")
let total l = List.sum (module Int) l ~f:snd

let args () =
  ( (if coin 0.5 then Some prefer_a else None),
    coin 0.3,
    pick [| 1; 2; 8 |],
    pick [| 1; 3; 8; 64 |],
    coin 0.3 )

let part_a () =
  let compared = ref 0 in
  for n = 1 to 3000 do
    let p = piece ~nested:true in
    let _, collections_only, per_existential, per_pass, keep_scalar =
      args ()
    in
    let prefer = Some prefer_a in
    let rounds = if coin 0.2 then 2 else 1 in
    let skip = coin 0.5 in
    let go fair =
      run ~fair ~skip ~prefer ~collections_only ~per_existential ~per_pass
        ~keep_scalar ~rounds p
    in
    let greedy, gt = go false in
    let fair, _ = go true in
    if rounds = 1 && total gt < per_pass then (
      incr compared;
      let same =
        match (greedy, fair) with
        | Ok f, Ok g -> Stdlib.( = ) f g
        | Error s, Error s' -> String.equal s s'
        | _ -> false
      in
      if not same then printf "  piece: %s\n" (Formula.str_of p);
      check (sprintf "(a) %d: equal where the budget does not bind" n) same)
  done;
  check "(a) some pieces compared" (!compared > 100);
  printf "(a) %d pieces compared\n" !compared

(* (b)'s properties of one run's counts against the available counts *)
let fair_counts ~per_pass ~avail taken =
  let have x = Option.value ~default:0 (List.Assoc.find avail x ~equal:String.equal) in
  let got x = Option.value ~default:0 (List.Assoc.find taken x ~equal:String.equal) in
  let names = List.map avail ~f:fst in
  let sum = total taken in
  sum <= per_pass
  && sum = Int.min per_pass (total avail)
  && List.for_all names ~f:(fun x -> got x <= have x)
  && List.for_all names ~f:(fun x ->
         got x >= have x || List.for_all names ~f:(fun y -> got y <= got x + 1))

let part_b () =
  let unfair_greedy = ref 0 in
  for n = 1 to 3000 do
    let p = piece ~nested:false in
    let prefer, collections_only, per_existential, per_pass, keep_scalar =
      args ()
    in
    let skip = coin 0.5 in
    let go fair per_pass =
      snd
        (run ~fair ~skip ~prefer ~collections_only ~per_existential ~per_pass
           ~keep_scalar ~rounds:1 p)
    in
    (* the substitutions each policy has to deal: the fair plan searches
       further without arithmetic patterns and with literal anchors, so its
       own unbounded run is its availability *)
    let avail_fair = go true 1_000_000 and avail_greedy = go false 1_000_000 in
    let fair = go true per_pass in
    let greedy = go false per_pass in
    check (sprintf "(b) %d: fair counts" n)
      (fair_counts ~per_pass ~avail:avail_fair fair);
    if not (fair_counts ~per_pass ~avail:avail_greedy greedy) then
      incr unfair_greedy
  done;
  check "(c) first come first served is unfair on some pieces"
    (!unfair_greedy > 0);
  printf "(c) first come first served unfair on %d pieces\n" !unfair_greedy

(* three premises' negations, each matching every one of the five reads the
   goals write, under a budget of three instances *)
let part_c () =
  let premise x k s =
    Formula.mk_exists
      [ (tv x, si); (tv k, int) ]
      (Formula.and_of
         [ eq (v x si) (v s si); neq (nth (v x si) (v k int)) (i 0) ])
  in
  let p =
    Formula.nnf_of
      (Formula.or_of
         [
           premise "x1" "k1" "a";
           premise "x2" "k2" "c";
           premise "x3" "k3" "b";
           eq (nth (v "a" si) (i 0)) (i 0);
           eq (nth (v "a" si) (i 1)) (i 0);
           eq (nth (v "a" si) (i 2)) (i 0);
           eq (nth (v "c" si) (i 2)) (i 0);
           eq (nth (v "b" si) (v "i" int)) (i 0);
         ])
  in
  let go fair =
    snd
      (run ~fair ~skip:true ~prefer:None ~collections_only:false
         ~per_existential:8 ~per_pass:3 ~keep_scalar:false ~rounds:1 p)
  in
  let got l x = Option.value ~default:0 (List.Assoc.find l x ~equal:String.equal) in
  let fair = go true and greedy = go false in
  check "(c) hand case: fair instantiates every premise"
    (List.for_all [ "x1"; "x2"; "x3" ] ~f:(fun x -> got fair x = 1));
  check "(c) hand case: first come first served starves one"
    (List.exists [ "x1"; "x2"; "x3" ] ~f:(fun x -> got greedy x = 0)
     && total greedy = 3);
  printf "(c) hand case: fair %s; first come first served %s\n"
    (String.concat ~sep:" "
       (List.map fair ~f:(fun (x, n) -> sprintf "%s:%d" x n)))
    (String.concat ~sep:" "
       (List.map greedy ~f:(fun (x, n) -> sprintf "%s:%d" x n)))

(* a premise whose literal [a[k] = 7] the goal writes at [len b] only, among
   six other reads of [a], under a budget of one instance: the fair plan's
   literal anchor puts [k := len b] first, and the instance writes
   [c[len b]] *)
let part_d () =
  let premise =
    Formula.mk_exists
      [ (tv "k", int) ]
      (Formula.and_of
         [ eq (nth (v "a" si) (v "k" int)) (i 7);
           neq (nth (v "c" si) (v "k" int)) (i 0) ])
  in
  let reads = List.init 6 ~f:(fun n -> eq (nth (v "a" si) (i n)) (i 0)) in
  let p =
    Formula.nnf_of
      (Formula.or_of
         ((premise :: reads) @ [ neq (nth (v "a" si) (len (v "b" si))) (i 7) ]))
  in
  let writes form t =
    not (Set.is_empty (Formula.filtered_terms_of form ~f:(Stdlib.( = ) t)))
  in
  let target = nth (v "c" si) (len (v "b" si)) in
  let go fair =
    fst
      (run ~fair ~skip:false ~prefer:None ~collections_only:false
         ~per_existential:8 ~per_pass:1 ~keep_scalar:false ~rounds:1 p)
  in
  match (go true, go false) with
  | Ok fair, Ok greedy ->
      check "(d) literal anchor: the fair form takes k := len b" (writes fair target);
      check "(d) sensitivity: first come first served takes another"
        (not (writes greedy target))
  | _ -> check "(d) both forms built" false

let () =
  part_a ();
  part_d ();
  part_b ();
  part_c ();
  printf "%d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
