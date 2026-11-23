(* Does the ground split of a MuStrat strategy check stop early only when its
   outcome is already fixed ([split_ground_alternative_stop_when_doomed])?

   On random CHC systems shaped like a strategy check with named ground
   alternatives -- leaves [V_i(1)] that are derivable (a fact) or not (no
   clause), layer predicates [A_j] each defined by one to three closed clauses
   over leaves and earlier layer predicates, and one or two goals over layer
   predicates -- it checks:
   - with and without the stop, the split gives the same outcome (derived or
     not), and both agree with an independent oracle: the propositional least
     model over the layer computed from which leaves have a fact;
   - without the stop every leaf is tried; with it at most every leaf, and
     strictly fewer on some systems (the stop acts);
   - mutation: a rule that stops at the first leaf not derived would report
     no counter-play on some system whose query is derivable, so a stop rule
     that ignores the layer's disjunctions is told apart;
   - the converse ([split ~prove], [split_ground_prove_leaves]): with the
     search given no attempts, a prover proving exactly the leaves without a
     fact makes the split report the query underivable exactly when the
     oracle says so, a prover proving a random subset of them never reports a
     derivable query underivable, and a prover claiming every leaf
     underivable (mutation) does on some system.

   Build and run from the repository root with
     dune build test/ground_goals_doomed.exe && ./_build/default/test/ground_goals_doomed.exe *)

open Core
module G = MuStrat.GroundGoals

let ok = ref 0
let bad = ref 0

let expect label b =
  if b then incr ok
  else (
    incr bad;
    printf "FAIL %s\n" label)

let fixture text =
  let file = Filename_unix.temp_file "ground_goals_doomed" ".smt2" in
  Out_channel.write_all file ~data:text;
  let pcsp =
    PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:false file
  in
  Sys_unix.remove file;
  pcsp

(* A random system: [facts.(i)] whether leaf [i] has a fact, [layer.(j)] the
   clauses of [A_j] (each a list of body items, [`L i] a leaf or [`A j'] an
   earlier layer predicate), [goals] the goal bodies over layer predicates. *)
type sys = {
  facts : bool array;
  layer : [ `L of int | `A of int ] list list array;
  goals : int list list;
}

let random_sys rng =
  let n_leaves = 2 + Random.State.int rng 6 in
  let n_layer = 1 + Random.State.int rng 5 in
  let facts =
    Array.init n_leaves ~f:(fun _ -> Random.State.int rng 100 < 65)
  in
  let item j =
    if j > 0 && Random.State.int rng 4 = 0 then `A (Random.State.int rng j)
    else `L (Random.State.int rng n_leaves)
  in
  let layer =
    Array.init n_layer ~f:(fun j ->
        List.init
          (1 + Random.State.int rng 3)
          ~f:(fun _ -> List.init (1 + Random.State.int rng 2) ~f:(fun _ -> item j)))
  in
  let goals =
    List.init
      (1 + Random.State.int rng 2)
      ~f:(fun _ ->
        List.dedup_and_sort ~compare:Int.compare
          (List.init
             (1 + Random.State.int rng n_layer)
             ~f:(fun _ -> Random.State.int rng n_layer)))
  in
  { facts; layer; goals }

let text s =
  let b = Buffer.create 1024 in
  Buffer.add_string b "(set-logic HORN)\n";
  Array.iteri s.facts ~f:(fun i fact ->
      Buffer.add_string b (sprintf "(declare-fun V%d (Int) Bool)\n" i);
      if fact then
        Buffer.add_string b
          (sprintf "(assert (forall ((x Int)) (=> (> x 0) (V%d x))))\n" i));
  Array.iteri s.layer ~f:(fun j _ ->
      Buffer.add_string b (sprintf "(declare-fun A%d () Bool)\n" j));
  let atom = function `L i -> sprintf "(V%d 1)" i | `A j -> sprintf "A%d" j in
  let conj = function
    | [ a ] -> a
    | xs -> sprintf "(and %s)" (String.concat ~sep:" " xs)
  in
  Array.iteri s.layer ~f:(fun j cls ->
      List.iter cls ~f:(fun body ->
          Buffer.add_string b
            (sprintf "(assert (=> %s A%d))\n" (conj (List.map body ~f:atom)) j)));
  List.iteri s.goals ~f:(fun g body ->
      Buffer.add_string b
        (sprintf "(declare-fun G%d () Bool)\n(assert (=> %s G%d))\n(assert (=> G%d false))\n"
           g
           (conj (List.map body ~f:(sprintf "A%d")))
           g g));
  Buffer.contents b

(* the query is derivable: the least model of the layer over the facts *)
let oracle s =
  let model = Array.create ~len:(Array.length s.layer) false in
  let holds = function `L i -> s.facts.(i) | `A j -> model.(j) in
  let rec fix () =
    let changed = ref false in
    Array.iteri s.layer ~f:(fun j cls ->
        if (not model.(j)) && List.exists cls ~f:(List.for_all ~f:holds) then (
          model.(j) <- true;
          changed := true));
    if !changed then fix ()
  in
  fix ();
  List.exists s.goals ~f:(List.for_all ~f:(fun j -> model.(j)))

(* the leaves in the order the split meets them: goal bodies first, each
   layer predicate's clauses on its first visit *)
let leaf_order s =
  let seen_a = Hash_set.create (module Int) in
  let seen_l = Hash_set.create (module Int) in
  let out = ref [] in
  let rec visit_a j =
    if not (Hash_set.mem seen_a j) then (
      Hash_set.add seen_a j;
      List.iter s.layer.(j) ~f:(List.iter ~f:visit))
  and visit = function
    | `A j -> visit_a j
    | `L i ->
        if not (Hash_set.mem seen_l i) then (
          Hash_set.add seen_l i;
          out := i :: !out)
  in
  List.iter s.goals ~f:(List.iter ~f:visit_a);
  List.rev !out

let outcome = function
  | G.Not_shape -> `Not_shape
  | G.Derived _ -> `Derived
  | G.Undecided { tried; _ } -> `Undecided tried
  | G.Won _ -> `Won (* only under [~smallest], which this test does not set *)
  | G.Underivable _ -> `Underivable

(* the leaf index of a leaf atom [V<i>(1)] *)
let leaf_index (p, _, _) =
  Int.of_string (String.chop_prefix_exn (Ast.Ident.name_of_pvar p) ~prefix:"V")

(* three rounds of one second each (the provers here ignore the budget) *)
let rounds i = if i < 3 then Some 1 else None

let () =
  let rng = Random.State.make [| 20261016 |] in
  let stopped = ref 0 and mutant_wrong = ref 0 and derived = ref 0 in
  let won_exact = ref 0 and lying_wrong = ref 0 in
  let n = 400 in
  for k = 1 to n do
    let s = random_sys rng in
    let cs =
      match G.clauses_of_problem (fixture (text s)) with
      | Some cs -> cs
      | None -> failwith "not clausal"
    in
    let run stop = G.split ~stop_when_doomed:stop ~ask:G.ask_z3 ~budget:200 cs in
    let off = run false and on = run true in
    let expected = oracle s in
    let leaves = List.length (leaf_order s) in
    if expected then incr derived;
    (match (outcome off, outcome on) with
    | `Derived, `Derived ->
        expect (sprintf "system %d: derived, as the oracle says" k) expected
    | `Undecided t_off, `Undecided t_on ->
        expect (sprintf "system %d: undecided, as the oracle says" k)
          (not expected);
        expect (sprintf "system %d: every leaf tried without the stop" k)
          (t_off = leaves);
        expect (sprintf "system %d: at most every leaf with the stop" k)
          (t_on <= t_off);
        if t_on < t_off then incr stopped
    | `Not_shape, `Not_shape ->
        expect (sprintf "system %d: of the shape" k) false
    | _ -> expect (sprintf "system %d: the same outcome with and without the stop" k) false);
    (* The converse ([prove]): with no attempt budget the search derives no
       leaf, so every outcome comes from the prover.  A prover that proves
       exactly the leaves without a fact wins exactly on the systems the
       oracle calls underivable; one that proves a random subset of those
       never wins on a derivable system; a prover that claims every leaf
       underivable (mutation) wins on derivable systems, so the oracle tells
       a wrong win apart. *)
    let with_prover prove =
      G.split ~stop_when_doomed:true ~prove:(prove, rounds) ~ask:G.ask_z3
        ~budget:0 cs
    in
    let exact = with_prover (fun a _ -> not s.facts.(leaf_index a)) in
    (match outcome exact with
    | `Underivable ->
        expect (sprintf "system %d: an exact prover wins only when underivable" k)
          (not expected);
        incr won_exact
    | `Undecided _ ->
        expect (sprintf "system %d: an exact prover wins when underivable" k)
          expected
    | _ -> expect (sprintf "system %d: an exact prover gives a win or nothing" k) false);
    let partial =
      with_prover (fun a _ ->
          (not s.facts.(leaf_index a)) && Random.State.bool rng)
    in
    (match outcome partial with
    | `Underivable ->
        expect (sprintf "system %d: a partial prover never wins wrongly" k)
          (not expected)
    | `Undecided _ -> ()
    | _ -> expect (sprintf "system %d: a partial prover gives a win or nothing" k) false);
    (match outcome (with_prover (fun _ _ -> true)) with
    | `Underivable when expected -> incr lying_wrong
    | _ -> ());
    (* mutation: stopping at the first leaf without a fact *)
    if
      expected
      && List.exists (leaf_order s) ~f:(fun i -> not s.facts.(i))
    then incr mutant_wrong
  done;
  expect "the stop acted on some system" (!stopped > 0);
  expect "both outcomes occur" (!derived > 0 && !derived < n);
  expect "mutation: stopping at the first failed leaf is wrong on some system"
    (!mutant_wrong > 0);
  expect "an exact prover wins on some system" (!won_exact > 0);
  expect "mutation: a prover claiming every leaf underivable wins wrongly on \
          some system"
    (!lying_wrong > 0);
  printf
    "ground_goals_doomed: the exact prover won on %d, the lying prover wrongly \
     on %d\n"
    !won_exact !lying_wrong;
  printf
    "ground_goals_doomed: %d systems, %d derivable, the stop acted on %d, the \
     first-failure mutant wrong on %d\n"
    n !derived !stopped !mutant_wrong;
  printf "%d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
