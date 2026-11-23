(* Does the ground split's literal box ([GroundGoals.split ~literal_box],
   [derive_smallest ?box], read under [split_ground_large_pass_literal_box])
   keep its contract?

   - on random grid games whose every move is guarded to stay within
     [-3, 3] (a box no larger than the clauses' literal bound), the split with
     the box stopping ([`Stop]) and recording ([`Record]) gives exactly the
     outcome, the derivation, the census of the last exploration and the
     number of cut explorations of the split without it, and no exploration
     escapes: the box changes nothing on a game the guards bound by its
     literals;
   - on random grid games with no such guard: with [`Record] the outcome and
     the census are always those without the box (recording only counts);
     with [`Stop] a win is read only where the split without the box reads
     one, a derivation only where it derives the query (and never where it
     proves a win), and the games exercise escapes, stops and wins;
   - [literal_bound] is the largest absolute integer literal (at least 1);
   - a game whose only derivation leaves the box: [U(1)] derivable through
     [U(x) <= U(x + 1)] and the fact [U(x) <= x * x > x + 1] (literals 1, so
     the box is [-1, 1], and the fact first holds at 2) -- without the box the
     query is derived; with [`Stop] the exploration stops at [U(2)] and the
     outcome is undecided, not a win.  This is the mutant check: a stop that
     left the exploration complete would read [U(1)] as proved underivable and
     the check as won.

   Build and run from the repository root with
     dune build test/ground_split_literal_box.exe &&
       ./_build/default/test/ground_split_literal_box.exe *)

open Core
open Common.Ext
open Ast
open Ast.LogicOld
module G = MuStrat.GroundGoals

let ok = ref 0
let bad = ref 0

let expect label b =
  if b then incr ok
  else (
    incr bad;
    printf "FAIL %s\n%!" label)

let x = Ident.Tvar "x"
let y = Ident.Tvar "y"
let tx = Term.mk_var x T_int.SInt
let ty = Term.mk_var y T_int.SInt
let int i = T_int.from_int i
let add t i = if i = 0 then t else T_int.mk_add t (int i)
let isorts = [ T_int.SInt; T_int.SInt ]
let u a b : G.atom = (Ident.Pvar "U", isorts, [ a; b ])
let d k a b : G.atom = (Ident.Pvar (sprintf "D%d" k), isorts, [ a; b ])

let clause ?(senv = [ (x, T_int.SInt); (y, T_int.SInt) ])
    ?(constr = Formula.mk_true ()) head body =
  { G.senv; head; body; constr }

let guard rng =
  let lit () =
    let v = if Random.State.bool rng then tx else ty in
    let c = int (Random.State.int rng 7 - 3) in
    match Random.State.int rng 4 with
    | 0 -> Formula.geq v c
    | 1 -> Formula.leq v c
    | 2 -> Formula.eq v c
    | _ -> Formula.neq v c
  in
  match Random.State.int rng 4 with
  | 0 -> Formula.mk_true ()
  | 1 -> lit ()
  | 2 -> Formula.and_of [ lit (); lit () ]
  | _ -> Formula.or_of [ lit (); lit () ]

(* [-3 <= t <= 3] *)
let in_box t = Formula.and_of [ Formula.geq t (int (-3)); Formula.leq t (int 3) ]

(* A grid game as in the tries test; with [bounded], every move's successor
   state is guarded to lie in [-3, 3], and the starts lie in [-2, 2]. *)
let random_game ~bounded rng =
  let m = 1 + Random.State.int rng 3 in
  let cs = ref [] in
  let addc c = cs := c :: !cs in
  for _ = 0 to Random.State.int rng 3 do
    addc (clause ~constr:(guard rng) (Some (u tx ty)) [])
  done;
  addc
    (clause ~constr:(guard rng)
       (Some (u tx ty))
       (List.init m ~f:(fun k -> d k tx ty)));
  for k = 0 to m - 1 do
    let shift () = Random.State.int rng 3 - 1 in
    let moves = 1 + Random.State.int rng 2 in
    for _ = 1 to moves do
      let nx = add tx (shift ()) and ny = add ty (shift ()) in
      let constr =
        if bounded then Formula.and_of [ guard rng; in_box nx; in_box ny ]
        else guard rng
      in
      addc (clause ~constr (Some (d k tx ty)) [ u nx ny ])
    done;
    if Random.State.bool rng then
      addc (clause ~constr:(guard rng) (Some (d k tx ty)) [])
  done;
  let alts = 1 + Random.State.int rng 3 in
  let start () =
    (int (Random.State.int rng 5 - 2), int (Random.State.int rng 5 - 2))
  in
  for i = 0 to alts - 1 do
    let alt = (Ident.Pvar (sprintf "Alt%d" i), [], []) in
    for _ = 0 to Random.State.int rng 2 do
      let a, b = start () in
      addc (clause ~senv:[] (Some alt) [ u a b ])
    done
  done;
  addc
    (clause ~senv:[] None
       (List.init alts ~f:(fun i -> (Ident.Pvar (sprintf "Alt%d" i), [], []))));
  List.permute ~random_state:rng (List.rev !cs)

let describe clauses r =
  let idx (c : G.clause) =
    match List.findi clauses ~f:(fun _ c' -> phys_equal c c') with
    | Some (i, _) -> i
    | None -> -1
  in
  let rec tree (n : G.node) =
    sprintf "%s#%d[%s]" (G.key n.pvar n.args) (idx n.clause)
      (String.concat_map_list ~sep:";" n.children ~f:tree)
  in
  match r with
  | G.Not_shape -> "not-shape"
  | Undecided { leaves; derived; tried } ->
      sprintf "undecided %d %d %d" leaves derived tried
  | Won { leaves; proved } -> sprintf "won %d %d" leaves proved
  | Underivable { leaves; proven; asked } ->
      sprintf "underivable %d %d %d" leaves proven asked
  | Derived { leaves; derived; root } ->
      sprintf "derived %d %d %s" leaves derived (tree root)

(* one split: the outcome with its census, and the escapes counted *)
let run ?literal_box ~opts clauses =
  let stop_at_root, budget, budget_after_cut = opts in
  let cuts0 = !G.smallest_cuts and esc0 = !G.smallest_escapes in
  let r =
    G.split ~stop_when_doomed:true ~smallest:true ~stop_at_root
      ?budget_after_cut ?literal_box
      ~ask:(fun _ -> None)
      ~budget clauses
  in
  let a, un, c = !G.last_smallest_stats in
  ( sprintf "%s | %d %d %b | cuts %d" (describe clauses r) a un c
      (!G.smallest_cuts - cuts0),
    !G.smallest_escapes - esc0 )

let random_opts rng =
  ( Random.State.bool rng,
    (match Random.State.int rng 3 with
    | 0 -> 1 + Random.State.int rng 10
    | 1 -> 10 + Random.State.int rng 100
    | _ -> 2000),
    if Random.State.bool rng then Some (1 + Random.State.int rng 20) else None
  )

let test_bounded rng =
  let differ = ref 0 and escaped = ref 0 and won = ref 0 and derived = ref 0 in
  for _ = 1 to 1500 do
    let clauses = random_game ~bounded:true rng in
    let opts = random_opts rng in
    let plain, _ = run ~opts clauses in
    let stop, e1 = run ~literal_box:`Stop ~opts clauses in
    let record, e2 = run ~literal_box:`Record ~opts clauses in
    if String.is_prefix plain ~prefix:"won" then incr won;
    if String.is_prefix plain ~prefix:"derived" then incr derived;
    escaped := !escaped + e1 + e2;
    if not (String.equal plain stop && String.equal plain record) then (
      incr differ;
      if !differ <= 3 then printf "  plain: %s\n  stop:  %s\n" plain stop)
  done;
  printf "bounded games: %d won, %d derived\n" !won !derived;
  expect "bounded games: the box changes nothing (1500 games)" (!differ = 0);
  expect "bounded games: no exploration escapes" (!escaped = 0);
  expect "bounded games exercise wins and derivations"
    (!won > 50 && !derived > 50)

let kind s = List.hd_exn (String.split s ~on:' ')

let test_unbounded rng =
  let record_differ = ref 0 and unsound = ref 0 in
  let escapes = ref 0 and changed = ref 0 and won_stop = ref 0 in
  for _ = 1 to 1500 do
    let clauses = random_game ~bounded:false rng in
    let opts = random_opts rng in
    let plain, _ = run ~opts clauses in
    let record, e = run ~literal_box:`Record ~opts clauses in
    let stop, _ = run ~literal_box:`Stop ~opts clauses in
    (* the query's status at an ample budget, without the box *)
    let ample, _ = run ~opts:(false, 20000, None) clauses in
    if e > 0 then incr escapes;
    if not (String.equal plain record) then incr record_differ;
    if not (String.equal plain stop) then incr changed;
    (match kind stop with
    | "won" ->
        incr won_stop;
        if not (String.equal (kind plain) "won") then incr unsound
    | "derived" ->
        if String.equal (kind plain) "won" || String.equal (kind ample) "won"
        then incr unsound
    | _ -> ());
    if
      String.equal (kind stop) "won"
      && String.equal (kind ample) "derived"
    then incr unsound
  done;
  printf "unbounded games: %d escaped, %d changed by the stop, %d won with it\n"
    !escapes !changed !won_stop;
  expect "unbounded games: recording changes nothing" (!record_differ = 0);
  expect "unbounded games: the stop reads no win or derivation the split \
          without it contradicts" (!unsound = 0);
  expect "unbounded games exercise escapes, stops and wins"
    (!escapes > 50 && !changed > 10 && !won_stop > 50)

let test_bound () =
  let c =
    clause
      ~constr:(Formula.leq tx (int (-7)))
      (Some (u tx (int 5)))
      [ u (add tx 2) ty ]
  in
  expect "literal_bound reads the largest absolute literal"
    (match G.literal_bound [ c ] with
    | Some m -> Z.equal m (Z.of_int 7)
    | None -> false);
  expect "literal_bound is at least 1"
    (match G.literal_bound [ clause (Some (u tx ty)) [] ] with
    | Some m -> Z.equal m Z.one
    | None -> false)

let test_escape_only_derivation () =
  let senv = [ (x, T_int.SInt) ] in
  let v a : G.atom = (Ident.Pvar "V", [ T_int.SInt ], [ a ]) in
  let clauses =
    [
      clause ~senv (Some (v tx)) [ v (add tx 1) ];
      clause ~senv
        ~constr:(Formula.gt (T_int.mk_mul tx tx) (add tx 1))
        (Some (v tx)) [];
      clause ~senv:[] None [ v (int 1) ];
    ]
  in
  let opts = (false, 1000, None) in
  let plain, _ = run ~opts clauses in
  let stop, e = run ~literal_box:`Stop ~opts clauses in
  expect "escape-only game: derived without the box"
    (String.equal (kind plain) "derived");
  expect "escape-only game: the stop escapes" (e = 1);
  expect "escape-only game: undecided, never won, with the stop"
    (String.equal (kind stop) "undecided")

let () =
  let rng = Random.State.make [| 2026; 10; 31 |] in
  test_bound ();
  test_escape_only_derivation ();
  test_bounded rng;
  test_unbounded rng;
  printf "ground_split_literal_box: %d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
