(* Does one retained MCTS Boolean-function synthesizer serialize its learned
   search state across domains?

   [MCTS_BFSynthesizer.Make] deliberately learns one tree over successive
   calls for one truth table.  The public functor result can be retained across
   tables and called from several domains, so a table change must start fresh,
   each successful call must commit exactly one visit, and an exceptional call
   must preserve the previous committed state and release the lock.  All-positive labels take
   the leaf path and need no populated truth-table cells, keeping this test
   about state ownership rather than Z3 or qualifier evaluation. *)

open Core
open PCSatCommon

module M = Bf_synthesis.MCTS_BFSynthesizer.Make (struct
  let config =
    Bf_synthesis.MCTS_BFSynthesizer.Config.
      { verbose = false; coeff = 2.; bias = 1 }
end)

let ok = ref 0
let bad = ref 0

let check name b =
  if b then incr ok
  else (
    incr bad;
    eprintf "VIOLATION: %s\n%!" name)

let one table labels =
  match M.synthesize table ([], labels) with
  | Ok _ -> ()
  | Error e -> failwith (Error.to_string_hum e)

let () =
  let table1 = TruthTable.create_table () in
  let table2 = TruthTable.create_table () in
  let table3 = TruthTable.create_table () in
  let positive = Map.Poly.singleton 0 TruthTable.label_pos in
  let mixed =
    Map.Poly.of_alist_exn
      [ (0, TruthTable.label_pos); (1, TruthTable.label_neg) ]
  in
  one table1 positive;
  one table1 positive;
  check "visits accumulate for one table" (M.visits () = 2);
  one table2 positive;
  check "a different table starts fresh" (M.visits () = 1);
  check "mixed labels without a qualifier are declined"
    (match M.synthesize table3 ([], mixed) with
    | Error _ -> true
    | Ok _ -> false);
  check "a declined call preserves the last committed state" (M.visits () = 1);
  one table1 positive;
  check "returning to a previous table starts fresh" (M.visits () = 1);
  let per_domain = 20_000 in
  let run () =
    for _ = 1 to per_domain do
      one table1 positive
    done
  in
  let d = Domain.spawn run in
  run ();
  Domain.join d;
  check "every concurrent successful call commits one visit"
    (M.visits () = 1 + (2 * per_domain));
  printf "mcts_bfsynth_state: %d ok, %d violations\n" !ok !bad;
  if !bad <> 0 then exit 1
