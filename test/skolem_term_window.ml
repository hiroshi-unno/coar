(* Does the recency window of MuStrat's Skolem term sets keep its contract?

   Under [skolem_term_window = Some n] a Skolem key keeps its [n] most recent
   terms, newest first.  [SkolemTermWindow.update ~n ~equal order fresh] must
   put [fresh] first, drop an earlier copy of it rather than keep two, keep
   the other terms in their order, and cut the list at [max 1 n].  The window
   is what bounds the product of term alternatives a check is built with, so
   a list that grows past [n] defeats it, and a list that drops the newest
   term drops the move the last refinement found.  Checked on every list of
   up to five distinct small integers, every fresh value and every window
   from 0 to 6, against a reference written independently: the reference
   builds the result by appending, the implementation by filtering. *)

open Core

let reference ~n order fresh =
  let n = max 1 n in
  let rec go acc = function
    | [] -> List.rev acc
    | _ when List.length acc >= n -> List.rev acc
    | x :: rest -> if x = fresh then go acc rest else go (x :: acc) rest
  in
  go [ fresh ] order

(* every list of distinct elements of [0 .. 5] of length at most [k] *)
let rec lists k =
  if k = 0 then [ [] ]
  else
    [] :: List.concat_map (lists (k - 1)) ~f:(fun l ->
        List.filter_map (List.init 6 ~f:Fn.id) ~f:(fun x ->
            if List.mem l x ~equal:Int.equal then None else Some (x :: l)))
    |> List.dedup_and_sort ~compare:(List.compare Int.compare)

let () =
  let checked = ref 0 and failed = ref 0 in
  List.iter (lists 5) ~f:(fun order ->
      for fresh = 0 to 6 do
        for n = 0 to 6 do
          incr checked;
          let got = MuStrat.Solver.SkolemTermWindow.update ~n ~equal:Int.equal order fresh in
          let want = reference ~n order fresh in
          let ok =
            List.equal Int.equal got want
            && (match got with x :: _ -> x = fresh | [] -> false)
            && List.length got <= max 1 n
            && not (List.contains_dup got ~compare:Int.compare)
          in
          if not ok then (
            incr failed;
            if !failed <= 5 then
              printf "FAIL n=%d order=[%s] fresh=%d got=[%s] want=[%s]\n" n
                (String.concat ~sep:";" (List.map order ~f:Int.to_string))
                fresh
                (String.concat ~sep:";" (List.map got ~f:Int.to_string))
                (String.concat ~sep:";" (List.map want ~f:Int.to_string)))
        done
      done);
  (* mutation check: a window that forgets to drop the earlier copy of
     [fresh] is told apart by the reference *)
  let mutant ~n order fresh = List.take (fresh :: order) (max 1 n) in
  let caught =
    List.exists (lists 3) ~f:(fun order ->
        List.exists (List.init 6 ~f:Fn.id) ~f:(fun fresh ->
            not
              (List.equal Int.equal (mutant ~n:3 order fresh)
                 (reference ~n:3 order fresh))))
  in
  printf "skolem_term_window: %d checked, %d failed, mutant %s\n" !checked
    !failed
    (if caught then "caught" else "NOT caught");
  if !failed > 0 || not caught then exit 1
