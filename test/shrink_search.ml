(* Does the search behind [shrink_candidate_literals] keep its contract?

   [Synthesis.SolutionTemplate.ShrinkSearch.run ~max_calls ~count ~ask model] asks for
   models under a bound on their count and keeps the best.  Held here against
   fake oracles over integer "models" whose count is the value itself:
     (a) the result is the input or a value [ask] returned, and its count is at
         most the input's;
     (b) [ask] is called at most [max_calls] times, and never with a bound
         below -1 or at or above the count in hand;
     (c) with enough calls and an oracle that answers every bound at or above a
         floor [f], the result is exactly [f];
     (d) with an oracle that refutes everything (or times out), the input is
         returned unchanged;
     (e) an oracle that returns a model over the bound it was asked is not
         trusted: the model in hand is kept;
     (f) with zero calls the input is returned.
   No solver is run.
     dune build test/shrink_search.exe && ./_build/default/test/shrink_search.exe *)
open Core

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    print_endline ("VIOLATION " ^ name))

let run ~max_calls ~ask n0 =
  let calls = ref [] in
  let ask m =
    calls := m :: !calls;
    ask m
  in
  let res, n = Synthesis.SolutionTemplate.ShrinkSearch.run ~max_calls ~count:Fn.id ~ask n0 in
  (res, n, List.rev !calls)

let () =
  (* floor oracles: any bound >= f is answered with a model of count
     between f and the bound *)
  for n0 = 0 to 25 do
    for f = 0 to n0 do
      for max_calls = 0 to 8 do
        let returned = ref [] in
        let ask m =
          if m >= f then (
            let v = max f (m - (m mod 3)) in
            let v = if v > m then m else v in
            returned := v :: !returned;
            Some v)
          else None
        in
        let res, n, calls = run ~max_calls ~ask n0 in
        let tag = sprintf "n0=%d f=%d calls=%d" n0 f max_calls in
        check ("(a) origin " ^ tag) (res = n0 || List.mem !returned res ~equal:( = ));
        check ("(a) no larger " ^ tag) (res <= n0 && n = res);
        check ("(b) call count " ^ tag) (List.length calls <= max_calls);
        check ("(b) bounds " ^ tag) (List.for_all calls ~f:(fun m -> m >= -1 && m < n0));
        if max_calls >= 6 then check ("(c) minimal " ^ tag) (res = f);
        if max_calls = 0 then check ("(f) zero calls " ^ tag) (res = n0 && List.is_empty calls)
      done
    done;
    let res, _, _ = run ~max_calls:8 ~ask:(fun _ -> None) n0 in
    check (sprintf "(d) all refuted n0=%d" n0) (res = n0);
    let res, _, _ = run ~max_calls:8 ~ask:(fun m -> Some (m + 1)) n0 in
    check (sprintf "(e) over-bound model n0=%d" n0) (res = n0)
  done;
  printf "shrink_search: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
