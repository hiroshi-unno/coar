open Core
module ZI = Z3Smt.Z3interface

let ok = ref 0
let violations = ref 0

let report name pass =
  if pass then incr ok else incr violations;
  printf "%s %s\n%!" (if pass then "ok  " else "FAIL") name

let chain = ([ ("skip", 7) ], "smt")
let outer : ZI.fp_policy = { fresh_context = true; tactic_chain = Some chain }
let inner : ZI.fp_policy = { fresh_context = false; tactic_chain = None }

let equal_policy (a : ZI.fp_policy) (b : ZI.fp_policy) =
  Bool.equal a.fresh_context b.fresh_context
  && Option.equal
       (fun (xs, x) (ys, y) ->
         List.equal
           (fun (a, i) (b, j) -> String.equal a b && Int.equal i j)
           xs ys
         && String.equal x y)
       a.tactic_chain b.tactic_chain

let () =
  ZI.set_fp_fresh_context false;
  let fallback = ZI.fp_policy () in
  report "legacy fallback is false/None"
    ((not fallback.fresh_context) && Option.is_none fallback.tactic_chain);
  let outer_seen, child_seen, inner_seen, restored =
    ZI.with_fp_policy outer (fun () ->
        let outer_seen = ZI.fp_policy () in
        let child_seen = Domain.spawn ZI.fp_policy |> Domain.join in
        let inner_seen = ZI.with_fp_policy inner ZI.fp_policy in
        (outer_seen, child_seen, inner_seen, ZI.fp_policy ()))
  in
  report "outer owns both fields" (equal_policy outer outer_seen);
  report "child inherits one complete policy" (equal_policy outer child_seen);
  report "inner explicitly owns false/None" (equal_policy inner inner_seen);
  report "inner restores outer" (equal_policy outer restored);
  let raised =
    try ZI.with_fp_policy outer (fun () -> raise Exit) with Exit -> ()
  in
  report "exception restores fallback"
    (Stdlib.(raised = ()) && equal_policy fallback (ZI.fp_policy ()));
  let rejects policy =
    try
      ZI.with_fp_policy policy ignore;
      false
    with Invalid_argument _ -> true
  in
  report "unknown tactic is rejected"
    (rejects { outer with tactic_chain = Some ([], "not-a-z3-tactic") });
  report "non-positive budget is rejected"
    (rejects { outer with tactic_chain = Some ([ ("skip", 0) ], "smt") });
  report "rejected nested policy preserves outer"
    (ZI.with_fp_policy outer (fun () ->
         let rejected =
           rejects { inner with tactic_chain = Some ([], "not-a-z3-tactic") }
         in
         rejected && equal_policy outer (ZI.fp_policy ())));
  printf "%d ok, %d violations\n" !ok !violations;
  exit (if !violations = 0 then 0 else 1)
