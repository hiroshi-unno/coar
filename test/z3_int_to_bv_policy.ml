open Core
module ZI = Z3Smt.Z3interface

let ok = ref 0
let violations = ref 0

let report name pass =
  if pass then incr ok else incr violations;
  printf "%s %s\n%!" (if pass then "ok  " else "FAIL") name

let all_false : ZI.int_to_bv_policy =
  {
    range = false;
    mod_pow2 = false;
    twins = false;
    split_ask_original = false;
    pow2_shifts = false;
  }

let mixed : ZI.int_to_bv_policy =
  {
    range = true;
    mod_pow2 = true;
    twins = false;
    split_ask_original = true;
    pow2_shifts = true;
  }

let complement (p : ZI.int_to_bv_policy) : ZI.int_to_bv_policy =
  {
    range = not p.range;
    mod_pow2 = not p.mod_pow2;
    twins = not p.twins;
    split_ask_original = not p.split_ask_original;
    pow2_shifts = not p.pow2_shifts;
  }

let equal_policy (a : ZI.int_to_bv_policy) (b : ZI.int_to_bv_policy) =
  Bool.equal a.range b.range
  && Bool.equal a.mod_pow2 b.mod_pow2
  && Bool.equal a.twins b.twins
  && Bool.equal a.split_ask_original b.split_ask_original
  && Bool.equal a.pow2_shifts b.pow2_shifts

let set_fallback b =
  ZI.set_int_to_bv_range b;
  ZI.set_int_to_bv_mod_pow2 b;
  ZI.set_int_to_bv_twins b;
  ZI.set_int_to_bv_split_ask_original b;
  ZI.set_int_to_bv_pow2_shifts b

let () =
  set_fallback false;
  Exn.protect
    ~finally:(fun () -> set_fallback false)
    ~f:(fun () ->
      report "legacy fallback is all false"
        (equal_policy all_false (ZI.int_to_bv_policy ()));
      let outer_seen, child_seen, inner_seen, restored =
        ZI.with_int_to_bv_policy mixed (fun () ->
            let outer_seen = ZI.int_to_bv_policy () in
            let child_seen = Domain.spawn ZI.int_to_bv_policy |> Domain.join in
            let inner_seen =
              ZI.with_int_to_bv_policy all_false ZI.int_to_bv_policy
            in
            (outer_seen, child_seen, inner_seen, ZI.int_to_bv_policy ()))
      in
      report "outer owns all five fields" (equal_policy mixed outer_seen);
      report "child inherits one complete policy" (equal_policy mixed child_seen);
      report "inner explicitly owns all false" (equal_policy all_false inner_seen);
      report "inner restores outer" (equal_policy mixed restored);
      let range_off, range_on, range_restored =
        ZI.with_int_to_bv_policy mixed (fun () ->
            let range_off =
              ZI.with_int_to_bv_range false ZI.int_to_bv_policy
            in
            let range_on = ZI.with_int_to_bv_range true ZI.int_to_bv_policy in
            (range_off, range_on, ZI.int_to_bv_policy ()))
      in
      report "range override preserves four siblings"
        (equal_policy { mixed with range = false } range_off);
      report "range-on override preserves four siblings"
        (equal_policy mixed range_on);
      report "range override restores outer" (equal_policy mixed range_restored);
      let () =
        try ZI.with_int_to_bv_policy mixed (fun () -> raise Exit)
        with Exit -> ()
      in
      report "exception restores fallback"
        (equal_policy all_false (ZI.int_to_bv_policy ()));
      report "legacy setter cannot perturb active policy"
        (ZI.with_int_to_bv_policy mixed (fun () ->
             let opposite = complement mixed in
             ZI.set_int_to_bv_range opposite.range;
             ZI.set_int_to_bv_mod_pow2 opposite.mod_pow2;
             ZI.set_int_to_bv_twins opposite.twins;
             ZI.set_int_to_bv_split_ask_original opposite.split_ask_original;
             ZI.set_int_to_bv_pow2_shifts opposite.pow2_shifts;
             equal_policy mixed (ZI.int_to_bv_policy ()))));
  printf "%d ok, %d violations\n" !ok !violations;
  exit (if !violations = 0 then 0 else 1)
