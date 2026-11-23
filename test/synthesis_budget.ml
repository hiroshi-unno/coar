(* Does the synthesis budget move between queries as [SynthesisBudget]'s
 * [keep] argument says?  The synthesizer always passes [keep] true; false is
 * the old reset, which left the doubled budget unread.
 *
 * [SynthesisBudget] computes the Z3 budget of the template synthesizer's
 * query after a timeout and after a template rebuild.  Checked here:
 *   - [keep] false: a timeout doubles the budget, uncapped, and every rebuild
 *     returns to the configured budget, whatever its reason;
 *   - [keep] true: a timeout doubles up to the cap; a rebuild caused only by a
 *     timeout keeps the current budget (capped); any other rebuild returns to
 *     the configured budget;
 *   - the cap is four times the configured budget unless stated, and never
 *     below the configured budget;
 *   - no budget stays no budget;
 *   - [ask_reasking] ([reask_on_timeout_without_rebuild]), over a scripted
 *     ask whose constraint set is generated once: a timeout-only answer is
 *     asked again, unchanged, at the doubled budget while the budget can
 *     grow (16, 32, 64 s, then the timeout at the cap is returned for the
 *     rebuild); an answer that is not a timeout, a timeout-labelled answer
 *     that did not raise the budget (Z3's [unknown]), no budget, a passed
 *     deadline and the switch off are asked once, as before.
 *   - [blame_after_learning] ([learning.widen.from_core_after_timeout]):
 *     off, the last map whatever it is; on, the newest informative map of
 *     the last and the earlier ones, and the last when none is;
 *   - [Z3interface.incr_check_sat_unsat_core ~asserted:true], the re-ask
 *     itself: on a solver that holds the tracked constraints of the first
 *     ask it asserts nothing (the assertion count is unchanged) and gives
 *     the first ask's answer -- the same unsat core, or a model of the same
 *     query -- with the untracked constraints pushed and popped as before.
 * The budget functions are pure; the last part asks Z3 four small
 * questions.
 *
 *   dune build test/synthesis_budget.exe && ./_build/default/test/synthesis_budget.exe *)

open Core
open PCSatCommon
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let check name b =
  if b then incr ok
  else (
    incr bad;
    printf "FAILED: %s\n" name)

let eq = Option.equal Int.equal

let () =
  let open SynthesisBudget in
  let configured = Some 16000 in
  let cap = cap_of ~configured ~max_timeout:None in
  check "default cap is four times the budget" (eq cap (Some 64000));
  check "stated cap is used"
    (eq (cap_of ~configured ~max_timeout:(Some 40000)) (Some 40000));
  check "cap never below the configured budget"
    (eq (cap_of ~configured ~max_timeout:(Some 1000)) configured);
  check "no budget, no cap"
    (eq (cap_of ~configured:None ~max_timeout:(Some 5)) None);
  (* [keep] false: the old reset *)
  let t = ref configured in
  for _ = 1 to 5 do
    t := after_timeout ~keep:false ~cap !t
  done;
  check "off: doubling uncapped" (eq !t (Some (16000 * 32)));
  List.iter [ Timeout_only; Other ] ~f:(fun r ->
      check "off: every rebuild resets"
        (eq (on_rebuild ~keep:false ~configured ~cap ~current:!t r) configured));
  (* [keep] true: the sequence 16, 32, 64, 64 across timeout-only rebuilds *)
  let seq = ref [] in
  let t = ref configured in
  for _ = 1 to 4 do
    seq := !t :: !seq;
    t := after_timeout ~keep:true ~cap !t;
    t := on_rebuild ~keep:true ~configured ~cap ~current:!t Timeout_only
  done;
  check "on: 16, 32, 64, 64 s across timeout-only rebuilds"
    (List.equal eq (List.rev !seq)
       [ Some 16000; Some 32000; Some 64000; Some 64000 ]);
  check "on: another rebuild resets"
    (eq (on_rebuild ~keep:true ~configured ~cap ~current:!t Other) configured);
  check "on: a kept budget above the cap is capped"
    (eq
       (on_rebuild ~keep:true ~configured ~cap ~current:(Some 999999)
          Timeout_only)
       cap);
  check "no budget stays none (off)"
    (eq (after_timeout ~keep:false ~cap None) None);
  check "no budget stays none (on)"
    (eq
       (on_rebuild ~keep:true ~configured:None ~cap:None ~current:None
          Timeout_only)
       None);
  (* [ask_reasking] over a scripted query.  [gen] stands for constraint
     generation and is called once, before the driver, as the synthesizer
     does; each ask records whether it was a re-ask and the budget it ran
     under, and a [`Timeout] answer doubles the budget as the timeout path
     does. *)
  let run ~reask ?(expired = false) ?(start = configured) script =
    let gens = ref 0 and asks = ref [] and budget = ref start in
    let script = ref script in
    let gen () = incr gens in
    gen ();
    let r =
      ask_reasking ~reask
        ~timeout_only:(function `Timeout | `Unknown -> true | _ -> false)
        ~budget:(fun () -> !budget)
        ~expired:(fun () -> expired)
        (fun ~again ->
          asks := (again, !budget) :: !asks;
          let a =
            match !script with
            | [] -> `Timeout
            | a :: rest ->
                script := rest;
                a
          in
          (match a with
          | `Timeout -> budget := after_timeout ~keep:true ~cap !budget
          | _ -> ());
          a)
    in
    (r, !gens, List.rev !asks, !budget)
  in
  let asks_eq = List.equal (fun (a, b) (c, d) -> Bool.equal a c && eq b d) in
  let r, gens, asks, _ = run ~reask:true [ `Timeout; `Sat ] in
  check "reask: timeout then sat answers sat" (Poly.equal r `Sat);
  check "reask: no second constraint generation" (gens = 1);
  check "reask: second ask is a re-ask at the doubled budget"
    (asks_eq asks [ (false, Some 16000); (true, Some 32000) ]);
  let r, gens, asks, b = run ~reask:true [] in
  check "reask: timeouts up to the cap, then returned for the rebuild"
    (Poly.equal r `Timeout && gens = 1
    && asks_eq asks
         [ (false, Some 16000); (true, Some 32000); (true, Some 64000) ]
    && eq b (Some 64000));
  let r, _, asks, _ = run ~reask:true [ `Core ] in
  check "reask: an unsat core is asked once (rebuild as before)"
    (Poly.equal r `Core && List.length asks = 1);
  let r, _, asks, _ = run ~reask:true [ `Unknown ] in
  check "reask: a timeout label that did not raise the budget is asked once"
    (Poly.equal r `Unknown && List.length asks = 1);
  let _, _, asks, _ = run ~reask:true ~start:None [ `Timeout ] in
  check "reask: no budget, one ask" (List.length asks = 1);
  let _, _, asks, _ = run ~reask:true ~expired:true [ `Timeout ] in
  check "reask: a passed deadline, one ask" (List.length asks = 1);
  let _, _, asks, _ = run ~reask:true ~start:(Some 64000) [ `Timeout ] in
  check "reask: a budget already at the cap, one ask" (List.length asks = 1);
  let r, gens, asks, _ = run ~reask:false [ `Timeout; `Sat ] in
  check "off: one ask, the timeout returned"
    (Poly.equal r `Timeout && gens = 1
    && asks_eq asks [ (false, Some 16000) ]);
  (* the re-ask at the Z3 interface *)
  let ctx = Z3.mk_context [ ("model", "true") ] in
  let x = Term.mk_var (Ident.Tvar "reask_x") T_int.SInt in
  let int n = T_int.mk_int (Z.of_int n) in
  let ask ~tracking_state ~asserted solver map non_tracked =
    Z3Smt.Z3interface.incr_check_sat_unsat_core ~tracking_state ~id:None ~asserted
      ~timeout:(Some 5000) ~non_tracked solver ctx Map.Poly.empty Set.Poly.empty map
  in
  let count solver = List.length (Z3.Solver.get_assertions solver) in
  let unsat_map =
    Map.Poly.of_alist_exn
      [ ("L1", Formula.gt x (int 0)); ("L2", Formula.lt x (int 0)) ]
  in
  let solver = Z3.Solver.mk_solver ctx None in
  let tracking_state = Z3Smt.Z3interface.create_core_tracking_state () in
  let core = function
    | `Unsat keys -> Some (List.sort ~compare:String.compare keys)
    | _ -> None
  in
  let first = ask ~tracking_state ~asserted:false solver unsat_map Set.Poly.empty in
  let n1 = count solver in
  let again = ask ~tracking_state ~asserted:true solver unsat_map Set.Poly.empty in
  check "re-ask: same unsat core"
    (Option.is_some (core first)
    && Option.equal (List.equal String.equal) (core first) (core again));
  check "re-ask: nothing asserted again" (n1 = count solver);
  let sat_map = Map.Poly.of_alist_exn [ ("L3", Formula.geq x (int 3)) ] in
  let solver = Z3.Solver.mk_solver ctx None in
  let tracking_state = Z3Smt.Z3interface.create_core_tracking_state () in
  let temp = Set.Poly.singleton (Formula.leq x (int 3)) in
  let value = function
    | `Sat model ->
        List.find_map model ~f:(fun ((v, _), t) ->
            if Ident.tvar_equal v (Ident.Tvar "reask_x") then t else None)
        |> Option.map ~f:Term.str_of
    | _ -> None
  in
  let first = ask ~tracking_state ~asserted:false solver sat_map temp in
  let n1 = count solver in
  let again = ask ~tracking_state ~asserted:true solver sat_map temp in
  check "re-ask: a model of the same query (x = 3)"
    (Option.equal String.equal (value first) (Some "3")
    && Option.equal String.equal (value again) (Some "3"));
  check "re-ask: untracked constraints popped, nothing added"
    (n1 = count solver);
  (* [blame_after_learning]: maps are strings here, "T" the timeout-only map *)
  let informative m = not (String.equal m "T") in
  let blame p last earlier =
    SynthesisBudget.blame_after_learning ~prefer_informative:p ~informative
      ~last ~earlier
  in
  check "blame: off returns the last map though it is a timeout"
    (String.equal (blame false "T" [ "a"; "core" ]) "T");
  check "blame: on, an informative last map is kept"
    (String.equal (blame true "b" [ "a"; "core" ]) "b");
  check "blame: on, a timeout falls back to the newest earlier core"
    (String.equal (blame true "T" [ "a"; "core" ]) "a");
  check "blame: on, past earlier timeouts to the search's core"
    (String.equal (blame true "T" [ "T"; "core" ]) "core");
  check "blame: on, nothing informative leaves the last map"
    (String.equal (blame true "T" [ "T"; "T" ]) "T");
  printf "synthesis_budget: %d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
