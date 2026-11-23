open Core
open Ast.LogicOld

module Cfg = struct
  let config =
    Common.Util.config_default MuCyc.Config.of_yojson "{}"
    |> MuCyc.Config.instantiate_ext_files |> Or_error.ok_exn
end

module Solver = MuCyc.Solver.Make (Cfg)

let sequent valid : MuCyc.Sequent.t =
  {
    eqvars = Map.Poly.empty;
    left_atms = [];
    left_phi = Formula.mk_true ();
    right_atms = [];
    right_phi = (if valid then Formula.mk_true () else Formula.mk_false ());
  }

let failures = ref 0
let checks = ref 0

let expect_state name holds =
  incr checks;
  if not holds then (
    incr failures;
    eprintf "FAIL %s\n%!" name)

let check ?interrupt name goals expected =
  incr checks;
  let fired = ref false in
  let print message =
    let message = Lazy.force message in
    match interrupt with
    | Some exn
      when (not !fired)
           && String.is_prefix message ~prefix:":: Proof tree overview:" ->
        fired := true;
        raise exn
    | _ -> ()
  in
  let problem =
    MuCyc.Problem.make Map.Poly.empty Set.Poly.empty []
      (List.map goals ~f:(fun (valid, hard) -> (sequent valid, None, hard)))
  in
  let result =
    MuCyc.InductiveEntailmentSearch.solve ~print ~config:Cfg.config Solver.pcsp_solver
      problem
  in
  match result with
  | Ok (actual, _)
    when Stdlib.(actual = expected) && (Option.is_none interrupt || !fired) ->
      ()
  | Ok (actual, _) ->
      incr failures;
      eprintf "FAIL %s: expected %s, got %s; interrupt fired=%b\n%!" name
        (Common.Verdict.str_of expected)
        (Common.Verdict.str_of actual)
        !fired
  | Error error ->
      incr failures;
      eprintf "FAIL %s: %s\n%!" name (Error.to_string_hum error)

let () =
  let module Search = MuCyc.InductiveEntailmentSearch in
  let module Live = MuCyc.EntailmentProofTree.LivePT in
  Search.reset_proof_tree ();
  let child =
    Domain.spawn (fun () ->
        Search.update_proof_tree Live.mk_valid;
        Search.proof_tree_snapshot ())
  in
  expect_state "a child advances its inherited proof tree"
    (match Domain.join child with Live.Valid -> true | _ -> false);
  expect_state "a child proof step does not advance its parent's tree"
    (match Search.proof_tree_snapshot () with Live.ToProve -> true | _ -> false);
  check "hard valid" [ (true, true) ] Common.Verdict.Valid;
  check "hard invalid" [ (false, true) ] Common.Verdict.Invalid;
  check "soft valid followed by hard valid"
    [ (true, false); (true, true) ]
    Common.Verdict.Valid;
  check "soft invalid followed by hard valid"
    [ (false, false); (true, true) ]
    Common.Verdict.Valid;
  check ~interrupt:Common.Timer.Timeout "hard timeout"
    [ (true, true) ]
    Common.Verdict.Unknown;
  check ~interrupt:Common.Timer.Timeout "soft timeout followed by hard valid"
    [ (true, false); (true, true) ]
    Common.Verdict.Valid;
  check ~interrupt:MuCyc.InductiveEntailmentSearch.Unkown "hard unknown"
    [ (true, true) ]
    Common.Verdict.Unknown;
  check ~interrupt:MuCyc.InductiveEntailmentSearch.Unkown
    "soft unknown followed by hard valid"
    [ (true, false); (true, true) ]
    Common.Verdict.Valid;
  (* Under a budget armed further out (as RCaml arms one around the search),
     [Timer.enable_timeout] runs its body without its handlers, and the
     search once read the remaining goals' outcome through them: only the
     first goal was attempted and, a soft one counting for nothing, the run
     answered valid whatever the hard goals said. *)
  let under_outer_budget f =
    Common.Timer.enable_timeout 600 Fn.id ignore f (fun _ r -> r) (fun _ e ->
        raise e)
  in
  under_outer_budget (fun () ->
      check "outer budget: soft valid followed by hard invalid"
        [ (true, false); (false, true) ]
        Common.Verdict.Invalid);
  under_outer_budget (fun () ->
      check "outer budget: soft invalid followed by hard valid"
        [ (false, false); (true, true) ]
        Common.Verdict.Valid);
  printf "relproof_goal_status: %d checks, %d failures\n%!" !checks !failures;
  if !failures <> 0 then exit 1
