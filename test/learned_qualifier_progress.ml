(* Does an Adm/Integ template claim progress from a learned qualifier exactly
   when its present piece count gives that qualifier a guard to control?

   No solver runs.  The test instantiates each template at one and two pieces;
   it pins the contract used by the unsat-core learner to avoid immediately
   repeating an identical synthesis question. *)
open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    print_endline ("VIOLATION " ^ name))

let adm_config nd =
  match
    Template.AdmPredicate.Config.of_yojson
    @@ Yojson.Safe.from_string (sprintf {|{ "number_of_expr": %d }|} nd)
  with
  | Ok c -> c
  | Error e -> failwith e

let integ_config nd =
  match
    Template.IntegPredicate.Config.of_yojson
    @@ Yojson.Safe.from_string (sprintf {|{ "number_of_expr": %d }|} nd)
  with
  | Ok c -> c
  | Error e -> failwith e

let adm nd : (module Template.Function.Type) =
  (module Template.AdmPredicate.Make
            (struct
              let config = adm_config nd
            end)
            (struct
              let name = Ident.Tvar "A"
              let sorts = [ T_real.SReal; T_real.SReal ]
              let fenv = FunEnv.mk_empty ()
              let id = None
              let adm = Kind.Adm_expectation
            end))

let integ nd : (module Template.Function.Type) =
  (module Template.IntegPredicate.Make
            (struct
              let config = integ_config nd
            end)
            (struct
              let name = Ident.Tvar "I"
              let sorts = [ T_real.SReal; T_real.SReal ]
              let fenv = FunEnv.mk_empty ()
              let id = None
            end))

let qualifier_effect ft has_new =
  Synthesis.SolutionTemplate.learned_qualifier_effect ft ~has_new

let reduction_progress ft quals_changed terms_changed =
  Synthesis.SolutionTemplate.reduced_vocabulary_is_progress ft ~quals_changed
    ~terms_changed

let is expected actual = Stdlib.(expected = actual)

let check_reduction label ft ~reads =
  check
    (label ^ " unchanged vocabulary is not progress")
    (not (reduction_progress ft false false));
  check
    (label ^ " qualifier-only reduction follows the reader")
    (Bool.equal reads (reduction_progress ft true false));
  check
    (label ^ " term-only reduction is progress")
    (reduction_progress ft false true);
  check
    (label ^ " term and qualifier reduction is progress")
    (reduction_progress ft true true)

let () =
  let open Synthesis.SolutionTemplate in
  check "no new Adm qualifier is not progress"
    (is No_new (qualifier_effect (adm 1) false));
  check "one-piece Adm retains without claiming progress"
    (is Retained_unread (qualifier_effect (adm 1) true));
  check "two-piece Adm reads learned qualifier"
    (is Progress (qualifier_effect (adm 2) true));
  check "no new Integ qualifier is not progress"
    (is No_new (qualifier_effect (integ 1) false));
  check "one-piece Integ retains without claiming progress"
    (is Retained_unread (qualifier_effect (integ 1) true));
  check "two-piece Integ reads learned qualifier"
    (is Progress (qualifier_effect (integ 2) true));
  check_reduction "one-piece Adm" (adm 1) ~reads:false;
  check_reduction "two-piece Adm" (adm 2) ~reads:true;
  check_reduction "one-piece Integ" (integ 1) ~reads:false;
  check_reduction "two-piece Integ" (integ 2) ~reads:true;
  printf "learned qualifier readers: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
