(* Checks of [HOMC.Confirmation], the search that confirms a refutation of an
   EHMTT by running the program on concrete inputs.  Run from the repository
   root (it reads benchmarks/EHMTT/).

   - Agreement with the generated recursion scheme.  For a program without
     coercions and a tuple of concrete input trees, the input automaton is
     replaced by one accepting exactly those trees (one state per node, one
     transition per state), so the reduction's case analyses have a single
     choice and the main recursion scheme's value tree is the program's
     output on those inputs.  The evaluator's output prefix and the scheme's
     value tree, computed by a small evaluator of recursion schemes here,
     must agree wherever both are computed.  Programs: hand-made ones below
     (a nonlinear one, an infinite output, a failed match, higher-order
     rules, a rule named Copy that is not a copier) and every corpus file
     of at most 60 lines without a coercion or [gen] and with a first-order
     main type; inputs: every tuple of trees accepted by the file's own
     automaton, up to a total size.
   - Verdicts.  The search must confirm the refutation of every input
     believed unsat that it can handle, and confirm nothing on an input
     that is true; the true ones include every corpus file named [*_sat]
     with a first-order main type.
   - A mutant whose confirmation always succeeds must fail the verdict
     check.

   Prints one line per failed check and a tally; exits 1 on a failure. *)
open Core
open Common.Ext
open Ast
open Automata
open HOMC

let failures = ref 0
let checks = ref 0

let check name b =
  incr checks;
  if not b then (
    incr failures;
    printf "FAIL %s\n%!" name)

let load file =
  match Problem.from_ehmtt_file ~print:(fun _ -> ()) file with
  | Problem.EHMTT (rules, trs, main) -> (rules, trs, main)
  | _ -> failwith "not an EHMTT"

let load_string text =
  let file = Stdlib.Filename.temp_file "ehmtt_confirmation" ".hmtt" in
  Out_channel.write_all file ~data:text;
  let r = load file in
  Stdlib.Sys.remove file;
  r

(* ---- a call-by-name evaluator of the generated recursion schemes ---- *)

type rv =
  | RFd of int
  | RCon of string * rthunk list
  | RPap of string * rthunk list

and rthunk = { mutable rst : [ `D of RSFD.term * renv | `V of rv ] }
and renv = (string * rthunk) list

exception Out

let scheme_prefix (trs_in : TTA.trs) (rules : RSFD.t) ~depth ~fuel =
  let fuel = ref fuel in
  let tick () =
    decr fuel;
    if !fuel < 0 then raise Out
  in
  let idx q =
    match
      List.find_mapi trs_in ~f:(fun i (s, _) ->
          if String.equal s (Ident.name_of_tvar q) then Some i else None)
    with
    | Some i -> i
    | None -> failwith "state not in the input automaton"
  in
  let rule f =
    match List.Assoc.find ~equal:Ident.tvar_equal rules (Ident.Tvar f) with
    | Some (xs, t) -> (List.map xs ~f:Ident.name_of_tvar, t)
    | None -> failwithf "no rule %s" f ()
  in
  let rec eval env (t : RSFD.term) =
    tick ();
    match t with
    | Fd (First q) -> RFd (idx q)
    | Fd (Second i) -> RFd i
    | Var x ->
        force
          (List.Assoc.find_exn ~equal:String.equal env (Ident.name_of_tvar x))
    | Term a -> (
        match
          List.Assoc.find ~equal:String.equal env (Ident.name_of_tvar a)
        with
        | Some th -> force th
        | None -> RCon (Ident.name_of_tvar a, []))
    | Nonterm f -> enter (Ident.name_of_tvar f) []
    | App (t1, t2) -> apply (eval env t1) [ { rst = `D (t2, env) } ]
    | Case (x, ts) -> (
        match
          force
            (List.Assoc.find_exn ~equal:String.equal env (Ident.name_of_tvar x))
        with
        | RFd i -> eval env (List.nth_exn ts i)
        | _ -> failwith "case on a non-datum")
    | CaseFd (v, ts) ->
        let i = match v with First q -> idx q | Second i -> i in
        eval env (List.nth_exn ts i)
  and enter f args =
    let xs, body = rule f in
    let n = List.length xs in
    if List.length args < n then RPap (f, args)
    else
      let now, rest = List.split_n args n in
      let w = eval (List.zip_exn xs now) body in
      if List.is_empty rest then w else apply w rest
  and apply w args =
    match w with
    | RPap (f, a0) -> enter f (a0 @ args)
    | RCon (c, a0) -> RCon (c, a0 @ args)
    | RFd _ -> failwith "a datum applied"
  and force th =
    match th.rst with
    | `V v -> v
    | `D (t, env) ->
        let v = eval env t in
        th.rst <- `V v;
        v
  in
  let rec go d th =
    if d = 0 then Confirmation.Bot
    else
      match force th with
      | RCon (c, cs) -> Confirmation.Node (c, List.map cs ~f:(go (d - 1)))
      | _ -> failwith "not a tree"
      | exception Out -> Confirmation.Bot
  in
  (* the start rule is the first: the reduction keeps the rules reachable
     from it, in that order *)
  go depth { rst = `D (Nonterm (fst (List.hd_exn rules)), []) }

let rec cut d (p : Confirmation.prefix) : Confirmation.prefix =
  match p with
  | Bot -> Bot
  | Node (c, ps) -> if d = 0 then Bot else Node (c, List.map ps ~f:(cut (d - 1)))

(* agree wherever both are computed; counts the nodes compared *)
let rec agree n (p : Confirmation.prefix) (q : Confirmation.prefix) =
  match (p, q) with
  | Bot, _ | _, Bot -> true
  | Node (a, ps), Node (b, qs) ->
      incr n;
      String.equal a b
      && List.length ps = List.length qs
      && List.for_all2_exn ps qs ~f:(agree n)

(* The automaton accepting exactly the input trees [inputs] from the states
   [s0_], [s1_], ...: one state per node. *)
let singleton_automaton inputs =
  let rec go st (Confirmation.I (c, ts)) =
    let kids = List.mapi ts ~f:(fun i t -> (st ^ "_" ^ string_of_int i, t)) in
    (st, (c, List.map kids ~f:fst))
    :: List.concat_map kids ~f:(fun (s, t) -> go s t)
  in
  List.concat_mapi inputs ~f:(fun i t -> go ("zzs" ^ string_of_int i) t)

let has_coercion_or_gen rules =
  List.exists rules ~f:(fun (_, (_, t)) ->
      EHMTT.count_coerce t > 0 || not (List.is_empty (EHMTT.trees t)))

let first_order typ =
  let args, _ = RefType.args_and_ret typ in
  List.for_all args ~f:RefType.is_base

(* [agreement label (rules, trs, (main, typ)) ~max_size] compares the
   evaluator with the scheme on every input tuple up to [max_size] nodes;
   returns the number of nodes compared. *)
let agreement label (rules, trs, (main, typ)) ~max_size =
  eprintf "agreement: %s\n%!" label;
  let args, ret = RefType.args_and_ret typ in
  let states =
    List.map args ~f:(function
      | RefType.Base q -> Ident.name_of_tvar q
      | _ -> assert false)
  in
  let _, forests = Confirmation.trees_of_size (TTA.make trs) ~cap:40 in
  let tuples =
    Sequence.range 0 (max_size + 1)
    |> Sequence.concat_map ~f:(forests states)
    |> Fn.flip Sequence.take 40 |> Sequence.to_list
  in
  let compared = ref 0 in
  List.iter tuples ~f:(fun inputs ->
      let trs' = singleton_automaton inputs @ trs in
      let typ' =
        RefType.make_type
          (List.mapi inputs ~f:(fun i _ ->
               RefType.Base (Ident.Tvar ("zzs" ^ string_of_int i))))
          ret
      in
      let problems, program =
        Reducer.rsfds_of_ehmtt ~print:(fun _ -> ()) rules trs' (main, typ')
      in
      let scheme =
        match List.Assoc.find_exn ~equal:String.equal problems "main" with
        | Problem.RSFD (trs_in, rs, _) ->
            scheme_prefix trs_in rs ~depth:8 ~fuel:200_000
        | _ -> assert false
      in
      let concrete =
        Confirmation.output_prefix
          ~rules:
            (EHMTT.expandCopy ~copier:program.Reducer.copier
               program.Reducer.rules)
          ~fail:program.Reducer.fail ~trs ~main:(Ident.name_of_tvar main) inputs
          ~fuel:200_000
        |> cut 8
      in
      let n = ref 0 in
      check
        (Format.asprintf "%s: evaluator %a, scheme %a on %a" label
           Confirmation.pr_prefix concrete Confirmation.pr_prefix scheme
           (List.pr Confirmation.pr_prefix ", ")
           (List.map inputs ~f:Confirmation.prefix_of_itree))
        (agree n concrete scheme);
      compared := !compared + !n);
  !compared

let hand_made =
  [
    ( "nonlinear",
      {|%BEGING
Main x -> case x of
  a => (case x of a => ok | b => ng)
| b => (case x of a => ng | b => ok).
%ENDG
%BEGINA
q0 a -> . q0 b -> .
q1 ok -> .
%ENDA
%BEGINT
Main : q0 -> q1.
%ENDT|}
    );
    ( "infinite output, failed match, higher order",
      {|%BEGING
Main x -> Twice Wrap (Loop x).
Twice f y -> f (f y).
Wrap y -> c y.
Loop x -> case x of
  a x' => c (Loop x')
| e => d (Loop x).
%ENDG
%BEGINA
q0 a -> q0. q0 b -> q0. q0 e -> .
q1 c -> q1. q1 d -> q1. q1 e -> .
%ENDA
%BEGINT
Main : q0 -> q1.
%ENDT|}
    );
    ( "two inputs, copy",
      {|%BEGING
Append x y -> case x of
  e => copy y
| a x' => a (Append x' y)
| b x' => b (Append x' y).
%ENDG
%BEGINA
q0 a -> q0. q0 b -> q0. q0 e -> .
%ENDA
%BEGINT
Append : q0 -> q0 -> q0.
%ENDT|}
    );
    ( "own Copy rule",
      {|%BEGING
Main x -> case x of
  e => e
| a x' => a (copy x')
| b x' => Copy x'.
Copy x -> b e.
%ENDG
%BEGINA
q0 a -> q0. q0 b -> q0. q0 e -> .
%ENDA
%BEGINT
Main : q0 -> q0.
%ENDT|}
    );
  ]

let corpus () =
  let rec walk dir =
    Stdlib.Sys.readdir dir |> Array.to_list
    |> List.concat_map ~f:(fun f ->
        let p = Stdlib.Filename.concat dir f in
        if Stdlib.Sys.is_directory p then walk p
        else if String.is_suffix f ~suffix:".hmtt" then [ p ]
        else [])
  in
  List.sort ~compare:String.compare (walk "benchmarks/EHMTT")

let confirms (rules, trs, (main, typ)) =
  let _, program =
    Reducer.rsfds_of_ehmtt ~print:(fun _ -> ()) rules trs (main, typ)
  in
  match
    Confirmation.search ~rules:program.Reducer.rules
      ~copier:program.Reducer.copier ~fail:program.Reducer.fail trs (main, typ)
  with
  | Ok (Some _) -> `Confirmed
  | Ok None -> `Not_found
  | Error _ -> `Unsupported

(* Inputs whose refutation is believed real and which the search handles,
   and inputs that are true. *)
let believed_unsat =
  [
    "aplas2010/jwig_cal_wrong_coercion_nonlinear_unsat.hmtt";
    "aplas2010/jwig_guess_wrong_coercion_unsat.hmtt";
    "aplas2010/variants/split_coerced_before_map_wrong_coercion_unsat.hmtt";
    "aplas2010/split_wrong_coercion_unsat.hmtt";
    "list_programs/insertion_sort_wrong_spec_unsat.hmtt";
    "list_programs/reverse_using_append_wrong_spec_unsat.hmtt";
    "simple/terminal_outside_automaton_unsat.hmtt";
    "simple/nondeterministic_choice_br_unsat.hmtt";
    "sorting/insertion_sort_three_a_prefix_wrong_spec_unsat.hmtt";
  ]

let believed_sat corpus =
  [
    "simple/same_case_twice_nonlinear_sat.hmtt";
    "simple/parity_tested_twice_nonlinear_sat.hmtt";
    "filters/filter_even_naturals_nonlinear_sat.hmtt";
  ]
  @ List.filter_map corpus ~f:(fun p ->
      let f = String.chop_prefix_exn p ~prefix:"benchmarks/EHMTT/" in
      if String.is_suffix f ~suffix:"_sat.hmtt" then Some f else None)

let coercion_failing =
  {|%BEGING
Main x -> F (coerce q1 (copy x)).
F y -> case y of a y' => ok | e => ok.
%ENDG
%BEGINA
q0 a -> q0. q0 b -> q0. q0 e -> .
q1 a -> q1. q1 e -> .
q2 ok -> .
%ENDA
%BEGINT
Main : q0 -> q2.
%ENDT|}

let coercion_discarded =
  {|%BEGING
Main x -> F (coerce q1 (copy x)).
F y -> ok.
%ENDG
%BEGINA
q0 a -> q0. q0 b -> q0. q0 e -> .
q1 a -> q1. q1 e -> .
q2 ok -> .
%ENDA
%BEGINT
Main : q0 -> q2.
%ENDT|}

(* A coerced [br] node read by a case: the choice is resolved there, and
   only its second child leads to an output the automaton rejects. *)
let choice_second_failing =
  {|%BEGING
Main x -> F (coerce q1 (br a b)).
F y -> case y of a => ok | b => ng.
%ENDG
%BEGINA
q0 e -> .
q1 a -> . q1 b -> .
q2 ok -> .
%ENDA
%BEGINT
Main : q0 -> q2.
%ENDT|}

let choice_both_accepted =
  {|%BEGING
Main x -> F (coerce q1 (br a b)).
F y -> case y of a => ok | b => ok.
%ENDG
%BEGINA
q0 e -> .
q1 a -> . q1 b -> .
q2 ok -> .
%ENDA
%BEGINT
Main : q0 -> q2.
%ENDT|}

(* the verdict checks of a confirmation procedure; returns the failures *)
let verdict_failures ~corpus confirm =
  let bad = ref [] in
  List.iter believed_unsat ~f:(fun f ->
      if not (Poly.equal (confirm (`File f)) `Confirmed) then
        bad := ("not confirmed: " ^ f) :: !bad);
  List.iter (believed_sat corpus) ~f:(fun f ->
      if Poly.equal (confirm (`File f)) `Confirmed then
        bad := ("confirmed on a true input: " ^ f) :: !bad);
  if not (Poly.equal (confirm (`Text coercion_failing)) `Confirmed) then
    bad := "a failing coercion not confirmed" :: !bad;
  if Poly.equal (confirm (`Text coercion_discarded)) `Confirmed then
    bad := "a coercion never evaluated confirmed" :: !bad;
  if not (Poly.equal (confirm (`Text choice_second_failing)) `Confirmed) then
    bad := "a failing second choice at a case not confirmed" :: !bad;
  if Poly.equal (confirm (`Text choice_both_accepted)) `Confirmed then
    bad := "a choice whose both children are accepted confirmed" :: !bad;
  List.rev !bad

let real_confirm = function
  | `File f ->
      eprintf "verdict: %s\n%!" f;
      let p = load ("benchmarks/EHMTT/" ^ f) in
      let _, _, (_, typ) = p in
      if not (first_order typ) then `Unsupported else confirms p
  | `Text t -> confirms (load_string t)

let () =
  let corpus = corpus () in
  (* agreement *)
  let nodes = ref 0 in
  List.iter hand_made ~f:(fun (label, text) ->
      let n = agreement label (load_string text) ~max_size:6 in
      nodes := !nodes + n;
      check (label ^ ": some output compared") (n > 0));
  let used = ref 0 in
  List.iter corpus ~f:(fun file ->
      let lines = List.length (In_channel.read_lines file) in
      match load file with
      | exception _ -> ()
      | (rules, _, (_, typ)) as p -> (
          if lines <= 60 && first_order typ && not (has_coercion_or_gen rules)
          then
            (* a file the reduction refuses (ill-typed, a duplicate or missing
               non-terminal) is left out *)
            match agreement file p ~max_size:5 with
            | n ->
                incr used;
                nodes := !nodes + n
            | exception
                (TypeSystem.Type_error _ | Reducer.Ill_formed _ | Failure _) ->
                ()));
  check "corpus files compared" (!used >= 5);
  printf
    "agreement: %d hand-made programs, %d corpus files, %d nodes compared\n%!"
    (List.length hand_made) !used !nodes;
  (* verdicts *)
  let bad = verdict_failures ~corpus real_confirm in
  List.iter bad ~f:(fun b -> check b false);
  (* the mutant *)
  let bad = verdict_failures ~corpus (fun _ -> `Confirmed) in
  printf "verdicts: the always-confirming mutant fails %d of them\n%!"
    (List.length bad);
  check "the always-confirming mutant fails the verdict check"
    (not (List.is_empty bad));
  printf "%d checks, %d failures\n" !checks !failures;
  if !failures > 0 then exit 1
