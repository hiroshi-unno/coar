(* Check of the muCLP optimizer's inlining of cycle pass-through predicates
   ([inline_cycle_passthrough]).

   A predicate that lies on a cycle of the call graph, does not call itself, does not occur
   in the query and is called only from predicates listed before it is replaced at every
   occurrence by its body and dropped ([Any_passthrough]; [Fix_passthrough] only when its
   sign is [fix]).  The rewrite is claimed exact for any signs and any nesting, because only
   a later equation's body is substituted into earlier ones.  Checked here:
   - on random Boolean equation systems (nullary predicates, least, greatest and [fix]
     equations mixed, [fix] solved as greatest), the query's value is the same before and
     after the rewrite under both variants, computed by brute-force hierarchical fixpoint
     iteration (the first equation outermost); the instances where each variant removed a
     predicate the original rule (called once) keeps are counted and must be some, and
     [Fix_passthrough] removes only [fix] predicates;
   - on the nested-loop shape whose inner loop head is listed before the outer one
     (NESTED.hes), [Any_passthrough] removes the outer head and the inner head calls itself
     directly, with no other predicate left on its cycle; without the field, and under
     [Fix_passthrough] (the outer head is [=mu] there), the problem keeps both heads;
   - the field loads from JSON and its default is [Fix_passthrough].

   Usage: cycle_passthrough.exe NESTED.hes
   (benchmarks/muCLP/simple/inline_passthrough_nested_loop_valid.hes); one line per check,
   a tally, exit 1 on a failure. *)
open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let failed = ref 0

let check name b =
  if b then incr ok else incr failed;
  printf "%s %s\n%!" (if b then "ok" else "FAIL") name

module E = MuCLP.Optimizer.Make (struct
  let config =
    MuCLP.Optimizer.Config.
      {
        enable = true;
        quantifier_erasure = No_erasure;
        elim_irrelevant_args = false;
        erase_determined_args = false;
        inline_cycle_passthrough = No_passthrough;
        passthrough_growth_bound = None;
        passthrough_size_cap = None;
        one_point_quantifiers = false;
        one_point_split = false;
        one_point_split_factor = false;
        one_point_linear_real = false;
        one_point_linear_real_atomic = false;
        topbot_exact_qe = false;
        verbose = false;
      }
end)

let inline cp m = E.InlineExtension.optimize ~cycle_passthrough:cp m

(* the value of a closed formula whose only predicate atoms are nullary, under [env] *)
let eval env fml =
  Evaluator.eval
  @@ Formula.map_atom fml ~f:(function
    | Atom.App (Predicate.Var (p, _), [], _) ->
        Formula.mk_bool (Map.Poly.find_exn env p)
    | atm -> Formula.mk_atom atm)

(* Hierarchical fixpoint of a Boolean equation system, the first equation outermost:
   [solve env eqs] gives the values of [eqs]'s predicates when the predicates of [env]
   (the outer ones) are fixed.  An equation's value is found by iterating from false
   (least) or true (greatest), solving the inner equations afresh at each step. *)
let rec solve env = function
  | [] -> env
  | (p : MuCLP.Pred.t) :: rest ->
      let inner v = solve (Map.Poly.set env ~key:p.name ~data:v) rest in
      let rec iter v =
        let env' = inner v in
        let v' = eval env' p.body in
        if Bool.equal v v' then env' else iter v'
      in
      iter (match p.kind with Predicate.Mu -> false | _ -> true)

let value m = eval (solve Map.Poly.empty m.MuCLP.Problem.preds) m.query

(* the text of a random system and the names of its [fix] equations, which the text
   writes [=nu] (the reader has no [=fix]) and the caller re-signs after reading *)
let random_problem rnd n =
  let atom () =
    match Random.State.int rnd (n + 2) with
    | k when k < n -> sprintf "X%d" k
    | k when k = n -> "true"
    | _ -> "false"
  in
  let rec fml d =
    if d = 0 || Random.State.int rnd 3 = 0 then atom ()
    else
      sprintf "(%s %s %s)"
        (fml (d - 1))
        (if Random.State.bool rnd then "/\\" else "\\/")
        (fml (d - 1))
  in
  let signs = List.init n ~f:(fun _ -> Random.State.int rnd 3) in
  let eqs =
    List.mapi signs ~f:(fun i k ->
        sprintf "X%d: bool =%s %s;" i (if k = 0 then "mu" else "nu") (fml 3))
  in
  ( String.concat ~sep:"\n" ("X0" :: "s.t." :: eqs),
    List.filter_mapi signs ~f:(fun i k ->
        if k = 2 then Some (sprintf "X%d" i) else None) )

let random_checks () =
  let rnd = Random.State.make [| 20261026 |] in
  let agree = ref true and fired = ref 0 and fired_fix = ref 0 in
  let fix_only_fix = ref true and tried = ref 0 in
  let unq_same = ref true in
  let once_subset = ref true and once_fewer = ref 0 in
  for _ = 1 to 3000 do
    let n = 2 + Random.State.int rnd 4 in
    let src, fixes = random_problem rnd n in
    match MuCLP.Util.from_string ~print:(fun _ -> ()) src with
    | Error _ -> ()
    | Ok m ->
        let m =
          {
            m with
            preds =
              List.map m.preds ~f:(fun p ->
                  if
                    List.mem fixes
                      (Ident.name_of_pvar p.name)
                      ~equal:String.equal
                  then { p with kind = Predicate.MuOrNu }
                  else p);
          }
        in
        incr tried;
        let base = inline No_passthrough m
        and out = inline Any_passthrough m
        and fix = inline Fix_passthrough m in
        (* these systems have no quantifier, so the unquantified variant must
           inline exactly what Fix_passthrough does *)
        let unq = inline Fix_passthrough_unquantified m in
        if
          not
            (String.equal (MuCLP.Problem.str_of unq) (MuCLP.Problem.str_of fix))
        then unq_same := false;
        (* Fix_passthrough_once_per_body withholds a candidate that occurs twice
           in one body: it removes a subset of what Fix_passthrough removes,
           and on some systems strictly fewer *)
        let once = inline Fix_passthrough_once_per_body m in
        let pnames m =
          Set.Poly.of_list
            (List.map m.MuCLP.Problem.preds ~f:(fun p -> p.MuCLP.Pred.name))
        in
        if not (Set.is_subset (pnames fix) ~of_:(pnames once)) then
          once_subset := false;
        if List.length once.preds > List.length fix.preds then incr once_fewer;
        if List.length out.preds < List.length base.preds then incr fired;
        if List.length fix.preds < List.length base.preds then incr fired_fix;
        let names m =
          Set.Poly.of_list
            (List.map m.MuCLP.Problem.preds ~f:(fun p -> p.MuCLP.Pred.name))
        in
        Set.iter
          (Set.diff (names base) (names fix))
          ~f:(fun p ->
            match List.find m.preds ~f:(fun q -> Ident.pvar_equal q.name p) with
            | Some q when Stdlib.( <> ) q.kind Predicate.MuOrNu ->
                fix_only_fix := false
            | _ -> ());
        let v = value m in
        (* a rewrite that leaves a call to a dropped predicate cannot be evaluated;
           that is a disagreement too *)
        let same m' =
          try Bool.equal v (value m') with Not_found_s _ | Failure _ -> false
        in
        if not (same out && same base && same fix && same once) then (
          agree := false;
          printf "disagreement on:\n%s\n%!" src)
  done;
  check
    (sprintf "random BES: the query's value is preserved (%d systems)" !tried)
    (!agree && !tried > 2000);
  check
    (sprintf
       "random BES: Any_passthrough removed a predicate the original rule \
        keeps (%d)"
       !fired)
    (!fired > 0);
  check
    (sprintf
       "random BES: Fix_passthrough did so too (%d), and only fix predicates"
       !fired_fix)
    (!fired_fix > 0 && !fix_only_fix);
  check
    "random BES: Fix_passthrough_unquantified equals Fix_passthrough without \
     quantifiers"
    !unq_same;
  check
    (sprintf
       "random BES: Fix_passthrough_once_per_body removes a subset of what \
        Fix_passthrough removes, strictly fewer on %d systems"
       !once_fewer)
    (!once_subset && !once_fewer > 0)

let find m name =
  List.find m.MuCLP.Problem.preds ~f:(fun p ->
      String.equal (Ident.name_of_pvar p.MuCLP.Pred.name) name)

let calls m name =
  Option.value_map (find m name) ~default:Set.Poly.empty ~f:(fun p ->
      Set.Poly.map ~f:Ident.name_of_pvar (Formula.pvs_of p.body))

let () =
  match List.tl_exn (Array.to_list (Sys.get_argv ())) with
  | [ nested ] ->
      let m =
        Or_error.ok_exn (MuCLP.Util.from_file ~print:(fun _ -> ()) nested)
      in
      let base = inline No_passthrough m and out = inline Any_passthrough m in
      let fix = inline Fix_passthrough m in
      check "nested control: without the field both loop heads are kept"
        (Option.is_some (find base "L9") && Option.is_some (find base "L11"));
      check "nested control: Fix_passthrough keeps the =mu outer head"
        (Option.is_some (find fix "L11"));
      check "nested: the outer head L11 is removed"
        (Option.is_none (find out "L11"));
      check "nested: L9 calls itself and no other loop head"
        (Set.equal (calls out "L9") (Set.Poly.singleton "L9"));
      check "nested: L0 now calls L9 directly"
        (Set.mem (calls out "L0") "L9" && not (Set.mem (calls out "L0") "L11"));
      random_checks ();
      (* the outer head is called under a quantifier from the inner one: the
         unquantified variant must keep it, Fix_passthrough inlines it *)
      let q =
        Or_error.ok_exn
          (MuCLP.Util.from_string
             ~print:(fun _ -> ())
             "forall (n: int). L0 n\n\
              s.t.\n\
              L0 (n: int): bool =mu L11 0 n;\n\
              L9 (i: int) (j: int) (n: int): bool =mu (j < n \\/ (forall (k: \
              int). k < 0 \\/ L11 (i + k) n)) /\\ (j >= n \\/ L9 i (j + 1) n);\n\
              L11 (i: int) (n: int): bool =mu i >= n \\/ L9 i 0 n;")
      in
      let q =
        {
          q with
          preds =
            List.map q.preds ~f:(fun p ->
                if String.equal (Ident.name_of_pvar p.name) "L11" then
                  { p with kind = Predicate.MuOrNu }
                else p);
        }
      in
      check "quantified: Fix_passthrough inlines the fix head L11"
        (Option.is_none (find (inline Fix_passthrough q) "L11"));
      check
        "quantified: Fix_passthrough_unquantified keeps L11, called under a \
         quantifier"
        (Option.is_some (find (inline Fix_passthrough_unquantified q) "L11"));
      (* the same with a binder whose variable the call's arguments do not
         mention: nothing is quantified at the call, so the variant inlines L11 *)
      let v =
        Or_error.ok_exn
          (MuCLP.Util.from_string
             ~print:(fun _ -> ())
             "forall (n: int). L0 n\n\
              s.t.\n\
              L0 (n: int): bool =mu L11 0 n;\n\
              L9 (i: int) (j: int) (n: int): bool =mu (j < n \\/ (forall (k: \
              int). k < 0 \\/ L11 (i + 1) n)) /\\ (j >= n \\/ L9 i (j + 1) n);\n\
              L11 (i: int) (n: int): bool =mu i >= n \\/ L9 i 0 n;")
      in
      let v =
        {
          v with
          preds =
            List.map v.preds ~f:(fun p ->
                if String.equal (Ident.name_of_pvar p.name) "L11" then
                  { p with kind = Predicate.MuOrNu }
                else p);
        }
      in
      check
        "vacuous binder: Fix_passthrough_unquantified inlines L11 like \
         Fix_passthrough"
        (Option.is_none (find (inline Fix_passthrough_unquantified v) "L11"));
      let load s =
        MuCLP.Optimizer.Config.of_yojson (Yojson.Safe.from_string s)
      in
      check "config: the field loads from JSON"
        (match load {|{"inline_cycle_passthrough":["Fix_passthrough"]}|} with
        | Ok { inline_cycle_passthrough = Fix_passthrough; _ } -> true
        | _ -> false);
      check "config: Fix_passthrough_unquantified loads from JSON"
        (match
           load
             {|{"inline_cycle_passthrough":["Fix_passthrough_unquantified"]}|}
         with
        | Ok { inline_cycle_passthrough = Fix_passthrough_unquantified; _ } ->
            true
        | _ -> false);
      check "config: the default is Fix_passthrough_unquantified"
        (match load {|{}|} with
        | Ok { inline_cycle_passthrough = Fix_passthrough_unquantified; _ } ->
            true
        | _ -> false);
      printf "%d ok, %d failed\n" !ok !failed;
      if !failed > 0 then exit 1
  | _ ->
      eprintf "usage: cycle_passthrough.exe NESTED.hes\n";
      exit 2
