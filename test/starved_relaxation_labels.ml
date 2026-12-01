(* Does the solution template's starvation relaxation
   ([learning.blame.force_after] positive, [Template.Function.relax_starved])
   hand each unknown only labels its own template accepts?

   The label type of the templates is extensible and every template module
   adds constructors of its own, so the array template's [Coeff] and the
   functional template's [ExprCoeff] are different constructors, and a
   template fails (an assertion) on a label that is not its own.  A
   relaxation that added one module's [Coeff] to every unknown an unsat core
   names made every run with a functional or well-founded unknown fail
   within seconds.  Stated on real template instances -- a functional (FN),
   a well-founded (WF), a disjunctively well-founded (DWF, two members) and an
   array (ordinary) unknown named by one core, plus a name with no template
   -- with force_after = 1:
     (a) the coefficient relaxation fires on the first core that blamed no
         coefficient bound, and each unknown gains exactly its own template's
         [coeff_labels]; the name without a template gains nothing;
     (b) every relaxed label set is accepted: [update_with_labels] and
         [actions_of] of each unknown's template return;
     (c) a core in which some unknown's labels include its own template's
         coefficient label counts as blaming the coefficients (counter reset,
         no relaxation), for the array and the functional template alike;
     (d) the constant relaxation fires after 500 starved cores and adds
         exactly the templates' [const_labels], and resets its counter;
     (e) the contract the relaxation keeps is real: the functional and the
         well-founded templates fail on the array template's [Coeff];
     (f) a bound the query offered a constraint for is not relaxed: with the
         functional unknown's [ExprCoeff] and the array unknown's [Coeff]
         offered (a core could have named them and did not), F gains only
         [CondCoeff], P gains nothing, the others gain their full
         [coeff_labels], and the counter still resets; with every label
         offered, the relaxation fires and changes no label set.
   No solver runs.  Build and run with
     dune build test/starved_relaxation_labels.exe && ./_build/default/test/starved_relaxation_labels.exe *)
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

let parse name of_yojson =
  match of_yojson @@ Yojson.Safe.from_string "{}" with
  | Ok c -> c
  | Error e -> failwith (name ^ " config: " ^ e)

let int = T_int.SInt
let arr = T_array.mk_array_sort int int

let fn () : (module Template.Function.Type) =
  (module Template.FNPredicate.Make
            (struct
              let config =
                parse "FN" Template.FNPredicate.Config.of_yojson
            end)
            (struct
              let name = Ident.Tvar "F"
              let sorts = [ int; int ]
              let fenv = FunEnv.mk_empty ()
              let sol_space = Map.Poly.empty
              let id = None
              let problem_clauses = lazy []
            end))

let wf_arg name =
  (module struct
    let name = Ident.Tvar name
    let sorts = [ int; int ]
    let fenv = FunEnv.mk_empty ()
    let sol_space = Map.Poly.empty
    let id = None
  end : Template.WFPredicate.ArgType)

let wf_config = parse "WF" Template.WFPredicate.Config.of_yojson

let wf () : (module Template.Function.Type) =
  let (module A) = wf_arg "W" in
  (module Template.WFPredicate.Make
            (struct
              let config = wf_config
            end)
            (A))

let dwf () : (module Template.Function.Type) =
  let (module A) = wf_arg "D" in
  (module Template.DWFPredicate.Make
            (struct
              let config = wf_config
            end)
            (struct
              let number = 2
            end)
            (A))

let pa () : (module Template.Function.Type) =
  (module Template.PredicateArrays.Make
            (struct
              let config =
                parse "PredicateArrays" Template.PredicateArrays.Config.of_yojson
            end)
            (struct
              let name = Ident.Tvar "P"
              let sorts = [ arr; int ]
              let fenv = FunEnv.mk_empty ()
              let sol_space = Map.Poly.empty
              let id = None
              let problem_int_consts = lazy []
              let problem_formulas = lazy []
              let declared_atoms = lazy []
              let problem_clauses = lazy []
              let problem_has_wf = lazy false
              let sequence_cells = true
              let sequence_sentinel_cell = true
              let hidden_positions () = []
            end))

let templates () =
  Map.Poly.of_alist_exn
    [
      (Ident.Tvar "F", fn ());
      (Ident.Tvar "W", wf ());
      (Ident.Tvar "D", dwf ());
      (Ident.Tvar "P", pa ());
    ]

let set = Set.Poly.of_list
let qd = Template.Function.QualDep

(* one core naming every unknown, and a name no template owns, each labelled
   only [QualDep] (accepted by every template, blames no bound) *)
let core =
  Map.Poly.of_alist_exn
    (List.map [ "F"; "W"; "D"; "P"; "X" ] ~f:(fun n ->
         (Ident.Tvar n, set [ qd ])))

let expected_coeff =
  [
    ("F", [ Template.FNPredicate.ExprCoeff; Template.FNPredicate.CondCoeff ]);
    ("W", [ Template.WFPredicate.RFunCoeff; Template.WFPredicate.DiscCoeff ]);
    ("D", [ Template.WFPredicate.RFunCoeff; Template.WFPredicate.DiscCoeff ]);
    ("P", [ Template.PredicateArrays.Coeff ]);
    ("X", []);
  ]

let expected_const =
  [
    ("F", [ Template.FNPredicate.ExprConst; Template.FNPredicate.CondConst ]);
    ("W", [ Template.WFPredicate.RFunConst; Template.WFPredicate.DiscConst ]);
    ("D", [ Template.WFPredicate.RFunConst; Template.WFPredicate.DiscConst ]);
    ("P", [ Template.PredicateArrays.Const ]);
    ("X", []);
  ]

let relax ?(offered = fun _ _ -> false) ~templates ~force_after ~sc ~sk map =
  Template.Function.relax_starved
    ~template_of:(Map.Poly.find templates)
    ~offered ~force_after ~starved_coeff:sc ~starved_const:sk map

let accepted templates name map =
  match Map.Poly.find templates (Ident.Tvar name) with
  | None -> true
  | Some (module FT : Template.Function.Type) -> (
      let labels = Map.Poly.find_exn map (Ident.Tvar name) in
      try
        ignore (FT.actions_of labels : string list);
        FT.update_with_labels labels;
        true
      with
      | Assert_failure _ -> false)

let exactly name map expected =
  List.iter expected ~f:(fun (n, extra) ->
      check
        (sprintf "%s: %s gains exactly its own template's labels" name n)
        (Set.equal
           (Map.Poly.find_exn map (Ident.Tvar n))
           (set (qd :: extra))))

let () =
  (* (a), (b) *)
  let templates = templates () in
  let sc = ref 0 and sk = ref 0 in
  let r = relax ~templates ~force_after:1 ~sc ~sk core in
  exactly "coefficient relaxation" r expected_coeff;
  check "coefficient counter reset when the relaxation fires" (!sc = 0);
  check "constant counter counts the starved core" (!sk = 1);
  check "the functional unknown is not given the array template's Coeff"
    (not
       (Set.mem
          (Map.Poly.find_exn r (Ident.Tvar "F"))
          Template.PredicateArrays.Coeff));
  List.iter [ "F"; "W"; "D"; "P" ] ~f:(fun n ->
      check (sprintf "%s's template accepts its relaxed labels" n)
        (accepted templates n r));
  (* (c) *)
  List.iter
    [
      ("P", Template.PredicateArrays.Coeff);
      ("F", Template.FNPredicate.ExprCoeff);
      ("W", Template.WFPredicate.DiscCoeff);
    ]
    ~f:(fun (n, label) ->
      let sc = ref 1 and sk = ref 0 in
      let blamed =
        Map.Poly.set core ~key:(Ident.Tvar n) ~data:(set [ qd; label ])
      in
      let r = relax ~templates ~force_after:2 ~sc ~sk blamed in
      check (sprintf "a core blaming %s's own coefficient label resets" n)
        (!sc = 0);
      check (sprintf "and relaxes nothing (%s)" n) (Map.Poly.equal Set.equal r blamed));
  (* (d) *)
  let sc = ref 0 and sk = ref 499 in
  let r = relax ~templates ~force_after:1 ~sc ~sk core in
  check "constant counter reset when the relaxation fires" (!sk = 0);
  exactly "constant and coefficient relaxation" r
    (List.map2_exn expected_coeff expected_const ~f:(fun (n, c) (_, k) ->
         (n, c @ k)));
  List.iter [ "F"; "W"; "D"; "P" ] ~f:(fun n ->
      check (sprintf "%s's template accepts its relaxed constant labels" n)
        (accepted templates n r));
  (* (e) *)
  let foreign =
    Map.Poly.of_alist_exn
      [
        (Ident.Tvar "F", set [ Template.PredicateArrays.Coeff ]);
        (Ident.Tvar "W", set [ Template.PredicateArrays.Coeff ]);
      ]
  in
  let fresh = Map.Poly.of_alist_exn [ (Ident.Tvar "F", fn ()); (Ident.Tvar "W", wf ()) ] in
  check "control: FN fails on the array template's Coeff"
    (not (accepted fresh "F" foreign));
  check "control: WF fails on the array template's Coeff"
    (not (accepted fresh "W" foreign));
  (* (f) *)
  let offered p l =
    (Ident.tvar_equal p (Ident.Tvar "F")
     && Stdlib.( = ) l Template.FNPredicate.ExprCoeff)
    || (Ident.tvar_equal p (Ident.Tvar "P")
       && Stdlib.( = ) l Template.PredicateArrays.Coeff)
  in
  let sc = ref 0 and sk = ref 0 in
  let r = relax ~offered ~templates ~force_after:1 ~sc ~sk core in
  exactly "relaxation skips offered bounds" r
    (List.map expected_coeff ~f:(fun (n, c) ->
         match n with
         | "F" -> (n, [ Template.FNPredicate.CondCoeff ])
         | "P" -> (n, [])
         | _ -> (n, c)));
  check "offered bounds: the counter still resets" (!sc = 0);
  let sc = ref 0 and sk = ref 0 in
  let r =
    relax ~offered:(fun _ _ -> true) ~templates ~force_after:1 ~sc ~sk core
  in
  check "every bound offered: the relaxation changes no label set"
    (Map.Poly.equal Set.equal r core);
  check "every bound offered: the counter still resets" (!sc = 0);
  printf "starved_relaxation_labels: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
