open Core
open Ast
open HOMC
open EHMTT

let passed = ref 0
let failed = ref 0

let check name condition =
  if condition then incr passed
  else (
    incr failed;
    printf "FAIL %s\n" name)

let id name = Ident.Tvar name
let name = Ident.name_of_tvar

(* A program's own [success__], [fail], [check__q] and [argcheck__q] are
   ordinary terminals: the names the reduction adds are drawn against them.
   A program's own [br] is the nondeterministic choice the reduction's
   branches also use, so it keeps its spelling and every state reads it into
   itself; an automaton that gives it a transition of its own is refused. *)
let source_terminal_tests () =
  let taken = [ "br"; "success__"; "check__q"; "argcheck__q"; "q"; "S" ] in
  let names = names_for taken in
  check "generated success avoids a program's success__"
    (not (List.mem taken (name names.success) ~equal:String.equal));
  check "generated argument checks avoid a program's argcheck__q"
    (not
       (List.exists taken
          ~f:(String.is_prefix ~prefix:names.arg_check_prefix)));
  check "the branch terminal is the program's br" (String.equal (name names.br) "br");
  let main = id "Main" and a = id "a" in
  let lowered, _ =
    Reducer.rsfds_of_ehmtt
      ~print:(fun _ -> ())
      [ (main, ([], App (Term (id "success__"), Term a))) ]
      [ ("q0", ("success__", [ "q0" ])); ("q0", ("a", [])) ]
      (main, RefType.Base (id "q0"))
  in
  check "a program's success__ keeps only its own transitions"
    (match lowered with
    | [ ("main", Problem.RSFD (_, _, Automata.TreeAutomaton.TTA trs)) ] ->
        let body = List.Assoc.find_exn trs "q0" ~equal:String.equal in
        List.equal Poly.equal
          (List.filter body ~f:(fun (l, _) -> String.equal l "success__"))
          [ ("success__", [ "q0" ]) ]
    | _ -> false);
  let lowered, _ =
    Reducer.rsfds_of_ehmtt
      ~print:(fun _ -> ())
      [ (main, ([], App (App (Term (id "br"), Term a), Term a))) ]
      [ ("q0", ("a", [])) ]
      (main, RefType.Base (id "q0"))
  in
  check "a program's br is read as a choice by every state"
    (match lowered with
    | [ ("main", Problem.RSFD (_, _, Automata.TreeAutomaton.TTA trs)) ] ->
        let body = List.Assoc.find_exn trs "q0" ~equal:String.equal in
        List.mem body ("br", [ "q0"; "q0" ]) ~equal:Poly.equal
    | _ -> false);
  check "an automaton giving br a transition of its own is refused"
    (match
       Reducer.rsfds_of_ehmtt
         ~print:(fun _ -> ())
         [ (main, ([], App (App (Term (id "br"), Term a), Term a))) ]
         [ ("q0", ("br", [ "q1"; "q1" ])); ("q0", ("a", [])); ("q1", ("a", [])) ]
         (main, RefType.Base (id "q0"))
     with
    | _ -> false
    | exception Reducer.Ill_formed msg ->
        String.is_substring msg ~substring:"reserved for nondeterministic choice");
  let names = names_for [ "fail"; "fail1"; "a"; "fail2_a"; "q" ] in
  check "the failure terminal avoids a program's fail"
    (not (List.mem [ "fail"; "fail1" ] names.fail ~equal:String.equal));
  check "the failure terminal's verbose variants avoid the program's names"
    (not (String.equal (names.fail ^ "_a") "fail2_a"));
  check "the failure terminal is fail when the program does not use it"
    (String.equal (names_for [ "q"; "S" ]).fail "fail")

(* The beta copy of a parameter lives beside every source parameter and
   under the source's pattern binders. *)
let beta_parameter_tests () =
  let x = id "x" and x2 = id "x_2" and y = id "y" and f = id "F" in
  let q = id "q" and a = id "a" in
  let variable v = Var (v, ref Out) in
  let generate rules terminals tm =
    let taken =
      names_of_program rules
        (List.map terminals ~f:(fun (t, _) -> ("q", (name t, []))))
        (RefType.Base q)
    in
    let names = names_for taken in
    (names, beta_rules ~names (q, tm, 1) rules terminals)
  in
  let second names rules =
    List.Assoc.find_exn rules (copy2 ~names f) ~equal:Ident.tvar_equal
  in
  let names, generated =
    generate [ (f, ([ x; x2 ], variable x)) ] [ (a, 0) ] (Term a)
  in
  let params, _ = second names generated in
  check "beta parameters have distinct identities"
    (List.length params = Set.length (Set.Poly.of_list params));
  check "beta parameters retain original alpha parameters"
    (Ident.tvar_equal (List.nth_exn params 0) x
    && Ident.tvar_equal (List.nth_exn params 2) x2);
  let z = id "z" in
  let names, generated =
    generate
      [ (f, ([ x; z ], Case (z, [ (a, ([ x2 ], variable x)) ]))) ]
      [ (a, 1) ] (Term a)
  in
  let params, body = second names generated in
  let bx = List.nth_exn params 1 in
  check "beta parameter avoids a pattern binder" (not (Ident.tvar_equal bx x2));
  check "beta body uses the allocated parameter under the pattern"
    (match body with
    | Case (_, [ (_, (_, Var (v, _))) ]) -> Ident.tvar_equal v bx
    | _ -> false);
  let names, generated =
    generate [ (f, ([ x; y ], variable x)) ] [ (a, 0) ] (Term a)
  in
  let params, _ = second names generated in
  check "beta parameter names are the copies"
    (Ident.tvar_equal (List.nth_exn params 1) (copy2 ~names x)
    && Ident.tvar_equal (List.nth_exn params 3) (copy2 ~names y));
  let copier = id "Copy" in
  let names, generated =
    generate
      [
        (f, ([ x ], App (Nonterm copier, Coerce (q, Term x2, 1))));
        make_tree_copier ~copier [ (a, 0); (x2, 0) ];
      ]
      [ (a, 0); (x2, 0) ] (Term x2)
  in
  let params, _ = second names generated in
  check "beta parameter avoids a constructor in the coercion body"
    (not (Ident.tvar_equal (List.nth_exn params 1) x2))

let nested_coercion_tests () =
  let q = id "q" and r = id "r" and a = id "a" in
  let body = Copy (Coerce (q, Copy (Coerce (r, Term a, 101)), 102)) in
  let copier = id "Copy" in
  let expanded =
    snd (snd (List.hd_exn (expandCopy ~copier [ (id "S", ([], body)) ])))
  in
  let names =
    names_for
      (names_of_program [ (id "S", ([], expanded)) ] [] (RefType.Base q))
  in
  let obligations = coercions expanded in
  check "nested coercions are all enumerated"
    (List.equal Int.equal
       (List.map obligations ~f:(fun (_, _, idx) -> idx))
       [ 102; 101 ]);
  check "frontier remains separate from full enumeration"
    (List.length (coerces expanded) = 1);
  let lowered = beta_term ~names (r, Term a, 101) expanded in
  check "nested target retains its original output witness"
    (List.mem (terminals [ (id "S", ([], lowered)) ]) a ~equal:Ident.tvar_equal);
  check "lowering removes every coercion constructor"
    (List.is_empty (coercions lowered));
  let guarded = Case (id "x", [ (a, ([], expanded)) ]) in
  let guarded = beta_term ~names (r, Term a, 101) guarded in
  check "nested obligation stays under its input case guard"
    (match guarded with
    | Case (_, [ (_, ([], branch)) ]) ->
        List.mem
          (terminals [ (id "S", ([], branch)) ])
          a ~equal:Ident.tvar_equal
    | _ -> false)

(* A program that writes [br] is outside the class for which a refutation
   of the generated problems refutes the program: the completeness check
   says so even when the program is linear and has no coercion, so its
   refutation is reported only when a concrete run confirms it. *)
let completeness_tests () =
  let main = id "Main" and a = id "a" and b = id "b" in
  let check_of body =
    let rules = [ (main, ([], body)) ] in
    let trs = [ ("q0", ("a", [])); ("q0", ("b", [])) ] in
    let typ = RefType.Base (id "q0") in
    let _, program =
      Reducer.rsfds_of_ehmtt ~print:(fun _ -> ()) rules trs (main, typ)
    in
    Completeness.check ~program:program.Reducer.rules
      ~start:program.Reducer.start ~user_rules:rules trs typ
  in
  check "a linear coercion-free program writing br is outside the class"
    (match check_of (App (App (Term (id "br"), Term a), Term b)) with
    | Error reasons ->
        List.exists reasons ~f:(String.is_substring ~substring:"writes br")
    | Ok () -> false);
  check "the same program without br is inside the class"
    (match check_of (Term a) with Ok () -> true | Error _ -> false);
  let x = id "x" and f = id "f" and h = id "H" and dup = id "Dup" in
  let wrap = Term (id "wrap") and ok = Term (id "ok") in
  let ng = Term (id "ng") in
  let case ta tb = Case (x, [ (a, ([], ta)); (b, ([], tb)) ]) in
  let correlated = case (case ok ng) (case ng ok) in
  let check_wrapped ~indirect body =
    let dup_call = App (Nonterm dup, mk_var x) in
    let main_body, wrappers =
      if indirect then
        ( App (App (Nonterm h, wrap), mk_var x),
          [ (h, ([ f; x ], App (mk_var f, dup_call))) ] )
      else (App (wrap, dup_call), [])
    in
    let rules =
      (main, ([ x ], main_body)) :: (dup, ([ x ], body)) :: wrappers
    in
    ignore (TypeSystem.f rules);
    let trs =
      [
        ("q0", ("a", []));
        ("q0", ("b", []));
        ("q1", ("wrap", [ "q1" ]));
        ("q1", ("ok", []));
      ]
    in
    let typ = RefType.Func (RefType.Base (id "q0"), RefType.Base (id "q1")) in
    let _, program =
      Reducer.rsfds_of_ehmtt ~print:(fun _ -> ()) rules trs (main, typ)
    in
    Completeness.check ~program:program.Reducer.rules
      ~start:program.Reducer.start ~user_rules:rules trs typ
  in
  let duplicated = function
    | Error reasons ->
        List.exists reasons ~f:(String.is_substring ~substring:"Dup.x")
    | Ok () -> false
  in
  check "direct terminal argument retains nonlinear call taint"
    (duplicated (check_wrapped ~indirect:false correlated));
  check "a terminal passed through a parameter retains nonlinear call taint"
    (duplicated (check_wrapped ~indirect:true correlated));
  check "an unsafe nonlinear terminal argument still needs confirmation"
    (duplicated (check_wrapped ~indirect:true (case (case ng ok) (case ok ng))));
  check "a linear terminal argument remains inside the complete class"
    (match check_wrapped ~indirect:true (case ok ok) with
    | Ok () -> true
    | Error _ -> false)

let () =
  if Array.exists (Sys.get_argv ()) ~f:(String.equal "--source-terminals-only")
  then (
    source_terminal_tests ();
    printf "EHMTT source terminals: %d passed, %d failed\n" !passed !failed;
    exit (if !failed = 0 then 0 else 1));
  if Array.exists (Sys.get_argv ()) ~f:(String.equal "--beta-params-only") then (
    beta_parameter_tests ();
    printf "EHMTT beta parameters: %d passed, %d failed\n" !passed !failed;
    exit (if !failed = 0 then 0 else 1));
  let a = id "a_1" and b = id "b" and q = id "q" in
  let s = id "S" and h = id "H" and user = id "T_a" in
  let rules =
    [
      (s, ([ id "x" ], App (Nonterm h, Coerce (q, Term a, 1))));
      (h, ([ id "y" ], Term a));
      (user, ([], Term b));
    ]
  in
  ignore (TypeSystem.f rules);
  let program_names terminals =
    List.concat_map rules ~f:(fun (f, _) -> [ name f ])
    @ List.map terminals ~f:(fun (t, _) -> name t)
    @ [ "x"; "y"; name q ]
  in
  let generate terminals =
    let names = names_for (program_names terminals) in
    (names, beta_rules ~names (q, Term a, 1) rules terminals)
  in
  let names, generated = generate [ (a, 0); (b, 0) ] in
  let heads = List.map generated ~f:(fun (f, _) -> name f) in
  check "generated heads are unique"
    (List.length heads = Set.length (Set.of_list (module String) heads));
  let helpers = List.drop generated (2 * List.length rules) in
  let helper = fst (List.hd_exn helpers) in
  check "helper differs from the user's T_a and its copies"
    (List.for_all [ user; copy1 ~names user; copy2 ~names user ] ~f:(fun u ->
         not (Ident.tvar_equal helper u)));
  let h2_body =
    snd (List.Assoc.find_exn generated (copy2 ~names h) ~equal:Ident.tvar_equal)
  in
  check "lowering uses the allocated helper"
    (match h2_body with Nonterm f -> Ident.tvar_equal f helper | _ -> false);
  let _, generated_more = generate [ (a, 0); (id "a_1_1", 0); (b, 0) ] in
  let heads_more = List.map generated_more ~f:(fun (f, _) -> name f) in
  check "generated heads stay unique with more terminals"
    (List.length heads_more
    = Set.length (Set.of_list (module String) heads_more));
  let copier = id "Copy" in
  let nested = [ (s, ([], Copy (Coerce (q, Copy (Term a), 1)))) ] in
  let expanded = expandCopy ~copier nested in
  check "nested copy expansion visits coercion arguments"
    (match snd (snd (List.hd_exn expanded)) with
    | App (Nonterm f, Coerce (q', App (Nonterm g, Term a'), 1)) ->
        Ident.tvar_equal f copier && Ident.tvar_equal g copier
        && Ident.tvar_equal q q' && Ident.tvar_equal a a'
    | _ -> false);
  beta_parameter_tests ();
  nested_coercion_tests ();
  source_terminal_tests ();
  completeness_tests ();
  printf "EHMTT helpers: %d passed, %d failed\n" !passed !failed;
  if !failed > 0 then exit 1
