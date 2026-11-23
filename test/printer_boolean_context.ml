(* Horn export must preserve every supported defining equation,
   including definitions unused by its assertions; dropping one let the
   exported file be satisfiable where the input was not. The oracles enumerate
   Boolean tables without using the AST evaluator or Z3. *)
open Core
open Ast
open Ast.LogicOld

module Solver = Z3Smt.Solver.Make (struct
  let config = Z3Smt.Config.{ verbose = false }
end)

let ok = ref 0
let bad = ref 0

let check label cond =
  if cond then incr ok
  else (
    incr bad;
    printf "FAIL %s\n%!" label)

let var s = Ident.Tvar s
let bsort = T_bool.SBool
let xt = Term.mk_var (var "x") bsort
let pt = Term.mk_var (var "p") bsort
let params = [ (var "x", bsort) ]

let app name args =
  Term.mk_fsym_app
    (FVar (var name, List.map args ~f:(fun _ -> bsort), bsort))
    args

let entry ?(args = params) body = (args, bsort, body, true, Formula.mk_true ())

let env entries =
  Map.Poly.of_alist_exn (List.map entries ~f:(fun (s, e) -> (var s, e)))

let bit mask n = mask land (1 lsl n) <> 0
let values = [ false; true ]
let tables = List.range 0 4

let term_table mask a b =
  T_bool.mk_if_then_else a
    (T_bool.mk_if_then_else b
       (T_bool.make (bit mask 3))
       (T_bool.make (bit mask 2)))
    (T_bool.mk_if_then_else b
       (T_bool.make (bit mask 1))
       (T_bool.make (bit mask 0)))

let table_value mask a b = bit mask ((if a then 2 else 0) + if b then 1 else 0)
let table_cell tab x = bit tab (if x then 1 else 0)

let solve fenv phi =
  let saved = get_fenv () in
  Exn.protect
    ~finally:(fun () -> set_fenv saved)
    ~f:(fun () ->
      set_fenv fenv;
      let pcsp =
        PCSP.Problem.of_old_formulas
          ~params:
            (PCSP.Params.make ~fenv
               (Ast.Logic.of_old_sort_env_map
                  (Map.Poly.singleton (var "p") bsort)))
          (Set.Poly.singleton (Map.Poly.empty, phi))
      in
      let printed = Printer.Smtlib2.of_pcsp ~id:None pcsp in
      let file = Filename_unix.temp_file "printer_boolean_context" ".smt2" in
      let reparsed =
        Exn.protect
          ~finally:(fun () -> Sys_unix.remove file)
          ~f:(fun () ->
            Out_channel.write_all file ~data:printed;
            set_fenv Map.Poly.empty;
            SMT.Smtlib2.from_smt2_file ~print:(fun _ -> ()) ~inline:true file)
      in
      check "all definitions retained"
        (Map.Poly.length (get_fenv ()) = Map.Poly.length fenv);
      match Solver.solve reparsed with
      | Ok (SMT.Problem.Sat _) -> Some true
      | Ok SMT.Problem.Unsat -> Some false
      | _ -> None)

let verdict label fenv phi expected =
  check label (Option.equal Bool.equal (solve fenv phi) (Some expected))

let integer_controls () =
  let isort = T_int.SInt in
  let ix = Term.mk_var (var "x") isort in
  let iargs = [ (var "x", isort) ] in
  let ientry ?(args = iargs) body =
    (args, isort, body, true, Formula.mk_true ())
  in
  let iapp ?(sorts = [ isort ]) name args =
    Term.mk_fsym_app (FVar (var name, sorts, isort)) args
  in
  let bi = ("b", entry (app "b" [ xt ])) in
  let bn = ("b", entry (T_bool.negate (app "b" [ xt ]))) in
  for delta = -1 to 1 do
    let plus t = T_int.mk_add t (T_int.from_int delta) in
    let feedback = ("f", ientry (plus (iapp "f" [ ix ]))) in
    (* Cancellation at x=0 refutes nonzero delta; constant zero models delta=0.
       An independent Boolean identity adds no obligation, self-negation does. *)
    List.iter [ ("none", [], true); ("identity", [ bi ], true);
                ("contradiction", [ bn ], false) ]
      ~f:(fun (label, companion, consistent) ->
        verdict (sprintf "integer feedback %d with %s" delta label)
          (env (feedback :: companion)) (Formula.mk_true ())
          (delta = 0 && consistent));
    verdict (sprintf "nullary integer feedback %d" delta)
      (env [ ("f", ientry ~args:[] (plus (iapp ~sorts:[] "f" []))) ])
      (Formula.mk_true ()) (delta = 0);
    verdict (sprintf "mutual integer feedback %d" delta)
      (env [ ("f", ientry (plus (iapp "g" [ ix ])));
             ("g", ientry (iapp "f" [ ix ])) ])
      (Formula.mk_true ()) (delta = 0)
  done;
  let identity = ("f", ientry ix) in
  verdict "integer identity cannot mask Boolean contradiction"
    (env [ identity; bn ]) (Formula.mk_true ()) false;
  verdict "integer identity and Boolean identity"
    (env [ identity; bi ]) (Formula.mk_true ()) true;
  let inc = env [ ("f", ientry (T_int.mk_add ix (T_int.from_int 1))) ] in
  let call = iapp "f" [ T_int.from_int 4 ] in
  verdict "called integer definition agrees" inc
    (Formula.eq call (T_int.from_int 5)) true;
  verdict "called integer definition refutes" inc
    (Formula.eq call (T_int.from_int 4)) false;
  (* The equation forces p=true. Retaining the definition while losing the
     source clause p=false is still an incorrect export. *)
  let coupled =
    env [ ("f", ientry (T_int.mk_add (iapp "f" [ ix ])
                         (T_bool.mk_if_then_else pt (T_int.zero ())
                            (T_int.from_int 1)))) ]
  in
  verdict "coupled Boolean global agrees" coupled
    (Formula.eq pt (T_bool.mk_true ())) true;
  verdict "coupled Boolean global refutes" coupled
    (Formula.eq pt (T_bool.mk_false ())) false

let () =
  let old_hook = !Z3Smt.Z3interface.rec_func_decl_hook in
  let native_declarations = ref 0 in
  (Z3Smt.Z3interface.rec_func_decl_hook := fun _ _ -> incr native_declarations);
  Exn.protect
    ~finally:(fun () -> Z3Smt.Z3interface.rec_func_decl_hook := old_hook)
    ~f:(fun () ->
      (* All 16 truth functions h and each assertion about the free p:
         b(x)=h(b(x),p). Enumerate p and the two cells of b independently. *)
      for mask = 0 to 15 do
        let fenv = env [ ("b", entry (term_table mask (app "b" [ xt ]) pt)) ] in
        List.iter [ None; Some false; Some true ] ~f:(fun pinned ->
            let expected =
              List.exists values ~f:(fun p ->
                  Option.value_map pinned ~default:true ~f:(Bool.equal p)
                  && List.exists tables ~f:(fun tab ->
                      List.for_all values ~f:(fun x ->
                          Bool.equal (table_cell tab x)
                            (table_value mask (table_cell tab x) p))))
            in
            let phi =
              match pinned with
              | None -> Formula.mk_true ()
              | Some p -> Formula.eq pt (T_bool.make p)
            in
            verdict (sprintf "feedback truth table %d" mask) fenv phi expected)
      done;
      (* All 256 mutually recursive equation pairs b(x)=h(c(x),x),
         c(x)=g(b(x),x), with an independent search over both tables. *)
      for h = 0 to 15 do
        for g = 0 to 15 do
          let fenv =
            env
              [
                ("b", entry (term_table h (app "c" [ xt ]) xt));
                ("c", entry (term_table g (app "b" [ xt ]) xt));
              ]
          in
          let expected =
            List.exists tables ~f:(fun b ->
                List.exists tables ~f:(fun c ->
                    List.for_all values ~f:(fun x ->
                        Bool.equal (table_cell b x)
                          (table_value h (table_cell c x) x)
                        && Bool.equal (table_cell c x)
                             (table_value g (table_cell b x) x))))
          in
          verdict
            (sprintf "mutual truth tables %d/%d" h g)
            fenv (Formula.mk_true ()) expected
        done
      done;
      let identity = env [ ("b", entry (app "b" [ xt ])) ] in
      let contradiction =
        env [ ("b", entry (T_bool.negate (app "b" [ xt ]))) ]
      in
      verdict "called identity" identity
        (Formula.of_bool_term (app "b" [ T_bool.mk_true () ]))
        true;
      verdict "called self-negation" contradiction
        (Formula.of_bool_term (app "b" [ T_bool.mk_true () ]))
        false;
      verdict "nullary self-negation"
        (env [ ("b", entry ~args:[] (T_bool.negate (app "b" []))) ])
        (Formula.mk_true ()) false;
      verdict "nullary identity"
        (env [ ("b", entry ~args:[] (app "b" [])) ])
        (Formula.mk_true ()) true;
      let two = [ (var "x", bsort); (var "y", bsort) ] in
      let yt = Term.mk_var (var "y") bsort in
      let xy = app "b" [ xt; yt ] in
      verdict "two-argument unused contradiction"
        (env [ ("b", entry ~args:two (T_bool.negate xy)) ])
        (Formula.mk_true ()) false;
      verdict "two-argument acyclic called"
        (env [ ("b", entry ~args:two (term_table 6 xt yt)) ])
        (Formula.of_bool_term
           (app "b" [ T_bool.mk_false (); T_bool.mk_true () ]))
        true;
      (* Reuse the same names across opposite contexts, even with optional
         reachability slicing and the clean-context pool enabled. *)
      let pruning = Z3Smt.Z3interface.reached_functions_only () in
      let pooling = Atomic.get Z3Smt.Z3interface.clean_reset_pool in
      Atomic.set Z3Smt.Z3interface.declare_reached_functions_only true;
      Z3Smt.Z3interface.set_clean_reset_pool true;
      Exn.protect
        ~finally:(fun () ->
          Atomic.set Z3Smt.Z3interface.declare_reached_functions_only pruning;
          Z3Smt.Z3interface.set_clean_reset_pool pooling)
        ~f:(fun () ->
          verdict "pruning cannot drop contradiction" contradiction
            (Formula.mk_true ()) false;
          verdict "next identity context" identity (Formula.mk_true ()) true;
          verdict "next contradictory context" contradiction
            (Formula.mk_true ()) false);
      integer_controls ();
      check "ordinary declarations only" (!native_declarations = 0));
  check "empty environment keeps ordinary path"
    (not (Z3Smt.Z3interface.supports_boolean_equations Map.Poly.empty));
  let int_result =
    Map.Poly.singleton (var "i")
      (params, T_int.SInt, T_int.zero (), true, Formula.mk_true ())
  in
  let int_arg =
    Map.Poly.singleton (var "i")
      ( [ (var "x", T_int.SInt) ],
        bsort,
        T_bool.mk_true (),
        true,
        Formula.mk_true () )
  in
  let property =
    Map.Poly.singleton (var "b")
      (params, bsort, app "b" [ xt ], true, Formula.mk_false ())
  in
  List.iter
    [
      ("integer result", int_result);
      ("integer argument", int_arg);
      ("nontrivial property", property);
    ]
    ~f:(fun (name, fenv) ->
      check
        (name ^ " is outside repair")
        (not (Z3Smt.Z3interface.supports_boolean_equations fenv)));
  List.iter [ int_result; int_arg ] ~f:(fun fenv ->
      check "scalar export supported"
        (Printer.Smtlib2.has_supported_defining_context fenv));
  check "empty export retains ordinary path"
    (not (Printer.Smtlib2.has_supported_defining_context Map.Poly.empty));
  let changing =
    env [ ("f", ([ (var "x", T_int.SInt) ], T_int.SInt,
                 Term.mk_fsym_app (FVar (var "f", [ T_int.SInt ], T_int.SInt))
                   [ T_int.zero () ], true, Formula.mk_true ())) ]
  in
  let others =
    List.map [ T_real.SReal; T_array.SArray (T_int.SInt, T_int.SInt) ]
      ~f:(fun s -> env [ ("f", ([], s, Term.mk_dummy s, true, Formula.mk_true ())) ])
  in
  List.iter (property :: changing :: others) ~f:(fun fenv ->
      let refused f =
        try ignore (f ()); false
        with PCSP.Problem.NoTemplate reason ->
          String.is_substring reason ~substring:"known defining context"
      in
      check "original unsupported context refused"
        (refused (fun () -> Printer.Smtlib2.has_supported_defining_context fenv));
      let pcsp =
        PCSP.Problem.of_old_formulas
          ~params:(PCSP.Params.make ~fenv Map.Poly.empty)
          (Set.Poly.singleton (Map.Poly.empty, Formula.mk_true ()))
      in
      check "direct serializer refuses unsupported context"
        (refused (fun () -> Printer.Smtlib2.of_pcsp ~id:None pcsp)));
  printf "%d ok, %d failed\n%!" !ok !bad;
  if !bad > 0 then exit 1
