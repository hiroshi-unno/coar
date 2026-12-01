(* Do the three lookups the SMT-LIB2 reader makes per symbol, per binder and per
   inlined argument give what they gave before they were made fast?

   - [LogicOld.DTEnv.look_up_func], now answered from an index of the
     environment cached by its physical identity, against the scan it replaced
     (copied below as the reference): the first datatype in key order with a
     constructor of the name, else a selector of it.  Random environments of up
     to twelve datatypes whose constructor and selector names are drawn from a
     small pool, so that one name is a constructor of one datatype and a
     selector of another, or two selectors of one; every pool name and a
     missing one is asked, the same environment twice (the cached index) and
     after an [update_dt] (a new environment).  The answer must be the same
     datatype value (physically) and an equal function.  An environment holding
     a datatype whose definition is not in its own group must raise where the
     scan raised and answer where it answered.
   - [LogicOld.Formula.subst_sorts_bounds] with an empty substitution, whose
     duplicate removal is now linear, against [List.dedup_keep_last] of the
     same list: random binder lists of 0 to 60 pairs over six variables and
     three sorts, so that equal variables with different sorts are kept and
     equal pairs are dropped, last occurrence kept.
   - [SMT.Smtlib2.rigid_of], now remembered for the last set asked, against
     the filter it wraps, on random sets asked in random order, repeats
     included.
   - [Typeinf] restores outer variable sorts after quantifier, random,
     term-let, array-lambda and fixpoint scopes, removes fresh local bindings,
     and checks fixpoint actuals against their declared formal sorts.
   - [Typeinf] restores outer variable sorts after quantifier, random,
     term-let, array-lambda and fixpoint scopes, removes fresh local bindings,
     and checks fixpoint actuals against their declared formal sorts.

   Build and run with
     dune build test/reader_lookups.exe && ./_build/default/test/reader_lookups.exe *)
open Core
open Common.Ext
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let check name b =
  if b then incr ok
  else (
    incr bad;
    printf "VIOLATION: %s\n" name)

(* the scan [DTEnv.look_up_func] was before it had an index *)
let reference_look_up_func t name =
  Map.Poly.fold t ~init:None ~f:(fun ~key:_ ~data:dt -> function
    | Some _ as ret -> ret
    | None -> (
        match Datatype.look_up_func dt name with
        | Some func -> Some (dt, func)
        | None -> None))

let pool = [ "a"; "b"; "c"; "d"; "e"; "f"; "g" ]
let pick rng l = List.nth_exn l (Random.State.int rng (List.length l))

let random_dt rng i =
  let name = sprintf "D%d" i in
  let conses =
    List.init
      (1 + Random.State.int rng 3)
      ~f:(fun _ ->
        Datatype.mk_cons (pick rng pool)
          ~sels:
            (List.init (Random.State.int rng 3) ~f:(fun _ ->
                 Datatype.mk_sel (pick rng pool) T_int.SInt)))
  in
  Datatype.make name [ { (Datatype.mk_dt name []) with conses } ] Datatype.FDt

(* a datatype whose own definition is missing from its group *)
let broken_dt i =
  let other = sprintf "Other%d" i in
  Datatype.make (sprintf "D%d" i)
    [ { (Datatype.mk_dt other []) with conses = [ Datatype.mk_cons "a" ] } ]
    Datatype.FDt

let same_answer a b =
  match (a, b) with
  | None, None -> true
  | Some (dt1, f1), Some (dt2, f2) -> phys_equal dt1 dt2 && Stdlib.( = ) f1 f2
  | _ -> false

(* a refusal of the input: [Failure] from most reader checks, and
   [Common.Refusal.Refused] from a redeclared sort or function name *)
let outcome f =
  try Ok (f ()) with Failure msg | Common.Refusal.Refused msg -> Error msg

let check_env name env =
  List.iter ("missing" :: pool) ~f:(fun n ->
      for _ = 1 to 2 do
        let got = outcome (fun () -> DTEnv.look_up_func env n) in
        let want = outcome (fun () -> reference_look_up_func env n) in
        check
          (sprintf "%s: look_up_func %s" name n)
          (match (got, want) with
          | Ok a, Ok b -> same_answer a b
          | Error m1, Error m2 -> String.equal m1 m2
          | _ -> false)
      done)

let test_look_up_func rng =
  check_env "empty" Map.Poly.empty;
  for round = 1 to 400 do
    let n = 1 + Random.State.int rng 12 in
    let dts = List.init n ~f:(random_dt rng) in
    let env = List.fold dts ~init:Map.Poly.empty ~f:DTEnv.update_dt in
    check_env (sprintf "env %d" round) env;
    let env' = DTEnv.update_dt env (random_dt rng (Random.State.int rng n)) in
    check_env (sprintf "env %d updated" round) env';
    check_env (sprintf "env %d again" round) env;
    if round % 4 = 0 then
      let k = Random.State.int rng (n + 1) in
      check_env
        (sprintf "env %d broken at %d" round k)
        (Map.Poly.set env ~key:(sprintf "D%d" k) ~data:(broken_dt k))
  done

let sorts = [ T_int.SInt; T_bool.SBool; T_real.SReal ]
let vars = List.init 6 ~f:(fun i -> Ident.Tvar (sprintf "x%d" i))

let test_bounds rng =
  for _ = 1 to 3000 do
    let len = Random.State.int rng 61 in
    let bounds = List.init len ~f:(fun _ -> (pick rng vars, pick rng sorts)) in
    check "subst_sorts_bounds"
      (Stdlib.( = )
         (Formula.subst_sorts_bounds Map.Poly.empty bounds)
         (List.dedup_keep_last bounds))
  done

let test_rigid rng =
  let svs =
    List.init 8 ~f:(fun i -> Sort.SVar (Ident.Svar (sprintf "s%d" i)))
  in
  let sets =
    List.init 6 ~f:(fun _ ->
        Set.Poly.of_list
          (List.filter (T_int.SInt :: svs) ~f:(fun _ -> Random.State.bool rng)))
  in
  for _ = 1 to 500 do
    let s = pick rng sets in
    check "rigid_of"
      (Set.equal (SMT.Smtlib2.rigid_of s)
         (Set.Poly.filter_map s ~f:(function
           | Sort.SVar v -> Some v
           | _ -> None)))
  done

let test_uninterpreted_sort_representation () =
  let param = Sort.SVar (Ident.Svar "T") in
  let box = Datatype.mk_dt "ReaderBox" [ param ] in
  let box =
    Datatype.make "ReaderBox"
      [
        {
          box with
          conses =
            [
              Datatype.mk_cons "reader_box"
                ~sels:[ Datatype.mk_sel "reader_value" param ];
            ];
        };
      ]
      Datatype.FDt
  in
  let env =
    List.fold
      [
        Datatype.mk_uninterpreted_datatype ~numeral:1 "ReaderS";
        Datatype.mk_uninterpreted_datatype "int";
        box;
        Datatype.make "ReaderUnit"
          [
            {
              (Datatype.mk_dt "ReaderUnit" []) with
              conses = [ Datatype.mk_cons "reader_unit" ];
            };
          ]
          Datatype.FDt;
      ]
      ~init:(DTEnv.mk_empty ()) ~f:DTEnv.update_dt
  in
  let read text =
    SMT.Smtlib2.sort_of_sexp
      ~print:(fun _ -> ())
      Set.Poly.empty env None (Sexp.of_string text)
  in
  let sus name args = T_dt.SUS (name, args) in
  List.iter
    [
      ("nullary uninterpreted", "int", sus "int" []);
      ("applied uninterpreted", "(ReaderS Int)", sus "ReaderS" [ T_int.SInt ]);
      ( "applied with a user parameter",
        "(ReaderS int)",
        sus "ReaderS" [ sus "int" [] ] );
      ( "nested uninterpreted",
        "(ReaderS (Array Bool (ReaderS Int)))",
        sus "ReaderS"
          [ T_array.SArray (T_bool.SBool, sus "ReaderS" [ T_int.SInt ]) ] );
    ]
    ~f:(fun (label, source, expected) ->
      check label Stdlib.(read source = expected));
  check "actual applied datatype remains SDT"
    (match read "(ReaderBox Int)" with
    | T_dt.SDT dt ->
        Datatype.is_dt dt && Stdlib.(Datatype.params_of dt = [ T_int.SInt ])
    | _ -> false);
  check "actual nullary datatype remains SDT"
    (match read "ReaderUnit" with
    | T_dt.SDT dt -> Datatype.is_dt dt && List.is_empty (Datatype.params_of dt)
    | _ -> false);
  List.iter [ "ReaderS"; "ReaderBox" ] ~f:(fun source ->
      check
        ("bare parametric sort refuses missing arguments: " ^ source)
        (match outcome (fun () -> read source) with
        | Error msg ->
            String.is_substring msg
              ~substring:"expects 1 sort argument(s), got 0"
        | Ok _ -> false));
  List.iter [ "(ReaderS)"; "(ReaderS Int Bool)" ] ~f:(fun source ->
      check
        ("uninterpreted application keeps arity validation: " ^ source)
        (match outcome (fun () -> read source) with
        | Error _ -> true
        | Ok _ -> false))

let read_smt ?(print = fun _ -> ()) source =
  let env : SMT.Problem.envs =
    {
      decl_reading = SMT.Problem.Uninterpreted;
      uni_sort = Set.Poly.empty;
      uni_senv = Map.Poly.empty;
      exi_senv = Map.Poly.empty;
      dep_map = Map.Poly.empty;
      kind_map = Map.Poly.empty;
      fenv = Map.Poly.empty;
      dtenv = Map.Poly.empty;
      lifted_universals = Map.Poly.empty;
      candidates = Map.Poly.empty;
    }
  in
  SMT.Smtlib2.toplevel ~print ~inline:true [] env
    (SMT.Parser.program SMT.Lexer.token (Lexing.from_string source))

(* The solver interface registers every datatype a query mentions in the
   process-global datatype environment ([update_dtenv]), keyed by the
   instance, and refuses a second, different definition under the same key.
   A run of the tool reads one input, so that never happens there; this test
   reads many independent inputs in one process, and two of them may define a
   datatype of one name differently ([Box] with a field of sort [T] and with
   one of sort [Bool], two mutually recursive groups both rooted at [A]).  So
   each case runs inside [isolated], which restores both global environments
   afterwards, and every query is asked through [check_sat_isolated], which
   undoes the registrations of that query, so that no input's datatypes reach
   the next input's query. *)
let isolated f =
  let dtenv = get_dtenv () and fenv = get_fenv () in
  Exn.protect ~f ~finally:(fun () ->
      set_dtenv dtenv;
      set_fenv fenv)

let check_sat_isolated ?(timeout = None) fenv phis =
  isolated (fun () ->
      Z3Smt.Z3interface.check_sat ~timeout ~fresh_solver:true ~id:None fenv
        phis)

let test_sort_alias_scope () =
  let read = read_smt in
  let sort_of_x (_, (env : SMT.Problem.envs)) =
    Map.Poly.find_exn env.exi_senv (Ident.Tvar "scope_x")
  in
  let alias = "(define-sort ScopeAlias () Bool)" in
  let seed () = ignore (read alias) in
  check "aliases compose within one input"
    Stdlib.(
      sort_of_x
        (read
           "(define-sort ScopeBase (T) (Array Int T))\n\
            (define-sort ScopeOuter (T) (ScopeBase T))\n\
            (declare-const scope_x (ScopeOuter Bool))")
      = T_array.SArray (T_int.SInt, T_bool.SBool));
  seed ();
  check "an alias is undeclared in the next input"
    (match outcome (fun () -> read "(declare-const scope_x ScopeAlias)") with
    | Error _ -> true
    | Ok _ -> false);
  seed ();
  let source =
    "(declare-sort ScopeAlias 0)\n\
     (declare-const scope_x ScopeAlias)\n\
     (declare-const scope_y ScopeAlias)\n\
     (declare-const scope_z ScopeAlias)\n\
     (assert (distinct scope_x scope_y scope_z))\n\
     (check-sat)"
  in
  let parsed = read source in
  check "a new input's declaration keeps its own sort"
    Stdlib.(sort_of_x parsed = T_dt.SUS ("ScopeAlias", []));
  let answer phis =
    check_sat_isolated Map.Poly.empty phis
  in
  let verdict = answer (fst parsed) in
  printf "alias scope: independent three-element carrier = %s\n"
    (match verdict with
    | `Sat _ -> "sat"
    | `Unsat -> "unsat"
    | _ -> "undecided");
  check "a previous Bool alias cannot refute a three-element carrier"
    (match verdict with `Sat _ -> true | _ -> false);
  check "three Boolean elements remain impossible"
    (match
       answer
         (fst
            (read
               (alias ^ "\n"
               ^ String.substr_replace_all source
                   ~pattern:"(declare-sort ScopeAlias 0)" ~with_:"")))
     with
    | `Unsat -> true
    | _ -> false);
  ignore
    (outcome (fun () -> read (alias ^ "\n(declare-const bad MissingScopeSort)")));
  check "a failed input leaves no alias behind"
    (match outcome (fun () -> read "(declare-const scope_x ScopeAlias)") with
    | Error _ -> true
    | Ok _ -> false);
  List.iter [ false; true ] ~f:(fun in_domain ->
      let print _ =
        let nested () = ignore (read alias) in
        if in_domain then Stdlib.Domain.join (Stdlib.Domain.spawn nested)
        else nested ()
      in
      check
        (if in_domain then "another domain cannot replace the active alias"
         else "a nested reader restores the active alias")
        Stdlib.(
          sort_of_x
            (read ~print
               "(define-sort ScopeAlias () Int)\n\
                (echo \"nested\")\n\
                (declare-const scope_x ScopeAlias)")
          = T_int.SInt))

let test_sort_alias_parameters () =
  let sort source =
    let _, (env : SMT.Problem.envs) = read_smt source in
    Map.Poly.find_exn env.exi_senv (Ident.Tvar "x")
  in
  let int = T_int.SInt and bool = T_bool.SBool in
  List.iter
    [
      ( "alias parameters shadow earlier aliases",
        "(define-sort T () Bool) (define-sort Id (T) T) (declare-const x (Id \
         Int))",
        int );
      ( "alias parameters shadow declared sorts",
        "(declare-sort T 0) (define-sort Id (T) T) (declare-const x (Id Int))",
        int );
      ( "free names keep the definition's scope",
        "(define-sort T () Bool) (define-sort Captured () T) (define-sort Use \
         (T) (Array T Captured)) (declare-const x (Use Int))",
        T_array.SArray (int, bool) );
      ( "composed aliases substitute simultaneously",
        "(define-sort Pair (T U) (Array T U)) (define-sort Swap (T U) (Pair U \
         T)) (declare-const x (Swap Int Bool))",
        T_array.SArray (bool, int) );
      ( "alias actual arguments use the local scope",
        "(define-sort T () Bool) (define-sort Pair (U) (Array U U)) \
         (define-sort Use (T) (Pair T)) (declare-const x (Use Int))",
        T_array.SArray (int, int) );
      ( "nested uninterpreted aliases keep structural arguments",
        "(declare-sort Carrier 1) (define-sort Wrap (T) (Carrier (Seq T))) \
         (declare-const x (Wrap Int))",
        T_dt.SUS ("Carrier", [ T_seq.SSeq int ]) );
    ]
    ~f:(fun (label, source, expected) ->
      check label Stdlib.(sort source = expected));
  let pair =
    "(declare-datatypes ((Pair 2)) ((par (T U) ((pair (first T) (second \
     U)))))) "
  in
  let s =
    sort
      (pair
     ^ "(define-sort Swap (T U) (Pair U T)) (declare-const x (Swap Int Bool))")
  in
  check "datatype aliases preserve swapped parameters"
    (match s with
    | T_dt.SDT dt -> Stdlib.(Datatype.params_of dt = [ bool; int ])
    | _ -> false);
  let answer source =
    let phis, _ = read_smt source in
    let phi =
      Typeinf.typeinf_formula
        ~print:(fun _ -> ())
        ~default:None ~to_sus:true (Formula.and_of phis)
    in
    check_sat_isolated Map.Poly.empty
      [ phi ]
  in
  List.iter [ false; true ] ~f:(fun capture ->
      let source =
        "(define-sort T () Bool) "
        ^ (if capture then "(define-sort Captured () T) " else "")
        ^ "(declare-datatypes ((Box 1)) ((par (T) ((box (value "
        ^ (if capture then "Captured" else "T")
        ^ ")))))) (declare-const b (Box Int)) (assert (= (value b) "
        ^ (if capture then "true" else "1")
        ^ ")) (check-sat)"
      in
      check
        (if capture then "datatype use cannot capture an alias's free name"
         else "datatype parameters shadow aliases")
        (match answer source with `Sat _ -> true | _ -> false));
  check "datatype alias selectors preserve simultaneous substitution"
    (match
       answer
         (pair
        ^ "(define-sort Swap (T U) (Pair U T)) (declare-const p (Swap Int \
           Bool)) (assert (= (first p) true)) (assert (= (second p) 1)) \
           (check-sat)")
     with
    | `Sat _ -> true
    | _ -> false);
  List.iter
    [
      ("wrong alias arity", "(define-sort A (T) T) (declare-const x A)");
      ( "too many alias arguments",
        "(define-sort A (T) T) (declare-const x (A Int Bool))" );
      ( "parameters are not constructors",
        "(define-sort T (U) U) (define-sort A (T) (T Int))" );
      ("duplicate parameters", "(define-sort A (T T) T)");
      ("theory parameters", "(define-sort A (Bool) Bool)");
      ("undeclared body", "(define-sort A () Missing)");
      ("forward body", "(define-sort A () Later) (declare-sort Later 0)");
      ("recursive body", "(define-sort A () A)");
      ( "global parameter in alias body",
        "(declare-forall-sort T) (define-sort A () T)" );
    ]
    ~f:(fun (label, source) ->
      check
        ("alias refusal: " ^ label)
        (match outcome (fun () -> read_smt source) with
        | Error _ -> true
        | Ok _ -> false))

let test_recursive_selector_parameters () =
  let tree tail =
    "(declare-datatypes ((Tree 1)) ((par (T) ((leaf (value T)) (node (next "
    ^ tail ^ "))))))"
  in
  let pair tail =
    "(declare-datatypes ((Pair 2)) ((par (T U) ((empty) (cons (next " ^ tail
    ^ "))))))"
  in
  List.iter
    [
      ("bare self", tree "Tree", "expects 1 sort argument(s), got 0");
      ("empty self", tree "(Tree)", "expects 1 sort argument(s), got 0");
      ("extra self", tree "(Tree T T)", "expects 1 sort argument(s), got 2");
      ("unknown argument", tree "(Tree Missing)", "Missing is not defined");
      ( "compound changed self",
        tree "(Tree (Array Bool T))",
        "unsupported non-uniform recursive" );
      (* reading the declaration succeeds; the instance (Pair Int Bool)
         reaches (Pair Bool Int), which reaches (Pair Int Bool) again *)
      ( "swapped self",
        pair "(Pair U T)" ^ " (declare-const p (Pair Int Bool))",
        "reaches itself" );
    ]
    ~f:(fun (label, source, diagnostic) ->
      check
        ("recursive selector refuses " ^ label)
        (match outcome (fun () -> read_smt source) with
        | Error msg -> String.is_substring msg ~substring:diagnostic
        | Ok _ -> false));
  (* A recursive argument that is a closed sort, or a formal parameter, keeps
     the instances reachable from any ground instance finite: such a
     declaration reads, and a use of it builds the separate instance. *)
  List.iter
    [
      ("changed self", tree "(Tree Bool)" ^ " (declare-const t (Tree Int))");
      ( "constant alias",
        "(define-sort C () Bool) " ^ tree "(Tree C)"
        ^ " (declare-const t (Tree Int))" );
      ( "captured alias",
        "(define-sort T () Bool) (define-sort C () T) " ^ tree "(Tree C)"
        ^ " (declare-const t (Tree Int))" );
      ("swapped self", pair "(Pair U T)");
      ( "swapped self at a symmetric instance",
        pair "(Pair U T)" ^ " (declare-const p (Pair Int Int))" );
    ]
    ~f:(fun (label, source) ->
      check
        ("recursive selector reads " ^ label)
        (match outcome (fun () -> read_smt source) with
        | Ok _ -> true
        | Error _ -> false));
  (* A group member inside another datatype's arguments is a nested datatype,
     read as a mutual declaration over the instances it reaches.  A member
     under a non-datatype sort, or inside a recursive member's arguments, has
     no such reading and is refused by name, never an internal "is not
     defined" failure. *)
  let lst =
    "(declare-datatypes ((Lst 1)) ((par (T) ((nil) (cons (hd T) (tl (Lst \
     T)))))))"
  in
  List.iter
    [
      ( "through a parametric datatype",
        lst
        ^ " (declare-datatypes ((Tree 0)) (((node (val Int) (kids (Lst \
           Tree))))))" );
      ( "through a sibling",
        lst
        ^ " (declare-datatypes ((A 0) (B 0)) (((a (f (Lst B)))) ((b (g A)) \
           (bnil))))" );
      ( "legacy syntax",
        lst ^ " (declare-datatypes () ((Tree (node (kids (Lst Tree))))))" );
    ]
    ~f:(fun (label, source) ->
      check
        ("nested datatype reads " ^ label)
        (match outcome (fun () -> read_smt source) with
        | Ok _ -> true
        | Error _ -> false));
  List.iter
    [
      ( "through an array",
        "(declare-datatypes ((Tree 0)) (((leaf) (node (kids (Array Int \
         Tree))))))" );
      ("in a recursive member's argument", lst ^ " " ^ tree "(Tree (Lst Tree))");
    ]
    ~f:(fun (label, source) ->
      check
        ("nested datatype refused " ^ label)
        (match outcome (fun () -> read_smt source) with
        | Error msg ->
            String.is_substring msg ~substring:"unsupported nested datatype"
        | Ok _ -> false));
  check "a parameter shadowing a member is not nesting"
    (match
       outcome (fun () ->
           read_smt
             (lst
            ^ " (declare-datatypes ((Box 1)) ((par (Box) ((box (v (Lst \
               Box)))))))"))
     with
    | Ok _ -> true
    | Error _ -> false);
  let mutual tail =
    "(declare-datatypes ((A 1) (B 1)) ((par (T) ((anil) (acons (ab " ^ tail
    ^ ")))) (par (U) ((bnil) (bcons (ba (A U)))))))"
  in
  List.iter
    [ ("B", 0); ("(B)", 0); ("(B T T)", 2) ]
    ~f:(fun (tail, got) ->
      check
        ("recursive sibling validates target arity: " ^ tail)
        (match outcome (fun () -> read_smt (mutual tail)) with
        | Error msg ->
            String.is_substring msg
              ~substring:(sprintf "B expects 1 sort argument(s), got %d" got)
        | Ok _ -> false));
  List.iter
    [
      ("uniform self", tree "(Tree T)");
      ("identity alias", "(define-sort Id (U) U) " ^ tree "(Tree (Id T))");
      ( "local parameter shadows alias",
        "(define-sort T () Bool) " ^ tree "(Tree T)" );
      ("uniform pair", pair "(Pair T U)");
      ("nullary self", "(declare-datatypes ((N 0)) (((nil) (cons (next N)))))");
      ( "legacy implicit self",
        "(declare-datatypes (T) ((L (nil) (cons (value T) (next L)))))" );
      ( "legacy explicit self",
        "(declare-datatypes (T) ((L (nil) (cons (value T) (next (L T))))))" );
      ("uniform sibling (reader only)", mutual "(B T)");
      ( "codatatype uniform self",
        "(declare-codatatypes ((Stream 1)) ((par (T) ((cons (value T) (next \
         (Stream T)))))))" );
    ]
    ~f:(fun (label, source) ->
      check
        ("recursive selector accepts " ^ label)
        (match outcome (fun () -> read_smt source) with
        | Ok _ -> true
        | Error _ -> false));
  let check_args label source owner selector expected =
    let _, env = read_smt source in
    let dt = Option.value_exn (DTEnv.look_up_dt env.dtenv owner) in
    check label
      (List.exists (Datatype.sels_of dt) ~f:(function
        | Datatype.InSel (name, _, args) ->
            String.equal name selector && Stdlib.(args = expected)
        | _ -> false))
  in
  let t = Sort.SVar (Ident.Svar "T") in
  check_args "self arguments retained" (tree "(Tree T)") "Tree" "next" [ t ];
  check_args "alias arguments resolved"
    ("(define-sort Id (U) U) " ^ tree "(Tree (Id T))")
    "Tree" "next" [ t ];
  check_args "legacy bare arguments retained"
    "(declare-datatypes (T) ((L (nil) (cons (next L)))))" "L" "next" [ t ];
  check_args "nullary sibling takes no owner arguments"
    "(declare-datatypes ((A 1) (B 0)) ((par (T) ((anil) (acons (ab B)))) \
     ((bnil) (bcons (ba (A Int))))))"
    "A" "ab" [];
  check_args "explicit sibling arguments retained" (mutual "(B T)") "A" "ab"
    [ t ];
  check "codatatype changed self refuses before a verdict"
    (match
       outcome (fun () ->
           read_smt
             "(declare-codatatypes ((Stream 1)) ((par (T) ((cons (value T) \
              (next (Stream Bool)))))))")
     with
    | Error msg ->
        String.is_substring msg ~substring:"unsupported non-uniform recursive"
    | Ok _ -> false)

let test_compound_field_parameters () =
  let t = Sort.SVar (Ident.Svar "T") in
  let u = Sort.SVar (Ident.Svar "U") in
  let bool = T_bool.SBool and int = T_int.SInt in
  let fields =
    [
      ("direct", t, bool);
      ("array", T_array.SArray (bool, t), T_array.SArray (bool, bool));
      ("sequence", T_seq.SSeq t, T_seq.SSeq bool);
      ("reference", T_ref.SRef t, T_ref.SRef bool);
      ("tuple", T_tuple.STuple [ t; int ], T_tuple.STuple [ bool; int ]);
      ( "uninterpreted",
        T_dt.SUS ("Carrier", [ t ]),
        T_dt.SUS ("Carrier", [ bool ]) );
      ( "nested",
        T_array.SArray (t, T_seq.SSeq t),
        T_array.SArray (bool, T_seq.SSeq bool) );
    ]
  in
  let template params field =
    let member = Datatype.mk_dt "FieldBox" params in
    Datatype.make "FieldBox"
      [
        {
          member with
          conses =
            [
              Datatype.mk_cons "field_box"
                ~sels:[ Datatype.mk_sel "contents" field ];
            ];
        };
      ]
      Datatype.FDt
  in
  let range dt =
    match Datatype.sels_of dt with
    | [ Datatype.Sel (_, range) ] -> range
    | _ -> failwith "compound field changed representation"
  in
  List.iter fields ~f:(fun (label, field, expected) ->
      let generic = template [ t ] field in
      let fresh = Datatype.fresh_of generic in
      let instance = Datatype.update_params fresh [ bool ] in
      check
        ("complete field instantiated: " ^ label)
        Stdlib.(range instance = expected);
      check
        ("original field preserved: " ^ label)
        Stdlib.(range generic = field));
  let field = T_array.SArray (t, T_seq.SSeq u) in
  let swapped =
    Datatype.update_params
      (Datatype.fresh_of (template [ t; u ] field))
      [ u; t ]
  in
  check "compound field substitution is simultaneous"
    Stdlib.(range swapped = T_array.SArray (u, T_seq.SSeq t));
  let _, env =
    read_smt
      "(declare-datatypes ((Inner 1)) ((par (T) ((inner (items (Seq T))))))) \
       (declare-datatypes ((Outer 1)) ((par (T) ((outer (inside (Inner \
       T))))))) (declare-const x (Outer Bool))"
  in
  check "nested datatype field instantiates its own compound range"
    (match Map.Poly.find_exn env.exi_senv (Ident.Tvar "x") with
    | T_dt.SDT outer -> (
        match range outer with
        | T_dt.SDT inner ->
            Stdlib.(
              Datatype.params_of inner = [ bool ]
              && range inner = T_seq.SSeq bool)
        | _ -> false)
    | _ -> false);
  let answer file =
    let phis, _ = read_smt (In_channel.read_all file) in
    let phi =
      Typeinf.typeinf_formula
        ~print:(fun _ -> ())
        ~default:None ~to_sus:true (Formula.and_of phis)
    in
    let result =
      check_sat_isolated Map.Poly.empty
        [ phi ]
    in
    (phi, result)
  in
  List.iter
    [
      "benchmarks/SMT/simple/parametric_array_field_unsat.smt2";
      "benchmarks/SMT/simple/parametric_sequence_field_unsat.smt2";
    ] ~f:(fun file ->
      check
        ("Bool cardinality: " ^ file)
        (match snd (answer file) with `Unsat -> true | _ -> false));
  let phi, result =
    answer "benchmarks/SMT/simple/parametric_array_field_sat.smt2"
  in
  match result with
  | `Sat model ->
      let model =
        Map.Poly.of_alist_exn
          (List.filter_map model ~f:(fun ((x, _), value) ->
               Option.map value ~f:(fun value -> (x, value))))
      in
      let witness = Formula.subst model phi in
      check "Int compound-field witness is complete and closed"
        (List.for_all [ "x0"; "x1"; "x2" ] ~f:(fun name ->
             Map.Poly.mem model (Ident.Tvar name))
        && Set.is_empty (Formula.fvs_of witness));
      check "Int compound-field witness satisfies the original formula"
        (Set.is_empty (Formula.fvs_of witness)
        &&
        match
          check_sat_isolated Map.Poly.empty
            [ Formula.mk_neg witness ]
        with
        | `Unsat -> true
        | _ -> false)
  | _ -> check "Int compound-field sat control" false

let test_mutual_datatype_instances () =
  let cases =
    [
      ("instances", [ ("A", [ T_int.SInt ]); ("B", [ T_int.SInt ]) ]);
      ( "swapped",
        [
          ("A", [ T_int.SInt; T_bool.SBool ]);
          ("B", [ T_bool.SBool; T_int.SInt ]);
        ] );
      ( "chain",
        [ ("A", [ T_int.SInt ]); ("B", [ T_int.SInt ]); ("C", [ T_int.SInt ]) ]
      );
      ("mixed_arity", [ ("A", []); ("B", [ T_bool.SBool ]) ]);
    ]
  in
  let coherent dt =
    List.for_all (Datatype.dts_of dt) ~f:(fun member ->
        List.for_all (Datatype.conses_of_dt member) ~f:(fun cons ->
            List.for_all (Datatype.sels_of_cons cons) ~f:(function
              | Datatype.Sel _ -> true
              | Datatype.InSel (_, target, args) -> (
                  match Datatype.look_up_dt dt target with
                  | Some member -> Stdlib.(Datatype.params_of_dt member = args)
                  | None -> false))))
  in
  List.iter cases ~f:(fun (name, expected) ->
      let file =
        "benchmarks/SMT/simple/mutual_datatype_" ^ name ^ "_sat.smt2"
      in
      let phis, env = read_smt (In_channel.read_all file) in
      let generic = Option.value_exn (DTEnv.look_up_dt env.dtenv "A") in
      let original = Datatype.str_of generic in
      let fresh1 = Datatype.fresh_of generic in
      let fresh2 = Datatype.fresh_of generic in
      let actual = List.Assoc.find_exn expected ~equal:String.equal "A" in
      let first = Datatype.update_params fresh1 actual in
      let second = Datatype.update_params fresh2 actual in
      check
        (name ^ ": all target instances coherent")
        (coherent first && coherent second);
      check
        (name ^ ": every member has its demanded parameters")
        (List.for_all expected ~f:(fun (target, params) ->
             match Datatype.look_up_dt first target with
             | Some member -> Stdlib.(Datatype.params_of_dt member = params)
             | None -> false));
      check
        (name ^ ": repeated root definitions merge")
        (match
           outcome (fun () ->
               DTEnv.force_merge
                 (Map.Poly.singleton (Datatype.full_name_of first) first)
                 (Map.Poly.singleton (Datatype.full_name_of second) second))
         with
        | Ok _ -> true
        | Error _ -> false);
      check
        (name ^ ": full group observation preserves correspondence")
        (Stdlib.compare (Datatype.full_dts_of first) (Datatype.dts_of first) = 0);
      check
        (name ^ ": template remains unchanged")
        (String.equal original (Datatype.str_of generic));
      let phi =
        Typeinf.typeinf_formula
          ~print:(fun _ -> ())
          ~default:None ~to_sus:true (Formula.and_of phis)
      in
      let result =
        check_sat_isolated Map.Poly.empty
          [ phi ]
      in
      check
        (name ^ ": original input is sat")
        (match result with `Sat _ -> true | _ -> false);
      match result with
      | `Sat decoded ->
          let sub =
            Map.Poly.of_alist_exn
              (List.filter_map decoded ~f:(fun ((x, _), value) ->
                   Option.map value ~f:(fun value -> (x, value))))
          in
          let complete =
            List.for_all [ "a0"; "a1" ] ~f:(fun n ->
                let x = Ident.Tvar n in
                match Map.Poly.find sub x with
                | Some term ->
                    Stdlib.compare (Term.sort_of term)
                      (Map.Poly.find_exn env.exi_senv x)
                    = 0
                | None -> false)
          in
          let witness = Formula.subst sub phi in
          let closed = Set.is_empty (Formula.fvs_of witness) in
          check
            (name ^ ": both typed model bindings and closedness")
            (complete && closed);
          check
            (name ^ ": closed witness satisfies input")
            (complete && closed
            &&
            match
              check_sat_isolated
                Map.Poly.empty
                [ Formula.mk_neg witness ]
            with
            | `Unsat -> true
            | _ -> false)
      | _ ->
          check (name ^ ": both typed model bindings and closedness") false;
          check (name ^ ": closed witness satisfies input") false);
  let nonuniform =
    "(declare-datatypes ((A 1) (B 1)) ((par (T) ((anil) (acons (ab (B \
     Bool))))) (par (U) ((bnil) (bcons (ba (A U)))))))"
  in
  (* A(Int) reaches B(Bool), which reaches A(Bool): finitely many
     instances, each built apart. *)
  check "mutual non-uniform instance reads"
    (match
       outcome (fun () -> read_smt (nonuniform ^ " (declare-const x (A Int))"))
     with
    | Error _ -> false
    | Ok _ -> true);
  List.iter
    [
      ( "concrete mutual specialization retains constructor inference",
        "constructor" );
      ( "nullary root retains polymorphic sibling constructor inference",
        "mixed_constructor" );
    ]
    ~f:(fun (label, name) ->
      let phis, _ =
        read_smt
          (In_channel.read_all
             ("benchmarks/SMT/simple/mutual_datatype_" ^ name ^ "_sat.smt2"))
      in
      let phi =
        Typeinf.typeinf_formula
          ~print:(fun _ -> ())
          ~default:None ~to_sus:true (Formula.and_of phis)
      in
      check label
        (match
           check_sat_isolated
             Map.Poly.empty [ phi ]
         with
        | `Sat _ -> true
        | _ -> false));
  let phis, _ =
    read_smt
      (In_channel.read_all
         "benchmarks/SMT/simple/mutual_datatype_bool_fields_unsat.smt2")
  in
  let phi =
    Typeinf.typeinf_formula
      ~print:(fun _ -> ())
      ~default:None ~to_sus:true (Formula.and_of phis)
  in
  check "mutual Bool selector cardinality remains unsat"
    (match
       check_sat_isolated Map.Poly.empty
         [ phi ]
     with
    | `Unsat -> true
    | _ -> false);
  let source =
    "(declare-datatypes ((Box 1)) ((par (T) ((box (value T)))))) \
     (declare-const x (Box (Box Bool)))"
  in
  let _, env = read_smt source in
  check
    "parameter containing same named datatype stays an external Sel instance"
    (match Map.Poly.find_exn env.exi_senv (Ident.Tvar "x") with
    | T_dt.SDT outer -> (
        match Datatype.sels_of outer with
        | [ Datatype.Sel (_, T_dt.SDT inner) ] ->
            Stdlib.(Datatype.params_of inner = [ T_bool.SBool ])
        | _ -> false)
    | _ -> false)

let test_datatype_scope () =
  let groups names bodies =
    SMT.Smtlib2.split_datatype_group names (List.map bodies ~f:Sexp.of_string)
    |> List.map ~f:(List.map ~f:fst)
  in
  List.iter
    [
      ( "constructor namespace",
        [
          "(par (T) ((B (value T))))";
          "(par (U) ((bnil) (bw (ba (A Bool)) (extra U))))";
        ],
        [ [ "A" ]; [ "B" ] ] );
      ( "selector namespace",
        [
          "(par (T) ((aw (B T))))";
          "(par (U) ((bnil) (bw (ba (A Bool)) (extra U))))";
        ],
        [ [ "A" ]; [ "B" ] ] );
      ( "bound sibling name",
        [ "(par (B) ((aw (value B))))"; "((bnil) (bw (ba (A Bool))))" ],
        [ [ "A" ]; [ "B" ] ] );
      ( "alternate parameter syntax",
        [ "((par (B)) (aw (value B)))"; "((bnil) (bw (ba (A Bool))))" ],
        [ [ "A" ]; [ "B" ] ] );
      ( "compound true dependency",
        [ "((aw (value (Array Int B))))"; "((bnil))" ],
        [ [ "B" ]; [ "A" ] ] );
      ( "true mutual dependency",
        [ "((anil) (aw (ab B)))"; "((bnil) (bw (ba A)))" ],
        [ [ "A"; "B" ] ] );
      ( "bare constructor namespace",
        [ "(B)"; "((bw (ba A)))" ],
        [ [ "A" ]; [ "B" ] ] );
      ("independent members", [ "((aw))"; "((bw))" ], [ [ "A" ]; [ "B" ] ]);
    ]
    ~f:(fun (label, bodies, expected) ->
      check
        ("datatype dependency: " ^ label)
        Stdlib.(groups [ "A"; "B" ] bodies = expected));
  check "datatype dependency: transitive dependency order"
    Stdlib.(
      groups [ "A"; "B"; "C" ]
        [ "((aw (ab B)))"; "((bw (bc (Seq C))))"; "((cw))" ]
      = [ [ "C" ]; [ "B" ]; [ "A" ] ]);
  List.iter
    [
      ("datatype_constructor_dependency_sat", `Sat, [ "x0"; "x1" ]);
      ("datatype_selector_dependency_sat", `Sat, [ "x0"; "x1" ]);
      ("datatype_parameter_shadow_sat", `Sat, [ "x0"; "x1" ]);
      ("datatype_parameter_shadow_unsat", `Unsat, []);
      ("datatype_parameter_alpha_unsat", `Unsat, []);
      ("mutual_parameter_shadow_unsat", `Unsat, []);
      ("singular_datatype_int_sat", `Sat, [ "x0"; "x1"; "x2" ]);
      ("singular_datatype_bool_unsat", `Unsat, []);
      ("singular_datatype_pair_unsat", `Unsat, []);
      ("singular_datatype_recursive_unsat", `Unsat, []);
      ("qualified_constructor_unsat", `Unsat, []);
      ("qualified_recursive_unsat", `Unsat, []);
      ("qualified_application_unsat", `Unsat, []);
      ("qualified_instances_sat", `Sat, [ "x"; "y" ]);
      ("qualified_let_shadow_sat", `Sat, []);
      ("qualified_forall_shadow_sat", `Sat, []);
      ("datatype_tester_instances_sat", `Sat, [ "x"; "y" ]);
      ("datatype_tester_instances_unsat", `Unsat, []);
      ("datatype_tester_reverse_sat", `Sat, [ "x"; "y" ]);
      ("datatype_tester_signature_sat", `Sat, [ "x"; "y" ]);
      ("datatype_tester_signature_unsat", `Unsat, []);
      ("definition_real_division_sat", `Sat, []);
      ("definition_real_division_unsat", `Unsat, []);
    ]
    ~f:(fun (name, expected, required) ->
      (* Independent inputs reuse datatype names. Clear the AST environment at
         parse time; query registration merges into it, rather than replacing it. *)
      set_dtenv Map.Poly.empty;
      let phis, env =
        read_smt
          (In_channel.read_all ("benchmarks/SMT/simple/" ^ name ^ ".smt2"))
      in
      let phi =
        Typeinf.typeinf_formula
          ~print:(fun _ -> ())
          ~default:None ~to_sus:true (Formula.and_of phis)
      in
      match
        check_sat_isolated Map.Poly.empty
          [ phi ]
      with
      | `Sat model ->
          check (name ^ ": verdict") Poly.(expected = `Sat);
          if Poly.(expected = `Sat) then (
            let sub =
              Map.Poly.of_alist_exn
              @@ List.filter_map model ~f:(fun ((x, _), t) ->
                  Option.map t ~f:(fun t -> (x, t)))
            in
            let typed =
              List.for_all required ~f:(fun n ->
                  let x = Ident.Tvar n in
                  match Map.Poly.find sub x with
                  | Some term ->
                      Stdlib.compare (Term.sort_of term)
                        (Map.Poly.find_exn env.exi_senv x)
                      = 0
                  | None -> false)
            in
            let witness = Formula.subst sub phi in
            let closed = Set.is_empty (Formula.fvs_of witness) in
            check (name ^ ": complete declared-sort witness") (typed && closed);
            check
              (name ^ ": witness satisfies input")
              (typed && closed
              &&
              match
                check_sat_isolated
                  Map.Poly.empty
                  [ Formula.mk_neg witness ]
              with
              | `Unsat -> true
              | _ -> false))
      | `Unsat ->
          check (name ^ ": verdict") Poly.(expected = `Unsat);
          if Poly.(expected = `Sat) then (
            check (name ^ ": complete declared-sort witness") false;
            check (name ^ ": witness satisfies input") false)
      | _ -> check (name ^ ": verdict") false);
  let self =
    "(declare-datatypes ((Box 1)) ((par (Box) ((box (value Box)))))) "
    ^ "(declare-const x0 (Box Bool)) (declare-const x1 (Box Bool)) "
    ^ "(declare-const x2 (Box Bool)) (assert (distinct x0 x1 x2))"
  in
  set_dtenv Map.Poly.empty;
  let phis, env = read_smt self in
  let dt = Option.value_exn (DTEnv.look_up_dt env.dtenv "Box") in
  check "datatype self parameter stays a scoped Sel"
    (match Datatype.sels_of dt with
    | [ Datatype.Sel (_, Sort.SVar (Ident.Svar "Box")) ] -> true
    | _ -> false);
  let phi =
    Typeinf.typeinf_formula
      ~print:(fun _ -> ())
      ~default:None ~to_sus:true (Formula.and_of phis)
  in
  check "datatype self parameter: Bool wrapper cardinality"
    (match
       check_sat_isolated Map.Poly.empty
         [ phi ]
     with
    | `Unsat -> true
    | _ -> false);
  check "applied local parameter cannot denote a recursive member"
    (match
       outcome (fun () ->
           read_smt
             "(declare-datatypes ((A 1)) ((par (A) ((aw (value (A Bool)))))))")
     with
    | Error msg ->
        String.is_substring msg
          ~substring:"sort parameter A cannot take arguments"
    | Ok _ -> false)

let test_sort_introduction_names () =
  let ok_before = !ok and bad_before = !bad in
  let declarations =
    [
      ("uninterpreted", fun n -> sprintf "(declare-sort %s 0)" n);
      ("alias", fun n -> sprintf "(define-sort %s () Bool)" n);
      ("singular", fun n -> sprintf "(declare-datatype %s ((sort_ctor)))" n);
      ( "group",
        fun n -> sprintf "(declare-datatypes ((%s 0)) (((sort_ctor))))" n );
      ("legacy", fun n -> sprintf "(declare-datatypes () ((%s (sort_ctor))))" n);
      ( "codatatype",
        fun n -> sprintf "(declare-codatatypes ((%s 0)) (((sort_ctor))))" n );
      ( "legacy codatatype",
        fun n -> sprintf "(declare-codatatypes () ((%s (sort_ctor))))" n );
    ]
  in
  let refuses label source name =
    let result =
      try outcome (fun () -> read_smt source)
      with exn -> Error (Exn.to_string exn)
    in
    check label
      (match result with
      | Error msg ->
          String.is_substring msg
            ~substring:("sort " ^ name ^ " is already declared")
      | Ok _ -> false)
  in
  List.iter declarations ~f:(fun (first_label, first) ->
      List.iter declarations ~f:(fun (second_label, second) ->
          refuses
            (first_label ^ " then " ^ second_label
           ^ " refuses a shared sort name")
            (first "SortCollision" ^ " " ^ second "|SortCollision|")
            "SortCollision"));
  List.iter declarations ~f:(fun (label, decl) ->
      List.iter
        [ "Int"; "Real"; "Bool"; "String"; "Array"; "Seq"; "RegEx"; "BitVec" ]
        ~f:(fun name ->
          refuses (label ^ " cannot redeclare " ^ name) (decl name) name);
      refuses
        (label ^ " cannot redeclare a global sort variable")
        ("(declare-forall-sort SortCollision) " ^ decl "SortCollision")
        "SortCollision";
      check
        (label ^ " admits a fresh sort name")
        (match outcome (fun () -> read_smt (decl "FreshSort")) with
        | Ok _ -> true
        | Error _ -> false));
  List.iter
    [
      "(declare-datatypes ((SortCollision 0) (|SortCollision| 0)) (((a)) \
       ((b))))";
      "(declare-datatypes () ((SortCollision (a)) (|SortCollision| (b))))";
      "(declare-codatatypes ((SortCollision 0) (|SortCollision| 0)) (((a)) \
       ((b))))";
      "(declare-codatatypes () ((SortCollision (a)) (|SortCollision| (b))))";
    ] ~f:(fun source ->
      refuses "duplicate names inside a datatype group" source "SortCollision");
  refuses "alias freshness is checked before body lookup"
    "(define-sort SortCollision () Bool) (define-sort SortCollision () \
     MissingBodySort)"
    "SortCollision";
  refuses "datatype freshness is checked before field lookup"
    "(define-sort SortCollision () Bool) (declare-datatype SortCollision ((a \
     (field MissingBodySort))))"
    "SortCollision";
  List.iter
    [
      "(declare-sort TermAndSort 0) (declare-const TermAndSort Bool) (assert \
       TermAndSort)";
      "(declare-const TermAndSort Bool) (declare-sort TermAndSort 0) (assert \
       TermAndSort)";
      "(define-sort TermAndSort () Bool) (define-fun TermAndSort () Bool true) \
       (assert TermAndSort)";
      "(declare-sort Existing 0) (define-sort Id (Existing) Existing) \
       (declare-const x (Id Int))";
      "(define-sort T () Bool) (declare-datatype Box (par (T) ((box (value \
       T))))) (declare-const x (Box Int))";
      "(declare-datatypes ((Wrap 0) (Element 0)) (((wrap (field (Array Int \
       Element)))) ((element))))";
      "(declare-datatypes ((Element 0) (Wrap 0)) (((element)) ((wrap (field \
       (Array Int Element))))))";
      "(declare-datatype List (par (T) ((nil) (cons (head T) (tail (List \
       T)))))) (declare-const x (List Int))";
    ] ~f:(fun source ->
      check
        "sort freshness preserves separate terms, local parameters and group \
         order"
        (match outcome (fun () -> read_smt source) with
        | Ok _ -> true
        | Error _ -> false));
  printf "sort_introductions: %d ok, %d violations\n" (!ok - ok_before)
    (!bad - bad_before)

let test_sort_parameter_declarations () =
  let declarations =
    [
      ( "alias",
        fun ps -> sprintf "(define-sort E (%s) T)" (String.concat ~sep:" " ps)
      );
      ( "singular datatype",
        fun ps ->
          sprintf "(declare-datatype E (par (%s) ((box (value T)))))"
            (String.concat ~sep:" " ps) );
      ( "alternate singular datatype",
        fun ps ->
          sprintf "(declare-datatype E ((par (%s)) (box (value T))))"
            (String.concat ~sep:" " ps) );
      ( "datatype",
        fun ps ->
          sprintf "(declare-datatypes ((E %d)) ((par (%s) ((box (value T))))))"
            (List.length ps)
            (String.concat ~sep:" " ps) );
      ( "alternate datatype",
        fun ps ->
          sprintf "(declare-datatypes ((E %d)) (((par (%s)) (box (value T)))))"
            (List.length ps)
            (String.concat ~sep:" " ps) );
      ( "legacy datatype",
        fun ps ->
          sprintf "(declare-datatypes (%s) ((E (box (value T)))))"
            (String.concat ~sep:" " ps) );
      ( "codatatype",
        fun ps ->
          sprintf
            "(declare-codatatypes ((E %d)) ((par (%s) ((box (value T))))))"
            (List.length ps)
            (String.concat ~sep:" " ps) );
      ( "alternate codatatype",
        fun ps ->
          sprintf
            "(declare-codatatypes ((E %d)) (((par (%s)) (box (value T)))))"
            (List.length ps)
            (String.concat ~sep:" " ps) );
      ( "legacy codatatype",
        fun ps ->
          sprintf "(declare-codatatypes (%s) ((E (box (value T)))))"
            (String.concat ~sep:" " ps) );
    ]
  in
  let refuses label expected source =
    check label
      (match outcome (fun () -> read_smt source) with
      | Error msg -> String.is_substring msg ~substring:expected
      | Ok _ -> false)
  in
  List.iter declarations ~f:(fun (label, declaration) ->
      List.iter
        [ "Int"; "Real"; "Bool"; "String"; "Array"; "Seq"; "RegEx"; "BitVec" ]
        ~f:(fun name ->
          refuses
            (label ^ ": theory parameter " ^ name)
            "a theory sort cannot be a sort parameter" (declaration [ name ]));
      refuses
        (label ^ ": duplicate parameters")
        "duplicate sort parameter"
        (declaration [ "T"; "T" ]);
      (* A non-atomic legacy header is dispatched to the standard declaration
         parser and fails its head grammar before parameter validation. *)
      refuses
        (label ^ ": non-atomic parameter")
        (if String.is_prefix label ~prefix:"legacy" then
           "Invalid datatype declaration"
         else "invalid parameter")
        (declaration [ "(T)" ]);
      let _, env =
        read_smt
          ("(declare-sort T 0) " ^ declaration [ "T" ]
         ^ " (declare-const x (E Bool))")
      in
      check
        (label ^ ": local parameter shadows a user sort")
        (match Map.Poly.find_exn env.exi_senv (Ident.Tvar "x") with
        | T_bool.SBool -> String.equal label "alias"
        | T_dt.SDT dt -> (
            match Datatype.sels_of dt with
            | [ Datatype.Sel (_, T_bool.SBool) ] -> true
            | _ -> false)
        | _ -> false));
  List.iter
    [
      "(declare-datatypes ((E 0)) ((par (T) ((box)))))";
      "(declare-datatypes ((E 2)) ((par (T) ((box (value T))))))";
      "(declare-codatatypes ((E 0)) ((par (T) ((box)))))";
      "(declare-codatatypes ((E 2)) ((par (T) ((box (value T))))))";
    ]
    ~f:
      (refuses "datatype parameter count matches declared arity"
         "declares arity")

let test_qualified_constructors () =
  let box = "(declare-datatype E (par (T) ((nil) (box (value T))))) " in
  let list =
    "(declare-datatype E (par (T) ((nil) (cons (head T) (tail (E T)))))) "
  in
  let pair =
    "(declare-datatype E (par (T U) ((nil) (pair (first T) (second U))))) "
  in
  List.iter
    [
      ("nullary", "(declare-datatype E ((a) (b))) ", "E", "(as a E)");
      ("Bool parameter", box, "(E Bool)", "(as nil (E Bool))");
      ("Int parameter", box, "(E Int)", "(as nil (E Int))");
      ( "uninterpreted parameter",
        "(declare-sort int 0) " ^ box,
        "(E int)",
        "(as nil (E int))" );
      ("two phantom parameters", pair, "(E Bool Int)", "(as nil (E Bool Int))");
      ( "two argument ranks",
        pair,
        "(E Bool Int)",
        "((as pair (E Bool Int)) true 1)" );
      ("recursive base", list, "(E Bool)", "(as nil (E Bool))");
      ( "recursive application",
        list,
        "(E Bool)",
        "((as cons (E Bool)) true (as nil (E Bool)))" );
      ( "alias result",
        box ^ "(define-sort A () (E Bool)) ",
        "(E Bool)",
        "(as nil A)" );
      ( "quoted constructor",
        "(declare-datatype E (par (T) ((|empty value|)))) ",
        "(E Bool)",
        "(as |empty value| (E Bool))" );
      ( "owner-name parameter",
        "(declare-datatype E (par (E) ((box (value E))))) ",
        "(E Bool)",
        "((as box (E Bool)) true)" );
    ]
    ~f:(fun (label, declarations, sort, body) ->
      set_dtenv Map.Poly.empty;
      let _, before = read_smt declarations in
      let _, after =
        read_smt (declarations ^ sprintf "(define-const q %s %s)" sort body)
      in
      let _, declared, term, _, _ =
        Map.Poly.find_exn after.fenv (Ident.Tvar "q")
      in
      check
        (label ^ ": qualified result is the declared instance")
        Stdlib.(Term.sort_of term = declared);
      check
        (label ^ ": concrete constructor argument ranks")
        (match term with
        | Term.FunApp (T_dt.DTCons (_, ranks, dt), args, _) ->
            Stdlib.(Datatype.sort_of dt = declared)
            && Stdlib.(ranks = List.map Term.sort_of args)
        | _ -> false);
      check
        (label ^ ": qualification leaves the declaration unchanged")
        Stdlib.(
          DTEnv.look_up_dt before.dtenv "E" = DTEnv.look_up_dt after.dtenv "E"));
  List.iter
    [
      ( "wrong owner",
        "not a constructor of",
        "(declare-datatype F ((f))) (define-const q F (as nil F))" );
      ( "theory result",
        "not a datatype result sort",
        "(define-const q Int (as nil Int))" );
      ( "uninterpreted result",
        "not a datatype result sort",
        "(declare-sort S 0) (define-const q S (as nil S))" );
      ( "unknown constructor",
        "not a constructor of",
        "(define-const q (E Bool) (as missing (E Bool)))" );
      ( "selector is not a constructor",
        "not a constructor of",
        "(define-const q (E Bool) (as value (E Bool)))" );
      ( "missing term argument",
        "expects 1 term argument(s), got 0",
        "(define-const q (E Bool) (as box (E Bool)))" );
      ( "extra term argument",
        "expects 0 term argument(s), got 1",
        "(define-const q (E Bool) ((as nil (E Bool)) true))" );
      ( "missing sort argument",
        "expects 1 sort argument(s), got 0",
        "(define-const q (E Bool) (as nil E))" );
      ( "undeclared result",
        "undeclared sort",
        "(define-const q (E Bool) (as nil Ghost))" );
      ( "empty application wrapper",
        "parse error",
        "(define-const q (E Bool) ((as nil (E Bool))))" );
      ( "scoped annotation mismatch",
        "does not have the annotated result sort",
        "(assert (let ((nil ((as box (E Int)) 1))) (= (as nil (E Bool)) (as \
         nil (E Bool)))))" );
      ( "wrong argument sort",
        "is not Num sort",
        "(define-const q (E Bool) ((as box (E Bool)) 1))" );
      ( "annotation cannot be discarded",
        "unification failure",
        "(declare-const x (E Int)) (assert (= x (as nil (E Bool))))" );
      ( "recursive argument instance mismatch",
        "unification failure",
        "(define-const q (E Bool) ((as cons (E Bool)) true (as nil (E Int))))"
      );
    ]
    ~f:(fun (label, diagnostic, input) ->
      set_dtenv Map.Poly.empty;
      check
        (label ^ ": qualified constructor refusal")
        (match
           outcome (fun () ->
               let phis, _ =
                 read_smt
                   ((if
                       String.equal label "recursive argument instance mismatch"
                     then list
                     else box)
                   ^ input)
               in
               Typeinf.typeinf_formula
                 ~print:(fun _ -> ())
                 ~default:None ~to_sus:true (Formula.and_of phis))
         with
        | Error msg -> String.is_substring msg ~substring:diagnostic
        | Ok _ -> false));
  List.iter
    [
      ("scoped scalar", "Int", "(as x Int)");
      ( "constant array",
        "(Array Int Bool)",
        "((as const (Array Int Bool)) false)" );
      ("empty sequence", "(Seq Bool)", "(as seq.empty (Seq Bool))");
      ( "legacy wrapped empty sequence",
        "(Seq Bool)",
        "((as seq.empty (Seq Bool)))" );
    ]
    ~f:(fun (label, sort, body) ->
      set_dtenv Map.Poly.empty;
      let _, env =
        read_smt
          ((if String.equal label "scoped scalar" then "(declare-const x Int) "
            else "")
          ^ sprintf "(define-const q %s %s)" sort body)
      in
      let _, declared, term, _, _ =
        Map.Poly.find_exn env.fenv (Ident.Tvar "q")
      in
      check
        (label ^ ": existing qualification preserved")
        Stdlib.(Term.sort_of term = declared))

let test_datatype_testers () =
  let enum = "(declare-datatype E (par (T) ((a) (b)))) " in
  let typecheck phis =
    Typeinf.typeinf_formula
      ~print:(fun _ -> ())
      ~default:None ~to_sus:true (Formula.and_of phis)
  in
  let tester_dt = function
    | Atom.App (Predicate.Psym (T_dt.IsCons (_, dt)), [ arg ], _) -> (dt, arg)
    | _ -> failwith "expected a constructor tester"
  in
  set_dtenv Map.Poly.empty;
  let _, env =
    read_smt (enum ^ "(declare-const x (E Bool)) (declare-const y (E Int))")
  in
  let before = DTEnv.look_up_dt env.dtenv "E" in
  let bare name var =
    SMT.Smtlib2.datatype_tester
      ~print:(fun _ -> ())
      env (Sexp.Atom name)
      (Term.mk_var (Ident.Tvar var)
         (Map.Poly.find_exn env.exi_senv (Ident.Tvar var)))
  in
  let dx, _ = tester_dt (bare "a" "x") in
  let dy, _ = tester_dt (bare "b" "y") in
  check "bare testers freshen their parameters independently"
    (not Stdlib.(Datatype.params_of dx = Datatype.params_of dy));
  check "bare tester freshening leaves its template unchanged"
    Stdlib.(before = DTEnv.look_up_dt env.dtenv "E");
  let phis, _ =
    read_smt
      (enum ^ "(declare-const x (E Bool)) (declare-const y (E Int)) "
     ^ "(assert ((_ is a) x)) (assert ((_ is b) y))")
  in
  let positive, negative = Formula.atoms_of (typecheck phis) in
  check "typed tester owners match each argument instance"
    (Set.length positive = 2
    && Set.is_empty negative
    && Set.for_all positive ~f:(fun atom ->
        let dt, arg = tester_dt atom in
        Stdlib.(Datatype.sort_of dt = Term.sort_of arg)));
  List.iter
    [
      ( "nullary signature",
        enum,
        "(declare-const x (E Bool))",
        "(a () (E Bool))" );
      ( "signature alias",
        enum ^ "(define-sort A () (E Int)) ",
        "(declare-const x A)",
        "(a () A)" );
      ( "uninterpreted parameter",
        "(declare-sort S 0) " ^ enum,
        "(declare-const x (E S))",
        "(b () (E S))" );
      ( "field rank",
        "(declare-datatype E (par (T) ((box (value T))))) ",
        "(declare-const x (E Bool))",
        "(box (Bool) (E Bool))" );
      ( "recursive rank",
        "(declare-datatype E (par (T) ((nil) (cons (head T) (tail (E T)))))) ",
        "(declare-const x (E Bool))",
        "(cons (Bool (E Bool)) (E Bool))" );
      ( "quoted constructor",
        "(declare-datatype E (par (T) ((|empty value|)))) ",
        "(declare-const x (E Bool))",
        "(|empty value| () (E Bool))" );
    ]
    ~f:(fun (label, declarations, variable, index) ->
      set_dtenv Map.Poly.empty;
      let _, before = read_smt (declarations ^ variable) in
      let phis, after =
        read_smt (declarations ^ variable ^ " (assert ((_ is " ^ index ^ ") x))")
      in
      let positive, negative = Formula.atoms_of (typecheck phis) in
      check
        (label ^ ": signature fixes the owner rank")
        (Set.length positive = 1
        && Set.is_empty negative
        && Set.for_all positive ~f:(fun atom ->
            let dt, arg = tester_dt atom in
            Stdlib.(Datatype.sort_of dt = Term.sort_of arg)));
      check
        (label ^ ": signature leaves the template unchanged")
        Stdlib.(
          DTEnv.look_up_dt before.dtenv "E" = DTEnv.look_up_dt after.dtenv "E"));
  let box =
    "(declare-datatype E (par (T) ((nil) (box (value T))))) (declare-const x \
     (E Bool)) "
  in
  List.iter
    [
      ("signature mismatch", "unification failure", "(nil () (E Int))");
      ( "missing constructor argument sort",
        "incompatible constructor argument rank",
        "(box () (E Bool))" );
      ( "extra constructor argument sort",
        "incompatible constructor argument rank",
        "(nil (Bool) (E Bool))" );
      ( "wrong constructor argument sort",
        "incompatible constructor argument rank",
        "(box (Int) (E Bool))" );
      ("wrong owner", "not a constructor of", "(other () (E Bool))");
      ("selector index", "not a constructor", "value");
      ("unknown index", "not a constructor", "missing");
      ("theory result", "not a datatype", "(nil () Int)");
      ("result arity", "expects 1 sort argument(s), got 0", "(nil () E)");
      ("malformed rank", "invalid constructor index", "(nil Bool (E Bool))");
      ("invalid index", "invalid constructor index", "(nil)");
    ]
    ~f:(fun (label, diagnostic, index) ->
      set_dtenv Map.Poly.empty;
      check
        (label ^ ": tester refusal")
        (match
           outcome (fun () ->
               let phis, _ =
                 read_smt (box ^ "(assert ((_ is " ^ index ^ ") x))")
               in
               typecheck phis)
         with
        | Error msg -> String.is_substring msg ~substring:diagnostic
        | Ok _ -> false));
  set_dtenv Map.Poly.empty;
  let phis, _ =
    read_smt
      (enum ^ "(assert (forall ((a (E Bool))) (or ((_ is a) a) ((_ is b) a))))")
  in
  let phi = typecheck phis in
  check
    "tester index names its constructor even when a term variable shadows it"
    (match
       check_sat_isolated Map.Poly.empty
         [ Formula.mk_neg phi ]
     with
    | `Unsat -> true
    | _ -> false)

let test_definition_results () =
  let read source =
    let saved_fenv = get_fenv () in
    let saved_inlined = get_inlined_defs () in
    Exn.protect
      ~finally:(fun () ->
        set_fenv saved_fenv;
        set_inlined_defs saved_inlined)
      ~f:(fun () ->
        init_fenv ();
        set_inlined_defs Map.Poly.empty;
        read_smt source)
  in
  let declaration kind result body =
    match kind with
    | "define-const" -> sprintf "(define-const q %s %s)" result body
    | "define-funs-rec" ->
        sprintf "(define-funs-rec ((q () %s)) (%s))" result body
    | _ -> sprintf "(%s q () %s %s)" kind result body
  in
  let kinds =
    [ "define-fun"; "define-const"; "define-fun-rec"; "define-funs-rec" ]
  in
  let prefix = "(declare-datatype E (par (T) ((a) (b)))) " in
  List.iter kinds ~f:(fun kind ->
      List.iter
        [
          ("integer numeral", "Int", "1");
          ("real quotient", "Real", "(/ 1 2)");
          ("fractional real", "Real", "(+ 1.5 2.5)");
          ("Boolean", "Bool", "true");
          ("datatype instance", "(E Bool)", "(as a (E Bool))");
          ( "constant array",
            "(Array Int Bool)",
            "((as const (Array Int Bool)) false)" );
        ]
        ~f:(fun (label, result, body) ->
          set_dtenv Map.Poly.empty;
          let _, env = read (prefix ^ declaration kind result body) in
          let _, declared, term, _, _ =
            Map.Poly.find_exn env.fenv (Ident.Tvar "q")
          in
          check
            (kind ^ ": " ^ label ^ " body has its declared result")
            Stdlib.(Term.sort_of term = declared));
      List.iter
        [
          ("Boolean as integer", "Int", "true");
          ("real as integer", "Int", "1.5");
          ("real quotient as integer", "Int", "(/ 1 2)");
          ("nested fraction as integer", "Int", "(+ 1.5 2)");
          ("different datatype instance", "(E Int)", "(as a (E Bool))");
          ( "different array range",
            "(Array Int Int)",
            "((as const (Array Int Bool)) false)" );
        ]
        ~f:(fun (label, result, body) ->
          set_dtenv Map.Poly.empty;
          check
            (kind ^ ": unused " ^ label ^ " is refused")
            (match
               outcome (fun () -> read (prefix ^ declaration kind result body))
             with
            | Error msg ->
                String.is_substring msg ~substring:"unification failure"
            | Ok _ -> false));
      set_dtenv Map.Poly.empty;
      let _, env =
        read
          ("(declare-forall-sort T) (declare-forall-fun x () T) "
         ^ declaration kind "T" "x")
      in
      let _, declared, term, _, _ =
        Map.Poly.find_exn env.fenv (Ident.Tvar "q")
      in
      check
        (kind ^ ": rigid result stays the declared quantified sort")
        (match declared with
        | Sort.SVar _ -> Stdlib.(Term.sort_of term = declared)
        | _ -> false));
  List.iter
    [
      ( "single recursion",
        "(define-fun-rec f ((n Int)) Int (ite (<= n 0) 0 (f (- n 1))))",
        [ "f" ] );
      ( "mutual recursion",
        "(define-funs-rec ((f ((n Int)) Int) (g ((n Int)) Int)) ((ite (<= n 0) \
         0 (g (- n 1))) (ite (<= n 0) 0 (f (- n 1)))))",
        [ "f"; "g" ] );
    ]
    ~f:(fun (label, source, names) ->
      set_dtenv Map.Poly.empty;
      let _, env = read source in
      check
        (label ^ ": actual recursive bodies retain result ranks")
        (List.for_all names ~f:(fun name ->
             let _, declared, term, recursive, _ =
               Map.Poly.find_exn env.fenv (Ident.Tvar name)
             in
             recursive && Stdlib.(Term.sort_of term = declared))))

let test_nullary_recursive_bools () =
  let read source =
    let saved_fenv = get_fenv () in
    let saved_inlined = get_inlined_defs () in
    Exn.protect
      ~finally:(fun () ->
        set_fenv saved_fenv;
        set_inlined_defs saved_inlined)
      ~f:(fun () ->
        init_fenv ();
        set_inlined_defs Map.Poly.empty;
        read_smt source)
  in
  let print _ = () in
  let has_call name phi =
    Set.exists (Formula.funsyms_of phi) ~f:(function
      | FVar (Ident.Tvar n, [], T_bool.SBool) -> String.equal n name
      | _ -> false)
  in
  let _, env = read "(define-fun-rec p () Bool true)" in
  let placeholder =
    {
      env with
      fenv =
        Map.Poly.set env.fenv ~key:(Ident.Tvar "p")
          ~data:
            ( [],
              T_bool.SBool,
              Term.mk_var (Ident.Tvar "p") T_bool.SBool,
              true,
              Formula.mk_true () );
    }
  in
  List.iter
    [ ("stored", env); ("placeholder", placeholder) ]
    ~f:(fun (label, env) ->
      List.iter [ true; false ] ~f:(fun inline ->
          let atom = Ppx_sexp_conv_lib.Sexp.Atom "p" in
          let phi = SMT.Smtlib2.of_formula ~print ~inline env atom in
          check (label ^ ": recursive atom stays a call") (has_call "p" phi);
          check
            (label ^ ": formula and term reference agree")
            Stdlib.(
              phi
              = Formula.of_bool_term
                  (SMT.Smtlib2.of_term ~print ~inline env atom))));
  List.iter
    [
      ( "captured variable",
        "(declare-var x Int) (define-fun-rec p () Bool (= x 0))",
        [ "p" ] );
      ( "captured array predicate",
        "(declare-forall-fun a (Int) Bool) \
         (define-fun-rec p () Bool (select a 0))",
        [ "p" ] );
      ( "mutual capture",
        "(declare-var x Int) \
         (define-funs-rec ((p () Bool) (q () Bool)) (q (= x 0)))",
        [ "p"; "q" ] );
    ]
    ~f:(fun (label, source, names) ->
      let _, env = read source in
      List.iter names ~f:(fun name ->
        List.iter [ true; false ] ~f:(fun inline ->
          let atom = Ppx_sexp_conv_lib.Sexp.Atom name in
          let label = sprintf "%s %s inline=%b" label name inline in
          let term = SMT.Smtlib2.of_term ~print ~inline env atom in
          let control =
            SMT.Smtlib2.of_formula ~print ~inline env
              (Ppx_sexp_conv_lib.Sexp.List
                 [ Ppx_sexp_conv_lib.Sexp.Atom "="; atom;
                   Ppx_sexp_conv_lib.Sexp.Atom "true" ])
          in
          check (label ^ ": term context carries captured arguments")
            (match term with
            | Term.FunApp
                (FVar (v, [ formal ], T_bool.SBool),
                 [ Term.Var (actual, sort, _) ], _) ->
                Ident.tvar_equal v (Ident.Tvar name)
                && Stdlib.(formal = sort)
                && Option.equal Stdlib.( = )
                     (Map.Poly.find env.uni_senv actual) (Some sort)
                && (match Map.Poly.find env.lifted_universals (Ident.Tvar name) with
                    | Some [ (captured, captured_sort) ] ->
                        Ident.tvar_equal actual captured
                        && Stdlib.(sort = captured_sort)
                    | _ -> false)
                && Set.equal (Set.Poly.singleton actual)
                     (Map.key_set env.uni_senv)
            | _ -> false);
          match outcome (fun () -> SMT.Smtlib2.of_formula ~print ~inline env atom) with
          | Error _ ->
              check (label ^ ": bare recursive reference is accepted") false;
              check (label ^ ": bare and equality contexts retain the same call") false
          | Ok phi ->
              check (label ^ ": bare recursive reference is accepted")
                Stdlib.(phi = Formula.of_bool_term term);
              check (label ^ ": bare and equality contexts retain the same call")
                (Set.equal (Formula.funsyms_of phi) (Formula.funsyms_of control)
                 && Set.equal (Formula.tvs_of phi) (Formula.tvs_of control)))));
  List.iter
    [
      ( "written parameter",
        "(define-fun-rec p ((n Int)) Bool (= n 0))" );
      ( "written parameter and capture",
        "(declare-var x Int) (define-fun-rec p ((n Int)) Bool (= n x))" );
    ]
    ~f:(fun (label, source) ->
      let _, env = read source in
      List.iter [ true; false ] ~f:(fun inline ->
        check (sprintf "%s inline=%b: bare reference is refused" label inline)
          (match outcome (fun () ->
               SMT.Smtlib2.of_formula ~print ~inline env
                 (Ppx_sexp_conv_lib.Sexp.Atom "p")) with
          | Error _ -> true
          | Ok _ -> false)));
  let _, ordinary = read "(define-fun p () Bool true)" in
  List.iter [ true; false ] ~f:(fun inline ->
      let phi =
        SMT.Smtlib2.of_formula ~print ~inline ordinary
          (Ppx_sexp_conv_lib.Sexp.Atom "p")
      in
      check "ordinary nullary definition respects the inline setting"
        Bool.(has_call "p" phi = not inline));
  List.iter
    [
      ("nullary_recursive_bool_sat", `Sat);
      ("nullary_recursive_bool_unsat", `Unsat);
      ("nullary_mutual_bool_sat", `Sat);
      ("nullary_mutual_bool_unsat", `Unsat);
    ]
    ~f:(fun (name, expected) ->
      set_dtenv Map.Poly.empty;
      let phis, env =
        read (In_channel.read_all ("benchmarks/SMT/simple/" ^ name ^ ".smt2"))
      in
      let phi =
        Typeinf.typeinf_formula ~print ~default:None ~to_sus:true
          (Formula.and_of phis)
      in
      let fenv = Map.Poly.filter env.fenv ~f:Quintuple.fth in
      (match
         check_sat_isolated fenv [ phi ]
       with
      | `Sat model ->
          check (name ^ ": verdict") Poly.(expected = `Sat);
          if Poly.(expected = `Sat) then (
            let fsub =
              Map.Poly.of_alist_exn
                (List.filter_map model ~f:(fun ((x, _), term) ->
                     Option.map term ~f:(fun t -> (x, ([], t)))))
            in
            (* Nullary interpretations may refer to other model entries. Resolve
               this finite acyclic model before checking it independently; the
               closure checks below reject any unresolved dependency or cycle. *)
            let fsub =
              List.fold
                (List.init (Map.Poly.length fsub) ~f:Fn.id)
                ~init:fsub
                ~f:(fun fsub _ ->
                  let sub = Map.Poly.map fsub ~f:snd in
                  Map.Poly.map fsub ~f:(fun (args, term) ->
                      (args, Term.subst sub (Term.subst_funcs fsub term))))
            in
            let complete =
              Map.Poly.for_alli fenv ~f:(fun ~key ~data:(_, sort, _, _, _) ->
                  match Map.Poly.find fsub key with
                  | Some ([], t) ->
                      Stdlib.(Term.sort_of t = sort)
                      && Set.is_empty (Term.fvs_of t)
                  | _ -> false)
            in
            check (name ^ ": complete closed Boolean interpretation") complete;
            let equations =
              Map.Poly.to_alist fenv
              |> List.map ~f:(fun (x, (_, sort, body, _, _)) ->
                  Formula.eq (Term.mk_fvar_app x [] sort []) body)
            in
            let witness =
              Formula.subst_funcs fsub (Formula.and_of (phi :: equations))
            in
            let closed =
              Set.is_empty (Formula.fvs_of witness)
              && not
                   (Set.exists (Formula.funsyms_of witness) ~f:(function
                     | FVar _ -> true
                     | _ -> false))
            in
            check
              (name ^ ": interpretation satisfies assertions and definitions")
              (complete && closed
              &&
              match
                check_sat_isolated
                  Map.Poly.empty
                  [ Formula.mk_neg witness ]
              with
              | `Unsat -> true
              | _ -> false))
      | `Unsat -> check (name ^ ": verdict") Poly.(expected = `Unsat)
      | _ -> check (name ^ ": verdict") false);
      if Poly.(expected = `Unsat) then
        check
          (name ^ ": dropping definitions would lose the refutation")
          (match
             check_sat_isolated
               Map.Poly.empty [ phi ]
           with
          | `Sat _ -> true
          | _ -> false));
  List.iter
    [
      ("let positive", "(let ((p false)) (not p))", `Sat);
      ("let negative", "(let ((p false)) p)", `Unsat);
      ("forall positive", "(forall ((p Bool)) (or p (not p)))", `Sat);
      ("forall negative", "(forall ((p Bool)) p)", `Unsat);
    ]
    ~f:(fun (label, body, expected) ->
      let phis, _ =
        read ("(define-fun-rec p () Bool true) (assert " ^ body ^ ")")
      in
      let phi =
        Typeinf.typeinf_formula ~print ~default:None ~to_sus:true
          (Formula.and_of phis)
      in
      check
        (label ^ ": local binder shadows the recursive symbol")
        (not (has_call "p" phi));
      check
        (label ^ ": scoped verdict")
        (match
           check_sat_isolated
             Map.Poly.empty [ phi ]
         with
        | `Sat _ -> Poly.(expected = `Sat)
        | `Unsat -> Poly.(expected = `Unsat)
        | _ -> false))

let test_recursive_group_names () =
  let read ~inline source =
    let saved_fenv = get_fenv () in
    let saved_inlined = get_inlined_defs () in
    Exn.protect
      ~finally:(fun () ->
        set_fenv saved_fenv;
        set_inlined_defs saved_inlined)
      ~f:(fun () ->
        init_fenv ();
        set_inlined_defs Map.Poly.empty;
        let _, env = read_smt "" in
        SMT.Smtlib2.toplevel
          ~print:(fun _ -> ())
          ~inline [] env
          (SMT.Parser.program SMT.Lexer.token (Lexing.from_string source)))
  in
  let collision = "[define-funs-rec] function f is already defined" in
  let bad_groups =
    [
      ( "empty",
        "(define-funs-rec () ())",
        "[define-funs-rec] expected at least one declaration" );
      ( "duplicate",
        "(define-funs-rec ((f () Bool) (f () Bool)) (true false))",
        collision );
      ( "quoted duplicate",
        "(define-funs-rec ((f () Bool) (|f| () Bool)) (true false))",
        collision );
      ( "different arity",
        "(define-funs-rec ((f () Bool) (f ((x Bool)) Bool)) (true x))",
        collision );
      ( "different result",
        "(define-funs-rec ((f () Int) (f () Bool)) (0 true))",
        collision );
      ( "unused duplicate",
        "(define-funs-rec ((f () Bool) (f () Bool)) (true false)) (assert true)",
        collision );
      ( "prior ordinary",
        "(define-fun f () Bool true) (define-funs-rec ((f () Bool)) (false))",
        collision );
      ( "prior constant",
        "(define-const f Bool true) (define-funs-rec ((f () Bool)) (false))",
        collision );
      ( "prior recursive",
        "(define-fun-rec f () Bool true) (define-funs-rec ((f () Bool)) \
         (false))",
        collision );
      ( "prior mutual",
        "(define-funs-rec ((f () Bool)) (true)) (define-funs-rec ((f () Bool)) \
         (false))",
        collision );
      ( "quoted prior",
        "(define-fun |f| () Bool true) (define-funs-rec ((f () Bool)) (false))",
        collision );
      ( "before bodies",
        "(define-funs-rec ((f () Bool) (f () Bool)) (unbound_a unbound_b))",
        collision );
      ( "body count",
        "(define-funs-rec ((f () Bool)) ())",
        "[define-funs-rec] declarations and bodies differ in number" );
    ]
  in
  List.iter [ true; false ] ~f:(fun inline ->
      List.iter bad_groups ~f:(fun (name, source, message) ->
          check
            (sprintf "recursive group %s inline=%b" name inline)
            (try
               ignore (read ~inline source);
               false
             with Failure got | Common.Refusal.Refused got ->
               String.equal got message)));
  let cases =
    [
      ( "forward",
        "(define-funs-rec ((f ((x Bool)) Bool) (g ((x Bool)) Bool)) ((g x) \
         (and old x)))",
        "(and old (f true) (not (f false)))",
        [ "f"; "g" ],
        `Sat );
      ( "reverse",
        "(define-funs-rec ((g ((x Bool)) Bool) (f ((x Bool)) Bool)) ((and old \
         x) (g x)))",
        "(f false)",
        [ "f"; "g" ],
        `Unsat );
      ( "singleton",
        "(define-funs-rec ((f ((x Bool)) Bool)) (x))",
        "(and old (f old))",
        [ "f" ],
        `Sat );
    ]
  in
  List.iter [ true; false ] ~f:(fun inline ->
      List.iter cases ~f:(fun (name, group, assertion, names, expected) ->
          let phis, env =
            read ~inline
              ("(define-fun old () Bool true) " ^ group ^ " (assert "
             ^ assertion ^ ")")
          in
          check
            (sprintf "recursive group %s stored ranks inline=%b" name inline)
            (List.length (Map.Poly.to_alist env.fenv) = List.length names + 1
            && List.for_all ("old" :: names) ~f:(fun n ->
                match Map.Poly.find env.fenv (Ident.Tvar n) with
                | Some (args, result, body, recursive, _) ->
                    let ordinary = String.equal n "old" in
                    Stdlib.(result = T_bool.SBool)
                    && Stdlib.(Term.sort_of body = result)
                    && Bool.equal recursive (not ordinary)
                    && Stdlib.(
                         args
                         =
                         if ordinary then []
                         else [ (Ident.Tvar "x", T_bool.SBool) ])
                | None -> false));
          let phi =
            Typeinf.typeinf_formula
              ~print:(fun _ -> ())
              ~default:None ~to_sus:true (Formula.and_of phis)
          in
          let result =
            check_sat_isolated env.fenv
              [ phi ]
          in
          check
            (sprintf "recursive group %s verdict inline=%b" name inline)
            (match result with
            | `Sat _ -> Poly.(expected = `Sat)
            | `Unsat -> Poly.(expected = `Unsat)
            | _ -> false)))

let test_function_symbol_collisions () =
  let read ~inline source =
    let saved_fenv = get_fenv () in
    let saved_inlined = get_inlined_defs () in
    Exn.protect
      ~finally:(fun () ->
        set_fenv saved_fenv;
        set_inlined_defs saved_inlined)
      ~f:(fun () ->
        init_fenv ();
        set_inlined_defs Map.Poly.empty;
        SMT.Smtlib2.with_sort_alias_scope (fun () ->
            let _, env = read_smt "" in
            SMT.Smtlib2.toplevel
              ~print:(fun _ -> ())
              ~inline [] env
              (SMT.Parser.program SMT.Lexer.token (Lexing.from_string source))))
  in
  let refuse ~inline label source what existing =
    let message = sprintf "[%s] function f is already %s" what existing in
    check
      (sprintf "function namespace %s inline=%b" label inline)
      (try
         ignore (read ~inline source);
         false
       with Common.Refusal.Refused got -> String.equal got message)
  in
  List.iter [ true; false ] ~f:(fun inline ->
      List.iter [ "ALL"; "HORN" ] ~f:(fun logic ->
          List.iter
            [ ("Bool", "true"); ("Int", "0") ]
            ~f:(fun (sort, value) ->
              let definitions =
                [
                  ("define-fun", sprintf "(define-fun f () %s %s)" sort value);
                  ("define-const", sprintf "(define-const f %s %s)" sort value);
                  ( "define-fun-rec",
                    sprintf "(define-fun-rec f () %s %s)" sort value );
                  ( "define-funs-rec",
                    sprintf "(define-funs-rec ((f () %s)) (%s))" sort value );
                ]
              in
              List.iter
                [
                  ("declare-fun", sprintf "(declare-fun f () %s)" sort);
                  ("declare-const", sprintf "(declare-const f %s)" sort);
                ]
                ~f:(fun (declaration, decl) ->
                  List.iter definitions ~f:(fun (definition, def) ->
                      let header = sprintf "(set-logic %s) " logic in
                      let label =
                        sprintf "%s %s %s/%s" logic sort declaration definition
                      in
                      refuse ~inline
                        (label ^ " declaration first")
                        (header ^ decl ^ " " ^ def)
                        definition "declared";
                      refuse ~inline
                        (label ^ " definition first")
                        (header ^ def ^ " " ^ decl)
                        declaration "defined"))));
      List.iter
        [
          ( "quoted declaration",
            "(declare-const |f| Bool) (define-fun f () Bool true)",
            "define-fun",
            "declared" );
          ( "quoted definition",
            "(define-const |f| Bool true) (declare-fun f () Bool)",
            "declare-fun",
            "defined" );
          ( "unary declaration",
            "(declare-fun f (Bool) Bool) (define-fun f ((x Bool)) Bool x)",
            "define-fun",
            "declared" );
          ( "unary definition",
            "(define-fun f ((x Bool)) Bool x) (declare-fun f (Bool) Bool)",
            "declare-fun",
            "defined" );
          ( "aliased declaration",
            "(define-sort B () Bool) (declare-fun f () B) (define-fun f () \
             Bool true)",
            "define-fun",
            "declared" );
          ( "aliased result redeclaration",
            "(define-fun f () Bool true) (define-sort B () Bool) (declare-fun \
             f () B)",
            "declare-fun",
            "defined" );
          ( "different declared rank",
            "(declare-const f Int) (define-fun f ((x Bool)) Bool x) (assert \
             true)",
            "define-fun",
            "declared" );
          ( "different defined rank",
            "(define-fun f ((x Bool)) Bool x) (declare-const f Int) (assert \
             true)",
            "declare-const",
            "defined" );
          ( "before ordinary body",
            "(declare-fun f () Bool) (define-fun f () Bool unbound)",
            "define-fun",
            "declared" );
          ( "before constant body",
            "(declare-fun f () Bool) (define-const f Bool unbound)",
            "define-const",
            "declared" );
          ( "before recursive body",
            "(declare-fun f () Bool) (define-fun-rec f () Bool unbound)",
            "define-fun-rec",
            "declared" );
          ( "before mutual body",
            "(declare-fun f () Bool) (define-funs-rec ((f () Bool)) (unbound))",
            "define-funs-rec",
            "declared" );
          ( "duplicate declared Bool",
            "(declare-fun f () Bool) (declare-fun f () Bool)",
            "declare-fun",
            "declared" );
          ( "duplicate declared Int",
            "(declare-const f Int) (declare-const f Int)",
            "declare-const",
            "declared" );
          ( "duplicate ordinary",
            "(define-fun f () Bool true) (define-fun f () Bool false)",
            "define-fun",
            "defined" );
          ( "duplicate recursive",
            "(define-fun-rec f () Bool true) (define-fun-rec f () Bool false)",
            "define-fun-rec",
            "defined" );
        ]
        ~f:(fun (name, source, what, existing) ->
          refuse ~inline name source what existing));
  List.iter [ true; false ] ~f:(fun inline ->
      List.iter
        [
          ( "distinct positive",
            "(declare-const x Bool)",
            "g",
            "b",
            "(= x (g x))",
            Some "x",
            `Sat );
          ( "distinct negative",
            "(declare-const x Bool)",
            "g",
            "b",
            "(g false)",
            Some "x",
            `Unsat );
          ( "local formal",
            "(declare-fun f () Bool)",
            "g",
            "f",
            "(g false)",
            Some "f",
            `Unsat );
          ("sort namespace", "(declare-sort f 0)", "f", "", "f", None, `Sat);
        ]
        ~f:(fun (name, decl, fn, formal, assertion, constant, expected) ->
          let params, body =
            if String.is_empty formal then ("()", "true")
            else (sprintf "((%s Bool))" formal, formal)
          in
          let expected_args =
            if String.is_empty formal then []
            else [ (Ident.Tvar formal, T_bool.SBool) ]
          in
          let phis, env =
            read ~inline
              (sprintf "%s (define-fun %s %s Bool %s) (assert %s)" decl fn
                 params body assertion)
          in
          check
            (sprintf "function namespace %s preserved ranks inline=%b" name
               inline)
            (Map.Poly.length env.fenv = 1
            && Map.Poly.length env.exi_senv
               = Option.value_map constant ~default:0 ~f:(fun _ -> 1)
            && Option.value_map constant ~default:true ~f:(fun n ->
                Stdlib.( = )
                  (Map.Poly.find env.exi_senv (Ident.Tvar n))
                  (Some T_bool.SBool))
            && Map.Poly.is_empty env.kind_map
            && Map.Poly.is_empty env.dep_map
            &&
            match Map.Poly.find env.fenv (Ident.Tvar fn) with
            | Some (args, result, term, recursive, _) -> (
                Stdlib.(result = T_bool.SBool && Term.sort_of term = result)
                && (not recursive)
                &&
                match (args, expected_args) with
                | [], [] -> true
                | [ (v, sort) ], [ (source, expected_sort) ] ->
                    Stdlib.(sort = expected_sort)
                    && (if Map.Poly.mem env.exi_senv source then
                          not Stdlib.(v = source)
                        else Stdlib.(v = source))
                    && Set.equal (Term.tvs_of term) (Set.Poly.singleton v)
                | _ -> false)
            | None -> false);
          let phi =
            Typeinf.typeinf_formula
              ~print:(fun _ -> ())
              ~default:None ~to_sus:true (Formula.and_of phis)
          in
          check
            (sprintf "function namespace %s verdict inline=%b" name inline)
            (match
               check_sat_isolated env.fenv
                 [ phi ]
             with
            | `Sat _ -> Poly.(expected = `Sat)
            | `Unsat -> Poly.(expected = `Unsat)
            | _ -> false)))

let test_extension_symbol_collisions () =
  let read ~inline source =
    let saved_fenv = get_fenv () in
    let saved_inlined = get_inlined_defs () in
    Exn.protect
      ~finally:(fun () ->
        set_fenv saved_fenv;
        set_inlined_defs saved_inlined)
      ~f:(fun () ->
        init_fenv ();
        set_inlined_defs Map.Poly.empty;
        SMT.Smtlib2.with_sort_alias_scope (fun () ->
            let _, env = read_smt "" in
            SMT.Smtlib2.toplevel
              ~print:(fun _ -> ())
              ~inline [] env
              (SMT.Parser.program SMT.Lexer.token (Lexing.from_string source))))
  in
  let extensions =
    [
      ("nep", "p", "(declare-nep p (Int) Bool)", "", [ T_int.SInt ]);
      ( "dwfp",
        "p",
        "(declare-dwfp p (Int Int) Bool)",
        "",
        [ T_int.SInt; T_int.SInt ] );
      ("integp", "p", "(declare-integp p (Real) Bool)", "", [ T_real.SReal ]);
      ("admp", "p", "(declare-admp p (Real) Bool)", "", [ T_real.SReal ]);
      ("admcp", "p", "(declare-admcp p (Real) Bool)", "", [ T_real.SReal ]);
      ("admpp", "p", "(declare-admpp p (Real) Bool)", "", [ T_real.SReal ]);
      ("admlp", "p", "(declare-admlp p (Real) Bool)", "", [ T_real.SReal ]);
      ("admfp", "p", "(declare-admfp p (Real) Bool)", "", [ T_real.SReal ]);
      ( "nwfp",
        "|F_{a,b}|",
        "(declare-nwfp (F (shared) (tags (a (Int)) (b (Int)))) a b |F_{a,b}| \
         (Int Int) Bool)",
        "",
        [ T_int.SInt; T_int.SInt ] );
      ( "parityp",
        "|G_{p@1,q@2}|",
        "(declare-parityp (G (tags (p (Int)) (q (Int))) (max-priority 1) \
         (priority (p 1) (q 2)) (accepting 2) (truncation halve)) p q \
         |G_{p@1,q@2}| (Int Int) Bool)",
        "",
        [ T_int.SInt; T_int.SInt ] );
      ( "totp",
        "p",
        "(declare-totp (0) p (Int Int) Bool)",
        "",
        [ T_int.SInt; T_int.SInt ] );
      ( "uniqp",
        "p",
        "(declare-uniqp 1 declared p (Int Int) Bool)",
        "",
        [ T_int.SInt; T_int.SInt ] );
      ( "fnp",
        "p",
        "(declare-fnp p (Int Int) Bool)",
        "",
        [ T_int.SInt; T_int.SInt ] );
      ( "wfp",
        "p",
        "(declare-wfp p (Int Int) Bool)",
        "",
        [ T_int.SInt; T_int.SInt ] );
      ( "dep",
        "p",
        "(declare-dep-exists-fun p (u) (Int) Bool)",
        "(declare-forall-fun u () Bool)\n",
        [ T_bool.SBool; T_int.SInt ] );
      ("rel", "p", "(declare-rel p (Int))", "", [ T_int.SInt ]);
    ]
  in
  let kind_matches label symbol = function
    | Kind.Tot positions ->
        (String.equal label "nep" && List.is_empty positions)
        || (String.equal label "totp" && Poly.(positions = [ 0 ]))
    | Kind.DWF -> String.equal label "dwfp"
    | Kind.Integ -> String.equal label "integp"
    | Kind.Adm adm -> (
        match adm with
        | Kind.Adm_expectation -> String.equal label "admp"
        | Kind.Adm_conditional -> String.equal label "admcp"
        | Kind.Adm_probability -> String.equal label "admpp"
        | Kind.Adm_liberal -> String.equal label "admlp"
        | Kind.Adm_finite -> String.equal label "admfp")
    | Kind.NWF (family, (left, right)) ->
        String.equal label "nwfp"
        && String.equal (Ident.name_of_tvar family.name) "F"
        && String.equal (Ident.name_of_tvar left) "a"
        && String.equal (Ident.name_of_tvar right) "b"
        && String.equal
             (Ident.name_of_tvar (Kind.nwf_tvar_of_nwf family.name left right))
             symbol
    | Kind.Parity (family, (left, right)) ->
        String.equal label "parityp"
        && String.equal (Ident.name_of_tvar family.name) "G"
        && String.equal (Ident.name_of_tvar left) "p"
        && String.equal (Ident.name_of_tvar right) "q"
        && String.equal
             (Ident.name_of_tvar (Kind.parity_tvar_of_nwf family left right))
             symbol
    | Kind.Uniq (position, provenance) ->
        String.equal label "uniqp" && position = 1
        && Poly.(Some provenance = Kind.provenance_of_string "declared")
    | Kind.FN -> String.equal label "fnp"
    | Kind.WF -> String.equal label "wfp"
    | Kind.Ord -> String.equal label "dep" || String.equal label "rel"
    | _ -> false
  in
  List.iter [ true; false ] ~f:(fun inline ->
      List.iter extensions
        ~f:(fun (label, symbol, declaration, prefix, arg_sorts) ->
          let name = String.strip symbol ~drop:(Char.equal '|') in
          let command =
            if String.equal label "dep" then "declare-dep-exists-fun"
            else if String.equal label "rel" then "declare-rel"
            else "declare-" ^ label
          in
          let refuses source expected suffix =
            check
              (sprintf "extension %s %s inline=%b" label suffix inline)
              (try
                 ignore (read ~inline source);
                 false
               with Common.Refusal.Refused got -> String.equal got expected)
          in
          List.iter [ "ALL"; "HORN" ] ~f:(fun logic ->
              List.iter
                [
                  ("define-fun", sprintf "(define-fun %s () Bool true)" symbol);
                  ("define-const", sprintf "(define-const %s Bool true)" symbol);
                  ( "define-fun-rec",
                    sprintf "(define-fun-rec %s () Bool true)" symbol );
                  ( "define-funs-rec",
                    sprintf "(define-funs-rec ((%s () Bool)) (true))" symbol );
                ]
                ~f:(fun (definition, body) ->
                  let header = sprintf "(set-logic %s) %s" logic prefix in
                  refuses
                    (header ^ body ^ " " ^ declaration)
                    (sprintf "[%s] function %s is already defined" command name)
                    (logic ^ " " ^ definition ^ " first");
                  refuses
                    (header ^ declaration ^ " " ^ body)
                    (sprintf "[%s] function %s is already declared" definition
                       name)
                    (logic ^ " " ^ definition ^ " last")));
          refuses
            (prefix ^ declaration ^ " " ^ declaration)
            (sprintf "[%s] function %s is already declared" command name)
            "same-map duplicate";
          let _, env =
            read ~inline
              (prefix ^ "(define-fun old () Bool true) " ^ declaration
             ^ " (assert old)")
          in
          let key = Ident.Tvar name in
          let got_sort = Map.Poly.find env.exi_senv key in
          let expected_sort = Sort.mk_fun (arg_sorts @ [ T_bool.SBool ]) in
          let old = Map.Poly.find env.fenv (Ident.Tvar "old") in
          check
            (sprintf "extension %s separate signatures inline=%b" label inline)
            (Map.Poly.length env.exi_senv = 1
            && Map.Poly.length env.fenv = 1
            && (not (Map.Poly.mem env.fenv key))
            && Stdlib.( = ) got_sort (Some expected_sort)
            &&
            match old with
            | Some ([], result, term, false, _) ->
                Stdlib.(result = T_bool.SBool && Term.sort_of term = result)
            | _ -> false);
          let expected_deps =
            if String.equal label "dep" then
              Some [ (Ident.Tvar "u", T_bool.SBool) ]
            else None
          in
          let got_deps = Map.Poly.find env.dep_map key in
          let dependency_state =
            if String.equal label "dep" then
              Map.Poly.length env.kind_map = 2
              && Stdlib.( = )
                   (Map.Poly.find env.uni_senv (Ident.Tvar "u"))
                   (Some T_bool.SBool)
              &&
              match Map.Poly.find env.kind_map (Ident.Tvar "u") with
              | Some Kind.Ord -> true
              | _ -> false
            else Map.Poly.length env.kind_map = 1
          in
          check
            (sprintf "extension %s kind/dependencies inline=%b" label inline)
            (dependency_state
            && Stdlib.( = ) got_deps expected_deps
            && (Map.Poly.length env.dep_map
               = if String.equal label "dep" then 1 else 0)
            &&
            match Map.Poly.find env.kind_map key with
            | Some kind -> kind_matches label name kind
            | None -> false)))

let test_random_binder_scope () =
  let read ~inline source =
    let saved_fenv = get_fenv () in
    let saved_inlined = get_inlined_defs () in
    Exn.protect ~finally:(fun () ->
        set_fenv saved_fenv; set_inlined_defs saved_inlined) ~f:(fun () ->
      init_fenv (); set_inlined_defs Map.Poly.empty;
      let _, env = read_smt "" in
      let phis, env = SMT.Smtlib2.toplevel ~print:(fun _ -> ()) ~inline [] env
        (SMT.Parser.program SMT.Lexer.token (Lexing.from_string source)) in
      (List.map phis ~f:(Typeinf.typeinf_formula ~print:(fun _ -> ())
          ~default:(Some T_real.SReal) ~to_sus:true
          ~rigid:(SMT.Smtlib2.rigid_of env.uni_sort)), env))
  in
  let random phis =
    List.find_map_exn phis ~f:(function
      | Formula.Bind (Formula.Random rand, [(v, sort)], body, _) -> Some (v, sort, rand, body)
      | _ -> None)
  in
  let rejects ~inline ~message source =
    try ignore (read ~inline source); false
    with exn when not (Common.Timer.is_async exn) ->
      String.is_substring (Exn.to_string exn) ~substring:message
  in
  List.iter [true; false] ~f:(fun inline ->
    List.iter [("Uniform", T_real.SReal); ("Gauss", T_real.SReal); ("IntUniform", T_int.SInt)]
      ~f:(fun (dist, sort) ->
        let global_sort = if Stdlib.(sort = T_int.SInt) then "Int" else "Real" in
        List.iter [("capture", "x", "g", true); ("alpha", "y", "g", true); ("direct", "x", "x", false)]
          ~f:(fun (case, draw, use, expected) ->
            let source = sprintf
              "(declare-const x %s) (define-fun g () %s x) (assert (random ((%s (%s 0 1))) (> %s 4)))"
              global_sort global_sort draw dist use in
            let phis, env = read ~inline source in
            let bound, actual_sort, _, body = random phis in
            let label = sprintf "random scope %s %s inline=%b" dist case inline in
            check (label ^ " sampled rank") Stdlib.(actual_sort = sort);
            check (label ^ " shadowing identity")
              (if String.equal draw "x" then not Stdlib.(bound = Ident.Tvar "x")
               else Stdlib.(bound = Ident.Tvar "y"));
            let body = Formula.map_term body ~f:(function
              | Term.FunApp (FVar (v, [], _), [], _) when String.equal (Ident.name_of_tvar v) "g" ->
                  let _, _, term, _, _ = Map.Poly.find_exn env.fenv v in term
              | term -> term) in
            let value q = if Stdlib.(sort = T_int.SInt) then T_int.mk_int (Z.of_int q)
              else T_real.mk_real (Q.of_int q) in
            let model = Map.Poly.of_alist_exn [(Ident.Tvar "x", value 5); (bound, value 0)] in
            check (label ^ " lexical event truth")
              (Bool.equal expected (Formula.is_true (Evaluator.simplify (Formula.subst model body))));
            let _, _, original, _, _ = Map.Poly.find_exn env.fenv (Ident.Tvar "g") in
            check (label ^ " definition still names original global")
              (Set.equal (Term.tvs_of original) (Set.Poly.singleton (Ident.Tvar "x")))));
    let phis, _ = read ~inline
      "(declare-const x Real) (assert (random ((x (Uniform 0 1)) (z (Uniform x (+ x 1)))) (> z x)))" in
    let xdraw, _, _, inner = random phis in
    let zdraw, _, zrand, body = random [inner] in
    let lower, upper = Rand.let_uniform zrand in
    printf "random_scope_parallel inline=%b lower=%s upper=%s lower_vars=%s upper_vars=%s\n"
      inline (Term.str_of lower) (Term.str_of upper)
      (String.concat ~sep:"," (List.map (Set.to_list (Term.tvs_of lower)) ~f:Ident.name_of_tvar))
      (String.concat ~sep:"," (List.map (Set.to_list (Term.tvs_of upper)) ~f:Ident.name_of_tvar));
    let label = sprintf "random parallel scope inline=%b" inline in
    check (label ^ " preserves source nesting order")
      (not Stdlib.(xdraw = Ident.Tvar "x") && Stdlib.(zdraw = Ident.Tvar "z"));
    check (label ^ " later support retains outer global")
      (Set.equal (Term.tvs_of lower) (Set.Poly.singleton (Ident.Tvar "x"))
       && Set.equal (Term.tvs_of upper) (Set.Poly.singleton (Ident.Tvar "x")));
    check (label ^ " body uses both sampled identities")
      (Set.equal (Formula.tvs_of body) (Set.Poly.of_list [xdraw; zdraw]));
    let phis, _ = read ~inline
      "(assert (random ((y (Uniform 0 1))) (random ((z (Uniform y (+ y 1)))) (> z y))))" in
    let outer, _, _, inner = random phis in
    let inner_id, _, rand, body = random [inner] in
    let lower, upper = Rand.let_uniform rand in
    printf "random_scope_nested inline=%b outer=%s inner=%s lower=%s upper=%s lower_vars=%s upper_vars=%s body_vars=%s\n"
      inline (Ident.name_of_tvar outer) (Ident.name_of_tvar inner_id)
      (Term.str_of lower) (Term.str_of upper)
      (String.concat ~sep:"," (List.map (Set.to_list (Term.tvs_of lower)) ~f:Ident.name_of_tvar))
      (String.concat ~sep:"," (List.map (Set.to_list (Term.tvs_of upper)) ~f:Ident.name_of_tvar))
      (String.concat ~sep:"," (List.map (Set.to_list (Formula.tvs_of body)) ~f:Ident.name_of_tvar));
    check (sprintf "random explicit nested dependency inline=%b" inline)
      (Set.equal (Term.tvs_of lower) (Set.Poly.singleton outer)
       && Set.equal (Term.tvs_of upper) (Set.Poly.singleton outer)
       && Set.equal (Formula.tvs_of body) (Set.Poly.of_list [outer; inner_id]));
    let phis, _ = read ~inline
      "(assert (random ((x (Uniform 0 1))) (random ((x (Uniform x (+ x 1)))) (> x 0))))" in
    let outer, _, _, inner = random phis in
    let inner_id, _, rand, body = random [inner] in
    let lower, upper = Rand.let_uniform rand in
    printf "random_scope_nested inline=%b outer=%s inner=%s lower=%s upper=%s lower_vars=%s upper_vars=%s body_vars=%s\n"
      inline (Ident.name_of_tvar outer) (Ident.name_of_tvar inner_id)
      (Term.str_of lower) (Term.str_of upper)
      (String.concat ~sep:"," (List.map (Set.to_list (Term.tvs_of lower)) ~f:Ident.name_of_tvar))
      (String.concat ~sep:"," (List.map (Set.to_list (Term.tvs_of upper)) ~f:Ident.name_of_tvar))
      (String.concat ~sep:"," (List.map (Set.to_list (Formula.tvs_of body)) ~f:Ident.name_of_tvar));
    check (sprintf "random nested shadow preserves support outer scope inline=%b" inline)
      (not Stdlib.(outer = inner_id)
       && Set.equal (Term.tvs_of lower) (Set.Poly.singleton outer)
       && Set.equal (Term.tvs_of upper) (Set.Poly.singleton outer)
       && Set.equal (Formula.tvs_of body) (Set.Poly.singleton inner_id));
    List.iter
      [("same-list dependency without outer binding", "(assert (random ((x (Uniform 0 1)) (z (Uniform x 1))) (> z x)))");
       ("forward same-list dependency", "(assert (random ((x (Uniform z 1)) (z (Uniform 0 1))) (> z x)))");
       ("self reference without outer binding", "(assert (random ((x (Uniform x 1))) (> x 0)))");
       ("duplicate draw name", "(assert (random ((x (Uniform 0 1)) (x (Uniform 0 1))) (> x 0)))")]
      ~f:(fun (name, source) ->
        check (sprintf "random scope rejects %s inline=%b" name inline) (rejects ~inline source
          ~message:(if String.equal name "duplicate draw name" then "bound twice" else "is not bound"))))

let test_definition_site_capture () =
  let read ~inline source =
    let saved_fenv = get_fenv () in
    let saved_inlined = get_inlined_defs () in
    Exn.protect
      ~finally:(fun () ->
        set_fenv saved_fenv;
        set_inlined_defs saved_inlined)
      ~f:(fun () ->
        init_fenv ();
        set_inlined_defs Map.Poly.empty;
        let _, env = read_smt "" in
        SMT.Smtlib2.toplevel
          ~print:(fun _ -> ())
          ~inline [] env
          (SMT.Parser.program SMT.Lexer.token (Lexing.from_string source)))
  in
  let verdict (env : SMT.Problem.envs) phis expected =
    let phi =
      Typeinf.typeinf_formula
        ~print:(fun _ -> ())
        ~default:(Some T_int.SInt) ~to_sus:true
        ~rigid:(SMT.Smtlib2.rigid_of env.uni_sort)
        (Formula.and_of phis)
      |> Normalizer.normalize_let ~rename:true
      |> Formula.elim_let |> Evaluator.simplify
    in
    (* The direct bridge also requires let-free function bodies. Normalize
       copies here; the properties below inspect the reader's stored bodies. *)
    let fenv =
      Map.Poly.map env.fenv ~f:(fun (args, result, body, recursive, property) ->
          (args, result, Term.elim_let body, recursive, property))
    in
    match
      check_sat_isolated fenv [ phi ]
    with
    | `Sat _ -> Poly.(expected = `Sat)
    | `Unsat -> Poly.(expected = `Unsat)
    | _ -> false
  in
  List.iter [ true; false ] ~f:(fun inline ->
      List.iter
        [
          ( "formal-int-unsat",
            "(set-logic ALL)\n\
             (declare-const x Int)\n\
             (define-fun g () Int x)\n\
             (define-fun f ((x Int)) Int g)\n\
             (assert (distinct (f 0) x))\n\
             (check-sat)\n",
            `Unsat );
          ( "formal-int-sat",
            "(set-logic ALL)\n\
             (declare-const x Int)\n\
             (define-fun g () Int x)\n\
             (define-fun f ((x Int)) Int g)\n\
             (assert (= x 1))\n\
             (assert (= (f 0) 1))\n\
             (check-sat)\n",
            `Sat );
          ( "formal-real-unsat",
            "(set-logic ALL)\n\
             (declare-const x Real)\n\
             (define-fun g () Real x)\n\
             (define-fun f ((x Real)) Real g)\n\
             (assert (distinct (f 0.0) x))\n\
             (check-sat)\n",
            `Unsat );
          ( "formal-array-unsat",
            "(set-logic ALL)\n\
             (declare-const x (Array Int Bool))\n\
             (define-fun g () (Array Int Bool) x)\n\
             (define-fun f ((x (Array Int Bool))) (Array Int Bool) g)\n\
             (assert (distinct (f ((as const (Array Int Bool)) false)) x))\n\
             (check-sat)\n",
            `Unsat );
          ( "forall-unsat",
            "(set-logic ALL)\n\
             (declare-const x Int)\n\
             (define-fun g () Int x)\n\
             (assert (forall ((x Int)) (= g x)))\n\
             (check-sat)\n",
            `Unsat );
          ( "exists-sat",
            "(set-logic ALL)\n\
             (declare-const x Int)\n\
             (define-fun g () Int x)\n\
             (assert (exists ((x Int)) (distinct g x)))\n\
             (check-sat)\n",
            `Sat );
          ( "term-let-sat",
            "(set-logic ALL)\n\
             (declare-const x Int)\n\
             (define-fun g () Int x)\n\
             (assert (= x 1))\n\
             (assert (= (let ((x 0)) g) x))\n\
             (check-sat)\n",
            `Sat );
          ( "formula-let-sat",
            "(set-logic ALL)\n\
             (declare-const x Int)\n\
             (define-fun g () Int x)\n\
             (assert (= x 1))\n\
             (assert (let ((x 0)) (= g 1)))\n\
             (check-sat)\n",
            `Sat );
          ( "lambda-unsat",
            "(set-logic ALL)\n\
             (declare-const x Int)\n\
             (define-fun g () Int x)\n\
             (assert (distinct (lambda ((x Int)) g) ((as const (Array Int \
             Int)) x)))\n\
             (check-sat)\n",
            `Unsat );
          ( "formal-local-unsat",
            "(set-logic ALL)\n\
             (declare-const x Int)\n\
             (define-fun f ((x Int)) Int (let ((x 1)) x))\n\
             (assert (distinct (f 0) 1))\n\
             (check-sat)\n",
            `Unsat );
          ( "universal-formal-sat",
            "(set-logic ALL)\n\
             (declare-forall-fun x () Int)\n\
             (define-fun f ((x Bool)) Bool x)\n\
             (assert (f true))\n\
             (check-sat)\n",
            `Sat );
        ]
        ~f:(fun (label, source, expected) ->
          let phis, env = read ~inline source in
          check
            (sprintf "definition-site %s inline=%b" label inline)
            (verdict env phis expected));
      List.iter [ "ordinary"; "recursive"; "mutual" ] ~f:(fun style ->
          List.iter
            [
              ("Int", T_int.SInt, "0");
              ("Real", T_real.SReal, "0.0");
              ( "(Array Int Bool)",
                T_array.mk_array_sort T_int.SInt T_bool.SBool,
                "((as const (Array Int Bool)) false)" );
            ]
            ~f:(fun (global_type, global_sort, actual) ->
              List.iter [ false; true ] ~f:(fun different ->
                  let param_type, param_sort, actual =
                    if different then ("Bool", T_bool.SBool, "true")
                    else (global_type, global_sort, actual)
                  in
                  let definition =
                    match style with
                    | "ordinary" ->
                        sprintf "(define-fun f ((x %s)) %s g)" param_type
                          global_type
                    | "recursive" ->
                        sprintf "(define-fun-rec f ((x %s)) %s g)" param_type
                          global_type
                    | _ ->
                        sprintf "(define-funs-rec ((f ((x %s)) %s)) (g))"
                          param_type global_type
                  in
                  let phis, env =
                    read ~inline
                      (sprintf
                         "(set-logic ALL) (declare-const x %s) (define-fun g \
                          () %s x) %s (assert (distinct (f %s) x))"
                         global_type global_type definition actual)
                  in
                  let label =
                    sprintf "definition-site %s %s different=%b inline=%b" style
                      global_type different inline
                  in
                  check
                    (label ^ " free global survives")
                    (match Map.Poly.find env.fenv (Ident.Tvar "f") with
                    | Some ([ (v, arg_sort) ], result, body, recursive, _) -> (
                        (not Stdlib.(v = Ident.Tvar "x"))
                        && Stdlib.(
                             arg_sort = param_sort && result = global_sort)
                        && Bool.equal recursive
                             (not (String.equal style "ordinary"))
                        &&
                        if inline then
                          Set.equal (Term.tvs_of body)
                            (Set.Poly.singleton (Ident.Tvar "x"))
                        else
                          match body with
                          | Term.FunApp (FVar (v, [], result), [], _) ->
                              Stdlib.(
                                v = Ident.Tvar "g" && result = global_sort)
                          | _ -> false)
                    | _ -> false);
                  check
                    (label ^ " outer definition unchanged")
                    (match Map.Poly.find env.fenv (Ident.Tvar "g") with
                    | Some ([], result, body, false, _) ->
                        Stdlib.(
                          result = global_sort && Term.sort_of body = result)
                        && Set.equal (Term.tvs_of body)
                             (Set.Poly.singleton (Ident.Tvar "x"))
                        && Stdlib.( = )
                             (Map.Poly.find env.exi_senv (Ident.Tvar "x"))
                             (Some global_sort)
                    | _ -> false);
                  check (label ^ " verdict") (verdict env phis `Unsat))));
      List.iter [ "ordinary"; "recursive"; "mutual" ] ~f:(fun style ->
          let definition =
            match style with
            | "ordinary" -> "(define-fun f ((x Bool)) Bool x)"
            | "recursive" -> "(define-fun-rec f ((x Bool)) Bool x)"
            | _ -> "(define-funs-rec ((f ((x Bool)) Bool)) (x))"
          in
          let phis, env =
            read ~inline
              ("(declare-forall-fun x () Int) " ^ definition
             ^ " (assert (f true))")
          in
          check
            (sprintf "formal shadows universal of different sort %s inline=%b"
               style inline)
            (Stdlib.( = )
               (Map.Poly.find env.uni_senv (Ident.Tvar "x"))
               (Some T_int.SInt)
            &&
            match Map.Poly.find env.fenv (Ident.Tvar "f") with
            | Some ([ (v, T_bool.SBool) ], T_bool.SBool, body, _, _) ->
                (not Stdlib.(v = Ident.Tvar "x"))
                && Set.equal (Term.tvs_of body) (Set.Poly.singleton v)
            | _ -> false);
          check
            (sprintf "formal/universal accepted verdict %s inline=%b" style
               inline)
            (verdict env phis `Sat)));
  let parse source =
    match SMT.Parser.program SMT.Lexer.token (Lexing.from_string source) with
    | [ sexp ] -> sexp
    | _ -> failwith "expected one source term"
  in
  let _, scope_env = read_smt "(declare-sort x 0)" in
  let renaming = Map.Poly.singleton (Ident.Tvar "x") (Ident.Tvar "fresh") in
  List.iter
    [
      ( "typed quantifier",
        "(forall ((y x)) (= x y))",
        "(forall ((y x)) (= fresh y))" );
      ( "inner quantifier",
        "(forall ((x Int)) (= x x))",
        "(forall ((x Int)) (= x x))" );
      ( "parallel let",
        "(let ((x x) (y x)) (+ x y))",
        "(let ((x fresh) (y fresh)) (+ x y))" );
      ("inner lambda", "(lambda ((x Int)) x)", "(lambda ((x Int)) x)");
      ("outer lambda", "(lambda ((y Int)) x)", "(lambda ((y Int)) fresh)");
      ("qualified term", "(as x (Array x Int))", "(as fresh (Array x Int))");
      ("constructor index", "((_ is x) x)", "((_ is x) fresh)");
      ( "attributes",
        "(! (= x x) :named x :pattern ((f x)))",
        "(! (= fresh fresh) :named x :pattern ((f x)))" );
      ( "random scope",
        "(random ((x (Uniform x x))) x)",
        "(random ((x (Uniform fresh fresh))) x)" );
      ("array variable head", "(x 1)", "(fresh 1)");
    ]
    ~f:(fun (label, source, expected) ->
      check ("source scope " ^ label)
        (Sexp.equal
           (SMT.Smtlib2.rename_bound_occurrences scope_env renaming (parse source))
           (parse expected)));
  let source = parse "(forall ((x Int)) x)" in
  check "empty source renaming preserves physical input"
    (phys_equal source
       (SMT.Smtlib2.rename_bound_occurrences scope_env Map.Poly.empty source))

let test_typeinf_constructor_arguments () =
  let accepts_formula phi =
    try
      ignore
        (Typeinf.typeinf_formula ~print:(fun _ -> ()) ~default:None phi);
      true
    with exn when not (Common.Timer.is_async exn) -> false
  in
  let accepts_term term =
    try
      ignore (Typeinf.typeinf_term ~print:(fun _ -> ()) ~default:None term);
      true
    with exn when not (Common.Timer.is_async exn) -> false
  in
  let int n = T_int.mk_int (Z.of_int n) in
  let real n = T_real.mk_real (Q.of_int n) in
  let atom psym left right =
    Formula.mk_atom (Atom.mk_app (Predicate.Psym psym) [ left; right ])
  in
  check "type inference accepts integer divisibility"
    (accepts_formula (atom T_int.PDiv (int 2) (int 4)));
  check "type inference accepts integer non-divisibility"
    (accepts_formula (atom T_int.NotPDiv (int 3) (int 4)));
  check "type inference visits the divisor of divisibility"
    (not (accepts_formula (atom T_int.PDiv (real 2) (int 4))));
  check "type inference visits the dividend of divisibility"
    (not (accepts_formula (atom T_int.NotPDiv (int 3) (real 4))));
  let embedded = T_bool.Formula (Formula.mk_true ()) in
  check "type inference accepts a nullary embedded formula"
    (accepts_term (Term.mk_fsym_app embedded []));
  check "type inference rejects arguments of an embedded formula"
    (not (accepts_term (Term.mk_fsym_app embedded [ int 0 ])))

(* Decimal source spelling carries Real rank even when its rational
   value is integral. Unconstrained generic numerals can default to Int later. *)
let test_typeinf_lexical_scope () =
  let tv s = Ident.Tvar s in
  let var x sort = Term.mk_var x sort in
  let int n = T_int.mk_int (Z.of_int n) in
  let typeinf_ok ?(senv = Map.Poly.empty) phi =
    try
      ignore
        (Typeinf.typeinf_formula ~print:(fun _ -> ()) ~senv ~default:None phi);
      true
    with exn when not (Common.Timer.is_async exn) -> false
  in
  let x = tv "typeinf_scope_x" in
  let outer sort = Map.Poly.singleton x sort in
  let bool_use = Formula.eq (var x T_bool.SBool) (T_bool.mk_true ()) in
  let int_use = Formula.eq (var x T_int.SInt) (int 0) in
  let real_use =
    Formula.eq (var x T_real.SReal) (T_real.mk_real Q.zero)
  in
  check "type inference restores an outer quantifier binding"
    (not
       (typeinf_ok ~senv:(outer T_int.SInt)
          (Formula.mk_and
             (Formula.mk_forall [ (x, T_real.SReal) ] real_use)
             bool_use)));
  check "type inference keeps an outer quantifier binding"
    (typeinf_ok ~senv:(outer T_int.SInt)
       (Formula.mk_and
          (Formula.mk_forall [ (x, T_real.SReal) ] real_use)
          int_use));
  let draw = Rand.mk_int_uniform (int 0) (int 1) in
  check "type inference restores an outer random binding"
    (typeinf_ok ~senv:(outer T_bool.SBool)
       (Formula.mk_and
          (Formula.mk_random draw [ (x, T_int.SInt) ] int_use)
          bool_use));
  check "type inference removes a fresh random binding"
    (typeinf_ok
       (Formula.mk_and
          (Formula.mk_random draw [ (x, T_int.SInt) ] int_use)
          bool_use));
  let ill_let =
    Term.mk_let_term x T_int.SInt (int 0) (var x T_bool.SBool)
  in
  check "type inference constrains a term-let body by its binder"
    (not (typeinf_ok (Formula.eq ill_let (T_bool.mk_true ()))));
  let good_let =
    Term.mk_let_term x T_int.SInt (int 0) (var x T_int.SInt)
  in
  check "type inference shadows and restores a term-let binder"
    (typeinf_ok ~senv:(outer T_bool.SBool)
       (Formula.mk_and (Formula.eq good_let (int 0)) bool_use));
  let lambda =
    T_array.mk_lambda (x, T_int.SInt) T_int.SInt (var x T_int.SInt)
  in
  check "type inference shadows and restores an array-lambda binder"
    (typeinf_ok ~senv:(outer T_bool.SBool)
       (Formula.mk_and (Formula.eq lambda lambda) bool_use));
  let p = Ident.Pvar "typeinf_scope_p" in
  let fix body actual =
    Formula.mk_atom
      (Atom.mk_app
         (Predicate.mk_fix Predicate.Mu p [ (x, T_int.SInt) ] body)
         [ actual ])
  in
  check "type inference scopes a fixpoint formal"
    (typeinf_ok ~senv:(outer T_bool.SBool)
       (Formula.mk_and (fix int_use (int 0)) bool_use));
  check "type inference checks a fixpoint actual against its formal"
    (not (typeinf_ok (fix int_use (T_bool.mk_true ()))));
  let self = Ident.pvar_to_tvar p in
  let recursive_body =
    Formula.mk_atom
      (Atom.mk_pvar_app p [ T_int.SInt ] [ var x T_int.SInt ])
  in
  let self_use = Formula.eq (var self T_bool.SBool) (T_bool.mk_true ()) in
  check "type inference shadows and restores a fixpoint self binding"
    (typeinf_ok
       ~senv:
         (Map.Poly.of_alist_exn
            [ (x, T_bool.SBool); (self, T_bool.SBool) ])
       (Formula.mk_and (fix recursive_body (int 0)) self_use));
  let p = Ident.Pvar "typeinf_letrec_p" in
  let q = Ident.Pvar "typeinf_letrec_q" in
  let px = tv "typeinf_letrec_x" in
  let qx = tv "typeinf_letrec_y" in
  let papp name sort actual =
    Formula.mk_atom (Atom.mk_pvar_app name [ sort ] [ actual ])
  in
  let def name arg body : Formula.t Formula.def =
    { kind = Predicate.Mu; name; args = [ arg ]; body }
  in
  let p_int body = def p (px, T_int.SInt) body in
  let p_zero = papp p T_int.SInt (int 0) in
  check "type inference checks a letrec definition body"
    (not
       (typeinf_ok
          (Formula.mk_letrec
             [
               p_int
                 (Formula.eq (var px T_bool.SBool) (T_bool.mk_true ()));
             ]
             p_zero)));
  check "type inference checks a letrec actual against its formal"
    (not
       (typeinf_ok
          (Formula.mk_letrec [ p_int (Formula.mk_true ()) ]
             (papp p T_bool.SBool (T_bool.mk_true ())))));
  let mutual_defs =
    [
      p_int (papp q T_int.SInt (var px T_int.SInt));
      def q (qx, T_int.SInt) (papp p T_int.SInt (var qx T_int.SInt));
    ]
  in
  check "type inference accepts mutually recursive letrec definitions"
    (typeinf_ok (Formula.mk_letrec mutual_defs p_zero));
  let p_term = Ident.pvar_to_tvar p in
  let outer_p_use =
    Formula.eq (var p_term T_bool.SBool) (T_bool.mk_true ())
  in
  check "type inference restores an outer name after letrec"
    (typeinf_ok ~senv:(Map.Poly.singleton p_term T_bool.SBool)
       (Formula.mk_and
          (Formula.mk_letrec [ p_int (Formula.mk_true ()) ] p_zero)
          outer_p_use));
  let collision_p = Ident.Pvar "typeinf_fix_collision" in
  let collision_x = Ident.pvar_to_tvar collision_p in
  let collision_actual = var collision_x T_int.SInt in
  let collision_body =
    Formula.mk_and
      (Formula.eq collision_actual (int 0))
      (papp collision_p T_int.SInt collision_actual)
  in
  let collision_fix =
    Formula.mk_atom
      (Atom.mk_app
         (Predicate.mk_fix Predicate.Mu collision_p
            [ (collision_x, T_int.SInt) ] collision_body)
         [ int 0 ])
  in
  check "type inference separates a fixpoint formal from its predicate"
    (typeinf_ok collision_fix);
  let shadowed_collision_body =
    Formula.mk_and
      (Formula.mk_forall [ (collision_x, T_bool.SBool) ]
         (Formula.eq (var collision_x T_bool.SBool) (T_bool.mk_true ())))
      (papp collision_p T_int.SInt collision_actual)
  in
  check "type inference preserves an inner shadow of a colliding formal"
    (typeinf_ok
       (Formula.mk_atom
          (Atom.mk_app
             (Predicate.mk_fix Predicate.Mu collision_p
                [ (collision_x, T_int.SInt) ] shadowed_collision_body)
             [ int 0 ])));
  let ill_collision_body =
    Formula.mk_and
      (Formula.eq (var collision_x T_bool.SBool) (T_bool.mk_true ()))
      (papp collision_p T_int.SInt collision_actual)
  in
  check "type inference still constrains a colliding fixpoint formal"
    (not
       (typeinf_ok
          (Formula.mk_atom
             (Atom.mk_app
                (Predicate.mk_fix Predicate.Mu collision_p
                   [ (collision_x, T_int.SInt) ] ill_collision_body)
                [ int 0 ]))));
  let mutual_p = Ident.Pvar "typeinf_collision_mutual_p" in
  let mutual_q = Ident.Pvar "typeinf_collision_mutual_q" in
  let q_formal = Ident.pvar_to_tvar mutual_q in
  let mutual_defs =
    [
      def mutual_p (q_formal, T_int.SInt)
        (papp mutual_q T_int.SInt (var q_formal T_int.SInt));
      def mutual_q (qx, T_int.SInt) (Formula.mk_true ());
    ]
  in
  check "type inference separates letrec formals from sibling predicates"
    (typeinf_ok
       (Formula.mk_letrec mutual_defs
          (papp mutual_p T_int.SInt (int 0))))

let test_decimal_source_ranks () =
  let parse source = Sexp.of_string source in
  let read ~inline source =
    let saved_fenv = get_fenv () and saved_inlined = get_inlined_defs () in
    Exn.protect
      ~finally:(fun () ->
        set_fenv saved_fenv;
        set_inlined_defs saved_inlined)
      ~f:(fun () ->
        init_fenv ();
        set_inlined_defs Map.Poly.empty;
        let _, env = read_smt "" in
        SMT.Smtlib2.toplevel
          ~print:(fun _ -> ())
          ~inline [] env
          (SMT.Parser.program SMT.Lexer.token (Lexing.from_string source)))
  in
  List.iter [ false; true ] ~f:(fun inline ->
      let _, env = read ~inline "" in
      List.iter
        [
          ("0.0", "0");
          ("1.0", "1");
          ("1.5", "3/2");
          ("0.125", "1/8");
          ("9007199254740993.125", "72057594037927945/8");
        ]
        ~f:(fun (source, rational) ->
          let t =
            SMT.Smtlib2.of_term ~print:(fun _ -> ()) ~inline env (parse source)
          in
          check
            (sprintf "decimal %s inline=%b has Real source rank" source inline)
            Stdlib.(Term.sort_of t = T_real.SReal);
          check
            (sprintf "decimal %s inline=%b keeps its exact rational value"
               source inline)
            (match t with
            | Term.FunApp (T_real.Real q, [], _) ->
                Q.equal q (Q.of_string rational)
            | Term.FunApp (T_num.Value (q, _), [], _) ->
                Q.equal (Q.of_string q) (Q.of_string rational)
            | _ -> false));
      List.iter [ "0"; "3" ] ~f:(fun source ->
          let t =
            SMT.Smtlib2.of_term ~print:(fun _ -> ()) ~inline env (parse source)
          in
          check
            (sprintf "integer numeral %s inline=%b remains generic" source
               inline)
            (match Term.sort_of t with Sort.SVar _ -> true | _ -> false));
      let _, env = read ~inline "(declare-const v.1 Real)" in
      let t =
        SMT.Smtlib2.of_term ~print:(fun _ -> ()) ~inline env (parse "v.1")
      in
      check
        (sprintf "dot in a bound identifier inline=%b does not make a literal"
           inline)
        (match t with
        | Term.Var (Ident.Tvar "v.1", T_real.SReal, _) -> true
        | _ -> false);
      List.iter
        [
          ("decimal comparison", "(assert (> 1.5 1.2))", true);
          ("decimal comparison negated", "(assert (not (> 1.5 1.2)))", false);
          ( "decimal conditional",
            "(assert (> (ite true 1.5 (to_real 0)) 1.2))",
            true );
          ( "decimal conditional negated",
            "(assert (not (> (ite true 1.5 (to_real 0)) 1.2)))",
            false );
          ("decimal distinct", "(assert (distinct 1.5 1.2))", true);
          ("decimal equality", "(assert (= 1.5 1.2))", false);
          ( "typed decimal control",
            "(declare-const x Real) (assert (= x 1.5)) (assert (> x 1.2))",
            true );
          ("integer comparison control", "(assert (> 15 12))", true);
          ("negative decimals", "(assert (> (- 1.2) (- 1.5)))", true);
          ( "precise decimals",
            "(assert (distinct 9007199254740993.125 9007199254740993.0))",
            true );
          ("integral decimal control", "(assert (= (to_int 1.0) 1))", true);
        ]
        ~f:(fun (label, source, expected_sat) ->
          let phis, _ = read ~inline source in
          let phi =
            Typeinf.typeinf_formula
              ~print:(fun _ -> ())
              ~default:(Some T_int.SInt) ~to_sus:true (Formula.and_of phis)
          in
          check
            (sprintf "%s inline=%b has its independent expected verdict" label
               inline)
            (match
               check_sat_isolated
                 ~timeout:(Some 1000) Map.Poly.empty [ phi ]
             with
            | `Sat _ -> expected_sat
            | `Unsat -> not expected_sat
            | _ -> false));
      check
        (sprintf
           "integral decimal inline=%b is refused as an Int definition body"
           inline)
        (match outcome (fun () -> read ~inline "(define-const q Int 1.0)") with
        | Error msg -> String.is_substring msg ~substring:"unification failure"
        | Ok _ -> false))

(* Quote removal must not turn an identifier into a literal, including
   at the source-renaming boundary of let and quantifier binders. *)
let test_quoted_literal_names () =
  let parse source =
    SMT.Parser.program SMT.Lexer.token (Lexing.from_string source)
  in
  List.iter
    [
      ("|3|", "|3|");
      ("|1.5|", "|1.5|");
      ("|#x01|", "|#x01|");
      ("|#b01|", "|#b01|");
      ("|\"a\"|", "|\"a\"|");
      ("|x.y|", "x.y");
      ("|!|", "|!|");
      ("|forall|", "|forall|");
      ("|let|", "|let|");
      ("|as|", "|as|");
      ("|_|", "|_|");
      ("|set-logic|", "|set-logic|");
      ("|:named|", "|:named|");
      (":named", ":named");
      ("|+|", "+");
      ("|p|", "p");
      ("3", "3");
      ("1.5", "1.5");
      ("#x01", "#x01");
      ("#b01", "#b01");
      ("\"a\"", "\"a\"");
    ]
    ~f:(fun (source, expected) ->
      check
        ("quoted literal lexeme identity: " ^ source)
        (match parse source with
        | [ Sexp.Atom got ] -> String.equal got expected
        | _ -> false));
  let read ~inline source =
    let fenv = get_fenv ()
    and inlined = get_inlined_defs ()
    and dtenv = get_dtenv () in
    Exn.protect
      ~finally:(fun () ->
        set_fenv fenv;
        set_inlined_defs inlined;
        set_dtenv dtenv)
      ~f:(fun () ->
        init_fenv ();
        set_inlined_defs Map.Poly.empty;
        set_dtenv Map.Poly.empty;
        let _, env = read_smt "" in
        let phis, env =
          SMT.Smtlib2.toplevel
            ~print:(fun _ -> ())
            ~inline [] env (parse source)
        in
        let phi =
          Typeinf.typeinf_formula
            ~print:(fun _ -> ())
            ~default:(Some T_int.SInt) ~to_sus:true (Formula.and_of phis)
          |> Formula.elim_let
        in
        (phi, env))
  in
  List.iter [ false; true ] ~f:(fun inline ->
      List.iter
        [
          ( "decimal name",
            "(declare-const |1.5| Real) (assert (= |1.5| 2.0))",
            true );
          ("integer name", "(declare-const |3| Int) (assert (= |3| 4))", true);
          ( "hex name",
            "(declare-const |#x01| (_ BitVec 8)) (assert (= |#x01| #x02))",
            true );
          ( "binary name",
            "(declare-const |#b01| (_ BitVec 2)) (assert (= |#b01| #b10))",
            true );
          ( "string name",
            "(declare-const |\"a\"| String) (assert (= |\"a\"| \"b\"))",
            true );
          ( "constructor name",
            "(declare-datatype D ((|3|))) (declare-const x D) (assert (= x \
             |3|))",
            true );
          ( "quantifier literal distinction",
            "(assert (forall ((|3| Int)) (= |3| 3)))",
            false );
          ( "let literal distinction",
            "(assert (let ((|3| 4)) (= |3| 3)))",
            false );
          ( "contradictory decimal control",
            "(declare-const |1.5| Real) (assert (= |1.5| 2.0)) (assert \
             (distinct |1.5| 2.0))",
            false );
          ( "ordinary quote control",
            "(declare-const |x.y| Real) (assert (= x.y 1.5))",
            true );
          ( "quoted keyword name",
            "(declare-const |:named| Int) (assert (= |:named| 4))",
            true );
          ( "quoted annotation predicate",
            "(declare-fun |!| (Bool Bool) Bool) (assert (not (|!| true false)))",
            true );
          ( "quoted annotation false operand",
            "(declare-fun |!| (Bool Bool) Bool) (assert (|!| false false))",
            true );
          ( "quoted annotation Int operand",
            "(declare-fun |!| (Int Int) Bool) (assert (|!| 0 1))",
            true );
          ( "explicit conversion control",
            "(declare-const x Int) (assert (= x 1)) (assert (> 1.5 (to_real \
             x)))",
            true );
        ]
        ~f:(fun (label, source, expected_sat) ->
          let got = outcome (fun () -> read ~inline source) in
          check
            (sprintf "quoted %s inline=%b reads and types" label inline)
            (Result.is_ok got);
          check
            (sprintf "quoted %s inline=%b has its independent verdict" label
               inline)
            (match got with
            | Error _ -> false
            | Ok (phi, _) -> (
                match
                  check_sat_isolated
                    ~timeout:(Some 1000) Map.Poly.empty [ phi ]
                with
                | `Sat _ -> expected_sat
                | `Unsat -> not expected_sat
                | _ -> false)));
      List.iter
        [
          ("|1.5|", "Real", "2.0", T_real.mk_real (Q.of_int 2));
          ("|3|", "Int", "4", T_int.mk_int (Z.of_int 4));
          ( "|#x01|",
            "(_ BitVec 8)",
            "#x02",
            T_bv.mk_bvnum ~size:(Some 8) (Z.of_int 2) );
          ( "|#b01|",
            "(_ BitVec 2)",
            "#b10",
            T_bv.mk_bvnum ~size:(Some 2) (Z.of_int 2) );
          ("|\"a\"|", "String", "\"b\"", T_string.make "b");
        ]
        ~f:(fun (name, sort, value, expected) ->
          let got =
            outcome (fun () ->
                let phi, env =
                  read ~inline
                    (sprintf "(declare-const %s %s) (assert (= %s %s))" name
                       sort name value)
                in
                match
                  check_sat_isolated
                    ~timeout:(Some 1000) Map.Poly.empty [ phi ]
                with
                | `Sat model ->
                    let sub =
                      Map.Poly.of_alist_exn
                        (List.filter_map model ~f:(fun ((x, _), t) ->
                             Option.map t ~f:(fun t -> (x, t))))
                    in
                    Some (phi, env, sub)
                | _ -> None)
          in
          let binding =
            match got with
            | Ok (Some (_, env, model)) ->
                Map.Poly.mem env.exi_senv (Ident.Tvar name)
                && Map.Poly.mem model (Ident.Tvar name)
            | _ -> false
          in
          check
            (sprintf "quoted %s inline=%b keeps its environment/model key" name
               inline)
            binding;
          check
            (sprintf "quoted %s inline=%b has its expected model value" name
               inline)
            (match got with
            | Ok (Some (_, _, model)) -> (
                match Map.Poly.find model (Ident.Tvar name) with
                | Some t -> Stdlib.(t = expected)
                | None -> false)
            | _ -> false);
          check
            (sprintf "quoted %s inline=%b has a closed valid scalar witness"
               name inline)
            (match got with
            | Ok (Some (phi, _, model)) ->
                let ground = Formula.subst model phi in
                Set.is_empty (Formula.fvs_of ground)
                && Formula.is_true (Evaluator.simplify ground)
            | _ -> false);
          check
            (sprintf "quoted %s inline=%b prints as the same source symbol" name
               inline)
            (match
               parse
                 (SMT.Smtlib2.str_of_term
                    (Term.mk_var (Ident.Tvar name) (Term.sort_of expected)))
             with
            | [ Sexp.Atom printed ] -> String.equal printed name
            | _ -> false)))

(* Source numeric sugar inserts casts without weakening core sorts. *)
let test_mixed_numeric_source () =
  let parse source =
    SMT.Parser.program SMT.Lexer.token (Lexing.from_string source)
  in
  let read ~inline source =
    let fenv = get_fenv ()
    and inlined = get_inlined_defs ()
    and dtenv = get_dtenv () in
    Exn.protect
      ~finally:(fun () ->
        set_fenv fenv;
        set_inlined_defs inlined;
        set_dtenv dtenv)
      ~f:(fun () ->
        init_fenv ();
        set_inlined_defs Map.Poly.empty;
        set_dtenv Map.Poly.empty;
        let _, env = read_smt "" in
        let phis, env =
          SMT.Smtlib2.toplevel
            ~print:(fun _ -> ())
            ~inline [] env (parse source)
        in
        let phi =
          Typeinf.typeinf_formula
            ~print:(fun _ -> ())
            ~default:(Some T_int.SInt) ~to_sus:true
            ~rigid:(SMT.Smtlib2.rigid_of env.uni_sort)
            (Formula.and_of phis)
          |> Formula.elim_let
        in
        (phi, env))
  in
  let solver_fenv (env : SMT.Problem.envs) =
    Map.Poly.map env.fenv ~f:(fun (args, result, body, recursive, property) ->
        (args, result, Term.elim_let body, recursive, property))
  in
  List.iter [ false; true ] ~f:(fun inline ->
      List.iter
        [
          ( "int_real_mixed_add_sat",
            "(set-logic AUFLIRA)\n\
             (declare-const x Int)\n\
             (assert (= x 1))\n\
             (assert (= (+ x 0.5) 1.5))\n\
             (check-sat)\n",
            true );
          ( "int_real_mixed_add_unsat",
            "(set-logic AUFLIRA)\n\
             (declare-const x Int)\n\
             (assert (= x 1))\n\
             (assert (not (= (+ x 0.5) 1.5)))\n\
             (check-sat)\n",
            false );
          ( "int_real_mixed_chain_sat",
            "(set-logic AUFLIRA)\n\
             (declare-const x Int)\n\
             (assert (= x 1))\n\
             (assert (< x 1.5 (+ x 1)))\n\
             (check-sat)\n",
            true );
          ( "int_real_mixed_compound_sat",
            "(set-logic AUFLIRA)\n\
             (declare-const x Int)\n\
             (assert (= x 0))\n\
             (assert (> 1.5 (+ x 1)))\n\
             (check-sat)\n",
            true );
          ( "int_real_mixed_decimal_sat",
            "(set-logic AUFLIRA)\n\
             (declare-const x Int)\n\
             (assert (= x 1))\n\
             (assert (> 1.5 x))\n\
             (check-sat)\n",
            true );
          ( "int_real_mixed_decimal_unsat",
            "(set-logic AUFLIRA)\n\
             (declare-const x Int)\n\
             (assert (= x 1))\n\
             (assert (not (> 1.5 x)))\n\
             (check-sat)\n",
            false );
          ( "int_real_mixed_function_result_sat",
            "(set-logic AUFLIRA)\n\
             (declare-fun f (Int) Int)\n\
             (assert (= (f 0) 1))\n\
             (assert (> 1.5 (f 0)))\n\
             (check-sat)\n",
            true );
          ( "int_real_mixed_mul_sat",
            "(set-logic AUFNIRA)\n\
             (declare-const x Int)\n\
             (assert (= x 1))\n\
             (assert (= (* x 1.5) 1.5))\n\
             (check-sat)\n",
            true );
          ( "int_real_mixed_reverse_sat",
            "(set-logic AUFLIRA)\n\
             (declare-const x Int)\n\
             (assert (= x 1))\n\
             (assert (< x 1.5))\n\
             (check-sat)\n",
            true );
          ( "int_real_mixed_sub_sat",
            "(set-logic AUFLIRA)\n\
             (declare-const x Int)\n\
             (assert (= x 1))\n\
             (assert (= (- x 0.5) 0.5))\n\
             (check-sat)\n",
            true );
          ( "int_real_mixed_typed_div_sat",
            "(set-logic AUFNIRA)\n\
             (declare-const x Int)\n\
             (declare-const y Int)\n\
             (assert (= x 3))\n\
             (assert (= y 2))\n\
             (assert (= (/ x y) 1.5))\n\
             (check-sat)\n",
            true );
          ( "explicit compound",
            "(declare-const x Int) (assert (= x 1)) (assert (= (+ (to_real (+ \
             x 1)) 0.5) 2.5))",
            true );
          ("generic division", "(assert (= (/ 3 2) 1.5))", true);
          ( "integer division stays integer",
            "(declare-const x Int) (assert (= x 3)) (assert (= (div x 2) 1))",
            true );
          ("ordinary quoted plus", "(assert (= (|+| 0.5 1.0) 1.5))", true);
          ( "integer compound remains integer",
            "(declare-const x Int) (assert (= x 1)) (assert (= (+ x 1) 2))",
            true );
          ( "formula let rank",
            "(declare-const x Int) (assert (= x 1)) (assert (let ((a (+ x 1))) \
             (< a 2.5)))",
            true );
          ( "term let rank",
            "(declare-const x Int) (assert (= x 1)) (assert (= (+ (let ((a (+ \
             x 1))) a) 0.5) 2.5))",
            true );
          ( "nested let rank",
            "(declare-const x Int) (assert (= x 1)) (assert (let ((a (+ x 1))) \
             (let ((b (+ a 1))) (= (+ b 0.5) 3.5))))",
            true );
          ( "integer ite operand",
            "(declare-const x Int) (assert (= x 1)) (assert (= (+ (ite true (+ \
             x 1) x) 0.5) 2.5))",
            true );
          ( "long arithmetic fold",
            "(declare-const x Int) (assert (= x 1)) (assert (= (+ x 1 0.5 x) \
             3.5))",
            true );
          ( "division compound",
            "(declare-const x Int) (assert (= x 1)) (assert (= (/ (+ x 2) (+ x \
             1)) 1.5))",
            true );
          ( "division chained",
            "(declare-const x Int) (assert (= x 6)) (assert (= (/ x 2 2) 1.5))",
            true );
          ( "mixed division false",
            "(declare-const x Int) (assert (= x 3)) (assert (not (= (/ x 2) \
             1.5)))",
            false );
          ( "mixed subtraction false",
            "(declare-const x Int) (assert (= x 1)) (assert (= (- 0.5 x) 0.5))",
            false );
          ( "mixed equality",
            "(declare-const x Int) (assert (= x 1)) (assert (= x 1.0))",
            true );
          ( "mixed equality false",
            "(declare-const x Int) (assert (= x 1)) (assert (= x 1.5))",
            false );
          ( "definition result",
            "(define-fun f ((x Int)) Real (+ x 0.5)) (assert (= (f 1) 1.5))",
            true );
          ( "mixed distinct",
            "(declare-const x Int) (assert (= x 1)) (assert (distinct x 1.0))",
            false );
          ( "contextual sat",
            "(set-logic AUFNIRA)\n\
             (assert (let ((a 3)) (and (= (div a 2) 1) (= (+ a 0.5) 3.5))))\n\
             (check-sat)\n",
            true );
          ( "contextual unsat",
            "(set-logic AUFNIRA)\n\
             (assert (let ((a 3)) (and (= (div a 2) 1) (not (= (+ a 0.5) \
             3.5)))))\n\
             (check-sat)\n",
            false );
          ( "contextual reverse_sat",
            "(set-logic AUFNIRA)\n\
             (assert (let ((a 3)) (and (= (+ a 0.5) 3.5) (= (div a 2) 1))))\n\
             (check-sat)\n",
            true );
          ( "contextual alias_sat",
            "(set-logic AUFNIRA)\n\
             (assert (let ((a 3)) (let ((b a)) (and (= (div b 2) 1) (= (+ a \
             0.5) 3.5)))))\n\
             (check-sat)\n",
            true );
          ( "contextual term_sat",
            "(set-logic AUFNIRA)\n\
             (assert (= (let ((a 3)) (ite (= (div a 2) 1) (+ a 0.5) 0.0)) 3.5))\n\
             (check-sat)\n",
            true );
          ( "contextual int_function_sat",
            "(set-logic AUFNIRA)\n\
             (declare-fun f (Int) Int) (assert (= (f 3) 7)) (assert (let ((a \
             3)) (and (= (f a) 7) (= (+ a 0.5) 3.5))))\n\
             (check-sat)\n",
            true );
          ( "contextual array_index_sat",
            "(set-logic AUFNIRA)\n\
             (declare-const arr (Array Int Int)) (assert (= (select arr 3) 7)) \
             (assert (let ((a 3)) (and (= (select arr a) 7) (= (+ a 0.5) \
             3.5))))\n\
             (check-sat)\n",
            true );
          ( "contextual compound",
            "(assert (let ((a 3)) (and (= (div a 2) 1) (= (+ (+ a 1) 0.5) \
             4.5))))",
            true );
          ( "contextual outer Int argument",
            "(assert (= (div (let ((a 3)) (ite (= (+ a 0.5) 3.5) a 1)) 2) 1))",
            true );
          ( "contextual Int definition result",
            "(define-fun f () Int (let ((a 3)) (ite (= (+ a 0.5) 3.5) a 1))) \
             (assert (= (div f 2) 1))",
            true );
          ( "contextual Real definition result",
            "(define-fun f () Real (let ((a 3)) (ite (= (div a 2) 1) (+ a 0.5) \
             0.0))) (assert (= f 3.5))",
            true );
          ( "contextual Int definition false",
            "(define-fun f () Int (let ((a 3)) (ite (= (+ a 0.5) 3.5) a 1))) \
             (assert (= f 4))",
            false );
          ( "contextual Real definition false",
            "(define-fun f () Real (let ((a 3)) (ite (= (div a 2) 1) (+ a 0.5) \
             0.0))) (assert (distinct f 3.5))",
            false );
          ( "contextual Boolean definition false",
            "(define-fun f () Bool (let ((a 3)) (and (= (div a 2) 1) (= (+ a \
             0.5) 3.5)))) (assert (not f))",
            false );
          ( "contextual Boolean definition",
            "(define-fun f () Bool (let ((a 3)) (and (= (div a 2) 1) (= (+ a \
             0.5) 3.5)))) (assert f)",
            true );
          ( "contextual nested shadow",
            "(assert (let ((a 3)) (and (= (div a 2) 1) (let ((a 1.0)) (= (+ a \
             0.5) 1.5)) (= (+ a 0.5) 3.5))))",
            true );
          ( "contextual parallel shadow",
            "(declare-const a Int) (assert (= a 3)) (assert (let ((a 3.0) (b \
             a)) (and (= (+ a 0.5) 3.5) (= (div b 2) 1))))",
            true );
          ( "contextual fraction",
            "(assert (let ((a 3)) (and (= (/ a 2) 1.5) (= (+ a 0.5) 3.5))))",
            true );
          ( "contextual pure Real logic",
            "(set-logic LRA) (assert (let ((a 3)) (= (+ a 0.5) 3.5)))",
            true );
          ( "contextual strict Real formal contract",
            "(declare-fun f (Real) Real) (assert (= (f 3.0) 7.0)) (assert (let \
             ((a 3)) (= (f a) 7.0)))",
            true );
          ( "contextual distinct false",
            "(assert (let ((a 3)) (and (= (div a 2) 1) (distinct a 3.0))))",
            false );
          ( "contextual unrelated numeral stays Int",
            "(assert (let ((a 3) (b 1)) (and (= (+ a 0.5) 3.5) (= (div b 1) \
             1))))",
            true );
          ( "contextual lambda body",
            "(assert (= (select (lambda ((i Int)) (let ((a 3)) (ite (= (div a \
             2) 1) (+ a 0.5) 0.0))) 0) 3.5))",
            true );
        ]
        ~f:(fun (label, source, expected_sat) ->
          let got = outcome (fun () -> read ~inline source) in
          check
            (sprintf "mixed source %s inline=%b reads and types" label inline)
            (Result.is_ok got);
          check
            (sprintf "mixed source %s inline=%b has the expected verdict" label
               inline)
            (match got with
            | Error _ -> false
            | Ok (phi, env) -> (
                let fenv = solver_fenv env in
                let answer =
                  check_sat_isolated ~timeout:(Some 1000) fenv [ phi ]
                in
                let guarded_real =
                  (not inline) && expected_sat
                  && List.mem
                       [
                         "definition result";
                         "contextual Real definition result";
                       ]
                       label ~equal:String.equal
                in
                if guarded_real then (
                  printf "mixed Real definition %s: public result=%s\n" label
                    (match answer with
                    | `Unknown reason -> "unknown: " ^ reason
                    | `Sat _ -> "sat"
                    | `Unsat -> "unsat"
                    | _ -> "other");
                  check
                    (label ^ " has a complete total context")
                    (Z3Smt.Z3interface.has_total_defining_context ~id:None fenv);
                  let expanded =
                    Z3Smt.Z3interface.finite_defining_expansion fenv [ phi ]
                  in
                  check
                    (label ^ " expands to a known-function-free query")
                    (Option.exists expanded ~f:(fun phis ->
                         not
                           (Z3Smt.Z3interface.query_uses_known_functions fenv
                              phis)));
                  check
                    (label ^ " expanded arithmetic is satisfiable")
                    (match expanded with
                    | Some phis -> (
                        match
                          check_sat_isolated ~timeout:(Some 1000)
                            (FunEnv.mk_empty ()) phis
                        with
                        | `Sat _ -> true
                        | _ -> false)
                    | None -> false);
                  (* the known Real definitions are total and acyclic, so a
                     native sat is accepted once the model, substituted, and
                     the definitions, unfolded, make the query valid *)
                  match answer with `Sat _ -> true | _ -> false)
                else
                  match answer with
                  | `Sat _ -> expected_sat
                  | `Unsat -> not expected_sat
                  | _ -> false)));
      List.iter
        [
          ( "contextual Real-to-Int formal",
            "(declare-fun f (Int) Int) (assert (let ((a 3.0)) (and (= (f a) 7) \
             (= (+ a 0.5) 3.5))))" );
          ( "contextual rigid rank",
            "(declare-forall-sort A) (declare-const x A) (assert (let ((a x)) \
             (= (+ a 0.5) 3.5)))" );
          ( "contextual Boolean rank",
            "(assert (let ((a true)) (= (+ a 0.5) 3.5)))" );
          ( "contextual BitVec rank",
            "(assert (let ((a #x03)) (= (+ a 0.5) 3.5)))" );
          ("decimal Int definition", "(define-fun f () Int 1.5)");
          ( "Real to Int user function",
            "(declare-fun f (Int) Int) (assert (= (f 1.5) 0))" );
          ("Real integer div", "(assert (= (div 1.5 2) 0))");
          ("Real integer mod", "(assert (= (mod 1.5 2) 0))");
          ("Boolean arithmetic", "(assert (= (+ true 1.0) 0.0))");
          ("String arithmetic", "(assert (= (+ \"x\" 1.0) 0.0))");
          ( "Real in Int constructor",
            "(declare-datatype D ((box (payload Int)))) (assert (= (payload \
             (box 1.5)) 0))" );
          ( "rigid source sort",
            "(declare-forall-sort A) (declare-const x A) (assert (> x 1.5))" );
        ]
        ~f:(fun (label, source) ->
          check
            (sprintf "mixed source rejects %s inline=%b" label inline)
            (Result.is_error (outcome (fun () -> read ~inline source))));
      List.iter
        [
          ( "contextual shared witness",
            "(declare-const x Int) (declare-const r Real) (assert (= x 3)) \
             (assert (let ((a 3)) (and (= x (div a 1)) (= r (/ a 2)))))" );
          ( "contextual definition witness",
            "(declare-const x Int) (declare-const r Real) (assert (= x 3)) \
             (define-fun f () Real (let ((a 3)) (ite (= (div a 2) 1) (/ a 2) \
             0.0))) (assert (= r f))" );
          ( "division",
            "(declare-const x Int) (declare-const y Int) (declare-const r \
             Real) (assert (= x 3)) (assert (= y 2)) (assert (= r (/ x y)))" );
          ( "addition",
            "(declare-const x Int) (declare-const r Real) (assert (= x 1)) \
             (assert (= r (+ x 0.5)))" );
          ( "negation",
            "(declare-const x Int) (declare-const r Real) (assert (= x 1)) \
             (assert (= r (+ (- x) 2.5)))" );
        ]
        ~f:(fun (label, source) ->
          let got =
            outcome (fun () ->
                let phi, env = read ~inline source in
                (* A registered nullary definition need not leave an explicit
                   scalar entry in Z3's model list. Obtain the closed witness
                   from the equivalent ordinary-definition expansion; the
                   verdict checks above exercise registration independently. *)
                let definitions =
                  Map.Poly.map env.fenv ~f:(fun (args, _, body, _, _) ->
                      (args, Term.elim_let body))
                in
                let witness_phi = Formula.subst_funcs definitions phi in
                match
                  check_sat_isolated
                    ~timeout:(Some 1000) Map.Poly.empty [ witness_phi ]
                with
                | `Sat model ->
                    Some
                      ( phi,
                        env,
                        Map.Poly.of_alist_exn
                          (List.filter_map model ~f:(fun ((x, _), value) ->
                               Option.map value ~f:(fun t -> (x, t)))) )
                | _ -> None)
          in
          check
            (sprintf "mixed source %s inline=%b preserves declared model ranks"
               label inline)
            (match got with
            | Ok (Some (_, env, sub)) -> (
                Option.equal Poly.equal
                  (Map.Poly.find env.exi_senv (Ident.Tvar "x"))
                  (Some T_int.SInt)
                && Option.equal Poly.equal
                     (Map.Poly.find env.exi_senv (Ident.Tvar "r"))
                     (Some T_real.SReal)
                &&
                match Map.Poly.find sub (Ident.Tvar "x") with
                | Some t -> Stdlib.(Term.sort_of t = T_int.SInt)
                | _ -> false)
            | _ -> false);
          check
            (sprintf "mixed source %s inline=%b has the exact Real witness"
               label inline)
            (match got with
            | Ok (Some (_, _, sub)) ->
                Option.equal Poly.equal
                  (Map.Poly.find sub (Ident.Tvar "r"))
                  (Some (T_real.mk_real (Q.of_string "3/2")))
            | _ -> false);
          check
            (sprintf "mixed source %s inline=%b has a closed satisfying witness"
               label inline)
            (match got with
            | Ok (Some (phi, env, sub)) ->
                let definitions =
                  Map.Poly.map env.fenv ~f:(fun (args, _, body, _, _) ->
                      (args, Term.elim_let body))
                in
                let sub = Map.remove_keys sub (Map.Poly.keys env.fenv) in
                let ground =
                  Formula.subst sub (Formula.subst_funcs definitions phi)
                in
                Set.is_empty (Formula.fvs_of ground)
                && Formula.is_true (Evaluator.simplify ground)
            | _ -> false)));
  (* A diagnostic callback can enter a second public reader while the outer
     let still has unresolved numeric conversions. Neither result may depend
     on the other's provisional symbols, including after a nested refusal. *)
  List.iter [ false; true ] ~f:(fun inline ->
      List.iter [ "term"; "formula"; "toplevel"; "refusal" ] ~f:(fun entry ->
          let _, env = read_smt "" in
          let nested_ok = ref false and entered = ref false in
          let print _ =
            if not !entered then (
              entered := true;
              nested_ok :=
                match entry with
                | "term" ->
                    let term =
                      SMT.Smtlib2.of_term
                        ~print:(fun _ -> ())
                        ~inline env
                        (Sexp.of_string "(let ((b 3)) (/ b 2))")
                    in
                    Set.is_empty
                      (Term.funsyms_of term
                      |> Set.filter ~f:(function FVar _ -> true | _ -> false))
                    && Stdlib.(Term.sort_of term = T_real.SReal)
                | "formula" ->
                    let phi =
                      SMT.Smtlib2.of_formula
                        ~print:(fun _ -> ())
                        ~inline env
                        (Sexp.of_string "(let ((b 3)) (= (/ b 2) 1.5))")
                    in
                    Set.is_empty
                      (Formula.funsyms_of phi
                      |> Set.filter ~f:(function FVar _ -> true | _ -> false))
                | "toplevel" ->
                    let phis, _ =
                      read_smt "(assert (let ((b 3)) (= (/ b 2) 1.5)))"
                    in
                    Set.is_empty
                      (Formula.funsyms_of (Formula.and_of phis)
                      |> Set.filter ~f:(function FVar _ -> true | _ -> false))
                | _ ->
                    Result.is_error
                      (outcome (fun () ->
                           read_smt
                             "(assert (let ((b 3)) (and (= (+ b 0.5) 3.5) (= \
                              (div true 2) 1))))")))
          in
          let got =
            outcome (fun () ->
                let phis, _ =
                  SMT.Smtlib2.toplevel ~print ~inline [] env
                    (parse
                       "(assert (let ((a 3)) (and (= (div a 2) 1) (= (+ a 0.5) \
                        3.5))))")
                in
                Typeinf.typeinf_formula
                  ~print:(fun _ -> ())
                  ~default:(Some T_int.SInt) ~to_sus:true (Formula.and_of phis)
                |> Formula.elim_let)
          in
          check
            (sprintf "nested numeric %s inline=%b is independent" entry inline)
            (!entered && !nested_ok);
          check
            (sprintf "nested numeric %s inline=%b preserves the outer verdict"
               entry inline)
            (match got with
            | Error _ -> false
            | Ok phi -> (
                match
                  check_sat_isolated
                    ~timeout:(Some 1000) Map.Poly.empty [ phi ]
                with
                | `Sat _ -> true
                | _ -> false))));
  check "core Int/Real equality still rejects incompatible ranks"
    (Result.is_error
       (outcome (fun () ->
            Typeinf.typeinf_formula
              ~print:(fun _ -> ())
              ~default:None
              (Formula.eq
                 (Term.mk_var (Ident.Tvar "core_int") T_int.SInt)
                 (Term.mk_var (Ident.Tvar "core_real") T_real.SReal)))))

let test_input_file_lifetime () =
  if Stdlib.Sys.file_exists "/proc/self/fd" then begin
    let descriptors () = Array.length (Stdlib.Sys.readdir "/proc/self/fd") in
    let file = Stdlib.Filename.temp_file "coar-reader-lifetime-" ".smt2" in
    let saved_gc = Stdlib.Gc.get () in
    Exn.protect
      ~finally:(fun () ->
        Stdlib.Gc.set saved_gc;
        Stdlib.Sys.remove file)
      ~f:(fun () ->
        (* An immediate-close contract must not depend on a collection during
           twelve small reads. Leave collector state outside this test intact. *)
        Stdlib.Gc.set
          {
            saved_gc with
            minor_heap_size = max saved_gc.minor_heap_size (2 * 1024 * 1024);
          };
        let cases =
          [
            ("true", "(assert true)", Some true);
            ("false", "(assert false)", Some false);
            ("unterminated-token", "(assert \"unterminated)", None);
            ("parser-error", "(assert true", None);
            ( "declaration-error",
              "(declare-sort S 1) (declare-const x S) (assert true)",
              None );
            ("type-error", "(assert (= 1 true))", None);
            ("callback-error", "(assert true)", None);
            ("io-error", "", None);
          ]
        in
        List.iter [ false; true ] ~f:(fun inline ->
            List.iter cases ~f:(fun (name, source, expected) ->
                Out_channel.write_all file ~data:source;
                Stdlib.Gc.full_major ();
                let before = descriptors () in
                let successes = ref 0 in
                let rejected = ref 0 in
                let first_error = ref None in
                for call = 1 to 12 do
                  let print =
                    if String.equal name "callback-error" then fun _ ->
                      failwith "reader-file-callback"
                    else fun _ -> ()
                  in
                  let result =
                    let input =
                      if String.equal name "io-error" then
                        Stdlib.Filename.dirname file
                      else file
                    in
                    try Ok (SMT.Smtlib2.from_smt2_file ~print ~inline input)
                    with exn -> Error exn
                  in
                  let correct =
                    match (result, expected) with
                    | Ok phi, Some truth ->
                        incr successes;
                        if truth then Formula.is_true phi
                        else Formula.is_false phi
                    | Error exn, None ->
                        incr rejected;
                        let message = Exn.to_string exn in
                        if Option.is_none !first_error then
                          first_error := Some message;
                        (not (String.equal name "callback-error"))
                        || String.is_substring message
                             ~substring:"reader-file-callback"
                    | Ok _, None ->
                        incr successes;
                        false
                    | Error exn, Some _ ->
                        incr rejected;
                        if Option.is_none !first_error then
                          first_error := Some (Exn.to_string exn);
                        false
                  in
                  check
                    (sprintf "input file %s inline=%b call=%d preserves outcome"
                       name inline call)
                    correct
                done;
                let growth = descriptors () - before in
                printf
                  "file-lifetime: %s inline=%b growth=%d successful=%d \
                   rejected=%d first-error=%s\n\
                   %!"
                  name inline growth !successes !rejected
                  (Option.value !first_error ~default:"none");
                check
                  (sprintf "input file %s inline=%b closes immediately" name
                     inline)
                  (growth = 0))))
  end
  else printf "file-lifetime: skipped (requires /proc/self/fd)\n%!"


let test_premise_witness_scope () =
  let prepare expected _ _ declared rhs =
    if not (Sexp.equal declared expected) then None
    else if Sexp.equal expected (Sexp.Atom "Real") then
      Some (Sexp.List [ Sexp.Atom "+"; Sexp.Atom "0.0"; rhs ])
    else Some rhs
  in
  let rewrite ?(sort = Sexp.Atom "Int") body =
    SMT.Smtlib2.premise_witness_disjuncts_of
      ~prepare_argument:(prepare sort)
      ~is_def:(String.equal "P") (Sexp.of_string body)
  in
  let status prelude phi =
    try
      let ctx = Z3.mk_context [] in
      let solver = Z3.Solver.mk_solver ctx None in
      Z3.Solver.from_string solver
        (prelude ^ " (assert " ^ Sexp.to_string phi ^ ")");
      Some (Z3.Solver.check solver [])
    with exn when not (Common.Timer.is_async exn) -> None
  in
  let prelude =
    "(declare-const a Int) (assert (= a 0)) \
     (define-fun P ((v Int)) Bool true)"
  in
  List.iter
    [
      ("shadowed let", "(P a)", "(let ((x 1)) (= x a))", prelude);
      ("compound witness", "(P (+ a 1))", "(let ((x 1)) (= x a))", prelude);
      ("parallel let RHS", "(P a)", "(let ((x 1) (y x)) (= y x))", prelude);
      ( "sort namespace", "(P a)", "(= (as c x) c)",
        prelude ^ " (declare-sort x 0) (declare-const c x)" );
    ]
    ~f:(fun (label, premise, body, prelude) ->
      let source =
        Sexp.of_string
          (sprintf "(=> %s (exists ((x Int)) (and (P x) %s)))" premise body)
      in
      let rewritten, n =
        SMT.Smtlib2.premise_witness_disjuncts_of
          ~prepare_argument:(prepare (Sexp.Atom "Int"))
          ~is_def:(String.equal "P") source
      in
      check (label ^ " gets a premise witness") (n > 0);
      let before = status prelude source in
      check (label ^ " source is a decided native Z3 formula")
        (match before with
        | Some Z3.Solver.SATISFIABLE | Some Z3.Solver.UNSATISFIABLE -> true
        | _ -> false);
      check (label ^ " witness rewrite preserves native Z3 result")
        Stdlib.(before = status prelude rewritten));
  let real_prelude =
    "(declare-const a Real) (assert (= a 0.5)) (define-fun P ((v Real)) Bool true)"
  in
  let real_source =
    "(=> (P a) (exists ((x Int)) (and (P x) (= x a))))"
  in
  let real_rewritten, real_n = rewrite ~sort:(Sexp.Atom "Real") real_source in
  check "a widened Real argument is not an Int witness" (real_n = 0);
  check "the mixed-sort source is unsatisfiable"
    Stdlib.(status real_prelude (Sexp.of_string real_source)
            = Some Z3.Solver.UNSATISFIABLE);
  check "mixed-sort witness instantiation preserves unsatisfiability"
    Stdlib.(status real_prelude real_rewritten = Some Z3.Solver.UNSATISFIABLE);
  List.iter [ "0"; "(+ 0 1)"; "i" ] ~f:(fun rhs ->
      let source =
        sprintf "(=> (P %s) (exists ((x Real)) (and (P x) (= x 0.5))))" rhs
      in
      let rewritten, n = rewrite ~sort:(Sexp.Atom "Real") source in
      let prelude = real_prelude ^ " (declare-const i Int)" in
      check "equal Real rank still generates a witness" (n > 0);
      check "Real witness from an Int expression preserves native semantics"
        Stdlib.(status prelude (Sexp.of_string source) = status prelude rewritten));
  let shadowed =
    Sexp.of_string
      "(forall ((P (Array Real Bool)) (a Real)) (=> (P a) (exists ((x Int)) (and (P x) (= x a)))))"
  in
  let retained, n =
    SMT.Smtlib2.premise_witness_disjuncts_of
      ~prepare_argument:(prepare (Sexp.Atom "Int"))
      ~is_def:(String.equal "P") shadowed
  in
  check "outer array binding shadows the global function rank"
    (n = 0 && Sexp.equal retained shadowed);
  let uncertified = "(=> (P a) (exists ((x Int)) (P x)))" in
  let original = Sexp.of_string uncertified in
  let retained, n =
    SMT.Smtlib2.premise_witness_disjuncts_of ~is_def:(String.equal "P") original
  in
  check "missing rank certificate preserves the original assertion"
    (n = 0 && Sexp.equal retained original);
  List.iter [ false; true ] ~f:(fun enabled ->
      let old = !SMT.Smtlib2.premise_witness_disjuncts in
      Exn.protect
        ~finally:(fun () -> SMT.Smtlib2.premise_witness_disjuncts := old)
        ~f:(fun () ->
          SMT.Smtlib2.premise_witness_disjuncts := enabled;
          List.iter
            [
              ( "shadowed let false",
                prelude
                ^ " (assert (=> (P a) (exists ((x Int)) (and (P x) (let ((x 1)) (= x a))))))",
                false );
              ( "shadowed let true",
                "(declare-const a Int) (assert (= a 1)) (define-fun P ((v Int)) Bool true) (assert (=> (P a) (exists ((x Int)) (and (P x) (let ((x 1)) (= x a))))))",
                true );
              ( "mixed-sort witness",
                real_prelude ^ " (assert " ^ real_source ^ ")", false );
              ( "array application head",
                "(declare-const p (Array Int Bool)) (declare-const a (Array Int Bool)) (assert (select p 0)) (assert (not (select a 0))) (define-fun P ((v (Array Int Bool))) Bool true) (assert (=> (P a) (exists ((p (Array Int Bool))) (and (P p) (p 0) (not (select p 0))))))",
                false );
            ]
            ~f:(fun (label, source, sat) ->
              let result =
                try
                  let phis, env = read_smt source in
                  let phi =
                    Typeinf.typeinf_formula ~print:(fun _ -> ())
                      ~default:None ~to_sus:true (Formula.and_of phis)
                  in
                  match check_sat_isolated env.fenv [ phi ] with
                  | `Sat _ -> sat
                  | `Unsat -> not sat
                  | _ -> false
                with exn when not (Common.Timer.is_async exn) -> false
              in
              check (sprintf "%s through reader, witness switch=%b" label enabled)
                result)));
  List.iter
    [ "(p 0)"; "((as p (Array Int Bool)) 0)" ]
    ~f:(fun app ->
      let source =
        sprintf
          "(=> (P a) (exists ((p (Array Int Bool))) (and (P p) %s (not (select p 0)))))"
          app
      in
      let rewritten, n = rewrite ~sort:(Sexp.of_string "(Array Int Bool)") source in
      check "array application head keeps the original existential"
        (n = 0 && Sexp.equal rewritten (Sexp.of_string source)));
  List.iter
    [ "(match d (((box a) (= x a))))";
      "(! (= x a) :named x)";
      "(lambda ((a Int)) (= x a))";
      "(random ((a (Uniform 0 1))) (= x a))" ]
    ~f:(fun body ->
      let source =
        sprintf "(=> (P a) (exists ((x Int)) (and (P x) %s)))" body
      in
      let rewritten, n = rewrite source in
      check "unsupported witness scope preserves the original assertion"
        (n = 0 && Sexp.equal rewritten (Sexp.of_string source)))

let test_sygus_fresh_names () =
  let domains = 8 and per_domain = 2_500 in
  let names =
    List.init domains ~f:(fun _ ->
        Domain.spawn (fun () ->
            List.init per_domain ~f:(fun _ ->
                SyGuS.Parser.get_var ~taken:(fun _ -> false)
                |> Ident.name_of_tvar)))
    |> List.concat_map ~f:Domain.join
  in
  check "SyGuS inv-constraint names are unique across domains"
    (List.length names
    = Set.length (Set.Poly.of_list names))

let () =
  let rng = Random.State.make [| 20261002 |] in
  (* each case starts from the environments the previous one found *)
  List.iter
    [
      test_sygus_fresh_names;
      test_premise_witness_scope;
      test_input_file_lifetime;
      (fun () -> test_look_up_func rng);
      (fun () -> test_bounds rng);
      (fun () -> test_rigid rng);
      test_uninterpreted_sort_representation;
      test_sort_alias_scope;
      test_sort_alias_parameters;
      test_recursive_selector_parameters;
      test_compound_field_parameters;
      test_mutual_datatype_instances;
      test_sort_parameter_declarations;
      test_sort_introduction_names;
      test_datatype_scope;
      test_qualified_constructors;
      test_datatype_testers;
      test_definition_results;
      test_nullary_recursive_bools;
      test_recursive_group_names;
      test_function_symbol_collisions;
      test_extension_symbol_collisions;
      test_definition_site_capture;
      test_random_binder_scope;
      test_typeinf_constructor_arguments;
      test_typeinf_lexical_scope;
      test_decimal_source_ranks;
      test_quoted_literal_names;
      test_mixed_numeric_source;
    ]
    ~f:isolated;
  printf "reader_lookups: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
