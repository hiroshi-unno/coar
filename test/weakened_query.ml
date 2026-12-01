(* Does the weakened form of a refused counterexample query keep its contract?
 *
 * [WeakenedQuery.decide] answers a query [may_not_return] refuses from its
 * other top-level conjuncts, keeping a model only when every refused conjunct
 * is shown to hold under it (the validator's [weaken_unreturnable_queries]).
 * Checked here, with [x], [y] integers and [s] a sequence of integers:
 *   - [x = 3 /\ (forall s. len (s ++ [x]) = len s + 1)] is [sat], and the
 *     model satisfies the whole query;
 *   - [x = 3 /\ x = 4 /\ law] is [unsat] from the rest alone;
 *   - [x = -1 /\ (forall s. len s + x >= 0)] gets no answer: the rest's model
 *     falsifies the refused conjunct;
 *   - [x >= 0 /\ (forall s. len s + x >= 0)]: whatever answer comes back, a
 *     [sat] model satisfies the whole query;
 *   - a variable only the refused conjunct mentions is treated universally:
 *     [forall s. len (s ++ [y]) = len s + 1] is shown to hold, and
 *     [forall s. len s + y >= 0] is not;
 *   - nothing refused, or nothing else left, gives no answer;
 *   - [discharge_in_copy]: a valid refused guard is [`Sat], an unsatisfiable
 *     one [`Unsat], a satisfiable one that is not valid [`Unknown];
 *   - [TruthTable.leave_unreturnable_cells_undecided]: a guarded cell whose
 *     question binds a sequence is [None] with the switch on, and is not
 *     recorded as such -- asked again with the switch off it is [Some true].
 *   - [seq_binders_only]: a conjunct whose binder only reaches a sequence
 *     (an array of sequences) stays in the rest, which is then asked in a
 *     killed copy: [x = 3 /\ (forall a. len a[0] < x - 10) /\ law] is [unsat]
 *     from that rest, where the default partition drops the array universal
 *     and gets no answer; a [sat] with the switch is a model of the whole;
 *     the same two with the copy asking in a fresh context and in a scope
 *     ([rest_copy_ask]);
 *   - [WeakenedQuery.leaves_cells_undecided] (the validator's
 *     [weaken_unreturnable_keep_cells]): the switch is set only by the
 *     weakening, and not when the cells are kept.
 *   - the self-feeding universal ([Z3interface.self_feeding_universal], set
 *     aside under [self_feeding_refusal]): the upward-closure law of a
 *     majority-quorum constant has the shape and the other quorum laws do
 *     not; with the switch on, the question q_529 that carries it is [sat]
 *     with a model of the whole (both partitions), and a question whose
 *     unsatisfiability needs the law gets no [sat] from the weaker rest.
 *
 *   dune build test/weakened_query.exe && ./_build/default/test/weakened_query.exe *)

open Core
open Ast
open Ast.LogicOld
open PCSatCommon

let ok = ref 0
let bad = ref 0

let check name b =
  if b then incr ok
  else (
    incr bad;
    printf "FAILED: %s\n" name)

let fenv = Map.Poly.empty
let int n = T_int.mk_int (Z.of_int n)
let seq = T_seq.SSeq T_int.SInt
let x = Ident.mk_fresh_tvar ()
let y = Ident.mk_fresh_tvar ()
let vx = Term.mk_var x T_int.SInt
let vy = Term.mk_var y T_int.SInt

(* [forall s. len (s ++ [t]) = len s + 1], valid whatever [t] is *)
let law_valid t =
  let s = Ident.mk_fresh_tvar () in
  let vs = Term.mk_var s seq in
  Formula.mk_forall [ (s, seq) ]
    (Formula.eq
       (T_seq.mk_len T_int.SInt
          (T_seq.mk_concat T_int.SInt vs (T_seq.mk_unit T_int.SInt t)))
       (T_int.mk_add (T_seq.mk_len T_int.SInt vs) (int 1)))

(* [forall s. len s + t >= 0], valid exactly when [t >= 0] *)
let law_dep t =
  let s = Ident.mk_fresh_tvar () in
  Formula.mk_forall [ (s, seq) ]
    (Formula.geq
       (T_int.mk_add (T_seq.mk_len T_int.SInt (Term.mk_var s seq)) t)
       (int 0))

let decide phi = fst (WeakenedQuery.decide ~id:None ~timeout:(Some 5000) fenv phi)

let validator_config () =
  match
    Validation.Validator.Config.load_ext_file
      (Common.Util.ExtFile.Filename "./config/pcsat/validator/nce.json")
  with
  | Ok (Common.Util.ExtFile.Instance c) -> c
  | Ok _ -> failwith "validator config not loaded"
  | Error e -> failwith (Error.to_string_hum e)

let instantiate_validator config =
  let module _ =
    Validation.Validator.Make
      (struct
        let config = RLConfig.disabled
      end)
      (struct
        let config = config
      end)
      (struct
        let problem = PCSP.Problem.of_clauses Set.Poly.empty
      end)
  in
  ()

(* the model, substituted into the whole query, leaves a formula whose
   negation is shown unsatisfiable (in this process when the negation is not a
   refused shape, else in a forked copy, which OCaml refuses to fork once a
   test below has spawned a domain) *)
let model_satisfies phi model =
  let sub =
    Map.Poly.of_alist_reduce ~f:(fun t _ -> t)
    @@ List.filter_map model ~f:(function
         | (v, _), Some t -> Some (v, t)
         | _ -> None)
  in
  WeakenedQuery.unsat_here_or_in_copy ~id:None ~ms:5000 fenv
    (Formula.mk_neg (Formula.subst sub phi))

let () =
  check "the laws have the refused shape"
    (Z3Smt.Z3interface.may_not_return (law_valid vx)
    && Z3Smt.Z3interface.may_not_return (law_dep vx));
  let a = Formula.and_of [ Formula.eq vx (int 3); law_valid vx ] in
  check "a law that holds under the model: sat, and the model is one of the whole"
    (match decide a with
    | Some (`Sat m) -> model_satisfies a m
    | _ -> false);
  let b = Formula.and_of [ Formula.eq vx (int 3); Formula.eq vx (int 4); law_valid vx ] in
  check "an unsatisfiable rest: unsat"
    (match decide b with Some `Unsat -> true | _ -> false);
  let c = Formula.and_of [ Formula.eq vx (int (-1)); law_dep vx ] in
  check "a law the model falsifies: no answer" (Option.is_none (decide c));
  let d = Formula.and_of [ Formula.geq vx (int 0); law_dep vx ] in
  check "a law that holds for some models of the rest: any sat is genuine"
    (match decide d with
    | Some (`Sat m) -> model_satisfies d m
    | Some `Unsat -> false
    | None -> true);
  let e = Formula.and_of [ Formula.eq vx (int 3); law_valid vy ] in
  check "a variable only the law mentions, law valid for all: sat"
    (match decide e with
    | Some (`Sat m) -> model_satisfies e m
    | _ -> false);
  let f = Formula.and_of [ Formula.eq vx (int 3); law_dep vy ] in
  check "a variable only the law mentions, law not valid for all: no answer"
    (Option.is_none (decide f));
  check "nothing refused: no answer"
    (Option.is_none (decide (Formula.eq vx (int 3))));
  check "only refused conjuncts: no answer"
    (Option.is_none (decide (law_valid vx)));
  (* the narrower partition: [forall a. len a[0] < t], over arrays of
     sequences, is refused by [may_not_return] but binds no sequence *)
  let aseq = T_array.SArray (T_int.SInt, seq) in
  let arr_univ t =
    let a = Ident.mk_fresh_tvar () in
    Formula.mk_forall [ (a, aseq) ]
      (Formula.lt
         (T_seq.mk_len T_int.SInt
            (T_array.mk_select T_int.SInt seq (Term.mk_var a aseq) (int 0)))
         t)
  in
  check "an array of sequences is refused but binds no sequence"
    (Z3Smt.Z3interface.may_not_return (arr_univ vx)
    && (not (WeakenedQuery.binds_sequence (arr_univ vx)))
    && WeakenedQuery.binds_sequence (law_valid vx));
  let decide_seq phi =
    fst
      (WeakenedQuery.decide ~seq_binders_only:true ~id:None
         ~timeout:(Some 5000) fenv phi)
  in
  let g =
    Formula.and_of
      [
        Formula.eq vx (int 3);
        arr_univ (T_int.mk_sub vx (int 10));
        law_valid vx;
      ]
  in
  check "seq binders only: a rest refused for an array of sequences is asked"
    (match decide_seq g with Some `Unsat -> true | _ -> false);
  check "the default partition drops that conjunct and gets no answer"
    (Option.is_none (decide g));
  (* [forall a. len a[0] >= x - 10]: true at [x = 3], so [h] is satisfiable *)
  let arr_univ_ge t =
    let a = Ident.mk_fresh_tvar () in
    Formula.mk_forall [ (a, aseq) ]
      (Formula.geq
         (T_seq.mk_len T_int.SInt
            (T_array.mk_select T_int.SInt seq (Term.mk_var a aseq) (int 0)))
         t)
  in
  let h =
    Formula.and_of
      [ Formula.eq vx (int 3); arr_univ_ge (T_int.mk_sub vx (int 10)); law_valid vx ]
  in
  check "seq binders only: any sat is a model of the whole"
    (match decide_seq h with
    | Some (`Sat m) -> model_satisfies h m
    | Some `Unsat -> false
    | None -> true);
  (* the copy's other ways of asking the rest keep the same contract *)
  List.iter [ (`Fresh_context, "fresh"); (`Pooled_scoped, "scoped") ]
    ~f:(fun (ask, name) ->
      let decide_ask phi =
        fst
          (WeakenedQuery.decide ~seq_binders_only:true ~rest_copy_ask:ask
             ~id:None ~timeout:(Some 5000) fenv phi)
      in
      check ("seq binders only, " ^ name ^ ": the refused rest is unsat")
        (match decide_ask g with Some `Unsat -> true | _ -> false);
      check ("seq binders only, " ^ name ^ ": any sat is a model of the whole")
        (match decide_ask h with
        | Some (`Sat m) -> model_satisfies h m
        | Some `Unsat -> false
        | None -> true));
  (* the guard decision *)
  let disch = WeakenedQuery.discharge_in_copy ~id:None ~ms:5000 fenv in
  check "a valid guard is discharged"
    (match disch (law_valid vx) with `Sat -> true | _ -> false);
  check "an unsatisfiable guard is dropped"
    (match disch (law_dep (int (-1))) with `Unsat -> true | _ -> false);
  check "a satisfiable guard that is not valid is kept"
    (match disch (law_dep vx) with `Unknown -> true | _ -> false);
  (* the truth table's refusal *)
  let p = Ident.mk_fresh_tvar () and z = Ident.mk_fresh_tvar () in
  let qual = law_dep (Term.mk_var p T_int.SInt) in
  let atom =
    ( Map.Poly.singleton z T_int.SInt,
      Formula.geq (Term.mk_var z T_int.SInt) (int 2),
      [ T_int.SInt ],
      [ Term.mk_var z T_int.SInt ] )
  in
  let eval () =
    TruthTable.eval_pred_aux
      ~print:(fun _ -> ())
      ~id:None fenv Map.Poly.empty
      ([ (p, T_int.SInt) ], qual)
      atom
  in
  let lcu = WeakenedQuery.leaves_cells_undecided in
  check "weakening leaves the cells undecided"
    (lcu ~weaken:true ~keep_cells:false);
  check "weakening with the cells kept asks them"
    (not (lcu ~weaken:true ~keep_cells:true));
  check "no weakening: cells asked"
    (not (lcu ~weaken:false ~keep_cells:false)
    && not (lcu ~weaken:false ~keep_cells:true));
  TruthTable.leave_unreturnable_cells_undecided := true;
  check "switch on: a cell over a sequence universal is not asked"
    (Option.is_none (eval ()));
  TruthTable.leave_unreturnable_cells_undecided := false;
  check "switch off: the same cell is asked and not recorded as undecided"
    (Option.equal Bool.equal (eval ()) (Some true));
  let base = validator_config () in
  let with_weaken weaken =
    {
      base with
      Validation.Validator.Config.questions =
        { base.questions with weaken };
    }
  in
  instantiate_validator
    (with_weaken
       (Validation.Validator.Config.Weaken
          {
            keep_cells = false;
            seq_binders_only = false;
            rest_copy_ask = Validation.Validator.Config.Pooled_unscoped;
          }));
  check "validator construction leaves the direct-caller fallback unchanged"
    (not !TruthTable.leave_unreturnable_cells_undecided);
  instantiate_validator (with_weaken Validation.Validator.Config.No_weaken);
  check "another validator construction still leaves the fallback unchanged"
    (not !TruthTable.leave_unreturnable_cells_undecided);
  instantiate_validator
    (with_weaken
       (Validation.Validator.Config.Weaken
          {
            keep_cells = true;
            seq_binders_only = false;
            rest_copy_ask = Validation.Validator.Config.Pooled_unscoped;
          }));
  check "a keep-cells validator leaves the fallback unchanged"
    (not !TruthTable.leave_unreturnable_cells_undecided);
  check "the cell policy is scoped and restored"
    (Option.is_none (TruthTable.configured_leave_unreturnable_cells ())
    && TruthTable.with_leave_unreturnable_cells true (fun () ->
           TruthTable.leave_unreturnable_cells ())
    && Option.is_none (TruthTable.configured_leave_unreturnable_cells ()));
  check "a child inherits the cell policy without changing its parent"
    (TruthTable.with_leave_unreturnable_cells true (fun () ->
         Domain.join
           (Domain.spawn (fun () ->
                let inherited = TruthTable.leave_unreturnable_cells () in
                TruthTable.with_leave_unreturnable_cells false (fun () -> ());
                inherited && TruthTable.leave_unreturnable_cells ()))));
  (* the self-feeding universal (the upward-closure law of a majority-quorum
     constant), on the question q_529 of a TLA+ input whose shared-body ask
     ran Z3 to its memory cap: [x0] the set [S], [x1] the quorums [Q],
       law 1: forall s. Q[s] => s != {} /\ s subset S
       law 3: Q[S] \/ S = {}
       closure C: forall s. Q[s] => forall j. S[j] => Q[store s j true]
     and the ground facts [S[0]], [not x2[0]].  Without [C] Z3 answers [sat]
     at once with [S] and the one quorum the full set; [C] holds under any
     such model, so the weakened question is [sat] with a model of the whole.
     The other direction: with [S[5]], [Q[{0}]] and [not Q[{0, 5}]] added,
     [C]'s own instance at [s := {0}, j := 5] makes the question
     unsatisfiable, while the rest without [C] is satisfiable; the weakened
     question must then give no [sat] -- a model of the rest falsifies [C]. *)
  let bset = T_array.SArray (T_int.SInt, T_bool.SBool) in
  let qsort = T_array.SArray (bset, T_bool.SBool) in
  let x0 = Term.mk_var (Ident.mk_fresh_tvar ()) bset in
  let x1 = Term.mk_var (Ident.mk_fresh_tvar ()) qsort in
  let x2 = Term.mk_var (Ident.mk_fresh_tvar ()) bset in
  let tt = T_bool.mk_true () and ff = T_bool.mk_false () in
  let mem a i = Formula.eq (T_array.mk_select T_int.SInt T_bool.SBool a i) tt in
  let quorum s = Formula.eq (T_array.mk_select bset T_bool.SBool x1 s) tt in
  let empty = T_array.mk_const_array T_int.SInt T_bool.SBool ff in
  let law1 =
    let s = Ident.mk_fresh_tvar () and k = Ident.mk_fresh_tvar () in
    let vs = Term.mk_var s bset and vk = Term.mk_var k T_int.SInt in
    Formula.mk_forall [ (s, bset) ]
      (Formula.mk_imply (quorum vs)
         (Formula.and_of
            [
              Formula.neq vs empty;
              Formula.mk_forall [ (k, T_int.SInt) ]
                (Formula.mk_imply (mem vs vk) (mem x0 vk));
            ]))
  in
  let law3 = Formula.or_of [ quorum x0; Formula.eq x0 empty ] in
  let closure =
    let s = Ident.mk_fresh_tvar () and j = Ident.mk_fresh_tvar () in
    let vs = Term.mk_var s bset and vj = Term.mk_var j T_int.SInt in
    Formula.mk_forall [ (s, bset) ]
      (Formula.mk_imply (quorum vs)
         (Formula.mk_forall [ (j, T_int.SInt) ]
            (Formula.mk_imply (mem x0 vj)
               (quorum (T_array.mk_store T_int.SInt T_bool.SBool vs vj tt)))))
  in
  let q529 =
    Formula.and_of
      [ Formula.mk_neg (mem x2 (int 0)); law1; closure; law3; mem x0 (int 0) ]
  in
  (* [y = {0}] a quorum, [5] in [S], and [{0, 5}] not a quorum: [C] at
     [s := y, j := 5] says it is; without [C] it is satisfiable ([S] any
     superset of [{0, 5, 6}] -- [S] itself must be a quorum by law 3, so
     [S = {0, 5}] is not a model) *)
  let singleton0 = T_array.mk_store T_int.SInt T_bool.SBool empty (int 0) tt in
  let needs_closure =
    Formula.and_of
      [
        q529;
        mem x0 (int 5);
        quorum singleton0;
        Formula.mk_neg
          (quorum
             (T_array.mk_store T_int.SInt T_bool.SBool singleton0 (int 5) tt));
      ]
  in
  let sf = Z3Smt.Z3interface.self_feeding_universal in
  check "self-feeding: the closure law has the shape, the other laws do not"
    (sf closure && (not (sf law1)) && (not (sf law3)) && sf q529
    && not (sf (law_dep vx)));
  (* both directions of the [store] rule: a binder written by [store] and
     occurring nowhere else ([forall s j. S[j] \/ not Q[store s j true]], the
     shape of a voting specification's validator questions) feeds no trigger
     and is not self-feeding; read once more outside the write ([s[j]], a
     [select] the array procedure can match against the new [store]) it is *)
  let only_written, read_too =
    let s = Ident.mk_fresh_tvar () and j = Ident.mk_fresh_tvar () in
    let vs = Term.mk_var s bset and vj = Term.mk_var j T_int.SInt in
    let w = T_array.mk_store T_int.SInt T_bool.SBool vs vj tt in
    let mk extra =
      Formula.mk_forall
        [ (s, bset); (j, T_int.SInt) ]
        (Formula.or_of (extra @ [ mem x0 vj; Formula.mk_neg (quorum w) ]))
    in
    (mk [], mk [ Formula.mk_neg (mem vs vj) ])
  in
  check "self-feeding: a binder only written by store is not, one also read is"
    ((not (sf only_written)) && sf read_too);
  check "self-feeding: an existential is self-feeding only under a negation"
    (match closure with
    | Formula.Bind (Formula.Forall, senv, body, _) ->
        let ex = Formula.mk_exists senv (Formula.mk_neg body) in
        (not (sf ex)) && sf (Formula.mk_neg ex)
    | _ -> false);
  check "self-feeding: the closure law is not refused with the switch off"
    (not (Z3Smt.Z3interface.may_not_return closure));
  check "self-feeding, switch off: nothing is set aside on q_529"
    (Option.is_none (decide q529));
  Atomic.set Z3Smt.Z3interface.self_feeding_refusal true;
  check "self-feeding: the closure law is refused with the switch on"
    (Z3Smt.Z3interface.may_not_return closure
    && not (Z3Smt.Z3interface.may_not_return law1));
  let answer_str = function
    | `Sat _ -> "sat"
    | `Unsat -> "unsat"
    | `Unknown r -> "unknown " ^ r
    | `Timeout -> "timeout"
  in
  let rest_of phi =
    Formula.and_of
      (List.filter (Formula.conjuncts_list_of phi) ~f:(fun c -> not (sf c)))
  in
  (* with the reason [decide] gives, printed on a failure *)
  let sat_whole name ?seq_binders_only phi =
    let r, why =
      WeakenedQuery.decide ?seq_binders_only ~id:None ~timeout:(Some 5000)
        fenv phi
    in
    let b =
      match r with Some (`Sat m) -> model_satisfies phi m | _ -> false
    in
    if not b then (
      printf "  (%s: %s)\n" name why;
      (* the rest's model as Z3 gives it here, and the dropped conjuncts with
         its values substituted, which [model_extends] asks about *)
      match
        Z3Smt.Z3interface.check_sat ~id:None ~timeout:(Some 5000) fenv
          [ rest_of phi ]
      with
      | `Sat m ->
          List.iter m ~f:(fun ((v, srt), t) ->
              printf "    model %s : %s = %s\n" (Ident.name_of_tvar v)
                (Term.str_of_sort srt)
                (match t with Some t -> Term.str_of t | None -> "(none)"));
          let sub =
            model_assigned_subst
              ~target:(Formula.term_sort_env_of phi)
              m
          in
          List.iter (Formula.conjuncts_list_of phi) ~f:(fun c ->
              if sf c then (
                let c' = Evaluator.simplify (Formula.subst sub c) in
                printf "    dropped, under the model: %s\n" (Formula.str_of c');
                (* what the closed negation gets asked in-process and in a
                   killed copy, as [model_extends] asks it *)
                (* a copy that raises names the exception on stderr *)
                Core_unix.putenv ~key:"COAR_FORK_EXN" ~data:"1";
                let copy =
                  match
                     ForkedQuery.run_forked ~ms:5000 (fun () ->
                         answer_str
                           (Z3Smt.Z3interface.check_sat ~id:None
                              ~timeout:None fenv [ Formula.mk_neg c' ]))
                   with
                  | `Value a -> a
                  | `Lost -> "lost (killed or died)"
                  | `Not_forked -> "not forked"
                in
                printf "    its negation, killed copy: %s\n" copy;
                (* why a copy was not forked: the memory test's figures, and
                   a bare fork whose child exits at once *)
                (if String.equal copy "not forked" then
                   let r = !Common.ForkGuard.readings in
                   let mb b = b / 1048576 in
                   printf
                     "    fork guard: fits=%b need_mb=%d headroom_mb=%s \
                      pending_mb=%d refused=%d live=%d\n"
                     (Common.ForkGuard.fits ())
                     (mb (Common.ForkGuard.copy_need ()))
                     (match r.headroom () with
                     | Some h -> string_of_int (mb h)
                     | None -> "none")
                     (mb (Common.ForkGuard.pending_bytes ()))
                     (Atomic.get Common.ForkGuard.refused)
                     (List.length (Atomic.get Common.ForkGuard.live));
                   match Common.ForkGuard.fork_reserving ~bytes:0 () with
                   | `In_the_child -> Common.ProcessExit.immediately 0
                   | `In_the_parent pid ->
                       ignore (Core_unix.waitpid pid : Core_unix.Exit_or_signal.t);
                       printf "    a bare fork: forked\n"
                   | exception exn when not (Common.Timer.is_async exn) ->
                       printf "    a bare fork raised: %s\n" (Exn.to_string exn));
                (* asked in-process only when the copy answered: a question
                   that did not return there may not return here either *)
                if List.mem [ "sat"; "unsat" ] copy ~equal:String.equal then (
                printf "    its negation, in-process: %s\n"
                  (answer_str
                     (Z3Smt.Z3interface.check_sat ~id:None
                        ~timeout:(Some 5000) fenv [ Formula.mk_neg c' ]));
                printf "    its negation, fresh context: %s\n"
                  (answer_str
                     (Z3Smt.Z3interface.check_sat ~id:None
                        ~timeout:(Some 5000) ~fresh_solver:true fenv
                        [ Formula.mk_neg c' ])))))
      | r -> printf "    rest asked again: %s\n" (answer_str r));
    check name b
  in
  sat_whole "self-feeding pin, sat direction: q_529 is sat with a model of the whole"
    q529;
  sat_whole "self-feeding pin, sat direction: also with seq binders only"
    ~seq_binders_only:true q529;
  check "self-feeding pin, unsat direction: no sat from the weaker rest"
    (match decide needs_closure with
    | Some (`Sat _) -> false
    | Some `Unsat | None -> true);
  List.iter
    [ ("q_529", q529); ("the closure-needed question", needs_closure) ]
    ~f:(fun (name, phi) ->
      List.iter [ false; true ] ~f:(fun fresh_solver ->
          printf "  (the rest of %s, %s context: %s)\n" name
            (if fresh_solver then "fresh" else "pooled")
            (answer_str
               (Z3Smt.Z3interface.check_sat ~id:None ~timeout:(Some 5000)
                  ~fresh_solver fenv [ rest_of phi ]))));
  check "self-feeding pin, unsat direction: the rest alone is satisfiable"
    (match
       Z3Smt.Z3interface.check_sat ~id:None ~timeout:(Some 5000)
         ~fresh_solver:true fenv [ rest_of needs_closure ]
     with
    | `Sat _ -> true
    | _ -> false);
  Atomic.set Z3Smt.Z3interface.self_feeding_refusal false;
  printf "weakened_query: %d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
