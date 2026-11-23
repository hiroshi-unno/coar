(* Does one deep form per shape ([SeqInstantiation.share_deep_shapes]) give
 * every piece the first deep form it gets without it?  With the switch on, a
 * piece [R \/ L] whose disjuncts [L] are small literals no step of the deep
 * form reads gets the form of [R \/ H] ([H] a placeholder), built once per
 * premise part [R] and replay position, with [H] replaced by its simplified
 * literals.  What must hold, for pieces built one after another in one replay
 * scope as the coordinator builds a clause's first forms for grouping, every
 * fresh-name counter restored before each pass:
 *   - each form built with the switch on has the top-level disjuncts of the
 *     form built with it off, as a multiset (so the two are equivalent in
 *     every model), the same replay position after it, and raises
 *     [Deep_form_too_large] exactly when that build does (under integer-step
 *     input bounds around the forms' sizes);
 *   - the shared form is reused on pieces sharing their premise part, and
 *     nothing is shared outside a replay or with the switch off;
 *   - a literal that compares the pair of terms a premise atom compares (which
 *     the simplification of the whole piece merges) is declined and built as
 *     without the switch, still equal to it;
 *   - a literal reading a sequence is not taken as inert.
 * With file arguments (run from the repository root), each input is read and
 * preprocessed as [seqinst_census] does, the ladder switches set from the
 * shipped coordinator configuration, and for every clause of more than one
 * piece (only clause FORM_CLAUSE=<n> when set) the first deep forms are built
 * as [PieceGroups.prove] builds them, off and on, the forms compared, the CPU
 * of each pass and the phase report of the integer step printed.
 * SHAPE_MEMO=1 also turns the integer step's instance memo on in both passes.
 *
 * Build and run with
 *   dune build test/deep_shape_share.exe && ./_build/default/test/deep_shape_share.exe [FILE.smt2 ...] *)

open Core
open Ast
open Ast.LogicOld
module Inst = PCSatCommon.SeqInstantiation

let ok = ref 0
let bad = ref 0

(* set while a mutant is run, whose failures are expected *)
let quiet = ref false

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    if not !quiet then printf "FAIL %s\n%!" name)

let counters =
  Ident.
    [
      tvar_count;
      dontcare_count;
      dummy_tvar_count;
      svar_count;
      evar_count;
      rvar_count;
      pvar_count;
      parameter_cout;
      head_arg_count;
    ]

let snapshot () =
  let saved = List.map counters ~f:Atomic.get in
  fun f ->
    List.iter2_exn counters saved ~f:Atomic.set;
    f ()

let with_switch sw f =
  let saved = !Inst.share_deep_shapes in
  Inst.share_deep_shapes := sw;
  Exn.protect ~f ~finally:(fun () -> Inst.share_deep_shapes := saved)

(* the first deep form of each piece, in one replay scope, with the replay
   position after it *)
let build_in_scope ~scope ?max_nodes ?max_int_input pieces =
  List.map pieces ~f:(fun piece ->
      Ident.with_replayed_fresh_names ~scope @@ fun () ->
      let r =
        try Ok (Inst.instantiate_deep_shaped ?max_nodes ?max_int_input piece)
        with Inst.Deep_form_too_large -> Error ()
      in
      (r, Option.map (Ident.replay_position ()) ~f:snd))

let sorted f = List.sort ~compare:Stdlib.compare (Formula.disjuncts_list_of f)

let same_build (a, pa) (b, pb) =
  Option.equal Int.equal pa pb
  &&
  match (a, b) with
  | Ok a, Ok b -> Stdlib.( = ) a b
  | Error (), Error () -> true
  | _ -> false

let compare_builds ~name ?max_nodes ?max_int_input pieces =
  let restore = snapshot () in
  let scope = Ident.fresh_replay_scope () in
  let off =
    restore (fun () ->
        with_switch false (fun () ->
            build_in_scope ~scope ?max_nodes ?max_int_input pieces))
  in
  let h0 = !Inst.deep_shape_hits and d0 = !Inst.deep_shape_declined in
  let on =
    restore (fun () ->
        with_switch true (fun () ->
            build_in_scope ~scope ?max_nodes ?max_int_input pieces))
  in
  Inst.reset_deep_shapes ();
  List.iteri (List.zip_exn off on) ~f:(fun k (a, b) ->
      let same = same_build a b in
      (if (not same) && Option.is_some (Sys.getenv "SHAPE_SHOW") then
         let show (r, p) =
           sprintf "pos=%s %s"
             (Option.value_map p ~default:"-" ~f:Int.to_string)
             (match r with
             | Ok f ->
                 String.concat ~sep:"\n    | "
                   (List.map (sorted f) ~f:Formula.str_of)
             | Error () -> "too large")
         in
         printf "PIECE %s\n  OFF %s\n  ON  %s\n"
           (Formula.str_of (List.nth_exn pieces k))
           (show a) (show b));
      check (sprintf "%s piece %d equal" name k) same);
  (!Inst.deep_shape_hits - h0, !Inst.deep_shape_declined - d0, off)

let si = T_seq.SSeq T_int.SInt
let var n srt = Term.mk_var (Ident.Tvar n) srt
let ivar n = var n T_int.SInt
let int n = T_int.mk_int (Z.of_int n)
let nth s i = T_seq.mk_nth T_int.SInt s i
let len s = T_seq.mk_len T_int.SInt s
let unit x = T_seq.mk_unit T_int.SInt x
let cat a b = T_seq.mk_concat T_int.SInt a b

let seqs =
  [|
    var "s" si;
    var "t" si;
    cat (var "s" si) (var "t" si);
    cat (var "s" si) (unit (ivar "v"));
  |]

let ints =
  [|
    ivar "n";
    ivar "v";
    int 0;
    int 1;
    T_int.mk_add (ivar "n") (int 1);
    ivar "u0";
    ivar "u1";
  |]

let pick a = a.(Random.int (Array.length a))

(* an integer existential over reads of a sequence, as a premise universal
   over positions is in a validity question's negation normal form *)
let premise_existential k =
  let j = Ident.Tvar (sprintf "j%d" k) in
  let jv = Term.mk_var j T_int.SInt in
  let s = pick seqs in
  let at =
    match Random.int 3 with
    | 0 -> jv
    | 1 -> T_int.mk_add jv (int 1)
    | _ -> T_int.mk_sub jv (int 1)
  in
  let body =
    Formula.and_of
      [
        Formula.leq (int 0) jv;
        Formula.lt jv (len s);
        (match Random.int 3 with
        | 0 -> Formula.gt (nth s at) (pick ints)
        | 1 -> Formula.neq (nth s at) (nth (pick seqs) jv)
        | _ ->
            Formula.mk_forall
              [ (Ident.Tvar (sprintf "u%d" (k mod 2)), T_int.SInt) ]
              (Formula.mk_or
                 (Formula.lt
                    (Term.mk_var
                       (Ident.Tvar (sprintf "u%d" (k mod 2)))
                       T_int.SInt)
                    jv)
                 (Formula.eq (nth s at) (pick ints))));
      ]
  in
  Formula.mk_exists [ (j, T_int.SInt) ] body

let ground_read () = Formula.neq (nth (pick seqs) (pick ints)) (pick ints)

(* the integer variables the case literals compare, apart from the premise's *)
let lit_ints =
  [| ivar "a"; ivar "b"; ivar "c"; int 2; T_int.mk_add (ivar "a") (int 3) |]

(* a case literal no step reads: a comparison of integer terms *)
let case_literal () =
  let a = pick lit_ints and b = pick lit_ints in
  match Random.int 6 with
  | 4 -> Formula.leq (int 1) (len (var "s" si))
  | 5 -> Formula.neq (len (var "t" si)) (pick lit_ints)
  | 0 -> Formula.lt a b
  | 1 -> Formula.neq a b
  | 2 -> Formula.eq a b
  | _ -> Formula.leq a b

let random_family () =
  let premise =
    List.init (1 + Random.int 3) ~f:premise_existential
    @ List.init (1 + Random.int 3) ~f:(fun _ -> ground_read ())
    (* sometimes a relation read at [s], which makes a literal over
       [len s] one the offsets could see: declined *)
    @ (if Random.int 3 = 0 then
         [
           Formula.eq
             (T_array.mk_select si T_bool.SBool
                (var "r" (T_array.SArray (si, T_bool.SBool)))
                (var "s" si))
             (T_bool.mk_true ());
         ]
       else [])
    (* sometimes a premise atom over the literals' terms, which a literal
       may then compare too: declined *)
    @ if Random.int 4 = 0 then [ case_literal () ] else []
  in
  let shared = Formula.or_of premise in
  List.init
    (2 + Random.int 6)
    ~f:(fun _ ->
      let lits = List.init (Random.int 3) ~f:(fun _ -> case_literal ()) in
      match lits with
      | [] -> shared
      | _ ->
          if Random.bool () then Formula.or_of (shared :: lits)
          else Formula.or_of (lits @ [ shared ]))

let synthetic () =
  Random.init 2026;
  let reused = ref 0 and declined = ref 0 in
  for trial = 1 to 600 do
    (* the offsets over lengths, which a length literal could reorder: off,
       on over the chain operands only (the coordinator's default), and on
       over every length (where a length literal is declined) *)
    Inst.offset_int_candidates := trial mod 3 <> 0;
    Inst.offset_int_candidates_chain_only := trial mod 3 = 1;
    let pieces = random_family () in
    let max_nodes =
      match trial mod 4 with
      | 0 -> None
      | 1 -> Some 60
      | 2 -> Some 400
      | _ -> None
    in
    (* an integer-step input bound between the sizes the pieces reach, so
       that some pieces are too large and others are not *)
    let max_int_input =
      if trial mod 5 = 0 then Some (40 + Random.int 120) else None
    in
    let h, d, _ =
      compare_builds ~name:(sprintf "trial %d" trial) ?max_nodes ?max_int_input
        pieces
    in
    reused := !reused + h;
    declined := !declined + d
  done;
  printf "synthetic: %d reuses, %d declined\n" !reused !declined;
  (* the mutant without the length check must be caught: offsets over every
     length, families with a length literal and a read of [s] *)
  let caught = ref 0 in
  Inst.deep_shape_length_check := false;
  Inst.offset_int_candidates := true;
  Inst.offset_int_candidates_chain_only := false;
  let saved_ok = !ok and saved_bad = !bad in
  quiet := true;
  for trial = 1 to 200 do
    ignore
      (compare_builds ~name:(sprintf "mutant %d" trial) (random_family ())
        : int * int * _)
  done;
  quiet := false;
  caught := !bad - saved_bad;
  ok := saved_ok;
  bad := saved_bad;
  Inst.deep_shape_length_check := true;
  printf "mutant without the length check: %d differing forms\n" !caught;
  check "the mutant without the length check is caught" (!caught > 0);
  check "the shared form is reused on pieces sharing a premise" (!reused > 0);
  check "some piece is declined" (!declined > 0);
  (* never outside a replay *)
  let h0 = !Inst.deep_shape_hits and b0 = !Inst.deep_shape_builds in
  with_switch true (fun () ->
      List.iter (random_family ()) ~f:(fun p ->
          ignore (Inst.instantiate_deep_shaped p : Formula.t)));
  check "nothing shared outside a replay"
    (!Inst.deep_shape_hits = h0 && !Inst.deep_shape_builds = b0);
  (* never with the switch off *)
  let scope = Ident.fresh_replay_scope () in
  ignore
    (with_switch false (fun () -> build_in_scope ~scope (random_family ()))
      : _ list);
  check "nothing shared with the switch off"
    (!Inst.deep_shape_hits = h0 && !Inst.deep_shape_builds = b0)

(* Directed: which disjuncts are inert, and a merge declined *)
let directed () =
  let s = var "s" si in
  check "an integer comparison is inert"
    (Inst.deep_shape_inert_disjunct (Formula.lt (ivar "a") (ivar "b")));
  check "the length of a sequence variable is inert"
    (Inst.deep_shape_inert_disjunct (Formula.leq (int 1) (len s)));
  check "the length of a concatenation is not inert"
    (not (Inst.deep_shape_inert_disjunct (Formula.leq (int 1) (len (cat s s)))));
  check "a read is not inert"
    (not
       (Inst.deep_shape_inert_disjunct (Formula.eq (nth s (ivar "a")) (int 0))));
  check "a binder is not inert"
    (not
       (Inst.deep_shape_inert_disjunct
          (Formula.mk_exists
             [ (Ident.Tvar "q", T_int.SInt) ]
             (Formula.lt (ivar "q") (int 0)))));
  (* a premise atom [a < b] and the literal its negation simplifies to: the
     whole piece's simplification groups the two by their pair of terms (and
     merges them into [true]), so the piece is declined, and its form is
     still the plain one *)
  let atom = Formula.lt (ivar "a") (ivar "b") in
  let neg = Evaluator.simplify (Formula.mk_neg atom) in
  let pa = Inst.deep_shape_pair (Evaluator.simplify atom)
  and pn = Inst.deep_shape_pair neg in
  check "directed merge: the negation compares the same pair"
    (match (pa, pn) with
    | Some p, Some q -> Inst.deep_shape_pairs_meet p q
    | _ -> false);
  let premise = Formula.or_of [ premise_existential 7; atom; ground_read () ] in
  let pieces =
    [
      Formula.or_of [ premise; neg ];
      Formula.or_of [ premise; Formula.lt (ivar "c") (int 2) ];
      Formula.or_of [ premise; Formula.neq (ivar "c") (int 5) ];
    ]
  in
  let h, d, _ = compare_builds ~name:"directed merge" pieces in
  check "directed merge: the merging piece declined" (d >= 1);
  check "directed merge: the others share" (h >= 1)

(* the clauses of [file] as the census reads them *)
let clauses_of file =
  let pcsp =
    PCSP.Parser.from_smt2_file
      ~print:(fun _ -> ())
      ~inline:true ~skolem_pred:true file
  in
  let cfg =
    match
      Preprocessing.Preprocessor.Config.load_ext_file
        (Common.Util.ExtFile.Filename "./config/pcsat/preprocessor/enable.json")
    with
    | Ok (Common.Util.ExtFile.Instance c) -> c
    | _ -> failwith "preprocessor configuration not loaded"
  in
  let (module P) = Preprocessing.Preprocessor.make cfg in
  let _, pcsp = P.preprocess ~normalize_params:true pcsp in
  Evaluator.split_constructor_equations := true;
  (match
     Coordination.Coordinator.Config.load_ext_file
       (Common.Util.ExtFile.Filename "./config/pcsat/coordinator/tbq_ar.json")
   with
  | Ok (Common.Util.ExtFile.Instance c) ->
      Coordination.Coordinator.LadderSwitches.set c
  | _ -> failwith "coordinator configuration not loaded");
  Set.to_list @@ ClauseSetOld.to_formulas
  @@ ClauseSet.to_old_clause_set Map.Poly.empty
  @@ PCSP.Problem.clauses_of pcsp
  |> List.map ~f:(fun phi ->
      Evaluator.elim_onepoint_and_split_binders
        (Evaluator.split_seq_reads_for_validity phi))

let real file =
  let only = Option.map (Sys.getenv "FORM_CLAUSE") ~f:Int.of_string in
  let clauses = clauses_of file in
  Inst.share_replayed_int_instances := Option.is_some (Sys.getenv "SHAPE_MEMO");
  Common.PhaseTime.enable ();
  List.iteri clauses ~f:(fun ci c ->
      if Option.value_map only ~default:true ~f:(Int.equal ci) then
        let nnf = Evaluator.simplify (Formula.nnf_of c) in
        let ps = Inst.pieces nnf in
        if List.length ps > 1 then (
          (* prepared inside the replay, as [PieceGroups.prove] prepares
             them, so that the names a preparation draws are replayed *)
          let pieces = ps in
          let scope = Ident.fresh_replay_scope () in
          let h0 = !Inst.deep_shape_hits and d0 = !Inst.deep_shape_declined in
          let t_off = ref 0. and t_on = ref 0. in
          (* each piece built off and then on from the same counters, so
             that two forms are held at a time; the shared table persists
             across the pieces of the on builds *)
          let build sw t piece =
            with_switch sw @@ fun () ->
            let t0 = Stdlib.Sys.time () in
            let r =
              Common.PhaseTime.with_phase (if sw then "on" else "off")
              @@ fun () ->
              Ident.with_replayed_fresh_names ~scope @@ fun () ->
              let piece = Inst.prepare_piece piece in
              let f =
                try Ok (Inst.instantiate_deep_shaped piece)
                with Inst.Deep_form_too_large -> Error ()
              in
              (f, Option.map (Ident.replay_position ()) ~f:snd)
            in
            t := !t +. (Stdlib.Sys.time () -. t0);
            r
          in
          List.iteri pieces ~f:(fun k piece ->
              let restore = snapshot () in
              let off = build false t_off piece in
              let on = restore (fun () -> build true t_on piece) in
              check
                (sprintf "%s clause %d piece %d: off = on" file ci k)
                (same_build off on));
          Inst.reset_int_memo ();
          Inst.reset_deep_shapes ();
          printf
            "CLAUSE %d pieces=%d off=%.2f on=%.2f reuses=%d declined=%d\n%!" ci
            (List.length ps) !t_off !t_on
            (!Inst.deep_shape_hits - h0)
            (!Inst.deep_shape_declined - d0)));
  Common.PhaseTime.report ~reason:"exit"

let () =
  let args = Sys.get_argv () in
  if Array.length args <= 1 then (
    synthetic ();
    directed ())
  else Array.iteri args ~f:(fun i f -> if i > 0 then real f);
  printf "deep_shape_share: %d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
