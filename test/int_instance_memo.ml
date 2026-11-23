(* Does the integer step's memo ([SeqInstantiation.share_replayed_int_instances])
 * keep the forms it builds the forms built without it, name for name?  With
 * the switch on, [instantiate_int] reuses the instances of an existential met
 * again inside one replay scope of fresh names with the same candidates, the
 * same node budget left and the replay at the same position.  What must hold:
 *   - every form built with the switch on is EQUAL ([Stdlib.( = )]) to the one
 *     built with it off, every fresh-name counter restored before each build
 *     and the same replay scope used, for pieces built one after another in
 *     one scope as the coordinator builds a clause's first forms for
 *     grouping: random pieces sharing a premise of integer existentials over
 *     sequence reads, with random goals (some adding reads that change the
 *     premise's candidates, some existentials of their own), under no budget
 *     and under budgets small enough to cut the instances short;
 *   - the memo is used (some reuse happens on pieces that share their
 *     premise), and never outside a replay or with the switch off;
 *   - a piece built in another order (its premise met at another replay
 *     position) is still equal to its build without the switch.
 * With file arguments (run from the repository root), each input is read and
 * preprocessed as [seqinst_census] does, the ladder switches set from the
 * shipped coordinator configuration, and for every clause of more than one
 * piece the first deep forms are built as [PieceGroups.prove] builds them
 * (in one replay scope, piece after piece), off and on, alternating, with the
 * CPU of each pass and the reuses printed and the forms compared.
 * FORM_MAX_NODES=<n> and FORM_MAX_INT_INPUT=<n> set the node budget and the
 * integer step's input bound ([piece_max_nodes], [piece_max_int_input_nodes]).
 *
 * Build and run with
 *   dune build test/int_instance_memo.exe && ./_build/default/test/int_instance_memo.exe [FILE.smt2 ...] *)

open Core
open Ast
open Ast.LogicOld
module Inst = PCSatCommon.SeqInstantiation

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    printf "FAIL %s\n%!" name)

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

(* [f ()] with every fresh-name counter at the values it had when [snapshot]
   was taken *)
let snapshot () =
  let saved = List.map counters ~f:Atomic.get in
  fun f ->
    List.iter2_exn counters saved ~f:Atomic.set;
    f ()

(* the first deep forms of [pieces], built one after another in one replay
   scope [scope], as [PieceGroups.prove] builds them *)
let build_in_scope ~scope ?max_nodes ?max_int_input pieces =
  List.map pieces ~f:(fun piece ->
      Ident.with_replayed_fresh_names ~scope @@ fun () ->
      try
        Some
          (Inst.instantiate_deep_unsimplified ?max_nodes ?max_int_input piece)
      with Inst.Deep_form_too_large -> None)

let with_switch sw f =
  let saved = !Inst.share_replayed_int_instances in
  Inst.share_replayed_int_instances := sw;
  Exn.protect ~f ~finally:(fun () -> Inst.share_replayed_int_instances := saved)

let si = T_seq.SSeq T_int.SInt
let var n srt = Term.mk_var (Ident.Tvar n) srt
let ivar n = var n T_int.SInt
let int n = T_int.mk_int (Z.of_int n)
let nth s i = T_seq.mk_nth T_int.SInt s i
let len s = T_seq.mk_len T_int.SInt s
let unit x = T_seq.mk_unit T_int.SInt x
let cat a b = T_seq.mk_concat T_int.SInt a b

(* random formulas over the free sequences [s], [t] and integers [n], [v] *)
let seqs = [| var "s" si; var "t" si; cat (var "s" si) (var "t" si); cat (var "s" si) (unit (ivar "v")) |]
(* [u0] and [u1] are also the names of the premises' inner universals, so a
   candidate mentioning one is substituted under a binder of that name, which
   is then renamed by a fresh draw: the instances' names then depend on the
   replay position *)
let ints =
  [| ivar "n"; ivar "v"; int 0; int 1; T_int.mk_add (ivar "n") (int 1); ivar "u0"; ivar "u1" |]
let pick a = a.(Random.int (Array.length a))

(* an integer existential over reads of a sequence: what a premise universal
   over positions becomes in a validity question's negation normal form *)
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
            (* a nested universal, skolemized by the integer step *)
            Formula.mk_forall
              [ (Ident.Tvar (sprintf "u%d" (k mod 2)), T_int.SInt) ]
              (Formula.mk_or
                 (Formula.lt (Term.mk_var (Ident.Tvar (sprintf "u%d" (k mod 2))) T_int.SInt) jv)
                 (Formula.eq (nth s at) (pick ints))));
      ]
  in
  Formula.mk_exists [ (j, T_int.SInt) ] body

(* a ground disjunct with reads outside every binder, which give the
   existentials their candidates *)
let ground_read () =
  Formula.neq (nth (pick seqs) (pick ints)) (pick ints)

let goal k =
  match Random.int 5 with
  | 4 ->
      (* a universal of the goal: skolemized before any existential is
         instantiated, it moves the replay position the premise is met at *)
      Formula.mk_forall
        [ (Ident.Tvar (sprintf "w%d" k), T_int.SInt) ]
        (Formula.lt (ivar (sprintf "w%d" k)) (pick ints))
  | 0 -> Formula.lt (pick ints) (pick ints)
  | 1 -> ground_read ()
  | 2 -> premise_existential (100 + k)
  | _ -> Formula.eq (len (pick seqs)) (pick ints)

let random_pieces () =
  let premise =
    List.init (1 + Random.int 3) ~f:premise_existential
    @ List.init (1 + Random.int 3) ~f:(fun _ -> ground_read ())
  in
  let shared = Formula.or_of premise in
  List.init (2 + Random.int 5) ~f:(fun k ->
      if Random.bool () then Formula.mk_or shared (goal k)
      else Formula.mk_or (goal k) shared)

let compare_builds ~name ?max_nodes pieces =
  let restore = snapshot () in
  let scope = Ident.fresh_replay_scope () in
  let off =
    restore (fun () ->
        with_switch false (fun () -> build_in_scope ~scope ?max_nodes pieces))
  in
  let h0 = Atomic.get Inst.int_memo_hits in
  let on =
    restore (fun () ->
        with_switch true (fun () -> build_in_scope ~scope ?max_nodes pieces))
  in
  List.iteri (List.zip_exn off on) ~f:(fun k (a, b) ->
      check (sprintf "%s piece %d equal" name k)
        (Option.equal Stdlib.( = ) a b));
  Atomic.get Inst.int_memo_hits - h0

let synthetic () =
  Random.init 2026;
  let reused = ref 0 in
  for trial = 1 to 300 do
    let pieces = random_pieces () in
    let max_nodes =
      match trial mod 3 with 0 -> None | 1 -> Some 60 | _ -> Some 400
    in
    reused :=
      !reused + compare_builds ~name:(sprintf "trial %d" trial) ?max_nodes pieces;
    (* the same pieces in reverse order *)
    ignore
      (compare_builds ~name:(sprintf "trial %d reversed" trial) ?max_nodes
         (List.rev pieces)
        : int)
  done;
  printf "synthetic: %d reuses, %d positional entries, %d not stored\n" !reused
    (Atomic.get Inst.int_memo_positional)
    (Atomic.get Inst.int_memo_unstored);
  check "the memo is used on pieces sharing a premise" (!reused > 0);
  (* never outside a replay *)
  let h0 = Atomic.get Inst.int_memo_hits and m0 = Atomic.get Inst.int_memo_misses in
  with_switch true (fun () ->
      List.iter (random_pieces ()) ~f:(fun p ->
          ignore (Inst.instantiate_deep_unsimplified p : Formula.t)));
  check "nothing consulted outside a replay"
    (Atomic.get Inst.int_memo_hits = h0 && Atomic.get Inst.int_memo_misses = m0);
  (* never with the switch off *)
  let scope = Ident.fresh_replay_scope () in
  ignore
    (with_switch false (fun () -> build_in_scope ~scope (random_pieces ()))
      : Formula.t option list);
  check "nothing consulted with the switch off"
    (Atomic.get Inst.int_memo_hits = h0 && Atomic.get Inst.int_memo_misses = m0)


(* Directed: the integer step alone ([instantiate_int]) on pieces whose
   premise existential is instantiated at a candidate [u0] under a binder of
   that name, so building its instances draws a replayed name (the binder
   renamed), and whose goals put zero, one or two universals before it, so
   the premise is met at three replay positions.  Each build must equal its
   build without the memo; the memo must store positional entries and reuse
   them only at their own position. *)
let directed () =
  let s = var "s" si in
  let j = Ident.Tvar "j" and u0 = Ident.Tvar "u0" in
  let jv = Term.mk_var j T_int.SInt and uv = Term.mk_var u0 T_int.SInt in
  let premise =
    Formula.or_of
      [
        Formula.neq (nth s uv) (int 0);
        Formula.mk_exists [ (j, T_int.SInt) ]
          (Formula.and_of
             [
              Formula.leq (int 0) jv;
              Formula.gt (nth s jv) (int 0);
              (* under a negation, where neither skolemization nor the
                 final drop reaches, so the renamed binder stays as drawn *)
              Formula.mk_neg
                (Formula.mk_exists [ (u0, T_int.SInt) ]
                   (Formula.mk_and (Formula.geq uv jv) (Formula.neq (nth s uv) jv)));
             ]);
      ]
  in
  let universals k =
    List.init k ~f:(fun i ->
        let w = Ident.Tvar (sprintf "w%d" i) in
        Formula.mk_forall [ (w, T_int.SInt) ]
          (Formula.lt (Term.mk_var w T_int.SInt) (ivar "n")))
  in
  let pieces =
    List.map [ 0; 1; 2; 1; 0; 2; 2 ] ~f:(fun k ->
        Formula.or_of (universals k @ [ premise ]))
  in
  let restore = snapshot () in
  let scope = Ident.fresh_replay_scope () in
  let build sw =
    restore @@ fun () ->
    with_switch sw @@ fun () ->
    List.map pieces ~f:(fun p ->
        Ident.with_replayed_fresh_names ~scope @@ fun () ->
        Inst.instantiate_int p)
  in
  let p0 = Atomic.get Inst.int_memo_positional and h0 = Atomic.get Inst.int_memo_hits in
  let off = build false in
  if Option.is_some (Sys.getenv "MEMO_SHOW") then
    List.iter off ~f:(fun f -> printf "OFF %s\n" (Formula.str_of f));
  let on = build true in
  List.iteri (List.zip_exn off on) ~f:(fun k (a, b) ->
      check (sprintf "directed piece %d equal" k) (Stdlib.( = ) a b));
  printf "directed: %d positional entries, %d reuses\n"
    (Atomic.get Inst.int_memo_positional - p0) (Atomic.get Inst.int_memo_hits - h0);
  check "directed: positional entries stored" (Atomic.get Inst.int_memo_positional > p0);
  check "directed: reused" (Atomic.get Inst.int_memo_hits > h0)

(* the clauses of [file] as the census reads them *)
let clauses_of file =
  let pcsp =
    PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true
      ~skolem_pred:true file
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
  let max_nodes = Option.map (Sys.getenv "FORM_MAX_NODES") ~f:Int.of_string in
  let max_int_input =
    Option.map (Sys.getenv "FORM_MAX_INT_INPUT") ~f:Int.of_string
  in
  let clauses = clauses_of file in
  Inst.piece_max_nodes := max_nodes;
  Inst.piece_max_int_input_nodes := max_int_input;
  let only = Option.map (Sys.getenv "FORM_CLAUSE") ~f:Int.of_string in
  List.iteri clauses ~f:(fun ci c ->
      if Option.value_map only ~default:true ~f:(Int.equal ci) then
      let nnf = Evaluator.simplify (Formula.nnf_of c) in
      let ps = Inst.pieces nnf in
      if List.length ps > 1 then (
        let pieces = List.map ps ~f:Inst.prepare_piece in
        let restore = snapshot () in
        let scope = Ident.fresh_replay_scope () in
        let pass ?(keep = true) sw =
          restore @@ fun () ->
          with_switch sw @@ fun () ->
          let h0 = Atomic.get Inst.int_memo_hits in
          let t0 = Stdlib.Sys.time () in
          let r =
            List.map pieces ~f:(fun piece ->
                let f =
                  Ident.with_replayed_fresh_names ~scope @@ fun () ->
                  try
                    Some
                      (Inst.instantiate_deep_unsimplified ?max_nodes
                         ?max_int_input piece)
                  with Inst.Deep_form_too_large -> None
                in
                (* without [keep] only the size is kept, so that a pass over
                   many large forms holds one at a time *)
                if keep then `Form f
                else `Size (Option.map f ~f:Formula.ast_size))
          in
          (r, Stdlib.Sys.time () -. t0, Atomic.get Inst.int_memo_hits - h0)
        in
        let off1, t_off1, _ = pass false in
        let on1, t_on1, hits = pass true in
        let form = function `Form f -> f | `Size _ -> None in
        check (sprintf "%s clause %d: off = on" file ci)
          (List.for_all2_exn off1 on1 ~f:(fun a b ->
               Option.equal Stdlib.( = ) (form a) (form b)));
        let sizes =
          String.concat ~sep:","
            (List.map (List.take on1 4) ~f:(fun f ->
                 match form f with
                 | Some f -> Int.to_string (Formula.ast_size f)
                 | None -> "-"))
        in
        Inst.reset_int_memo ();
        Gc.full_major ();
        let _, t_off2, _ = pass ~keep:false false in
        let _, t_on2, _ = pass ~keep:false true in
        Inst.reset_int_memo ();
        printf
          "CLAUSE %d pieces=%d off=%.2f/%.2f on=%.2f/%.2f reuses=%d sizes=%s\n%!"
          ci (List.length ps) t_off1 t_off2 t_on1 t_on2 hits sizes))

let concurrent_counts () =
  Inst.reset_int_memo_counts ();
  List.init 8 ~f:(fun _ ->
      Domain.spawn (fun () ->
          for _ = 1 to 2_500 do
            Inst.note_int_memo_hit ();
            Inst.note_int_memo_miss ();
            Inst.note_int_memo_positional ();
            Inst.note_int_memo_unstored ()
          done))
  |> List.iter ~f:Domain.join;
  check "concurrent diagnostic counts are exact"
    (Poly.equal (Inst.int_memo_counts ()) (20_000, 20_000, 20_000, 20_000))

let () =
  let args = Sys.get_argv () in
  if Array.length args <= 1 then (
    concurrent_counts ();
    synthetic ();
    directed ())
  else Array.iteri args ~f:(fun i f -> if i > 0 then real f);
  printf "int_instance_memo: %d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
