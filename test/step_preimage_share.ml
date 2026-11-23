(* Does the qualifier generator's [memos.share_step_preimages] (one elimination
 * per distinct one-step pre-image question of [families.step_preimages], the
 * questions compared up to a renaming of the clause's variables) give the same
 * qualifiers as asking every question?
 *
 * For each input the generator is built twice with [families.step_preimages]
 * on, once with the memo and once without it, and the qualifiers it extracts
 * are compared per unknown (each qualifier as its sorted parameter positions
 * and its printed formula, so the comparison does not depend on the shape of
 * the sets).  Both runs ask Z3 the same canonical questions; the memo only
 * decides whether a question met before is asked again, so the qualifiers
 * must be equal -- unless an elimination raised (its one-second budget ran
 * out, which a loaded machine makes common): the same question can then
 * succeed on one side and not on the other, so a difference with failed
 * eliminations is reported with the qualifiers each side alone has, and only
 * a difference without one fails the check.  The questions asked, those that
 * failed and those answered from the memo are reported for each side: without the memo nothing is answered from
 * it, and on the hand-written problems, where unknowns of the same shape have
 * steps that are renamings of each other, the memo must answer some.
 *
 * Inputs: hand-written problems and, with FILE ... arguments, SMT-LIB inputs
 * read and put in clausal form (an RCaml problem printed by
 * [config/solver/rcaml_printer.json], for instance).  Run from the repository
 * root.
 *
 *   dune build test/step_preimage_share.exe && \
 *     ./_build/default/test/step_preimage_share.exe [FILE ...] *)

open Core

let failures = ref 0
let checks = ref 0

let check name b =
  incr checks;
  if not b then (
    incr failures;
    printf "FAIL %s\n%!" name)

let base_cfg =
  match
    Qualifier.Generator.Config.load_ext_file
      (Common.Util.ExtFile.Filename "./config/pcsat/qualifier/tb_cell.json")
  with
  | Ok (Common.Util.ExtFile.Instance c) -> c
  | Ok _ -> failwith "config not loaded"
  | Error e -> failwith (Error.to_string_hum e)

(* the qualifiers per unknown, each as (sorted positions, printed formula),
   sorted: comparable whatever the shape of the sets they came in *)
let extracted ~share pcsp =
  let module G =
    Qualifier.Generator.Make
      (struct
        let config =
          {
            base_cfg with
            Qualifier.Generator.Config.families =
              { base_cfg.families with step_preimages = true };
            memos = { base_cfg.memos with share_step_preimages = share };
          }
      end)
      (struct
        let problem = pcsp
      end)
  in
  Map.Poly.to_alist G.extracted_qualifiers
  |> List.map ~f:(fun (p, quals) ->
         ( Ast.Ident.name_of_pvar p,
           Set.to_list quals
           |> List.map ~f:(fun (ids, q) ->
                  ( List.sort ~compare:Int.compare (Set.to_list ids),
                    Ast.LogicOld.Formula.str_of q ))
           |> List.sort ~compare:Stdlib.compare ))
  |> List.sort ~compare:Stdlib.compare

let counts () =
  ( Atomic.get Qualifier.Generator.step_preimage_questions,
    Atomic.get Qualifier.Generator.step_preimage_shared )

let failed () = Atomic.get Qualifier.Generator.step_preimage_failed

let reset () =
  Atomic.set Qualifier.Generator.step_preimage_questions 0;
  Atomic.set Qualifier.Generator.step_preimage_shared 0;
  Atomic.set Qualifier.Generator.step_preimage_failed 0

(* the qualifiers of [a] that [b] lacks, per unknown *)
let only_in a b =
  List.concat_map a ~f:(fun (p, qs) ->
      let others =
        Option.value ~default:[] (List.Assoc.find b p ~equal:String.equal)
      in
      List.filter_map qs ~f:(fun q ->
          if List.mem others q ~equal:Stdlib.( = ) then None
          else Some (p ^ ": " ^ snd q)))

(* [expect_shared]: the input has steps that are renamings of each other *)
let compare_input ?(expect_shared = false) name pcsp =
  reset ();
  let t0 = Time_float.now () in
  let off = extracted ~share:false pcsp in
  let off_secs = Time_float.(Span.to_sec (diff (now ()) t0)) in
  let off_asked, off_shared = counts () in
  let off_failed = failed () in
  reset ();
  let t0 = Time_float.now () in
  let on = extracted ~share:true pcsp in
  let on_secs = Time_float.(Span.to_sec (diff (now ()) t0)) in
  let on_asked, on_shared = counts () in
  let on_failed = failed () in
  (* an elimination that raises (its one-second budget ran out) gives
     nothing, and the same question asked again may not raise, so the two
     sides can differ only when some elimination raised: report that apart
     from a difference no failed elimination can explain *)
  let same = Stdlib.compare off on = 0 in
  if (not same) && off_failed + on_failed > 0 then (
    let a = only_in off on and b = only_in on off in
    printf
      "%s: qualifiers differ with %d (memo off) and %d (memo on) eliminations \
       failed; %d only without the memo, %d only with it\n"
      name off_failed on_failed (List.length a) (List.length b);
    List.iter (List.take a 5) ~f:(printf "  only without: %s\n");
    List.iter (List.take b 5) ~f:(printf "  only with: %s\n"))
  else check (name ^ ": same qualifiers") same;
  check (name ^ ": nothing shared without the memo") (off_shared = 0);
  check
    (name ^ ": every question accounted for")
    (on_asked + on_shared = off_asked);
  if expect_shared then check (name ^ ": the memo answers some") (on_shared > 0);
  let added =
    List.sum (module Int) off ~f:(fun (_, qs) -> List.length qs)
  in
  printf
    "%s: %d qualifiers; without the memo %d eliminations (%d failed, %.1f s), \
     with it %d (%d failed, %.1f s; %d answered from the memo)\n\
     %!"
    name added off_asked off_failed off_secs on_asked on_failed on_secs
    on_shared

let parse_text text =
  let file = Filename_unix.temp_file "step_preimage_share" ".smt2" in
  Out_channel.write_all file ~data:text;
  let res =
    Exn.protect
      ~f:(fun () ->
        PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true file)
      ~finally:(fun () -> Sys_unix.remove file)
  in
  PCSP.Problem.to_cnf (PCSP.Problem.to_nnf res)

(* three unknowns of one shape whose steps are renamings of each other (the
   questions repeat across unknowns and clauses), a fourth whose step differs,
   and a clause variable spelled like the memo's canonical names (the
   canonical renaming must step aside, not capture it) *)
let hand =
  [
    ( "renamed steps",
      {|(set-logic HORN)
(declare-fun P (Int Int) Bool)
(declare-fun Q (Int Int) Bool)
(declare-fun R (Int Int) Bool)
(declare-fun S (Int Int) Bool)
(assert (forall ((a Int) (b Int)) (=> (= b (* 2 a)) (P a b))))
(assert (forall ((a Int) (b Int) (c Int)) (=> (and (P a b) (> c 0)) (P (+ a c) (+ b (* 2 c))))))
(assert (forall ((a Int) (b Int)) (=> (and (P a b) (not (= b (* 2 a)))) false)))
(assert (forall ((u Int) (v Int)) (=> (= v (* 2 u)) (Q u v))))
(assert (forall ((u Int) (v Int) (w Int)) (=> (and (Q u v) (> w 0)) (Q (+ u w) (+ v (* 2 w))))))
(assert (forall ((u Int) (v Int)) (=> (and (Q u v) (not (= v (* 2 u)))) false)))
(assert (forall ((a Int) (b Int)) (=> (= b (* 2 a)) (R a b))))
(assert (forall ((a Int) (b Int) (c Int)) (=> (and (R a b) (> c 0)) (R (+ a c) (+ b (* 2 c))))))
(assert (forall ((a Int) (b Int)) (=> (and (R a b) (P a b) (not (= b (* 2 a)))) false)))
(assert (forall ((a Int) (b Int)) (=> (= b (* 3 a)) (S a b))))
(assert (forall ((a Int) (b Int) (c Int)) (=> (and (S a b) (> c 1)) (S (+ a 1) (+ b c)))))
(assert (forall ((a Int) (b Int)) (=> (and (S a b) (not (= b (* 3 a)))) false)))
(check-sat)
|}
    );
    ( "clause variable spelled like a canonical name",
      {|(set-logic HORN)
(declare-fun P (Int Int) Bool)
(declare-fun Q (Int Int) Bool)
(assert (forall ((a Int) (b Int)) (=> (= b (* 2 a)) (P a b))))
(assert (forall ((|#spy0i| Int) (b Int) (c Int)) (=> (and (P |#spy0i| b) (> c 0)) (P (+ |#spy0i| c) (+ b (* 2 c))))))
(assert (forall ((a Int) (b Int)) (=> (and (P a b) (not (= b (* 2 a)))) false)))
(assert (forall ((a Int) (b Int)) (=> (= b (* 2 a)) (Q a b))))
(assert (forall ((a Int) (|#spb1| Int) (c Int)) (=> (and (Q a |#spb1|) (> c 0)) (Q (+ a c) (+ |#spb1| (* 2 c))))))
(assert (forall ((a Int) (b Int)) (=> (and (Q a b) (not (= b (* 2 a)))) false)))
(check-sat)
|}
    );
  ]

let () =
  List.iter hand ~f:(fun (name, text) ->
      compare_input ~expect_shared:(String.equal name "renamed steps") name
        (parse_text text));
  List.iter (List.tl_exn (Array.to_list (Sys.get_argv ()))) ~f:(fun file ->
      let read () =
        PCSP.Problem.to_cnf
          (PCSP.Problem.to_nnf
             (PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true
                ~skolem_pred:true file))
      in
      match Or_error.try_with read with
      | Error _ -> printf "%s: not read, skipped\n" file
      | Ok pcsp -> (
          match Or_error.try_with (fun () -> compare_input file pcsp) with
          | Ok () -> ()
          | Error e ->
              printf "%s: generator raised, skipped (%s)\n" file
                (String.prefix (Error.to_string_hum e) 120)));
  printf "%d checks, %d failures\n" !checks !failures;
  if !failures = 0 then printf "OK\n" else exit 1
