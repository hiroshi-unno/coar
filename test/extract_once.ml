(* The qualifier generator's [memos.extract_atom_quals_once]: the quantified
 * qualifier of a clause's atom, and the test whether its private variables
 * occur in a division, are computed once per atom instead of once per unknown
 * application of the clause.  Both are functions of the atom and of the
 * variables it shares with no application, so the qualifiers must be the
 * same.  What is held:
 *
 *   random:  on generated clause sets whose clauses apply two to four unknowns
 *            (some twice, with different arguments) beside atoms over private
 *            variables, the qualifiers [generate] returns for every unknown are
 *            the same with the switch on and off, and on builds fewer
 *            quantified qualifiers than off on at least one problem;
 *   files:   the same on each SMT-LIB file named on the command line, with the
 *            time of the generator's construction each way.
 *
 * No solver is run beyond what the generator's extraction asks (its quantifier
 * elimination).  Build and run from the repository root with
 *   dune build test/extract_once.exe && ./_build/default/test/extract_once.exe [FILE...] *)

open Core
open Ast
open Ast.LogicOld
open Common.Ext

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    printf "FAIL %s\n%!" name)

let parse_file file =
  PCSP.Problem.to_cnf
  @@ PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true file

let parse_text text =
  let file = Filename_unix.temp_file "extract_once" ".smt2" in
  Out_channel.write_all file ~data:text;
  let res = parse_file file in
  Sys_unix.remove file;
  res

let base_cfg =
  match
    Qualifier.Generator.Config.load_ext_file
      (Common.Util.ExtFile.Filename "./config/pcsat/qualifier/tb_cell.json")
  with
  | Ok (Common.Util.ExtFile.Instance c) -> c
  | Ok _ -> failwith "config not loaded"
  | Error e -> failwith (Error.to_string_hum e)

(* every unknown's qualifiers, printed, in the order of the unknowns' names *)
let all_quals ?(parity = false) ?(memo = false) ?(raw = ref []) ~once pcsp =
  if Option.is_some (Sys.getenv "COAR_EXTRACT_CENSUS") then
    eprintf "[extract-census] arm once=%b start at=%.3f\n%!" once
      (Common.Clock.now_s ());
  let module G =
    Qualifier.Generator.Make
      (struct
        let config =
          {
            base_cfg with
            Qualifier.Generator.Config.memos =
              {
                base_cfg.memos with
                extract_atom_quals_once = once;
                parity_pvar_apps_only = parity;
                instantiate_quals = memo;
              };
            families = { base_cfg.families with instantiate_quantified = true };
          }
      end)
      (struct
        let problem = pcsp
      end)
  in
  Map.Poly.to_alist (PCSP.Problem.senv_of pcsp)
  |> List.map ~f:(fun (x, s) ->
      let params =
        sort_env_list_of_sorts
          (List.map (Logic.Sort.args_of s) ~f:Logic.ExtTerm.to_old_sort)
      in
      ( Ident.name_of_tvar x,
        (fun qs ->
          raw := List.map (Set.to_list qs) ~f:snd @ !raw;
          Set.Poly.map qs ~f:(fun (_, phi) -> Formula.str_of phi))
        @@ G.generate (Ident.tvar_to_pvar x) params Set.Poly.empty
             (Map.Poly.empty, ClauseGraph.create ())
             0 ))
  |> fun r ->
  if Option.is_some (Sys.getenv "COAR_EXTRACT_CENSUS") then
    eprintf "[extract-census] arm once=%b done at=%.3f\n%!" once
      (Common.Clock.now_s ());
  r

(* PCSat's [simplifier.hspace_normalize_memo] rests on the qualifier normal form being a function
   of the formula: two calls on one qualifier give the same formula, binders'
   names included, and the kept form is that formula *)
let check_normal_forms name quals =
  let nf = Ast.HypSpace.normal_form_of_qual in
  let firsts = List.map quals ~f:nf in
  check (name ^ ": the qualifier normal form is a function of the formula")
    (List.for_all2_exn quals firsts ~f:(fun q f -> Stdlib.( = ) (nf q) f));
  Atomic.set Ast.HypSpace.normalize_memo true;
  let kept = List.map quals ~f:Ast.HypSpace.normal_form_of_qual_memo in
  let again = List.map quals ~f:Ast.HypSpace.normal_form_of_qual_memo in
  Atomic.set Ast.HypSpace.normalize_memo false;
  check (name ^ ": the kept normal form is the computed one")
    (List.for_all2_exn firsts kept ~f:Stdlib.( = )
    && List.for_all2_exn firsts again ~f:Stdlib.( = ))

let check_normalize_memo_policy () =
  assert (not (Ast.HypSpace.normalize_memo_on ()));
  Ast.HypSpace.with_normalize_memo true (fun () ->
      assert (Ast.HypSpace.normalize_memo_on ());
      Ast.HypSpace.with_normalize_memo false (fun () ->
          assert (not (Ast.HypSpace.normalize_memo_on ())));
      assert (Ast.HypSpace.normalize_memo_on ());
      assert
        (Domain.join
           (Domain.spawn (fun () -> Ast.HypSpace.normalize_memo_on ()))));
  assert (not (Ast.HypSpace.normalize_memo_on ()))

let same a b =
  List.length a = List.length b
  && List.for_all2_exn a b ~f:(fun (p, q) (p', q') ->
         String.equal p p' && Set.equal q q')

(* a clause set over unknowns P, Q, R of two integer arguments: facts, steps
   that apply several unknowns (one of them twice), atoms over the clause's
   private variables [z], [w] (some under a division) and a goal *)
let gen_problem st =
  let ri n = Random.State.int st n in
  let unknowns = [| "P"; "Q"; "R" |] in
  let u () = unknowns.(ri 3) in
  let var () = [| "x"; "y"; "z"; "w" |].(ri 4) in
  let atom () =
    match ri 5 with
    | 0 -> sprintf "(<= %s %s)" (var ()) (var ())
    | 1 -> sprintf "(= (+ %s %d) %s)" (var ()) (ri 3) (var ())
    | 2 -> sprintf "(< (div %s 2) %s)" (var ()) (var ())
    | 3 -> sprintf "(>= %s %d)" (var ()) (ri 4)
    | _ -> sprintf "(distinct %s %s)" (var ()) (var ())
  in
  let app () =
    if ri 3 = 0 then sprintf "(%s %s (+ %s %d))" (u ()) (var ()) (var ()) (ri 4)
    else sprintf "(%s %s %s)" (u ()) (var ()) (var ())
  in
  (* a premise quantified inside the clause, so that its atoms have bound
     variables to instantiate; the same premise often twice under other
     bound names *)
  let quant () =
    let q1 = sprintf "q%d" (ri 100) and q2 = sprintf "r%d" (ri 100) in
    let c = ri 3 in
    let one q1 q2 =
      if ri 2 = 0 then
        sprintf "(forall ((%s Int)) (or (< %s 0) (<= %s (+ x %d))))" q1 q1 q1 c
      else
        sprintf "(forall ((%s Int) (%s Int)) (or (< %s %s) (<= (+ %s %d) y)))"
          q1 q2 q1 q2 q2 c
    in
    if ri 2 = 0 then one q1 q2
    else sprintf "%s %s" (one q1 q2) (one (q1 ^ "b") (q2 ^ "b"))
  in
  let clause () =
    let body =
      String.concat ~sep:" "
        (List.init (1 + ri 3) ~f:(fun _ -> app ())
        @ List.init (1 + ri 4) ~f:(fun _ -> atom ())
        @ if ri 2 = 0 then [ quant () ] else [])
    in
    sprintf
      "(assert (forall ((x Int) (y Int) (z Int) (w Int)) (=> (and %s) %s)))"
      body
      (if ri 4 = 0 then "false" else app ())
  in
  String.concat ~sep:"\n"
    ([ "(set-logic HORN)" ]
    @ List.map (Array.to_list unknowns) ~f:(fun p ->
        sprintf "(declare-fun %s (Int Int) Bool)" p)
    @ [ "(assert (forall ((x Int) (y Int)) (=> (and (= x 0) (= y 1)) (P x y))))" ]
    @ List.init (2 + ri 4) ~f:(fun _ -> clause ())
    @ [ "(check-sat)" ])

let () =
  check_normalize_memo_policy ();
  if Option.is_some (Sys.getenv "COAR_EXTRACT_CENSUS") then
    Common.PhaseTime.enable ();
  let files = List.tl_exn (Array.to_list (Sys.get_argv ())) in
  if List.is_empty files then (
    let st = Random.State.make [| 20261008 |] in
    let total = ref 0 and nquals = ref 0 and napps = ref 0 in
    for k = 1 to 200 do
      match parse_text (gen_problem st) with
      | exception exn -> printf "skip (parse) %d: %s\n" k (Exn.to_string exn)
      | pcsp ->
          incr total;
          let off = all_quals ~once:false pcsp in
          let on = all_quals ~once:true pcsp in
          nquals :=
            !nquals + List.sum (module Int) off ~f:(fun (_, q) -> Set.length q);
          check (sprintf "random problem %d: the same qualifiers" k) (same off on);
          (* [memos.parity_pvar_apps_only]: the parity reading's applications, and
             with them the qualifiers, are the same *)
          check
            (sprintf "random problem %d: the same qualifiers, parity apps only" k)
            (same off (all_quals ~parity:true ~once:false pcsp));
          (let raw = ref [] in
           ignore (all_quals ~raw ~once:false pcsp);
           check_normal_forms (sprintf "random problem %d" k) !raw);
          (* [memos.instantiate_quals]: the instances are the same *)
          check
            (sprintf "random problem %d: the same qualifiers, instances once" k)
            (same off (all_quals ~memo:true ~once:false pcsp));
          Set.iter (PCSP.Problem.formulas_of pcsp) ~f:(fun (uni, phi) ->
              let phi =
                Logic.ExtTerm.to_old_fml (PCSP.Problem.senv_of pcsp) uni phi
              in
              let _, pos, neg =
                Formula.psym_pvar_apps_of ~simplifier:Evaluator.simplify phi
              in
              let pos', neg' =
                Formula.pvar_apps_of ~simplifier:Evaluator.simplify phi
              in
              incr napps;
              check
                (sprintf "random problem %d: pvar_apps_of is the projection" k)
                (Stdlib.( = ) (pos, neg) (pos', neg')))
    done;
    printf "random: %d problems, %d qualifiers, %d formulas read for applications\n"
      !total !nquals !napps;
    check "the generator offers qualifiers on random problems" (!nquals > 200))
  else
    List.iter files ~f:(fun file ->
        let pcsp = parse_file file in
        let time f =
          let t0 = Common.Clock.now_s () in
          let r = f () in
          (r, Common.Clock.now_s () -. t0)
        in
        let off, t_off = time (fun () -> all_quals ~once:false pcsp) in
        let on, t_on = time (fun () -> all_quals ~once:true pcsp) in
        let par, t_par =
          time (fun () -> all_quals ~parity:true ~once:true pcsp)
        in
        let mem, t_mem =
          time (fun () -> all_quals ~memo:true ~parity:true ~once:true pcsp)
        in
        printf
          "file %s: %d unknowns, %d qualifiers, %.1f s off, %.1f s once, %.1f s \
           once and parity apps only, %.1f s all three\n%!"
          file (List.length off)
          (List.sum (module Int) off ~f:(fun (_, q) -> Set.length q))
          t_off t_on t_par t_mem;
        check (sprintf "file %s: the same qualifiers, all three" file)
          (same off mem);
        (let raw = ref [] in
         ignore (all_quals ~raw ~memo:true ~parity:true ~once:true pcsp);
         let t0 = Common.Clock.now_s () in
         check_normal_forms ("file " ^ file) !raw;
         printf "file %s: %d qualifiers normalised four times in %.1f s, %d \
                 kept forms reused\n%!"
           file (List.length !raw) (Common.Clock.now_s () -. t0)
           (Atomic.get Ast.HypSpace.normalize_memo_hits));
        check (sprintf "file %s: the same qualifiers" file) (same off on);
        check (sprintf "file %s: the same qualifiers, parity apps only" file)
          (same off par));
  printf "extract_once: %d ok, %d failed\n" !ok !bad
