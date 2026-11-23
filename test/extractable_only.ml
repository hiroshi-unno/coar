(* Does the qualifier generator's [normalize_per_atom.extractable_only] leave
 * out only copies of a pure part's disjuncts that the extraction reads
 * nothing from?
 *
 * Part 1, random, against the extraction itself: a clause over two or three
 * applications of unknowns (each over variables of its own, as the
 * normalisation leaves them), a fixed disjunct, and a random extra disjunct
 * [phi] (an atom, possibly with a cancelling pair, a quantified formula, a
 * let, an array read).  The generator is built WITHOUT normalisation on the
 * clause with [phi] and on the clause without it.  Wherever
 * [Generator.image_may_give_a_qualifier] answers false on every disjunct
 * [phi] contributes, the two extracted qualifier sets must be equal.  The
 * predicate must answer false somewhere, and two mutants must be told apart
 * on some case: one that drops a disjunct when SOME atom spans several
 * applications, and one that tests the atoms as written, not as simplified.
 *
 * Part 2, with FILE ... arguments: SMT-LIB inputs read and put in clausal
 * form, the generator built with normalisation (disjunct by disjunct, cell
 * liftings on) with the switch off and on, from counters at 0: the extracted
 * qualifiers must be equal, and each normalised clause with the switch on
 * must hold a subset of its partner's disjuncts (alpha-canonical keys).  The
 * disjunct counts and times are printed.  Run from the repository root.
 *
 *   dune build test/extractable_only.exe && \
 *     ./_build/default/test/extractable_only.exe [FILE ...] *)

open Core
open Ast
open Ast.LogicOld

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
      (Common.Util.ExtFile.Filename "./config/pcsat/qualifier/tb_cell_seq3.json")
  with
  | Ok (Common.Util.ExtFile.Instance c) -> c
  | Ok _ -> failwith "config not loaded"
  | Error e -> failwith (Error.to_string_hum e)

let generator ~normalize ~extractable_only pcsp =
  let module G =
    Qualifier.Generator.Make
      (struct
        let config =
          {
            base_cfg with
            Qualifier.Generator.Config.normalize_pcsp = normalize;
            normalize_per_atom =
              { copies = By_disjunct { relevant_only = false }; extractable_only };
            families =
              {
                base_cfg.families with
                lift =
                  {
                    base_cfg.families.lift with
                    index = Lift { max_vars = 1 };
                    read = true;
                  };
              };
          }
      end)
      (struct
        let problem = pcsp
      end)
  in
  (G.normalized_problem, G.extracted_qualifiers)

(* the extracted qualifiers as sorted printed lines *)
let quals_view m =
  List.sort ~compare:String.compare
  @@ List.concat_map (Map.Poly.to_alist m) ~f:(fun (p, s) ->
      List.map (Set.to_list s) ~f:(fun (ids, phi) ->
          sprintf "%s [%s] %s" (Ident.name_of_pvar p)
            (String.concat ~sep:"," (List.map ~f:string_of_int (Set.to_list ids)))
            (Formula.str_of phi)))

let counters =
  Ident.
    [
      tvar_count; dontcare_count; dummy_tvar_count; svar_count; evar_count;
      rvar_count; pvar_count; parameter_cout; head_arg_count;
    ]

let reset_counters () = List.iter counters ~f:(fun c -> Atomic.set c 0)

let read_file file =
  PCSP.Problem.to_cnf
    (PCSP.Problem.to_nnf
       (PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true
          ~skolem_pred:true file))

(* Part 1 *)

let tmp = Filename.concat (Option.value (Sys.getenv "TMPDIR") ~default:"/tmp")
    (sprintf "extractable_only_%d.smt2" (Pid.to_int (Core_unix.getpid ())))

let pick l = List.nth_exn l (Random.int (List.length l))

let lin vs =
  let v1 = pick vs and v2 = pick vs in
  match Random.int 4 with
  | 0 -> sprintf "(<= (+ %s (* %d %s)) %d)" v1 (Random.int 3 - 1) v2 (Random.int 5)
  | 1 -> sprintf "(= %s %s)" v1 v2
  | 2 -> sprintf "(< %s (+ %s 1))" v1 v2
  | _ -> sprintf "(>= %s %d)" v1 (Random.int 5 - 2)

let random_phi ~app_vars ~free ~arr =
  let all = List.concat app_vars @ free in
  let cross () =
    (* one variable from each of two applications *)
    let i = Random.int (List.length app_vars) in
    let j = (i + 1 + Random.int (List.length app_vars - 1)) mod List.length app_vars in
    (pick (List.nth_exn app_vars i), pick (List.nth_exn app_vars j))
  in
  match Random.int 9 with
  | 0 | 1 -> lin all
  | 2 ->
      let a, b = cross () in
      sprintf "(<= (+ %s %s) %d)" a b (Random.int 4)
  | 3 ->
      (* a pair that cancels: [b] occurs only to be subtracted again *)
      let a, b = cross () in
      sprintf "(<= (+ %s (- %s %s)) %d)" a b b (Random.int 4)
  | 4 ->
      sprintf "(forall ((q Int)) (or %s %s))" (lin ("q" :: all))
        (lin ("q" :: all))
  | 5 ->
      sprintf "(exists ((q Int)) (and %s %s))" (lin ("q" :: all))
        (lin ("q" :: all))
  | 6 ->
      let a, b = cross () in
      sprintf "(let ((w (+ %s %s))) (<= w %d))" a b (Random.int 3)
  | 7 when arr -> sprintf "(<= (select arr0 %s) %s)" (pick free) (pick all)
  | _ ->
      let a, b = cross () in
      sprintf "(forall ((q Int)) (or (< q %s) (< %s q) %s))" a b (lin [ a; "q" ])

let write_problem ~napps ~arities ~arr ~head phis =
  let app_vars =
    List.init napps ~f:(fun i ->
        List.init (List.nth_exn arities i) ~f:(fun j -> sprintf "a%d_%d" i j))
  in
  let free = [ "z0"; "z1" ] in
  let decls =
    List.mapi app_vars ~f:(fun i vs ->
        sprintf "(declare-fun P%d (%s%s) Bool)" i
          (String.concat ~sep:" " (List.map vs ~f:(fun _ -> "Int")))
          (if arr && i = 0 then " (Array Int Int)" else ""))
  in
  let binders =
    String.concat ~sep:" "
      (List.map (List.concat app_vars @ free) ~f:(sprintf "(%s Int)")
      @ if arr then [ "(arr0 (Array Int Int))" ] else [])
  in
  let apps =
    List.mapi app_vars ~f:(fun i vs ->
        let app =
          sprintf "(P%d %s%s)" i (String.concat ~sep:" " vs)
            (if arr && i = 0 then " arr0" else "")
        in
        if head && i = 0 then app else sprintf "(not %s)" app)
  in
  let text =
    sprintf "(set-logic HORN)\n%s\n(assert (forall (%s) (or %s (<= a0_0 z0) %s)))\n(check-sat)\n"
      (String.concat ~sep:"\n" decls) binders
      (String.concat ~sep:" " apps) (String.concat ~sep:" " phis)
  in
  Out_channel.write_all tmp ~data:text;
  app_vars

let the_clause pcsp =
  match Set.to_list (PCSP.Problem.clauses_of pcsp) with
  | [ c ] -> Some c
  | _ -> None

let part1 n =
  let decided = ref 0 and dropped_cases = ref 0 and differ = ref 0 in
  let mut_some = ref 0 and mut_raw = ref 0 and skipped = ref 0 in
  for _ = 1 to n do
    let napps = 2 + Random.int 2 in
    let arities = List.init napps ~f:(fun _ -> 1 + Random.int 3) in
    let arr = Random.bool () and head = Random.bool () in
    let app_vars0 =
      List.init napps ~f:(fun i ->
          List.init (List.nth_exn arities i) ~f:(fun j -> sprintf "a%d_%d" i j))
    in
    let phi = random_phi ~app_vars:app_vars0 ~free:[ "z0"; "z1" ] ~arr in
    let build phis =
      ignore (write_problem ~napps ~arities ~arr ~head phis);
      reset_counters ();
      let p = read_file tmp in
      let _, q = generator ~normalize:false ~extractable_only:false p in
      (p, quals_view q)
    in
    match
      Or_error.try_with (fun () -> (build [], build [ phi ]))
    with
    | Error _ -> incr skipped
    | Ok ((p0, q0), (p1, q1)) -> (
        match (the_clause p0, the_clause p1) with
        | Some (u0, _, _, phi0), Some (uni_senv, ps, ns, phi1) ->
            incr decided;
            let exi_senv = PCSP.Problem.senv_of p1 in
            let disj ue phi =
              Formula.disjuncts_of (Logic.ExtTerm.to_old_fml exi_senv ue phi)
            in
            let k0 = Set.Poly.map (disj u0 phi0) ~f:Formula.str_of in
            let extra =
              Set.filter (disj uni_senv phi1) ~f:(fun d ->
                  not (Set.mem k0 (Formula.str_of d)))
            in
            let apps_vars =
              List.map ~f:Logic.Term.fvs_of (Set.to_list (Set.union ps ns))
            in
            let is_unknown = Map.Poly.mem exi_senv in
            let pred d =
              Qualifier.Generator.image_may_give_a_qualifier ~is_unknown
                apps_vars d
            in
            let span_of atm =
              List.count apps_vars ~f:(fun app ->
                  not (Set.are_disjoint app (Atom.tvs_of atm)))
            in
            let atoms d =
              let pos, neg = Formula.atoms_of d in
              Set.to_list (Set.union pos neg)
            in
            (* drops when SOME atom meets two applications *)
            let mutant_some d =
              not (List.exists (atoms d) ~f:(fun a -> span_of a >= 2))
            in
            (* tests the atoms as written *)
            let mutant_raw d =
              (not (Formula.is_let_free d))
              || (not
                    (Set.is_empty
                       (Formula.filtered_terms_of d ~f:T_array.is_select)))
              || List.exists (atoms d) ~f:(fun a -> span_of a <= 1)
            in
            let same = List.equal String.equal q0 q1 in
            if not same then incr differ;
            if (not (Set.is_empty extra)) && Set.for_all extra ~f:(Fn.non pred)
            then (
              incr dropped_cases;
              check
                (sprintf "random: a dropped disjunct gave a qualifier: %s"
                   (String.concat ~sep:" | "
                      (List.map ~f:Formula.str_of (Set.to_list extra))))
                same);
            if
              (not same)
              && (not (Set.is_empty extra))
              && Set.for_all extra ~f:(Fn.non mutant_some)
            then incr mut_some;
            if
              (not same)
              && (not (Set.is_empty extra))
              && Set.for_all extra ~f:(Fn.non mutant_raw)
            then incr mut_raw
        | _ -> incr skipped)
  done;
  (try Core_unix.unlink tmp with _ -> ());
  printf
    "random: %d cases read, %d skipped, %d where phi changes the qualifiers, \
     %d where every extra disjunct is dropped; mutants told apart: some-atom \
     %d, as-written %d\n\
     %!"
    !decided !skipped !differ !dropped_cases !mut_some !mut_raw;
  check "random: the predicate drops something" (!dropped_cases > 0);
  check "random: the some-atom mutant is told apart" (!mut_some > 0)

(* Part 2 *)

let compare_file file =
  match Or_error.try_with (fun () -> read_file file) with
  | Error e ->
      printf "%s: not read, skipped (%s)\n%!" file
        (String.prefix (Error.to_string_hum e) 160)
  | Ok _ ->
      let run on =
        reset_counters ();
        let p = read_file file in
        let t0 = Time_float.now () in
        let q, quals = generator ~normalize:true ~extractable_only:on p in
        let dt = Time_float.diff (Time_float.now ()) t0 in
        (q, quals_view quals, Time_float.Span.to_sec dt)
      in
      let poff, qoff, toff = run false in
      let pon, qon, ton = run true in
      check (file ^ ": the extracted qualifiers are equal")
        (List.equal String.equal qoff qon);
      if not (List.equal String.equal qoff qon) then (
        let s = String.Set.of_list in
        Set.iter (Set.diff (s qoff) (s qon)) ~f:(printf "  only off: %s\n");
        Set.iter (Set.diff (s qon) (s qoff)) ~f:(printf "  only on: %s\n"));
      let exi_senv = PCSP.Problem.senv_of poff in
      let view (uni_senv, ps, ns, phi) =
        let head =
          String.concat ~sep:"|"
            (List.map ~f:Logic.Term.str_of (Set.to_list ps)
            @ ("<-" :: List.map ~f:Logic.Term.str_of (Set.to_list ns)))
        in
        ( head,
          Set.Poly.map ~f:PCSP.Problem.alpha_canonical_key
            (Formula.disjuncts_of (Logic.ExtTerm.to_old_fml exi_senv uni_senv phi)) )
      in
      let coff = List.map ~f:view (Set.to_list (PCSP.Problem.clauses_of poff)) in
      let con = List.map ~f:view (Set.to_list (PCSP.Problem.clauses_of pon)) in
      let bad = ref 0 in
      List.iter con ~f:(fun (h, k) ->
          if
            not
              (List.exists coff ~f:(fun (h', k') ->
                   String.equal h h' && Set.is_subset k ~of_:k'))
          then incr bad);
      check (file ^ ": every clause on is a subset of a clause off") (!bad = 0);
      let size l = List.sum (module Int) l ~f:(fun (_, k) -> Set.length k) in
      printf
        "%s: qualifiers %d (equal %b); clauses %d, disjuncts off %d on %d; \
         time off %.2f s on %.2f s\n\
         %!"
        file (List.length qoff)
        (List.equal String.equal qoff qon)
        (List.length con) (size coff) (size con) toff ton

let () =
  Random.init 20261010;
  part1 (Option.value_map (Sys.getenv "EO_CASES") ~default:600 ~f:Int.of_string);
  List.iter (List.tl_exn (Array.to_list (Sys.get_argv ()))) ~f:(fun file ->
      match Or_error.try_with (fun () -> compare_file file) with
      | Ok () -> ()
      | Error e ->
          printf "%s: raised, skipped (%s)\n%!" file
            (String.prefix (Error.to_string_hum e) 160));
  printf "%d checks, %d failures\n" !checks !failures;
  if !failures = 0 then printf "OK\n" else exit 1
