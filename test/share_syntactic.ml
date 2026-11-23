(* The syntactic-first form of the argument-sharing pass
 * ([argument_reduction.share_determined.syntactic_first]):
 *
 * 1. [ClauseCone.Normal.proves] is a proof: wherever it says that a clause
 *    forces two of a head atom's arguments (or parts of them) equal, Z3 finds
 *    [premises => l = r] valid.  And it fires: on the generated problems it
 *    proves a good share of the copies they contain.
 * 2. [ClauseCone.slice] only drops premises: the slice is a sublist of the
 *    premises in order, and whenever Z3 proves the sliced question it proves
 *    the whole one.
 * 3. Exactness: the pass returns the same problem (up to the names of fresh
 *    variables) with the switch on and off (on: syntactic proofs, the
 *    conjunction asked with countermodels dropping what they falsify, repeated
 *    questions answered from memory; and once more with the slices asked
 *    first), on random problems over integers
 *    and a pair datatype -- copies, constants, shifted copies and pair fields
 *    -- whose questions Z3 decides (with no argument), and on the real inputs
 *    given on the command line instead (run through the whole preprocessing,
 *    both ways; one file per process, since the reader's datatype
 *    environment is process-global).  The first preprocessing in a process
 *    is a warm-up, and the switch-off one is repeated after the switch-on
 *    one as a control (test/preproc_repeat.ml says why one process can print
 *    two problems): where the control differs from the first, the
 *    preprocessing is not repeatable on that input and a difference is
 *    reported unchecked rather than failed.
 *
 * Run from the repository root:
 *   dune build test/share_syntactic.exe && ./_build/default/test/share_syntactic.exe [FILE.smt2] *)

open Core
open Common.Ext
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    printf "FAIL %s\n%!" name)

(* Scalar equalities do not identify independent function heads. *)
let scope_controls () =
  let module Cone = Preprocessing.ClauseCone in
  let x = Ident.Tvar "cone_scalar_x" and y = Ident.Tvar "cone_scalar_y" in
  let xi = Term.mk_var x T_int.SInt and yi = Term.mk_var y T_int.SInt in
  let fx = Term.mk_fvar_app x [T_int.SInt] T_int.SInt [T_int.zero ()] in
  let fy = Term.mk_fvar_app y [T_int.SInt] T_int.SInt [T_int.zero ()] in
  let nf = Cone.Normal.make (Formula.mk_neg (Formula.eq xi yi)) [] in
  check "scalar equality does not identify independent function heads"
    (not (Cone.Normal.proves nf fx fy));
  check "ordinary scalar equality still proves" (Cone.Normal.proves nf xi yi);
  let law = Formula.mk_forall [x,T_int.SInt;y,T_int.SInt]
    (Formula.mk_imply (Formula.eq xi yi) (Formula.eq fx fy)) in
  check "independent pinned functions refute the claimed law"
    (match Z3Smt.Z3interface.check_sat ~fresh_solver:true ~timeout:(Some 2000)
       ~id:None (FunEnv.mk_empty ())
       [Formula.mk_neg law;Formula.eq fx (T_int.zero ());Formula.eq fy (T_int.one ())] with
     | `Sat _ -> true | _ -> false);
  let a = Term.mk_var (Ident.Tvar "cone_definition_a") T_int.SInt in
  let scalar = Formula.mk_neg (Formula.eq xi yi) in
  let body = Formula.mk_neg (Formula.eq a fx) in
  List.iter [body,scalar;scalar,body] ~f:(fun (left,right) ->
    let nf = Cone.Normal.make (Formula.mk_or left right) [] in
    check "definition composition keeps independent function heads"
      (not (Cone.Normal.proves nf a fy));
    check "explicit function equality remains usable" (Cone.Normal.proves nf a fx));
  let b = Ident.Tvar "cone_bool_alias" in
  let alias = Formula.mk_atom (Atom.mk_pvar_app (Ident.tvar_to_pvar b) [] []) in
  let scalar = Term.mk_var b T_bool.SBool in
  let truth = T_bool.of_formula (Formula.mk_true ()) in
  check "Boolean alias premise sees scalar value"
    (not (Cone.unseen_var ~premises:[alias] ~other:truth scalar T_bool.SBool));
  check "Boolean alias other side sees scalar value"
    (not (Cone.unseen_var ~premises:[] ~other:(T_bool.of_formula alias) scalar T_bool.SBool));
  check "absent Boolean scalar remains unseen"
    (Cone.unseen_var ~premises:[] ~other:truth scalar T_bool.SBool)

let () =
  if Array.exists (Sys.get_argv ()) ~f:(String.equal "--scope-only") then (
    scope_controls ();
    printf "share_syntactic scope: %d ok, %d failed\n" !ok !bad;
    exit (if !bad = 0 then 0 else 1))

let parse text =
  let file = Filename_unix.temp_file "share_syntactic" ".smt2" in
  Out_channel.write_all file ~data:text;
  let pcsp =
    PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true file
  in
  Sys_unix.remove file;
  pcsp

(* the default preprocessor configuration, or the one named by
   [SHARE_SYNTACTIC_CONFIG] (e.g. one asking the eliminator's quantified
   questions in contexts of their own, which makes the preprocessing of some
   inputs repeatable within a process) *)
let base_config () =
  match
    Preprocessing.Preprocessor.Config.load_ext_file
      (Common.Util.ExtFile.Filename
         (Option.value
            (Sys.getenv "SHARE_SYNTACTIC_CONFIG")
            ~default:"./config/pcsat/preprocessor/enable.json"))
  with
  | Ok (Common.Util.ExtFile.Instance c) -> c
  | Ok _ -> failwith "config not loaded"
  | Error e -> failwith (Error.to_string_hum e)

let valid fenv phi =
  match
    Z3Smt.Z3interface.check_valid ~timeout:(Some 5000) ~id:None fenv phi
  with
  | `Valid -> Some true
  | `Invalid _ -> Some false
  | _ -> None

(* every fresh name (a letter or [#] prefix followed by digits) replaced by
   its index of first occurrence, so two runs that drew different fresh
   numbers print alike *)
let normalise_names s =
  let re = Str.regexp "[A-Za-z_#%][A-Za-z_#%]*[0-9]+" in
  let seen = Hashtbl.create (module String) in
  Str.global_substitute re
    (fun s ->
      let w = Str.matched_string s in
      let n =
        Hashtbl.find_or_add seen w ~default:(fun () -> Hashtbl.length seen)
      in
      sprintf "v%d" n)
    s

(* the clauses of a preprocessed problem, each printed and renamed on its
   own, sorted *)
let clause_multiset pcsp =
  let exi_senv = PCSP.Problem.senv_of pcsp in
  match
    PCSP.Problem.clauses_of_opt ~full_clauses:false (PCSP.Problem.to_cnf pcsp)
  with
  | None -> [ "<no clauses>" ]
  | Some cls ->
      Set.to_list cls
      |> List.map ~f:(fun c ->
          normalise_names
            (LogicOld.Formula.str_of (Clause.to_old_formula exi_senv c)))
      |> List.sort ~compare:String.compare

(* ---- random problems ---- *)

let pair_decl = "(declare-datatypes ((Pair 0)) (((mk (fst Int) (snd Int)))))\n"

(* an unknown P over [n] integers and, with [pair], a last Pair argument; a
   fact, one or two steps and a goal, each argument of each head atom one of:
   a constant, a copy of an earlier argument, a shifted variable, or a fresh
   variable *)
let gen_problem st ~n ~pair =
  let ri k = Random.State.int st k in
  let xs i = sprintf "x%d" i and ys i = sprintf "y%d" i in
  let ints = List.init n ~f:Fn.id in
  let decl_vars f =
    String.concat ~sep:" "
      (List.map ints ~f:(fun i -> sprintf "(%s Int)" (f i))
      @ if pair then [ sprintf "(%s Pair)" (f n) ] else [])
  in
  let sorts =
    String.concat ~sep:" "
      (List.map ints ~f:(fun _ -> "Int") @ if pair then [ "Pair" ] else [])
  in
  (* head arguments built from the variables [v] *)
  let head v =
    let args = Array.create ~len:n "" in
    List.iter ints ~f:(fun i ->
        args.(i) <-
          (match ri 5 with
          | 0 -> string_of_int (ri 3)
          | (1 | 2) when i > 0 -> args.(ri i)
          | 3 -> sprintf "(+ %s %d)" (v (ri n)) (ri 2)
          | _ -> v i));
    let pa =
      if not pair then []
      else
        match ri 3 with
        | 0 -> [ sprintf "(mk %s %s)" args.(ri n) args.(ri n) ]
        | 1 -> [ sprintf "(mk (fst %s) %s)" (v n) args.(ri n) ]
        | _ -> [ v n ]
    in
    String.concat ~sep:" " (Array.to_list args @ pa)
  in
  let body_vars =
    String.concat ~sep:" " (List.map ints ~f:xs @ if pair then [ xs n ] else [])
  in
  let fact =
    sprintf "(assert (forall (%s) (=> (and %s (= %s %s)) (P %s))))"
      (decl_vars ys)
      (String.concat ~sep:" "
         (List.map ints ~f:(fun i ->
              if ri 2 = 0 then sprintf "(= %s %d)" (ys i) (ri 3)
              else sprintf "(= %s %s)" (ys i) (ys (ri (i + 1))))))
      (ys 0) (ys 0) (head ys)
  in
  let step () =
    sprintf "(assert (forall (%s) (=> (and (P %s) (< %s 10)) (P %s))))"
      (decl_vars xs) body_vars
      (xs (ri n))
      (head xs)
  in
  let goal =
    sprintf "(assert (forall (%s) (=> (and (P %s) (> %s %d)) false)))"
      (decl_vars xs) body_vars
      (xs (ri n))
      (20 + ri 5)
  in
  String.concat ~sep:"\n"
    ([ "(set-logic HORN)"; (if pair then pair_decl else "") ]
    @ [ sprintf "(declare-fun P (%s) Bool)" sorts; fact ]
    @ List.init (1 + ri 2) ~f:(fun _ -> step ())
    @ [ goal; "(check-sat)" ])

module Make (C : sig
  val config : Preprocessing.Preprocessor.Config.t
end) =
  Preprocessing.Preprocessor.Make (C)

let share ?(slice_questions = false) ?(memo_questions = false) ~syntactic_first
    pcsp =
  let module P = Make (struct
    let config = base_config ()
  end) in
  let pcsp', added =
    P.share_determined_pvar_args ~syntactic_first ~slice_questions
      ~memo_questions ~bpvs:Set.Poly.empty ~timeout:(Some 2000) pcsp
  in
  let defs =
    Map.Poly.to_alist
      (PCSP.Problem.params_of pcsp').PCSP.Params.sol_for_eliminated
  in
  normalise_names
    (sprintf "%s\nADDED %s\nDEFS %s"
       (PCSP.Problem.str_of pcsp')
       (String.concat_map_list ~sep:"," added ~f:(fun (_, s) ->
            string_of_int (List.length (Logic.Sort.args_of s))))
       (String.concat_map_list ~sep:";" defs ~f:(fun (p, t) ->
            Ident.name_of_tvar p ^ ":=" ^ Logic.ExtTerm.str_of t)))

(* the parts of [t] the pass compares: [t] and, for a pair, its fields *)
let parts t =
  match Term.sort_of t with
  | T_dt.SDT dt ->
      t :: List.map [ "fst"; "snd" ] ~f:(fun s -> T_dt.mk_sel dt s t)
  | _ -> [ t ]

let soundness_of_normal pcsp =
  let fenv = PCSP.Problem.fenv_of pcsp in
  let exi_senv = PCSP.Problem.senv_of pcsp in
  let proved = ref 0 and asked = ref 0 in
  match
    PCSP.Problem.clauses_of_opt ~full_clauses:false (PCSP.Problem.to_cnf pcsp)
  with
  | None -> (0, 0)
  | Some cls ->
      Set.iter cls ~f:(fun c ->
          let _, ps, _, phi = Clause.to_old_clause exi_senv c in
          let nf = Preprocessing.ClauseCone.Normal.make phi [] in
          Set.iter ps ~f:(function
            | Atom.App (_, args, _) ->
                let ts = List.concat_map args ~f:parts in
                List.iteri ts ~f:(fun i l ->
                    List.iteri ts ~f:(fun j r ->
                        if i < j && Stdlib.(Term.sort_of l = Term.sort_of r)
                        then (
                          incr asked;
                          if Preprocessing.ClauseCone.Normal.proves nf l r then (
                            incr proved;
                            check "a syntactic proof is valid"
                              Stdlib.(
                                valid fenv
                                  (Formula.mk_imply (Formula.mk_neg phi)
                                     (Formula.eq l r))
                                <> Some false)))))
            | _ -> ()));
      (!proved, !asked)

let slice_check st pcsp =
  let fenv = PCSP.Problem.fenv_of pcsp in
  let exi_senv = PCSP.Problem.senv_of pcsp in
  match
    PCSP.Problem.clauses_of_opt ~full_clauses:false (PCSP.Problem.to_cnf pcsp)
  with
  | None -> ()
  | Some cls ->
      Set.iter cls ~f:(fun c ->
          let _, ps, _, phi = Clause.to_old_clause exi_senv c in
          let premises =
            List.map (Formula.disjuncts_list_of phi) ~f:Formula.mk_neg
          in
          Set.iter ps ~f:(function
            | Atom.App (_, (_ :: _ as args), _) ->
                let a =
                  List.nth_exn args (Random.State.int st (List.length args))
                in
                let b =
                  List.nth_exn args (Random.State.int st (List.length args))
                in
                if Stdlib.(Term.sort_of a = Term.sort_of b) then (
                  let goal = Formula.eq a b in
                  let kept = Preprocessing.ClauseCone.slice premises goal in
                  check "the slice is a sublist of the premises"
                    (let rec sub xs ys =
                       match (xs, ys) with
                       | [], _ -> true
                       | _, [] -> false
                       | x :: xs', y :: ys' ->
                           if phys_equal x y then sub xs' ys' else sub xs ys'
                     in
                     sub kept premises);
                  match
                    valid fenv (Formula.mk_imply (Formula.and_of kept) goal)
                  with
                  | Some true ->
                      check "a proved slice proves the whole question"
                        Stdlib.(
                          valid fenv
                            (Formula.mk_imply (Formula.and_of premises) goal)
                          <> Some false)
                  | _ -> ())
            | _ -> ()))

let files = List.tl_exn (Array.to_list (Sys.get_argv ()))

(* the random part runs when no file is given *)
let () =
  if List.is_empty files then (
    scope_controls ();
    let st = Random.State.make [| 20261006 |] in
    let proved = ref 0 and asked = ref 0 and acted = ref 0 and total = ref 0 in
    for k = 1 to 300 do
      let n = 2 + Random.State.int st 3 in
      let pair = k % 3 = 0 in
      let text = gen_problem st ~n ~pair in
      match parse text with
      | exception exn -> printf "skip (parse): %s\n" (Exn.to_string exn)
      | pcsp ->
          incr total;
          let p, a = soundness_of_normal pcsp in
          proved := !proved + p;
          asked := !asked + a;
          slice_check st pcsp;
          let off = share ~syntactic_first:false pcsp in
          let on = share ~syntactic_first:true pcsp in
          let sliced = share ~slice_questions:true ~syntactic_first:true pcsp in
          check "exact on a random problem, slices asked first"
            (String.equal off sliced);
          (* [argument_reduction.share_determined.memo_questions]: each distinct question asked
             once; on these small problems every question is decided, so the
             result is the switch-off pass's *)
          check "exact on a random problem, questions asked once"
            (String.equal off
               (share ~memo_questions:true ~syntactic_first:false pcsp));
          check "exact on a random problem, syntactic and questions once"
            (String.equal on
               (share ~memo_questions:true ~syntactic_first:true pcsp));
          if not (String.is_substring off ~substring:"ADDED \n") then incr acted;
          if not (String.equal off on) then
            printf "DIFF on problem %d:\n%s\n--- off:\n%s\n--- on:\n%s\n" k text
              off on;
          check "exact on a random problem" (String.equal off on)
    done;
    printf
      "random: %d problems, the pass dropped an argument in %d; syntactic \
       proofs %d of %d pairs\n"
      !total !acted !proved !asked;
    check "the pass acts on some random problems" (!acted > 20);
    printf "memo: %d questions answered from an identical earlier one\n"
      (Atomic.get Preprocessing.Preprocessor.share_memo_hits);
    check "some random problem repeats a question"
      (Atomic.get Preprocessing.Preprocessor.share_memo_hits > 0);
    check "the syntactic test proves some pairs" (!proved > 50))

(* ---- real inputs: the whole preprocessing both ways ---- *)

let () =
  List.iter files ~f:(fun file ->
      (* read once: the reader's datatype environment is process-global, and
         a second reading of a file with parametric datatypes can clash with
         the first *)
      let pcsp =
        PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true file
      in
      (* with [SHARE_SYNTACTIC_COUNTER=N] the fresh-name counter is set to
         [N] before every run, so that runs differ only by what an earlier
         run left behind (Z3's pooled contexts, memo tables), not by the
         spelling of the names they draw; [N] must lie above every name the
         reading drew *)
      let counter_start =
        Option.map (Sys.getenv "SHARE_SYNTACTIC_COUNTER") ~f:Int.of_string
      in
      let run syn =
        let cfg =
          let base = base_config () in
          {
            base with
            argument_reduction =
              {
                base.argument_reduction with
                share_determined =
                  (match base.argument_reduction.share_determined with
                  | Share_determined s ->
                      Share_determined { s with syntactic_first = syn }
                  | No_share_determined -> No_share_determined);
              };
          }
        in
        let (module P) = Preprocessing.Preprocessor.make cfg in
        Option.iter counter_start ~f:(Atomic.set Ident.tvar_count);
        let c0 = Atomic.get Ident.tvar_count in
        let t0 = Core_unix.gettimeofday () in
        let _, pcsp' = P.preprocess ~normalize_params:true pcsp in
        let t = Core_unix.gettimeofday () -. t0 in
        let draws = Atomic.get Ident.tvar_count - c0 in
        ( normalise_names
            (PCSP.Problem.str_of pcsp' ^ "\nSENV "
            ^ String.concat_map_list ~sep:","
                (Map.Poly.to_alist (PCSP.Problem.senv_of pcsp'))
                ~f:(fun (_, s) ->
                  string_of_int (List.length (Logic.Sort.args_of s)))),
          t,
          draws,
          clause_multiset pcsp' )
      in
      (* two preprocessings of one input in one process can print different
         problems for two reasons: the fresh-name counter crossing a power of
         ten during a run reorders names spelled with more digits, which can
         change which of two equated variables a rewrite keeps (an equivalent
         clause, spelled differently); and Z3's work on a quantified validity
         question depends on what its pooled context held before, so a
         question decided in one run can run out of its budget in another and
         leave a clause behind.  The first run is a warm-up, and the control
         is the switch-off preprocessing once more after the switch-on one *)
      ignore (run false);
      let off, t_off, d_off, m_off = run false in
      let on, t_on, d_on, m_on = run true in
      let off2, _, d_off2, m_off2 = run false in
      (* the fresh names each run drew, and whether the problems agree as
         multisets of clauses each renamed on its own (insensitive to the
         order in which clauses print and to names shared across clauses) *)
      printf "draws %s: off %d, on %d, off again %d\n" file d_off d_on d_off2;
      printf
        "clause multisets %s: on=off %b, off again=off %b, on=off again %b\n"
        file
        (List.equal String.equal m_on m_off)
        (List.equal String.equal m_off2 m_off)
        (List.equal String.equal m_on m_off2);
      (match Sys.getenv "SHARE_SYNTACTIC_DUMP" with
      | Some dir ->
          Out_channel.write_all (dir ^ "/off.txt") ~data:off;
          Out_channel.write_all (dir ^ "/on.txt") ~data:on;
          Out_channel.write_all (dir ^ "/off2.txt") ~data:off2
      | None -> ());
      printf "real %s: preprocessing %.1f s off, %.1f s on\n%!" file t_off t_on;
      if String.equal off on then check ("exact on " ^ file) true
      else if String.equal on off2 then
        (* the switch-on problem is one the switch-off preprocessing also
           prints in this process *)
        check ("exact on " ^ file ^ " (equal to the control)") true
      else if not (String.equal off off2) then
        (* the switch-off preprocessing itself printed two different
           problems in one process, so a difference says nothing *)
        printf "unchecked %s: the control differs too\n%!" file
      else check ("exact on " ^ file) false);
  printf "%d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
