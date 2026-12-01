(* Declared candidate atoms: the reader, their survival through preprocessing,
 * and the Houdini-style pre-pass over them.
 *
 * An input declares candidate atoms for an unknown with
 *
 *   (set-info :candidates (P ((x1 S1) ... (xn Sn)) (A1 ... Ak)))
 *
 * which asserts nothing.  What is held:
 *
 *   reader:   the atoms are attached to the unknown they name, over its
 *             parameters (for an unknown with a dependency set, the
 *             dependencies are prepended under their own names); a second
 *             declaration for the same unknown is renamed onto the first; the
 *             clauses read are the same with and without the declaration; and a
 *             malformed declaration (an undeclared unknown, a wrong arity or
 *             sort, an atom over an unknown variable or applying an unknown, a
 *             wrong shape) is refused with a message naming the declaration;
 *   drops:    restricting an entry to the kept positions drops exactly the
 *             atoms that mention a dropped parameter; an argument record is
 *             applied before the sorts are compared, and a sort mismatch gives
 *             nothing, and the atoms it hides are reported as unread; moving
 *             an entry to a new unknown restricts it;
 *   carry:    a dropped argument with a definition (a constant, or a chain of
 *             equalities ending at a kept argument) is substituted into the
 *             atoms, so none is lost, and one without a definition loses
 *             exactly the atoms over it, which are reported; and over
 *             the preprocessor as configured by default, an unknown whose
 *             argument is shared with another keeps every atom, carried onto
 *             the kept argument, and one whose argument is erased keeps just
 *             the atoms over what is left, read at its arity;
 *   houdini:  on a loop whose full conjunction of atoms is not inductive but a
 *             subset is, the pre-pass returns that subset and it satisfies
 *             every clause; where the inductive subset misses the goal it
 *             returns nothing; with no declared atom it returns nothing (all
 *             with the generated candidate classes off).
 *
 * Build and run from the repository root (the validator's and the
 * preprocessor's configuration files are read by relative path) with
 *   dune build test/candidate_atoms.exe && ./_build/default/test/candidate_atoms.exe *)

open Core
open Ast
open Ast.LogicOld
open Common.Ext

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

let parse text =
  let file = Filename_unix.temp_file "candidate_atoms" ".smt2" in
  Out_channel.write_all file ~data:text;
  let res =
    try Ok (PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true file)
    with exn_ -> Error (Exn.to_string exn_)
  in
  Sys_unix.remove file;
  res

let parse_exn text =
  match parse text with Ok p -> p | Error e -> failwith e

let entry pcsp name =
  Map.Poly.find (PCSP.Problem.params_of pcsp).PCSP.Params.candidate_atoms
    (Ident.Tvar name)

let names xs = List.map xs ~f:(fun (x, _) -> Ident.name_of_tvar x)

let loop ?(extra = "") () =
  sprintf
    {|(set-logic HORN)
(declare-fun P (Int Int) Bool)
%s
(assert (forall ((x Int) (y Int)) (=> (and (= x 0) (= y 0)) (P x y))))
(assert (forall ((x Int) (y Int)) (=> (and (P x y) (< x 10)) (P (+ x 1) (+ y 1)))))
(assert (forall ((x Int) (y Int)) (=> (and (P x y) (> x 10)) false)))
(check-sat)
|}
    extra

(* ---- reader ---- *)

let () =
  let p =
    parse_exn
      (loop
         ~extra:
           "(set-info :candidates (P ((a Int) (b Int)) ((>= a 0) (= a b))))\n\
            (set-info :candidates (P ((u Int) (w Int)) ((<= w 10))))\n\
            (set-info :status sat)"
         ())
  in
  match entry p "P" with
  | None -> check "reader: atoms attached to P" false
  | Some (xs, atoms) ->
      check "reader: atoms attached to P" true;
      check "reader: over P's two parameters, the first declaration's names"
        (List.equal String.equal (names xs) [ "a"; "b" ]);
      check "reader: three atoms, the second declaration renamed onto the first"
        (List.length atoms = 3
        && List.for_all atoms ~f:(fun phi ->
               Set.is_subset
                 (Set.Poly.map (Formula.tvs_of phi) ~f:Ident.name_of_tvar)
                 ~of_:(Set.Poly.of_list [ "a"; "b" ])));
      let plain = parse_exn (loop ()) in
      (* the two parses draw fresh names from one counter, so each clause is
         compared with its generated names numbered by first occurrence *)
      let canon str =
        let seen = Hashtbl.create (module String) in
        let buf = Buffer.create (String.length str) in
        let n = String.length str in
        let rec go i =
          if i >= n then ()
          else if String.is_substring_at str ~pos:i ~substring:"#tvar" then (
            let j = ref (i + 5) in
            while !j < n && Char.is_digit str.[!j] do
              incr j
            done;
            let name = String.sub str ~pos:i ~len:(!j - i) in
            let k =
              Hashtbl.find_or_add seen name ~default:(fun () -> Hashtbl.length seen)
            in
            Buffer.add_string buf (sprintf "#v%d" k);
            go !j)
          else (
            Buffer.add_char buf str.[i];
            go (i + 1))
        in
        go 0;
        Buffer.contents buf
      in
      let shown pcsp =
        List.sort ~compare:String.compare
        @@ List.map (Set.to_list (PCSP.Problem.formulas_of pcsp))
             ~f:(fun (senv, t) ->
               canon @@ Formula.str_of
               @@ Logic.ExtTerm.to_old_fml (PCSP.Problem.senv_of pcsp) senv t)
      in
      List.iter2_exn (shown p) (shown plain) ~f:(fun x y ->
          if not (String.equal x y) then printf "  %s\n  %s\n" x y);
      check "reader: the clauses are those read without the declaration"
        (List.equal String.equal (shown p) (shown plain));
      check "reader: no entry without a declaration" (Option.is_none (entry plain "P"))

let () =
  let p =
    parse_exn
      {|(set-logic QHORN)
(declare-forall-fun f (Int) Bool)
(declare-dep-exists-fun P (f) (Int) Bool)
(set-info :candidates (P ((x Int)) ((f x) (>= x 0))))
(assert (forall ((x Int)) (=> (and (= x 0) (f x)) (P x))))
(check-sat)
|}
  in
  match entry p "P" with
  | Some (xs, atoms) ->
      check "reader: a dependency is prepended under its own name"
        (List.equal String.equal (names xs) [ "f"; "x" ]
        && List.length atoms = 2)
  | None -> check "reader: a dependency is prepended under its own name" false

let refused label decl =
  match parse (loop ~extra:decl ()) with
  | Ok _ -> check ("reader refuses " ^ label) false
  | Error e ->
      check ("reader refuses " ^ label)
        (String.is_substring e ~substring:"[set-info :candidates]")

let () =
  refused "an undeclared unknown" "(set-info :candidates (Q ((a Int)) ((>= a 0))))";
  refused "a wrong arity" "(set-info :candidates (P ((a Int)) ((>= a 0))))";
  refused "a wrong sort"
    "(set-info :candidates (P ((a Int) (b Bool)) ((>= a 0))))";
  refused "an atom over a variable that is no parameter"
    "(set-info :candidates (P ((a Int) (b Int)) ((>= c 0))))";
  refused "an atom applying an unknown"
    "(set-info :candidates (P ((a Int) (b Int)) ((P a b))))";
  refused "a repeated parameter"
    "(set-info :candidates (P ((a Int) (a Int)) ((>= a 0))))";
  refused "a wrong shape" "(set-info :candidates (P (>= a 0)))"

(* a function the input defines ([define-fun-rec]) is not a parameter but is a
   legal symbol of an atom: its definition fixes it in every model *)
let () =
  let text =
    {|(set-logic HORN)
(define-fun-rec cnt ((n Int)) Int (ite (<= n 0) 0 (+ 1 (cnt (- n 1)))))
(declare-fun P (Int Int) Bool)
(set-info :candidates (P ((a Int) (b Int)) ((= b (cnt a)) (>= a 0))))
(assert (forall ((x Int) (y Int)) (=> (and (= x 0) (= y 0)) (P x y))))
(assert (forall ((x Int) (y Int)) (=> (and (P x y) (< x 10)) (P (+ x 1) (+ y 1)))))
(assert (forall ((x Int) (y Int)) (=> (and (P x y) (> x 10)) false)))
(check-sat)
|}
  in
  match parse text with
  | Error e ->
      check ("reader: an atom applying a defined function is accepted (" ^ e ^ ")")
        false
  | Ok p -> (
      match entry p "P" with
      | None -> check "reader: an atom applying a defined function is accepted" false
      | Some (_, atoms) ->
          check "reader: an atom applying a defined function is accepted"
            (List.length atoms = 2))

(* ---- argument drops ---- *)

let a = Ident.Tvar "a" and b = Ident.Tvar "b" and c = Ident.Tvar "c"
let va = Term.mk_var a T_int.SInt
let vb = Term.mk_var b T_int.SInt
let vc = Term.mk_var c T_int.SInt
let zero = T_int.zero ()
let xs3 = [ (a, T_int.SInt); (b, T_int.SInt); (c, T_int.SInt) ]
let atoms3 = [ Formula.geq va zero; Formula.eq va vb; Formula.leq vc zero ]

let () =
  let alpha = Ident.Svar "candidate_alpha" in
  let beta = Ident.Svar "candidate_beta" in
  let poly = Sort.SPoly (Set.Poly.singleton alpha, Sort.SVar alpha) in
  let poly' =
    Sort.SPoly (Set.add Set.Poly.empty alpha, Sort.SVar alpha)
  in
  let other = Sort.SPoly (Set.Poly.singleton beta, Sort.SVar beta) in
  let p = Ident.Tvar "PolyCandidates" in
  let x = Ident.Tvar "poly_x" in
  let y = Ident.Tvar "poly_y" in
  let vx = Term.mk_var x poly in
  let vy = Term.mk_var y poly' in
  let params =
    {
      PCSP.Params.empty with
      candidate_atoms =
        Map.Poly.singleton p ([ (x, poly) ], [ Formula.eq vx vx ]);
      late_candidate_atoms =
        Map.Poly.singleton p ([ (y, poly') ], [ Formula.eq vy vy ]);
    }
  in
  (match PCSP.Params.candidate_atoms_at params p [ poly' ] with
  | Some (xs, atoms) ->
      check "drops: equal independently built SPoly sorts are accepted"
        (List.length xs = 1 && List.length atoms = 2);
      check "drops: an equal SPoly late entry is renamed and merged"
        (List.for_all atoms ~f:(fun phi ->
             Set.equal (Formula.tvs_of phi) (Set.Poly.singleton x)))
  | None ->
      check "drops: equal independently built SPoly sorts are accepted" false;
      check "drops: an equal SPoly late entry is renamed and merged" false);
  check "drops: different SPoly sorts are rejected"
    (Option.is_none (PCSP.Params.candidate_atoms_at params p [ other ]))

let () =
  let xs, atoms =
    PCSP.Params.restrict_candidate_atoms (xs3, atoms3) ~keep:(fun i -> i <> 1)
  in
  check "drops: restricting drops the parameter and the atoms mentioning it"
    (List.equal String.equal (names xs) [ "a"; "c" ]
    && List.length atoms = 2
    && List.for_all atoms ~f:(fun phi -> not (Set.mem (Formula.tvs_of phi) b)))

let () =
  let p = Ident.Tvar "P" in
  let params =
    {
      PCSP.Params.empty with
      candidate_atoms = Map.Poly.singleton p (xs3, atoms3);
      args_record =
        Map.Poly.singleton (Ident.Pvar "P")
          ( [| true; false; true |],
            List.map xs3 ~f:(fun _ -> Logic.IntTerm.SInt) );
    }
  in
  (match
     PCSP.Params.candidate_atoms_at params p [ T_int.SInt; T_int.SInt ]
   with
  | Some (xs, atoms) ->
      check "drops: the argument record is applied before the sorts are compared"
        (List.length xs = 2 && List.length atoms = 2)
  | None ->
      check "drops: the argument record is applied before the sorts are compared"
        false);
  check "drops: a sort mismatch gives nothing"
    (Option.is_none
       (PCSP.Params.candidate_atoms_at params p [ T_int.SInt; T_bool.SBool ]));
  let params' = { params with args_record = Map.Poly.empty } in
  let q = Ident.Tvar "Q" in
  let moved =
    PCSP.Params.move_candidate_atoms params' ~from:p
      ~sorts:[ T_int.SInt; T_int.SInt; T_int.SInt ] ~to_:q ~keep:(fun i -> i = 0)
  in
  check "drops: moving an entry to a new unknown restricts it"
    (match Map.Poly.find moved.candidate_atoms q with
    | Some (xs, atoms) -> List.length xs = 1 && List.length atoms = 1
    | None -> false);
  check "drops: the atoms an argument record hides are reported as unread"
    (List.length
       (PCSP.Params.candidate_atoms_unread_at params p [ T_int.SInt; T_int.SInt ])
     = 1);
  let lost = ref [] in
  let carried =
    PCSP.Params.move_candidate_atoms params' ~from:p
      ~sorts:[ T_int.SInt; T_int.SInt; T_int.SInt ] ~to_:q
      ~keep:(fun i -> i <> 1)
      ~defs:(fun _ -> [ (1, T_int.from_int 5) ])
      ~on_lost:(fun l -> lost := l)
  in
  check "carry: a dropped constant argument is substituted, no atom lost"
    (List.is_empty !lost
    &&
    match Map.Poly.find carried.candidate_atoms q with
    | Some (xs, atoms) ->
        List.length xs = 2
        && List.length atoms = 3
        && List.for_all atoms ~f:(fun phi -> not (Set.mem (Formula.tvs_of phi) b))
    | None -> false)

let () =
  (* b := c and c := a: the chain is followed to the kept argument *)
  let (xs, atoms), lost =
    PCSP.Params.carry_candidate_atoms (xs3, atoms3) ~keep:(fun i -> i = 0)
      ~defs:(fun ys -> [ (1, List.nth_exn ys 2); (2, List.nth_exn ys 0) ])
  in
  check "carry: chained definitions reach the kept argument"
    (List.is_empty lost
    && List.equal String.equal (names xs) [ "a" ]
    && List.length atoms = 3
    && List.for_all atoms ~f:(fun phi ->
           Set.is_subset (Formula.tvs_of phi) ~of_:(Set.Poly.singleton a)));
  let (_, atoms), lost =
    PCSP.Params.carry_candidate_atoms (xs3, atoms3) ~keep:(fun i -> i <> 1)
      ~defs:(fun _ -> [])
  in
  check "carry: without a definition the atoms over the dropped argument are lost"
    (List.length atoms = 2 && List.length lost = 1)

let preprocess pcsp =
  let cfg =
    match
      Preprocessing.Preprocessor.Config.load_ext_file
        (Common.Util.ExtFile.Filename "./config/pcsat/preprocessor/enable.json")
    with
    | Ok (Common.Util.ExtFile.Instance c) -> c
    | Ok _ -> failwith "config not loaded"
    | Error e -> failwith (Error.to_string_hum e)
  in
  let (module P) = Preprocessing.Preprocessor.make cfg in
  snd (P.preprocess ~normalize_params:true pcsp)

(* read [pv]'s declared atoms at its current signature, whatever it is now
   called: the one unknown left whose entry reads *)
let current_atoms pcsp =
  let params = PCSP.Problem.params_of pcsp in
  Map.Poly.filter_mapi (PCSP.Problem.senv_of pcsp) ~f:(fun ~key ~data ->
      let sorts =
        List.map (Logic.Sort.args_of data) ~f:Logic.ExtTerm.to_old_sort
      in
      Option.map (PCSP.Params.candidate_atoms_at params key sorts)
        ~f:(fun e -> (List.length sorts, e)))

let () =
  (* [y] is a copy of [x] in every clause, so the default preprocessing drops
     it; the atoms over [a] alone survive *)
  let p =
    parse_exn
      (loop
         ~extra:
           "(set-info :candidates (P ((a Int) (b Int)) ((>= a 0) (= a b) (<= b \
            10) (<= a 10))))"
         ())
  in
  let pre = preprocess p in
  let cur = current_atoms pre in
  printf "  (after preprocessing: %s)\n"
    (String.concat_map_list ~sep:"; " (Map.Poly.to_alist cur)
       ~f:(fun (k, (n, (_, atoms))) ->
         sprintf "%s/%d: %s" (Ident.name_of_tvar k) n
           (String.concat_map_list ~sep:", " atoms ~f:Formula.str_of)));
  (* which of the two copies is kept is the pass's choice; either way the
     dropped copy equals the kept one, so every atom is carried by putting the
     kept parameter in its place: four atoms, all over the kept one alone *)
  check "drops: through preprocessing, a copied argument's atoms are carried"
    (Map.Poly.length cur = 1
    && Map.Poly.for_all cur ~f:(fun (n, (xs, atoms)) ->
           n = 1
           && List.length xs = 1
           && List.length atoms = 4
           && List.for_all atoms ~f:(fun phi ->
                  Set.is_subset (Formula.tvs_of phi)
                    ~of_:(Set.Poly.of_list (List.map xs ~f:fst)))))

let () =
  (* [z] is fresh in the only fact, so the dimension reducer erases it *)
  let p =
    parse_exn
      {|(set-logic HORN)
(declare-fun P (Int Int) Bool)
(set-info :candidates (P ((a Int) (b Int)) ((>= a 0) (>= b 0) (<= a 10))))
(assert (forall ((x Int) (z Int)) (=> (= x 0) (P x z))))
(assert (forall ((x Int) (z Int)) (=> (and (P x z) (< x 10)) (P (+ x 1) z))))
(assert (forall ((x Int) (z Int)) (=> (and (P x z) (> x 10)) false)))
(check-sat)
|}
  in
  let pre = preprocess p in
  let cur = current_atoms pre in
  check "drops: through preprocessing, an erased argument takes its atoms with it"
    (Map.Poly.length cur = 1
    && Map.Poly.for_all cur ~f:(fun (n, (xs, atoms)) ->
           n = 1 && List.length xs = 1 && List.length atoms = 2))

(* ---- per-predicate targeting ---- *)

let generator ~propagate pcsp =
  let cfg =
    match
      Qualifier.Generator.Config.load_ext_file
        (Common.Util.ExtFile.Filename "./config/pcsat/qualifier/tb_cell_seq3.json")
    with
    | Ok (Common.Util.ExtFile.Instance c) -> c
    | Ok _ -> failwith "config not loaded"
    | Error e -> failwith (Error.to_string_hum e)
  in
  (module Qualifier.Generator.Make
            (struct
              let config =
                {
                  cfg with
                  Qualifier.Generator.Config.declared_atoms =
                    (if propagate then Propagated else Own_unknown);
                }
            end)
            (struct
              let problem = pcsp
            end) : Qualifier.Generator.GeneratorType)

(* [P] is copied into [Q] by a clause, so qualifier propagation relates them;
   [x <= 7] occurs in no clause *)
let chain =
  {|(set-logic HORN)
(declare-fun P (Int) Bool)
(declare-fun Q (Int) Bool)
(set-info :candidates (P ((x Int)) ((<= x 7))))
(assert (forall ((x Int)) (=> (= x 0) (P x))))
(assert (forall ((x Int)) (=> (and (P x) (< x 5)) (P (+ x 1)))))
(assert (forall ((x Int)) (=> (P x) (Q x))))
(assert (forall ((x Int)) (=> (and (Q x) (< x 3)) (Q (+ x 2)))))
(assert (forall ((x Int)) (=> (and (Q x) (> x 20)) false)))
(check-sat)
|}

let mentions_seven quals =
  Set.exists quals ~f:(fun (_, phi) ->
      String.is_substring (Formula.str_of phi) ~substring:"7")

let () =
  let pcsp = PCSP.Problem.to_cnf @@ parse_exn chain in
  let quals ~propagate name =
    let (module G) = generator ~propagate pcsp in
    G.generate (Ident.Pvar name)
      [ (Ident.Tvar "x1", T_int.SInt) ]
      Set.Poly.empty
      (Map.Poly.empty, ClauseGraph.create ())
      0
  in
  check "targeting: the declared atom is a qualifier of its unknown"
    (mentions_seven (quals ~propagate:false "P"));
  check "targeting: and of no other, by default"
    (not (mentions_seven (quals ~propagate:false "Q")));
  check "targeting: propagated under declared_atoms = Propagated"
    (mentions_seven (quals ~propagate:true "Q"))

(* ---- houdini ---- *)

module type HOUDINI = sig
  val houdini_candidate : FunEnv.t -> ClauseSet.t -> CandSol.t option
end

let validator pcsp =
  let cfg =
    match
      Validation.Validator.Config.load_ext_file
        (Common.Util.ExtFile.Filename "./config/pcsat/validator/nce.json")
    with
    | Ok (Common.Util.ExtFile.Instance c) -> c
    | Ok _ -> failwith "config not loaded"
    | Error e -> failwith (Error.to_string_hum e)
  in
  (module Validation.Validator.Make
            (struct
              let config = PCSatCommon.RLConfig.disabled
            end)
            (struct
              (* the pre-pass over the declared atoms alone: the generated
                 candidate classes, on by default, are switched off *)
              let config =
                {
                  cfg with
                  Validation.Validator.Config.houdini =
                    (let h = (cfg).Validation.Validator.Config.houdini in
                     {
                       h with
                       candidates =
                         {
                           h.candidates with
                           defined_body_atoms = 0;
                           frame_equations = 0;
                           contract_memberships = 0;
                           oriented_inequalities = 0;
                           quantified_facts = 0;
                           relation_inclusions = 0;
                         };
                       schedule = HoudiniConfig.Switch.schedule_of ~before_synthesis:(HoudiniConfig.Switch.before_synthesis h) ~in_parallel:(HoudiniConfig.Switch.in_parallel h) ~declared_atoms:true ~after_ms:(HoudiniConfig.Switch.after_ms h) ~parallel_unbounded:(HoudiniConfig.Switch.parallel_unbounded h) ~parallel_budget_ms:(HoudiniConfig.Switch.parallel_budget_ms h);
                     });
                  houdini_extracted_qualifiers = None;
                }
            end)
            (struct
              let problem = pcsp
            end) : HOUDINI)

let houdini text =
  let pcsp = PCSP.Problem.to_cnf @@ parse_exn text in
  let (module V) = validator pcsp in
  V.houdini_candidate
    (PCSP.Problem.fenv_of pcsp)
    (PCSP.Problem.clauses_of pcsp)

let one_loop ~goal decl =
  sprintf
    {|(set-logic HORN)
(declare-fun P (Int) Bool)
%s
(assert (forall ((x Int)) (=> (= x 0) (P x))))
(assert (forall ((x Int)) (=> (and (P x) (< x 10)) (P (+ x 1)))))
(assert (forall ((x Int)) (=> (and (P x) %s) false)))
(check-sat)
|}
    decl goal

let conjuncts cand =
  match Set.to_list (snd (CandSol.to_old cand)) with
  | [ (_, (_, phi)) ] -> Set.length (Formula.conjuncts_of phi)
  | _ -> -1

let () =
  (match
     houdini
       (one_loop ~goal:"(> x 10)"
          "(set-info :candidates (P ((x Int)) ((>= x 0) (<= x 10) (= x 0))))")
   with
  | Some cand ->
      check "houdini: the inductive subset is returned, x = 0 dropped"
        (conjuncts cand = 2)
  | None -> check "houdini: the inductive subset is returned, x = 0 dropped" false);
  check "houdini: an inductive subset that misses the goal gives nothing"
    (Option.is_none
       (houdini
          (one_loop ~goal:"(> x 5)"
             "(set-info :candidates (P ((x Int)) ((>= x 0) (<= x 10) (= x 0))))")));
  check "houdini: no declared atom gives nothing"
    (Option.is_none (houdini (one_loop ~goal:"(> x 10)" "")))

let () =
  printf "candidate_atoms: %d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
