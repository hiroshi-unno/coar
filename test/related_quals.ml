(* The array template's [extra_quals.related_positions]: the qualifiers the hypothesis
 * space generates over combinations of reached terms are offered only over
 * parameter positions the clauses relate ([Ast.RelatedPositions]).  What is
 * held, with no file argument:
 *
 *   relation:  on hand-written clause sets, the pairs the definition's rules
 *              give (one atom, a chain of atoms through a clause-local
 *              variable, a quantified premise, a pair passed on to an unknown
 *              that relates it, a pair met only in two atoms of one pure part
 *              -- related by the whole-clause form only --, a pair met only in
 *              the disjunction of applications, a ground argument) are
 *              related exactly as stated;
 *   reference: on random clause sets, the relation equals the one an
 *              independent fixpoint over explicit variable pairs computes,
 *              in both forms, and a variant without the propagation rule
 *              differs from it on some problem (the problems exercise it);
 *   filter:    on random problems over sequences, a multi-constructor and a
 *              single-constructor datatype, every family the hypothesis space
 *              generates is reported, its kept part is exactly its qualifiers
 *              whose positions are connected under the reference relation,
 *              the normal forms of the extracted qualifiers and the reported
 *              families' kept parts are the space's qualifiers with the
 *              filter on (and the generated parts with it off), and the
 *              filter drops something on some problem.
 *
 * With files: a parse-only census.  For each file, each unknown's qualifier
 * count with the filter off ([off~]: the extracted qualifiers and every
 * generated family, counted before the normal form, so that the unfiltered
 * space is never built) and on ([atoms~] counted the same way, [atoms=] the
 * space as built), and per family the qualifiers generated and kept, on the hypothesis space the default chain's
 * array template builds at its first update (the default generator
 * configuration, extracted constants and no extracted terms, the sequence suffix equations,
 * term depth 1, guarded payload offset 3, selector paths with the problem's
 * integer literals), for the atom form of the relation ([RELPOS_WHOLE=1] adds
 * the whole-clause form).  [RELPOS_PAIRS_ONLY=1] prints only the related
 * pairs per unknown; [RELPOS_DIAG=1] the pairs without the propagation rule
 * and, per clause, the largest edges and local components.  No solver is asked beyond the generator's extraction;
 * [RELPOS_NO_EXTRACT=1] skips the extraction (the extracted qualifiers and
 * terms are then empty).  [RELPOS_OPAQUE_SHAPES=1] builds every space with
 * the clause-shape filter on the terms of an opaque sort
 * ([OpaqueShapes.keep_term], the array template's
 * [opaque_clause_shapes_only]); [RELPOS_OPAQUE_DUMP=<unknown>] prints that
 * unknown's reached terms of an opaque sort by shape, each marked kept or
 * not; [RELPOS_OPAQUE=1] prints only the clauses' comparisons and terms of an
 * opaque sort by shape, and per sort the number of comparisons.
 *
 * Build and run from the repository root with
 *   dune build test/related_quals.exe && ./_build/default/test/related_quals.exe [FILE...] *)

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
  let file = Filename_unix.temp_file "related_quals" ".smt2" in
  Out_channel.write_all file ~data:text;
  let res = parse_file file in
  Sys_unix.remove file;
  res

let clauses_of pcsp =
  match PCSP.Problem.clauses_of_opt pcsp with
  | None -> []
  | Some cls ->
      Set.to_list @@ ClauseSet.to_old_clause_set (PCSP.Problem.senv_of pcsp) cls

let pairs rel p = Set.to_list (RelatedPositions.related_of rel (Ident.Pvar p))

(* ---------- an independent reference ---------- *)

(* the same definition, computed over explicit variable pairs: the hyperedges
   of a clause become all their pairs, components are grown by search *)
let reference ?(propagate = true) ~whole_clause clauses =
  let module S = Set.Poly in
  let clause_info ((_, ps, ns, phi) : ClauseOld.t) =
    let edges = RelatedPositions.pure_edges [] phi in
    let edges =
      if whole_clause then List.fold edges ~init:S.empty ~f:Set.union :: edges
      else edges
    in
    let apps =
      List.filter_map
        (Set.to_list (Set.union ps ns))
        ~f:(function
          | Atom.App (Predicate.Var (p, _), ts, _) ->
              Some (p, List.map ts ~f:Term.tvs_of)
          | _ -> None)
    in
    (edges, apps)
  in
  let infos = List.map clauses ~f:clause_info in
  let find rel p = Option.value (Map.Poly.find rel p) ~default:S.empty in
  let rec loop rel =
    let rel' =
      List.fold infos ~init:rel ~f:(fun rel (edges, apps) ->
          let hyper =
            edges
            @ List.concat_map apps ~f:(fun (q, args) ->
                args
                @
                if not propagate then []
                else
                  List.filter_map
                    (Set.to_list (find rel q))
                    ~f:(fun (k, l) ->
                      match (List.nth args k, List.nth args l) with
                      | Some a, Some b -> Some (Set.union a b)
                      | _ -> None))
          in
          let terminals =
            List.fold apps ~init:S.empty ~f:(fun acc (_, args) ->
                List.fold args ~init:acc ~f:Set.union)
          in
          (* the terminals reachable from [start] through edges whose
             interior vertices are local *)
          let reach start =
            let rec go seen_locals found = function
              | [] -> found
              | v :: todo ->
                  let vs =
                    List.fold hyper ~init:S.empty ~f:(fun acc e ->
                        if Set.mem e v then Set.union acc e else acc)
                  in
                  let found = Set.union found (Set.inter vs terminals) in
                  let locals =
                    Set.to_list (Set.diff (Set.diff vs terminals) seen_locals)
                  in
                  go
                    (List.fold locals ~init:seen_locals ~f:Set.add)
                    found (locals @ todo)
            in
            go S.empty S.empty [ start ]
          in
          List.fold apps ~init:rel ~f:(fun rel (p, args) ->
              let args = Array.of_list args in
              let n = Array.length args in
              let acc = ref (find rel p) in
              for i = 0 to n - 1 do
                for j = i + 1 to n - 1 do
                  let ri =
                    Set.fold args.(i) ~init:S.empty ~f:(fun acc v ->
                        Set.union acc (reach v))
                  in
                  if not (Set.are_disjoint ri args.(j)) then
                    acc := Set.add !acc (i, j)
                done
              done;
              if Set.is_empty !acc then rel
              else Map.Poly.set rel ~key:p ~data:!acc))
    in
    if Map.Poly.equal Set.equal rel rel' then rel else loop rel'
  in
  loop Map.Poly.empty

let same_rel (a : RelatedPositions.t) b =
  let keys = Set.union (Map.Poly.key_set a) (Map.Poly.key_set b) in
  Set.for_all keys ~f:(fun p ->
      Set.equal
        (RelatedPositions.related_of a p)
        (RelatedPositions.related_of b p))

(* connectivity of [ps] under [rel]'s pairs of [p], by search *)
let connected_ref rel p ps =
  match ps with
  | [] | [ _ ] -> true
  | p0 :: _ ->
      let pr = RelatedPositions.related_of rel p in
      let rel i j = i = j || Set.mem pr (min i j, max i j) in
      let rec go seen = function
        | [] -> seen
        | i :: todo ->
            let next =
              List.filter ps ~f:(fun j ->
                  (not (List.mem seen j ~equal:( = ))) && rel i j)
            in
            go (next @ seen) (next @ todo)
      in
      List.length (go [ p0 ] [ p0 ]) = List.length ps

(* ---------- hand cases ---------- *)

let header =
  "(set-logic HORN)\n\
   (declare-fun P (Int Int) Bool)\n\
   (declare-fun Q (Int Int) Bool)\n\
   (declare-fun A (Int) Bool)\n\
   (declare-fun B (Int) Bool)\n"

let rel_of ?(whole_clause = false) body =
  RelatedPositions.compute ~whole_clause
    (clauses_of (parse_text (header ^ body ^ "\n(check-sat)\n")))

let hand () =
  let has ?whole_clause body p =
    List.mem (pairs (rel_of ?whole_clause body) p) (0, 1) ~equal:Stdlib.( = )
  in
  check "one atom relates"
    (has "(assert (forall ((x Int) (y Int)) (=> (= x y) (P x y))))" "P");
  check "a chain of atoms through a clause variable relates"
    (has
       "(assert (forall ((x Int) (y Int) (z Int)) (=> (and (= x z) (<= z y)) \
        (P x y))))"
       "P");
  check "a let-bound formula relates through its uses"
    (has
       "(assert (forall ((x Int) (y Int) (z Int)) (=> (let ((a (<= x y)) (b \
        (<= z 0))) (and a b)) (P x y))))"
       "P");
  check "a let binding alone relates nothing"
    (not
       (has
          "(assert (forall ((x Int) (y Int)) (=> (let ((a (<= x y))) (>= x 0)) \
           (P x y))))"
          "P"));
  check "a quantified premise relates"
    (has
       "(assert (forall ((x Int) (y Int)) (=> (forall ((q Int)) (<= (+ x q) (* \
        2 y))) (P x y))))"
       "P");
  let passed =
    "(assert (forall ((x Int) (y Int)) (=> (and (P x y) (= x 0)) (Q x y))))\n\
     (assert (forall ((a Int) (b Int)) (=> (and (Q a b) (< a b)) false)))\n\
     (assert (forall ((x Int) (y Int)) (=> (and (A x) (B y)) (P x y))))"
  in
  check "a pair passed to an unknown that relates it is related"
    (has passed "P" && has passed "Q");
  check "the passing alone does not relate the receiver's pair"
    (not
       (has
          "(assert (forall ((x Int) (y Int)) (=> (P x y) (Q x y))))\n\
           (assert (forall ((x Int) (y Int)) (=> (and (A x) (B y)) (P x y))))"
          "Q"));
  let lockstep =
    "(assert (forall ((x Int) (y Int)) (=> (and (A x) (B y)) (P x y))))\n\
     (assert (forall ((x Int) (y Int) (u Int) (v Int)) (=> (and (P x y) (= u \
     (+ x 1)) (= v (+ y 1))) (P u v))))\n\
     (assert (forall ((x Int) (y Int)) (=> (and (P x y) (>= x 10) (< y 10)) \
     false)))"
  in
  check "two atoms of one pure part: unrelated by atoms"
    (not (has lockstep "P"));
  check "two atoms of one pure part: related by the whole clause"
    (has ~whole_clause:true lockstep "P");
  let disj =
    "(assert (forall ((x Int) (y Int)) (=> (and (A x) (B y)) (P x y))))\n\
     (assert (forall ((x Int) (y Int)) (=> (and (P x y) (A x) (B y)) false)))"
  in
  check "a pair met only in applications is related by neither form"
    ((not (has disj "P")) && not (has ~whole_clause:true disj "P"));
  check "a ground argument relates nothing"
    (not
       (has ~whole_clause:true
          "(assert (forall ((y Int)) (=> (= y 0) (P 0 y))))" "P"));
  let hub =
    "(assert (forall ((x Int) (y Int) (w Int)) (=> (and (<= x w) (<= w y)) (R \
     x y w))))"
  in
  let rel_hub =
    RelatedPositions.compute
      (clauses_of
         (parse_text
            ("(set-logic HORN)\n(declare-fun R (Int Int Int) Bool)\n" ^ hub
           ^ "\n(check-sat)\n")))
  in
  check "a path through a third argument does not relate"
    (Stdlib.( = ) (pairs rel_hub "R") [ (0, 2); (1, 2) ]);
  check "a shared variable relates"
    (has "(assert (forall ((x Int)) (=> (A x) (P x x))))" "P")

(* ---------- random relation problems ---------- *)

let gen_problem st =
  let ri n = Random.State.int st n in
  let unknowns = [| ("P", 3); ("Q", 2); ("R", 3); ("A", 1) |] in
  let vars = [| "x"; "y"; "z"; "w"; "u" |] in
  let var () = vars.(ri 5) in
  let term () = if ri 5 = 0 then string_of_int (ri 3) else var () in
  let app () =
    let p, n = unknowns.(ri 4) in
    sprintf "(%s %s)" p
      (String.concat ~sep:" " (List.init n ~f:(fun _ -> term ())))
  in
  let atom () =
    match ri 4 with
    | 0 -> sprintf "(<= %s %s)" (var ()) (var ())
    | 1 -> sprintf "(= (+ %s 1) %s)" (var ()) (var ())
    | 2 -> sprintf "(>= %s %d)" (var ()) (ri 3)
    | _ ->
        sprintf "(forall ((q Int)) (or (< q 0) (<= (+ %s q) %s)))" (var ())
          (var ())
  in
  let clause () =
    let body =
      String.concat ~sep:" "
        (List.init (1 + ri 2) ~f:(fun _ -> app ())
        @ List.init (ri 3) ~f:(fun _ -> atom ()))
    in
    sprintf
      "(assert (forall ((x Int) (y Int) (z Int) (w Int) (u Int)) (=> (and %s \
       true) %s)))"
      body
      (if ri 4 = 0 then "false" else app ())
  in
  String.concat ~sep:"\n"
    ([ "(set-logic HORN)" ]
    @ List.map (Array.to_list unknowns) ~f:(fun (p, n) ->
        sprintf "(declare-fun %s (%s) Bool)" p
          (String.concat ~sep:" " (List.init n ~f:(fun _ -> "Int"))))
    @ List.init (2 + ri 5) ~f:(fun _ -> clause ())
    @ [ "(check-sat)" ])

let random_relations () =
  let st = Random.State.make [| 20261009 |] in
  let differs = ref 0 and total = ref 0 in
  for k = 1 to 300 do
    match parse_text (gen_problem st) with
    | exception _ -> ()
    | pcsp ->
        incr total;
        let cls = clauses_of pcsp in
        List.iter [ false; true ] ~f:(fun whole_clause ->
            let mine = RelatedPositions.compute ~whole_clause cls in
            let refr = reference ~whole_clause cls in
            check
              (sprintf "random %d (whole=%b): the reference relation" k
                 whole_clause)
              (same_rel mine refr);
            if
              not (same_rel refr (reference ~propagate:false ~whole_clause cls))
            then incr differs)
  done;
  check "some random problem needs the propagation rule" (!differs > 0);
  printf "relations: %d problems, %d where propagation matters\n" !total
    !differs

(* ---------- the filter on the hypothesis space ---------- *)

let dt_header =
  "(set-logic HORN)\n\
   (declare-datatypes ((Opt 0)) (((none) (some (val Int)))))\n\
   (declare-datatypes ((Pr 0)) (((pr (fst Int) (snd Opt)))))\n\
   (declare-fun P ((Seq Int) (Seq Int) Int Opt Pr Opt) Bool)\n\
   (declare-fun Q ((Seq Int) Int Opt) Bool)\n"

let gen_dt_problem st =
  let ri n = Random.State.int st n in
  let pick a = a.(ri (Array.length a)) in
  let s () = pick [| "s"; "t" |]
  and i () = pick [| "i"; "j" |]
  and o () = pick [| "o"; "o2" |] in
  let app () =
    if ri 2 = 0 then
      sprintf "(P %s %s %s %s r %s)" (s ()) (s ()) (i ()) (o ()) (o ())
    else sprintf "(Q %s %s %s)" (s ()) (i ()) (o ())
  in
  let atom () =
    match ri 5 with
    | 0 -> sprintf "(= (seq.len %s) %s)" (s ()) (i ())
    | 1 -> sprintf "(= %s %s)" (s ()) (s ())
    | 2 -> sprintf "((_ is some) %s)" (o ())
    | 3 -> sprintf "(<= %s (fst r))" (i ())
    | _ -> sprintf "(= %s %s)" (o ()) (o ())
  in
  let clause () =
    sprintf
      "(assert (forall ((s (Seq Int)) (t (Seq Int)) (i Int) (j Int) (o Opt) \
       (o2 Opt) (r Pr)) (=> (and %s true) %s)))"
      (String.concat ~sep:" "
         (List.init (1 + ri 2) ~f:(fun _ -> app ())
         @ List.init (ri 3) ~f:(fun _ -> atom ())))
      (if ri 4 = 0 then "false" else app ())
  in
  dt_header
  ^ String.concat ~sep:"\n" (List.init (2 + ri 4) ~f:(fun _ -> clause ()))
  ^ "\n(check-sat)\n"

(* the hypothesis space of the default chain's array template at its first
   update, with [keep] as the filter, and the families reported *)
let space ?keep ?keep_opaque_term ~params ~quals ~terms ~consts ~int_consts () =
  let fams = ref [] in
  let seq_params =
    List.filter_map params ~f:(fun (x, sort) ->
        match sort with
        | T_seq.SSeq se -> Some (Term.mk_var x sort, se)
        | _ -> None)
  in
  let int_params =
    List.filter_map params ~f:(fun (x, sort) ->
        if Term.is_int_sort sort then Some (Term.mk_var x sort) else None)
  in
  let suffixes =
    Set.Poly.of_list
    @@ List.concat_map seq_params ~f:(fun (t, se) ->
        List.map int_params ~f:(fun i ->
            T_seq.mk_extract se t i (T_int.mk_sub (T_seq.mk_len se t) i)))
  in
  let suffix_eqs =
    if List.is_empty seq_params then Set.Poly.empty
    else
      Set.Poly.of_list @@ Formula.eqs @@ Set.to_list @@ Set.union suffixes
      @@ Set.Poly.of_list (List.map seq_params ~f:fst)
  in
  let suffix_kept =
    match keep with None -> suffix_eqs | Some k -> Set.filter suffix_eqs ~f:k
  in
  fams := [ ("seq-suffix", suffix_eqs, suffix_kept) ];
  let hs =
    HypSpace.qualifiers_of ?keep_generated:keep ?keep_opaque_term
      ~on_family:(fun n b a -> fams := (n, b, a) :: !fams)
      ~fenv:Map.Poly.empty ~add_mod2_quals:false
      ~guarded_partial_selector_quals:true ~guarded_partial_selector_offset:3
      ~selector_path_quals:true ~selector_path_consts:int_consts
      ~add_bv_quals:true 1
      {
        HypSpace.depth = 1;
        params;
        consts;
        terms =
          (if List.is_empty seq_params then terms else Set.union terms suffixes);
        quals = Set.union quals suffix_kept;
        qdeps = Map.Poly.empty;
      }
  in
  (hs, List.rev !fams)

let positions params phi =
  RelatedPositions.positions_of ~params (Formula.tvs_of phi)

let random_filter () =
  let st = Random.State.make [| 1009 |] in
  let dropped = ref 0 and total = ref 0 in
  for k = 1 to 60 do
    match parse_text (gen_dt_problem st) with
    | exception exn -> printf "skip %d: %s\n" k (Exn.to_string exn)
    | pcsp ->
        incr total;
        let cls = clauses_of pcsp in
        let rel = RelatedPositions.compute cls in
        let refr = reference ~whole_clause:false cls in
        Map.Poly.iteri (PCSP.Problem.senv_of pcsp) ~f:(fun ~key:x ~data:s ->
            let p = Ident.tvar_to_pvar x in
            let params =
              sort_env_list_of_sorts
                (List.map (Logic.Sort.args_of s) ~f:Logic.ExtTerm.to_old_sort)
            in
            let space ?keep () =
              space ?keep ~params ~quals:Set.Poly.empty ~terms:Set.Poly.empty
                ~consts:Set.Poly.empty
                ~int_consts:[ T_int.mk_int (Z.of_int 2) ]
                ()
            in
            let keep = RelatedPositions.keep_qual rel p ~params in
            let off, fams_off = space () in
            let on, fams = space ~keep () in
            let nf = Set.Poly.map ~f:HypSpace.normal_form_of_qual in
            let name = sprintf "filter %d %s" k (Ident.name_of_pvar p) in
            check
              (name ^ ": the families with the filter off are the space")
              (Set.equal off.quals
                 (nf
                    (Set.Poly.union_list
                       (List.map fams_off ~f:(fun (_, b, _) -> b)))));
            check
              (name ^ ": the kept families are the space with the filter")
              (Set.equal on.quals
                 (nf
                    (Set.Poly.union_list
                       (List.map fams ~f:(fun (_, _, a) -> a)))));
            check
              (name
             ^ ": a kept qualifier's positions are connected, a dropped one's \
                not")
              (List.for_all fams ~f:(fun (_, b, a) ->
                   Set.for_all b ~f:(fun q ->
                       Bool.equal (Set.mem a q)
                         (connected_ref refr p (positions params q)))));
            check
              (name ^ ": the filter only removes")
              (Set.is_subset on.quals ~of_:off.quals);
            dropped := !dropped + Set.length off.quals - Set.length on.quals)
  done;
  check "the filter drops something on some problem" (!dropped > 0);
  printf "filter: %d problems, %d qualifiers dropped in all\n" !total !dropped

(* ---------- the census ---------- *)

let base_cfg =
  match
    Qualifier.Generator.Config.load_ext_file
      (Common.Util.ExtFile.Filename "./config/pcsat/qualifier/tb_cell.json")
  with
  | Ok (Common.Util.ExtFile.Instance c) -> c
  | Ok _ -> failwith "config not loaded"
  | Error e -> failwith (Error.to_string_hum e)

let census file =
  let t0 = Common.Clock.now_s () in
  let pcsp = parse_file file in
  let cls = clauses_of pcsp in
  let rels =
    ("atoms", RelatedPositions.compute ~whole_clause:false cls)
    ::
    (if Option.is_some (Sys.getenv "RELPOS_WHOLE") then
       [ ("whole", RelatedPositions.compute ~whole_clause:true cls) ]
     else [])
  in
  printf "FILE %s clauses=%d parsed+related in %.1fs\n%!" file (List.length cls)
    (Common.Clock.now_s () -. t0);
  Map.Poly.iteri (PCSP.Problem.senv_of pcsp) ~f:(fun ~key:x ~data:s ->
      let n = List.length (Logic.Sort.args_of s) in
      printf "PAIRS %s args=%d all=%d%s\n" (Ident.name_of_tvar x) n
        (n * (n - 1) / 2)
        (String.concat
           (List.map rels ~f:(fun (rn, rel) ->
                sprintf " %s=%d" rn
                  (Set.length
                     (RelatedPositions.related_of rel (Ident.tvar_to_pvar x)))))));
  if Option.is_some (Sys.getenv "RELPOS_DIAG") then (
    let np = reference ~propagate:false ~whole_clause:false cls in
    Map.Poly.iteri (PCSP.Problem.senv_of pcsp) ~f:(fun ~key:x ~data:_ ->
        printf "NOPROP %s %d\n" (Ident.name_of_tvar x)
          (Set.length (RelatedPositions.related_of np (Ident.tvar_to_pvar x))));
    List.iteri cls ~f:(fun ci ((_, _, _, phi) as c) ->
        let apps = RelatedPositions.apps_of c in
        let terminals =
          List.fold apps ~init:Set.Poly.empty ~f:(fun acc (_, a) ->
              Array.fold a ~init:acc ~f:Set.union)
        in
        let edges = RelatedPositions.pure_edges [] phi in
        let big =
          List.filter edges ~f:(fun e ->
              Set.length (Set.inter e terminals) >= 6)
        in
        let uf = RelatedPositions.UF.create () in
        List.iter edges ~f:(fun e ->
            RelatedPositions.UF.link uf (Set.diff e terminals));
        let comps = Hashtbl.Poly.create () in
        List.iter edges ~f:(fun e ->
            match Set.choose (Set.diff e terminals) with
            | None -> ()
            | Some v ->
                let r = RelatedPositions.UF.find uf v in
                Hashtbl.update comps r ~f:(fun o ->
                    Set.union
                      (Option.value o ~default:Set.Poly.empty)
                      (Set.inter e terminals)));
        let maxc =
          Hashtbl.fold comps ~init:(0, "") ~f:(fun ~key ~data (m, k) ->
              if Set.length data > m then
                (Set.length data, Ident.name_of_tvar key)
              else (m, k))
        in
        let maxarg =
          List.fold apps ~init:0 ~f:(fun m (_, a) ->
              Array.fold a ~init:m ~f:(fun m v -> max m (Set.length v)))
        in
        printf
          "CLAUSE %d apps=%d terminals=%d edges=%d bigedges=%d \
           maxlocalcomp=%d(%s) maxarg=%d\n"
          ci (List.length apps) (Set.length terminals) (List.length edges)
          (List.length big) (fst maxc) (snd maxc) maxarg;
        let rec atoms acc = function
          | Formula.Atom (a, _) -> a :: acc
          | Formula.UnaryOp (_, f, _) -> atoms acc f
          | Formula.BinaryOp (_, f1, f2, _) -> atoms (atoms acc f1) f2
          | Formula.Bind (_, _, f, _) -> atoms acc f
          | Formula.LetFormula (_, _, _, f, _) -> atoms acc f
          | Formula.LetRec (_, f, _) -> atoms acc f
        in
        List.iter
          (List.take
             (List.filter (atoms [] phi) ~f:(fun a ->
                  Set.length (Atom.tvs_of a) >= 20))
             1)
          ~f:(fun a ->
            printf "  ATOM %s\n" (String.prefix (Atom.str_of a) 1500));
        List.iter (List.take big 2) ~f:(fun e ->
            printf "  BIG %d: %s\n" (Set.length e)
              (String.concat ~sep:","
                 (List.map (List.take (Set.to_list e) 12) ~f:Ident.name_of_tvar))));
    exit 0);
  if Option.is_some (Sys.getenv "RELPOS_OPAQUE") then (
    (* the comparisons the clauses state between terms of an opaque sort,
       each side classified by its shape *)
    let opaque s =
      match s with
      | T_int.SInt | T_real.SReal | T_bool.SBool | T_bv.SBV _ | T_array.SArray _
      | T_seq.SSeq _ | T_tuple.STuple _ | T_dt.SDT _ | Sort.SArrow _ ->
          false
      | _ -> true
    in
    let rec shape t =
      match t with
      | Term.Var _ -> "var"
      | Term.FunApp (T_seq.SqNth _, [ s; i ], _) ->
          sprintf "nth(%s,%s)" (shape s)
            (match i with
            | Term.Var _ -> "v"
            | Term.FunApp (T_int.Int _, _, _) -> "c"
            | _ -> "e")
      | Term.FunApp (T_dt.DTSel (n, _, _), [ a ], _) -> n ^ "(" ^ shape a ^ ")"
      | Term.FunApp (f, _, _) -> Term.str_of_funsym f
      | _ -> "?"
    in
    let hist = Hashtbl.Poly.create () in
    let rec atoms acc = function
      | Formula.Atom (a, _) -> atom_terms (a :: acc) a
      | Formula.UnaryOp (_, f, _) -> atoms acc f
      | Formula.BinaryOp (_, f1, f2, _) -> atoms (atoms acc f1) f2
      | Formula.Bind (_, _, f, _) -> atoms acc f
      | Formula.LetFormula (_, _, t, f, _) -> atoms (term_atoms acc t) f
      | Formula.LetRec (_, f, _) -> atoms acc f
    and atom_terms acc = function
      | Atom.App (_, ts, _) -> List.fold ts ~init:acc ~f:term_atoms
      | _ -> acc
    and term_atoms acc = function
      | Term.FunApp (T_bool.Formula phi, ts, _) ->
          List.fold ts ~init:(atoms acc phi) ~f:term_atoms
      | Term.FunApp (_, ts, _) as t ->
          (if opaque (Term.sort_of t) then
             let k = "TERM " ^ shape t in
             Hashtbl.update hist k ~f:(function
               | None -> (1, Term.str_of t)
               | Some (n, e) -> (n + 1, e)));
          List.fold ts ~init:acc ~f:term_atoms
      | Term.LetTerm (_, _, t1, t2, _) -> term_atoms (term_atoms acc t1) t2
      | _ -> acc
    in
    List.iter cls ~f:(fun (_, _, _, phi) ->
        List.iter (atoms [] phi) ~f:(function
          | Atom.App (Predicate.Psym (T_bool.Eq | T_bool.Neq), [ t1; t2 ], _)
            when opaque (Term.sort_of t1) ->
              let k =
                List.sort ~compare:String.compare [ shape t1; shape t2 ]
                |> String.concat ~sep:" = "
              in
              Hashtbl.update hist k ~f:(function
                | None -> (1, Atom.str_of (T_bool.mk_eq t1 t2))
                | Some (n, e) -> (n + 1, e))
          | Atom.App (Predicate.Psym (T_bool.Eq | T_bool.Neq), [ t1; _ ], _) ->
              let k = "SORT " ^ Term.str_of_sort (Term.sort_of t1) in
              Hashtbl.update hist k ~f:(function
                | None -> (1, "")
                | Some (n, e) -> (n + 1, e))
          | _ -> ()));
    List.iter
      (List.sort (Hashtbl.to_alist hist)
         ~compare:(fun (_, (a, _)) (_, (b, _)) -> compare b a))
      ~f:(fun (k, (n, e)) ->
        printf "OPAQUE %6d %s  e.g. %s\n" n k (String.prefix e 200));
    exit 0);
  if Option.is_some (Sys.getenv "RELPOS_PAIRS_ONLY") then exit 0;
  let extract = Option.is_none (Sys.getenv "RELPOS_NO_EXTRACT") in
  let module G =
    Qualifier.Generator.Make
      (struct
        let config =
          {
            base_cfg with
            Qualifier.Generator.Config.memos =
              {
                base_cfg.Qualifier.Generator.Config.memos with
                extract_atom_quals_once = true;
                parity_pvar_apps_only = true;
                instantiate_quals = true;
              };
          }
      end)
      (struct
        let problem = pcsp
      end)
  in
  let int_consts =
    Set.to_list
    @@ Set.concat_map (PCSP.Problem.old_formulas_of pcsp) ~f:(fun phi ->
        Set.Poly.filter_map (Formula.funsyms_of phi) ~f:(function
          | T_int.Int n -> Some (T_int.mk_int (Z.abs n))
          | _ -> None))
  in
  let keep_opaque_term =
    if Option.is_some (Sys.getenv "RELPOS_OPAQUE_SHAPES") then
      Some (OpaqueShapes.keep_term (OpaqueShapes.of_clauses cls))
    else None
  in
  let tot = Hashtbl.Poly.create () in
  let add k n =
    Hashtbl.update tot k ~f:(fun o -> Option.value o ~default:0 + n)
  in
  Map.Poly.iteri (PCSP.Problem.senv_of pcsp) ~f:(fun ~key:x ~data:s ->
      let p = Ident.tvar_to_pvar x in
      let params =
        sort_env_list_of_sorts
          (List.map (Logic.Sort.args_of s) ~f:Logic.ExtTerm.to_old_sort)
      in
      let quals =
        if extract then
          Set.Poly.map ~f:snd
          @@ G.generate p params Set.Poly.empty
               (Map.Poly.empty, ClauseGraph.create ())
               0
        else Set.Poly.empty
      in
      (* the default chain does not extract terms ([learning.extract.terms] is off) *)
      let terms = Set.Poly.empty in
      let consts =
        Set.concat_map quals ~f:(fun phi ->
            Set.Poly.filter_map (Formula.funsyms_of phi) ~f:(function
              | T_int.Int n when Z.(Compare.(abs n > one)) ->
                  Some (T_int.mk_int n)
              | _ -> None))
      in
      (* counts only, so that no two spaces are held at once: the families
         as generated (counted before the normal form) and as kept, and the
         size of the space built *)
      let run keep =
        let hs, fams =
          space ~keep ?keep_opaque_term ~params ~quals ~terms ~consts
            ~int_consts ()
        in
        let counts =
          List.fold fams ~init:String.Map.empty ~f:(fun m (f, b, a) ->
              Map.update m f ~f:(function
                | None -> (Set.length b, Set.length a)
                | Some (x, y) -> (x + Set.length b, y + Set.length a)))
        in
        let n = Set.length hs.quals in
        Gc.compact ();
        (n, counts)
      in
      let pname = Ident.name_of_pvar p in
      (* the reached terms of an opaque sort by shape, each shape marked with
         whether the clause-shape filter keeps it *)
      (match Sys.getenv "RELPOS_OPAQUE_DUMP" with
      | Some q when String.equal q pname ->
          let shapes = OpaqueShapes.of_clauses cls in
          let _, fams = space ~params ~quals ~terms ~consts ~int_consts () in
          let fams =
            List.filter_map fams ~f:(fun (n, b, _) ->
                if String.equal n "other" then Some b else None)
          in
          let ts =
            Set.Poly.union_list
            @@ List.map fams ~f:(fun b ->
                Set.concat_map b ~f:(fun phi ->
                    match phi with
                    | Formula.Atom (Atom.App (_, [ t1; t2 ], _), _) ->
                        Set.Poly.of_list [ t1; t2 ]
                    | _ -> Set.Poly.empty))
          in
          let h = Hashtbl.Poly.create () in
          Set.iter ts ~f:(fun t ->
              let k =
                ( OpaqueShapes.keep_term shapes t,
                  Term.str_of_sort (Term.sort_of t),
                  OpaqueShapes.shape_of t )
              in
              Hashtbl.update h k ~f:(function
                | None -> (1, Term.str_of t)
                | Some (n, e) -> (n + 1, e)));
          List.iter (Hashtbl.to_alist h) ~f:(fun ((kept, so, sh), (n, e)) ->
              printf "OTERM %s kept=%b %s %d %s  e.g. %s\n" pname kept so n sh
                (String.prefix e 160))
      | _ -> ());
      (* with the filter off, counted from the families with nothing kept:
         the space itself would be built from all of them *)
      let _, fams_off = run (fun _ -> false) in
      let gen_total =
        Map.fold fams_off ~init:0 ~f:(fun ~key:_ ~data:(g, _) n -> n + g)
      in
      printf "PRED %s args=%d extracted=%d off~%d" pname (List.length params)
        (Set.length quals)
        (Set.length quals + gen_total);
      add "off~" (Set.length quals + gen_total);
      let per_rel =
        List.map rels ~f:(fun (rn, rel) ->
            let pr = Set.length (RelatedPositions.related_of rel p) in
            let n = List.length params in
            let on, fams = run (RelatedPositions.keep_qual rel p ~params) in
            let kept =
              Map.fold fams ~init:0 ~f:(fun ~key:_ ~data:(_, a) n -> n + a)
            in
            printf " %s~%d %s=%d(pairs %d/%d)" rn
              (Set.length quals + kept)
              rn on pr
              (n * (n - 1) / 2);
            add (rn ^ "~") (Set.length quals + kept);
            add rn on;
            (rn, fams))
      in
      printf "\n";
      Map.iteri fams_off ~f:(fun ~key:fam ~data:(gen, _) ->
          if gen > 0 then (
            printf "  FAM %s %s gen=%d" pname fam gen;
            add ("fam " ^ fam ^ " gen") gen;
            List.iter per_rel ~f:(fun (rn, fams) ->
                let kept =
                  match Map.find fams fam with Some (_, a) -> a | None -> 0
                in
                add (sprintf "fam %s %s" fam rn) kept;
                printf " %s=%d" rn kept);
            printf "\n"));
      Out_channel.flush stdout);
  printf "TOTAL %s %s\n" file
    (String.concat ~sep:" "
       (List.map
          (List.sort (Hashtbl.to_alist tot) ~compare:(fun (a, _) (b, _) ->
               String.compare a b))
          ~f:(fun (k, v) -> sprintf "[%s]=%d" k v)));
  printf "TIME %.1fs\n%!" (Common.Clock.now_s () -. t0)

let () =
  let files = List.tl_exn (Array.to_list (Sys.get_argv ())) in
  if List.is_empty files then (
    hand ();
    random_relations ();
    random_filter ();
    printf "related_quals: %d ok, %d failed\n" !ok !bad;
    if !bad > 0 then exit 1)
  else List.iter files ~f:census
