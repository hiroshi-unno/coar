(* Do MuStrat's joint term alternatives ([joint_term_alternatives]) keep
   their contract?

   Part A, the history ([MuStrat.Solver.JointTerms]), on random refinement
   sequences over six keys: a refinement touches a random subset of the keys
   and proposes one term for each (sometimes two, sometimes a term the key
   already has), and the history is recorded as the solver records it (a
   key's initial terms are its term set at its first touch).  After every
   refinement, over the vectors the keys are offered as -- one row per unit,
   one term per key outside every unit -- it is checked that
   (a) every row is a vector of current terms (a subset of the product);
   (b) every class of two or more touched keys is a unit, and its rows cover
       each member's term set;
   (c) the offered vectors only grow (monotonicity);
   (d) every vector of the terms the refinement just proposed is offered on
       the keys it touched;
   (e) a unit has at most [prod |I|] + [sum_r prod |S_r|] rows;
   (f) the units over a subset of the keys are the units over all keys
       restricted to it (what a clause mentioning some of the keys gets).
   A mutant that keeps only the newest refinement's block of a unit must
   break (c), so the monotonicity check is shown able to fail.

   Part B, the placement ([TermAlternatives.of_clause ~joint]): on clauses of
   the one-point shape and of the general shape, the placed clause's
   universal closure is equivalent (asked of Z3) to the disjunction, over the
   offered vectors, of the whole-clause substitution of each vector, with the
   results renamed apart per vector; it implies the product placement, and on
   a case whose rows are a strict subset of the product the converse is not
   valid.  A key nested in another is not offered to [joint].  A wrong
   reference (one row dropped) must be reported as not equivalent. *)

open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let fail what =
  incr bad;
  print_endline ("VIOLATION  " ^ what)

let pass what =
  incr ok;
  print_endline ("ok    " ^ what)

module JT = MuStrat.Solver.JointTerms
module TA = MuStrat.Solver.TermAlternatives

let tv s = Ident.Tvar s
let lint = Logic.IntTerm.SInt

(* ------------------------------------------------------------------ *)
(* Part A *)

let term c = Logic.ExtTerm.mk_int (Z.of_int c)

type hist = {
  sets : (Ident.tvar, Logic.term Set.Poly.t) Hashtbl.t;
  initial : (Ident.tvar, Logic.term list) Hashtbl.t;
  refs : (Ident.tvar, (int * Logic.term list) list) Hashtbl.t;
}

let keys = List.init 6 ~f:(fun i -> tv (sprintf "K%d" i))

(* the solver's [joint_units] with a given [units] *)
let units_with units h ks =
  List.iter ks ~f:(fun k ->
      match Hashtbl.find h.initial k with
      | None -> ()
      | Some initial ->
          Hashtbl.set h.initial ~key:k
            ~data:
              (JT.initial_closed ~term_set:(Hashtbl.find_exn h.sets k) ~initial
                 ~refinements:(Option.value ~default:[] (Hashtbl.find h.refs k))));
  units
    ~term_set:(Hashtbl.find_exn h.sets)
    ~initial:(Hashtbl.find h.initial)
    ~refinements:(fun k -> Option.value ~default:[] (Hashtbl.find h.refs k))
    ks

(* a mutant of [JT.units]: a unit's rows are its initial block and the block
   of its newest refinement only *)
let units_newest_only ~term_set ~initial ~refinements ks =
  JT.units ~term_set ~initial
    ~refinements:(fun k ->
      let rs = refinements k in
      match List.max_elt (List.map rs ~f:fst) ~compare:Int.compare with
      | None -> rs
      | Some top ->
          (* keep every id (the signature must not change), but give the
             older refinements the newest one's terms *)
          let newest =
            List.concat_map rs ~f:(fun (r, ts) -> if r = top then ts else [])
          in
          List.map rs ~f:(fun (r, _) -> (r, newest)))
    ks

(* the offered vectors over [ks], as lists of terms in the order of [ks] *)
let offered units_fn h ks =
  let us = units_with units_fn h ks in
  let unit_of k =
    List.find us ~f:(fun (ms, _) -> List.mem ms k ~equal:Ident.tvar_equal)
  in
  (* a vector is built as an assoc list key -> term, then read in order *)
  let parts =
    List.filter_map ks ~f:(fun k ->
        match unit_of k with
        | None ->
            Some
              (List.map (Set.to_list (Hashtbl.find_exn h.sets k)) ~f:(fun t ->
                   [ (k, t) ]))
        | Some (ms, rows) ->
            if Ident.tvar_equal (List.hd_exn ms) k then
              Some (List.map rows ~f:(List.zip_exn ms))
            else None)
  in
  JT.product parts
  |> List.map ~f:(fun choice ->
      let assoc = List.concat choice in
      List.map ks ~f:(fun k ->
          List.Assoc.find_exn assoc k ~equal:Ident.tvar_equal))
  |> Set.Poly.of_list

let random_history ?(min_keys = 2) ~mutant rng =
  let h =
    {
      sets = Hashtbl.Poly.create ();
      initial = Hashtbl.Poly.create ();
      refs = Hashtbl.Poly.create ();
    }
  in
  List.iteri keys ~f:(fun i k ->
      let init =
        if Random.State.int rng 4 = 0 then [ term (100 + i); term (200 + i) ]
        else [ term (100 + i) ]
      in
      Hashtbl.set h.sets ~key:k ~data:(Set.Poly.of_list init));
  let units_fn =
    if mutant then units_newest_only else JT.units ~min_keys ~distinct:false
  in
  let mono_broken = ref false in
  let errors = ref [] in
  let err s = errors := s :: !errors in
  let prev = ref (offered units_fn h keys) in
  for r = 1 to 6 do
    let touched =
      List.filter keys ~f:(fun _ -> Random.State.int rng 3 > 0)
      |> function
      | [] -> [ List.hd_exn keys ]
      | ts -> ts
    in
    let proposed =
      List.map touched ~f:(fun k ->
          let n = if Random.State.int rng 6 = 0 then 2 else 1 in
          ( k,
            List.init n ~f:(fun _ ->
                if Random.State.int rng 5 = 0 then
                  List.hd_exn (Set.to_list (Hashtbl.find_exn h.sets k))
                else term (Random.State.int rng 6)) ))
    in
    List.iter proposed ~f:(fun (k, ts) ->
        List.iter ts ~f:(fun t ->
            if not (Hashtbl.mem h.initial k) then
              Hashtbl.set h.initial ~key:k
                ~data:(Set.to_list (Hashtbl.find_exn h.sets k));
            Hashtbl.update h.refs k ~f:(function
              | Some ((r', ts) :: rest) when r' = r -> (r', ts @ [ t ]) :: rest
              | rs -> (r, [ t ]) :: Option.value ~default:[] rs);
            Hashtbl.update h.sets k ~f:(fun s -> Set.add (Option.value_exn s) t)));
    let now = offered units_fn h keys in
    (* (c) *)
    if not (Set.is_subset !prev ~of_:now) then mono_broken := true;
    prev := now;
    if not mutant then (
      let us = units_with (JT.units ~min_keys ~distinct:false) h keys in
      (* (a) *)
      List.iter us ~f:(fun (ms, rows) ->
          List.iter rows ~f:(fun row ->
              List.iter2_exn ms row ~f:(fun k t ->
                  if not (Set.mem (Hashtbl.find_exn h.sets k) t) then
                    err "a row term not in the key's set")));
      (* (b) *)
      let sigs =
        List.filter_map keys ~f:(fun k ->
            Option.map (Hashtbl.find h.refs k) ~f:(fun rs ->
                (k, List.dedup_and_sort ~compare:Int.compare (List.map rs ~f:fst))))
      in
      let classes =
        List.map sigs ~f:snd
        |> List.dedup_and_sort ~compare:(List.compare Int.compare)
        |> List.filter ~f:(fun sg ->
            List.count sigs ~f:(fun (_, sg') -> List.equal Int.equal sg sg')
            >= Int.max 2 min_keys)
      in
      if List.length classes <> List.length us then
        err
          (sprintf "%d classes of two or more keys but %d units"
             (List.length classes) (List.length us));
      List.iter us ~f:(fun (ms, rows) ->
          List.iteri ms ~f:(fun i k ->
              if
                not
                  (Set.equal
                     (Set.Poly.of_list (List.map rows ~f:(fun row -> List.nth_exn row i)))
                     (Hashtbl.find_exn h.sets k))
              then err "a unit's rows do not cover a member's set"));
      (* (d) *)
      let idx k =
        fst
          (List.findi_exn keys ~f:(fun _ k' -> Ident.tvar_equal k k'))
      in
      List.iter (JT.product (List.map proposed ~f:snd)) ~f:(fun tau ->
          if
            not
              (Set.exists now ~f:(fun vec ->
                   List.for_all2_exn proposed tau ~f:(fun (k, _) t ->
                       JT.equal_terms (List.nth_exn vec (idx k)) t)))
          then err "a proposed tuple is not offered");
      (* (e) *)
      List.iter us ~f:(fun (ms, rows) ->
          let card l = List.length (List.dedup_and_sort ~compare:Stdlib.compare l) in
          let ini =
            List.fold ms ~init:1 ~f:(fun acc k ->
                acc * card (Hashtbl.find_exn h.initial k))
          in
          let sg =
            List.dedup_and_sort ~compare:Int.compare
              (List.map (Hashtbl.find_exn h.refs (List.hd_exn ms)) ~f:fst)
          in
          let blocks =
            List.sum (module Int) sg ~f:(fun r ->
                List.fold ms ~init:1 ~f:(fun acc k ->
                    acc
                    * card
                        (List.concat_map (Hashtbl.find_exn h.refs k)
                           ~f:(fun (r', ts) -> if r = r' then ts else []))))
          in
          if List.length rows > ini + blocks then err "too many rows");
      (* (f), for the ungated units only: a gate on the class's size in
         the clause makes a subset's units smaller than the restriction *)
      if min_keys <= 2 then
      let sub = List.filter keys ~f:(fun _ -> Random.State.bool rng) in
      let us_sub = units_with (JT.units ~min_keys ~distinct:false) h sub in
      let expected =
        List.filter_map us ~f:(fun (ms, rows) ->
            let pos =
              List.filter_mapi ms ~f:(fun i k ->
                  if List.mem sub k ~equal:Ident.tvar_equal then Some (i, k)
                  else None)
            in
            if List.length pos < 2 then None
            else
              let proj =
                List.map rows ~f:(fun row ->
                    List.map pos ~f:(fun (i, _) -> List.nth_exn row i))
                |> List.fold ~init:[] ~f:(fun acc row ->
                    if List.mem acc row ~equal:(List.equal JT.equal_terms) then acc
                    else row :: acc)
                |> List.rev
              in
              Some (List.map pos ~f:snd, Set.Poly.of_list proj))
      in
      let got =
        List.map us_sub ~f:(fun (ms, rows) -> (ms, Set.Poly.of_list rows))
      in
      let same =
        List.length got = List.length expected
        && List.for_all expected ~f:(fun (ms, rs) ->
            List.exists got ~f:(fun (ms', rs') ->
                List.equal Ident.tvar_equal ms ms' && Set.equal rs rs'))
      in
      if not same then err "units over a subset are not the restriction")
  done;
  (!mono_broken, !errors)

let part_a () =
  let rng = Random.State.make [| 20261016 |] in
  let runs = 400 in
  let violations = ref 0 and mono = ref 0 in
  for _ = 1 to runs do
    let broken, errors = random_history ~mutant:false rng in
    if broken then incr mono;
    List.iter (List.dedup_and_sort ~compare:String.compare errors) ~f:(fun e ->
        incr violations;
        print_endline ("  " ^ e))
  done;
  if !violations = 0 && !mono = 0 then
    pass
      (sprintf "history: %d random sequences of six refinements, (a)-(f) hold" runs)
  else
    fail
      (sprintf "history: %d violations, monotonicity broken in %d sequences"
         !violations !mono);
  (* the same with classes of fewer than three keys offered as a product
     ([joint_term_alternatives_min_keys] 3) *)
  let violations = ref 0 and mono = ref 0 in
  for _ = 1 to runs do
    let broken, errors = random_history ~min_keys:3 ~mutant:false rng in
    if broken then incr mono;
    List.iter (List.dedup_and_sort ~compare:String.compare errors) ~f:(fun e ->
        incr violations;
        print_endline ("  " ^ e))
  done;
  if !violations = 0 && !mono = 0 then
    pass
      (sprintf
         "history with min_keys 3: %d random sequences, (a)-(e) and monotonicity hold"
         runs)
  else
    fail
      (sprintf "history with min_keys 3: %d violations, monotonicity broken in %d"
         !violations !mono);
  let caught = ref 0 in
  for _ = 1 to runs do
    let broken, _ = random_history ~mutant:true rng in
    if broken then incr caught
  done;
  if !caught > 0 then
    pass
      (sprintf "the newest-block-only mutant breaks monotonicity in %d of %d" !caught
         runs)
  else fail "the newest-block-only mutant was not caught"

(* ------------------------------------------------------------------ *)
(* Part B *)

let int = T_int.SInt
let v name = Term.mk_var (tv name) int
let n k = T_int.mk_int (Z.of_int k)
let atom = Formula.mk_atom

let key_lit key args r =
  Formula.mk_neg @@ atom
  @@ Atom.mk_pvar_app (Ident.Pvar key)
       (List.map (args @ [ r ]) ~f:(fun _ -> int))
       (List.map (args @ [ r ]) ~f:v)

let papp name args =
  atom @@ Atom.mk_pvar_app (Ident.Pvar name) (List.map args ~f:(fun _ -> int)) args

let preds =
  Map.Poly.of_alist_exn
    [
      (tv "P", Logic.Sort.mk_fun [ lint; lint; lint; Logic.BoolTerm.SBool ]);
      (tv "Q", Logic.Sort.mk_fun [ lint; Logic.BoolTerm.SBool ]);
      (tv "H", Logic.Sort.mk_fun [ lint; Logic.BoolTerm.SBool ]);
    ]

let params1 = [ (tv "p1", lint); (tv "py", lint) ]

(* a key's term from a LogicOld formula over [p1] and [py] *)
let kterm phi =
  Logic.ExtTerm.of_old_formula phi

let eq_c c = kterm (Formula.eq (v "py") (n c))
let eq_p c = kterm (Formula.eq (v "py") (T_int.mk_add (v "p1") (n c)))
(* [py = c] written as two inequalities, so that the one-point rule does not
   apply and the placement goes by footprints *)
let geq_c c =
  kterm (Formula.and_of [ Formula.geq (v "py") (n c); Formula.leq (v "py") (n c) ])

let senv_of names =
  Map.Poly.of_alist_exn (List.map names ~f:(fun x -> (tv x, lint)))

let closure uni_senv phi =
  Formula.forall
    (List.map (Map.Poly.to_alist uni_senv) ~f:(fun (x, s) ->
         (x, Logic.ExtTerm.to_old_sort s)))
    (Logic.ExtTerm.to_old_fml preds uni_senv phi)

let valid phi =
  match
    Z3Smt.Z3interface.check_valid ~timeout:(Some 10000) ~id:None
      (LogicOld.get_fenv ()) phi
  with
  | `Valid -> Some true
  | `Invalid _ -> Some false
  | _ -> None

(* the reference: the disjunction, over the vectors (each an assoc list key ->
   term over every key of the clause), of the whole clause with every key
   replaced by its term and the results [rets] renamed apart per vector *)
let reference strat (uni_senv, phi) rets vectors =
  let senvs, disjuncts =
    List.unzip
    @@ List.mapi vectors ~f:(fun i vec ->
        let sub =
          Map.Poly.of_alist_exn
          @@ List.map vec ~f:(fun (k, t) ->
              (k, Logic.ExtTerm.mk_lambda (fst (Map.Poly.find_exn strat k)) t))
        in
        let ren =
          Map.Poly.of_alist_exn
            (List.map rets ~f:(fun r ->
                 (r, tv (sprintf "%s_v%d" (Ident.name_of_tvar r) i))))
        in
        ( Common.Ext.Map.rename_keys_map ren uni_senv,
          Logic.ExtTerm.rename ren (Logic.ExtTerm.subst sub phi) ))
  in
  (Common.Ext.Map.force_merge_list senvs, Logic.BoolTerm.or_of disjuncts)

let dedup _ terms = Set.to_list terms

(* [case]: a clause with keys [strat], a unit [members] with [rows] offered by
   [joint], the other keys individually *)
let case ?one_point ?offer ?(second = ([], [])) name ~strat ~uni ~rets ~phi
    ~members ~rows ~strict =
  let members2, rows2 = second in
  let offer_members, offer_rows =
    match offer with Some o -> o | None -> (members, rows)
  in
  let uni_senv = senv_of uni in
  let phi = Logic.ExtTerm.of_old_formula phi in
  let strat = Map.Poly.of_alist_exn strat in
  let offered_to = ref [] in
  let joint lone =
    offered_to := lone;
    let pos =
      List.filter_mapi offer_members ~f:(fun i m ->
          if List.mem lone m ~equal:Ident.tvar_equal then Some i else None)
    in
    (if List.length pos < 2 then []
     else
       [
         ( List.map pos ~f:(List.nth_exn offer_members),
           List.map offer_rows ~f:(fun row -> List.map pos ~f:(List.nth_exn row)) );
       ])
    @ if List.is_empty members2 then [] else [ second ]
  in
  let before = Atomic.get TA.one_point_count in
  let uj, tj, _ = TA.of_clause ~joint ~dedup strat (uni_senv, phi) in
  (match one_point with
  | None -> ()
  | Some expected ->
      let used = Atomic.get TA.one_point_count > before in
      if Bool.equal used expected then
        pass
          (sprintf "%s: placed %s the one-point rule" name
             (if used then "by" else "without"))
      else fail (sprintf "%s: one-point rule used = %b" name used));
  let up, tp, _ = TA.of_clause ~dedup strat (uni_senv, phi) in
  let others =
    Map.Poly.keys strat
    |> List.filter ~f:(fun k ->
        not (List.mem (members @ members2) k ~equal:Ident.tvar_equal))
  in
  let vectors rows =
    JT.product
      (List.map rows ~f:(fun row -> List.zip_exn members row)
      :: (if List.is_empty members2 then []
          else [ List.map rows2 ~f:(fun row -> List.zip_exn members2 row) ])
      @ List.map others ~f:(fun k ->
          List.map (Set.to_list (snd (Map.Poly.find_exn strat k))) ~f:(fun t ->
              [ (k, t) ])))
    |> List.map ~f:List.concat
  in
  let ur, pr = reference strat (uni_senv, phi) rets (vectors rows) in
  let cj = closure uj (TA.to_term tj) and cp = closure up (TA.to_term tp) in
  (match valid (Formula.mk_iff cj (closure ur pr)) with
  | Some true -> pass (name ^ ": joint placement equivalent to the rows' substitution")
  | Some false -> fail (name ^ ": joint placement NOT equivalent to the rows' substitution")
  | None -> fail (name ^ ": Z3 did not decide"));
  (match valid (Formula.mk_imply cj cp) with
  | Some true -> pass (name ^ ": joint placement implies the product placement")
  | _ -> fail (name ^ ": joint placement does not imply the product placement"));
  (if strict then
     match valid (Formula.mk_imply cp cj) with
     | Some false -> pass (name ^ ": the product does not imply the joint placement")
     | _ -> fail (name ^ ": the product implies the joint placement (not strict)"));
  (* a wrong reference, one row dropped, must be told apart *)
  (match rows with
  | _ :: (_ :: _ as rest) -> (
      let ur', pr' = reference strat (uni_senv, phi) rets (vectors rest) in
      match valid (Formula.mk_iff cj (closure ur' pr')) with
      | Some false -> pass (name ^ ": a reference with one row dropped is told apart")
      | _ -> fail (name ^ ": a reference with one row dropped is NOT told apart"))
  | _ -> ());
  (TA.num_alternatives tj, TA.num_alternatives tp, !offered_to)

let part_b () =
  (* B1: the one-point shape, a transition drawing three values *)
  let strat =
    [
      (tv "K1", (params1, Set.Poly.of_list [ eq_c 0; eq_c 1; eq_p 2 ]));
      (tv "K2", (params1, Set.Poly.of_list [ eq_c 0; eq_c 5 ]));
      (tv "K3", (params1, Set.Poly.of_list [ eq_c 0; eq_p 1 ]));
    ]
  in
  let phi =
    Formula.or_of
      [
        key_lit "K1" [ "x" ] "y1";
        key_lit "K2" [ "x" ] "y2";
        key_lit "K3" [ "x" ] "y3";
        papp "P" [ v "y1"; v "y2"; v "y3" ];
        papp "Q" [ v "x" ];
      ]
  in
  let rows =
    [ [ eq_c 0; eq_c 0; eq_c 0 ]; [ eq_c 1; eq_c 5; eq_p 1 ]; [ eq_p 2; eq_c 0; eq_p 1 ] ]
  in
  let nj, np, _ =
    case ~one_point:true "B1 one-point" ~strat ~uni:[ "x"; "y1"; "y2"; "y3" ]
      ~rets:[ tv "y1"; tv "y2"; tv "y3" ] ~phi
      ~members:[ tv "K1"; tv "K2"; tv "K3" ] ~rows ~strict:true
  in
  if nj = 3 then pass (sprintf "B1: 3 alternatives joint (product placement: %d)" np)
  else fail (sprintf "B1: %d alternatives joint, expected 3" nj);
  (* B1b: two of the three keys in the unit, the third on its own *)
  let _ =
    case "B1b partial unit" ~strat ~uni:[ "x"; "y1"; "y2"; "y3" ]
      ~rets:[ tv "y1"; tv "y2"; tv "y3" ] ~phi ~members:[ tv "K1"; tv "K2" ]
      ~rows:[ [ eq_c 0; eq_c 0 ]; [ eq_c 1; eq_c 5 ]; [ eq_p 2; eq_c 5 ] ]
      ~strict:true
  in
  (* B2: the general shape (terms not of the form [y = s]), the unit in one
     conjunct and a key on its own in the other *)
  let strat2 =
    [
      (tv "K1", (params1, Set.Poly.of_list [ geq_c 0; geq_c 3 ]));
      (tv "K2", (params1, Set.Poly.of_list [ geq_c 1; geq_c 7 ]));
      (tv "K3", (params1, Set.Poly.of_list [ geq_c 2; geq_c 4 ]));
    ]
  in
  let phi2 =
    Formula.and_of
      [
        Formula.or_of
          [
            key_lit "K1" [ "x" ] "y1";
            key_lit "K2" [ "x" ] "y2";
            papp "P" [ v "y1"; v "y2"; v "x" ];
          ];
        Formula.or_of [ key_lit "K3" [ "x" ] "y3"; papp "Q" [ v "y3" ] ];
      ]
  in
  let _ =
    case ~one_point:false "B2 general shape" ~strat:strat2 ~uni:[ "x"; "y1"; "y2"; "y3" ]
      ~rets:[ tv "y1"; tv "y2"; tv "y3" ] ~phi:phi2
      ~members:[ tv "K1"; tv "K2" ]
      ~rows:[ [ geq_c 0; geq_c 1 ]; [ geq_c 3; geq_c 7 ] ]
      ~strict:true
  in
  (* B3: K2 nested in K1 (its argument is K1's result), offered as one unit
     in the one-point shape: the row's map is closed (K2's argument [y1] is
     replaced by K1's value); every key of the clause is offered to [joint].
     The head [not H(x)] makes [x] the equation's parameter, as a fixpoint
     equation's head does, so no copy renames it apart although K2's
     argument does not mention it. *)
  let phi3 =
    Formula.or_of
      [
        Formula.mk_neg (papp "H" [ v "x" ]);
        key_lit "K1" [ "x" ] "y1";
        key_lit "K2" [ "y1" ] "y2";
        key_lit "K3" [ "x" ] "y3";
        papp "P" [ v "y1"; v "y2"; v "y3" ];
      ]
  in
  let _, _, offered =
    case ~one_point:true "B3 nested unit, one-point" ~strat
      ~uni:[ "x"; "y1"; "y2"; "y3" ] ~rets:[ tv "y1"; tv "y2"; tv "y3" ]
      ~phi:phi3 ~members:[ tv "K1"; tv "K2" ]
      ~rows:[ [ eq_c 0; eq_c 0 ]; [ eq_p 2; eq_c 5 ]; [ eq_c 1; eq_c 0 ] ]
      ~strict:true
  in
  if List.length offered = 3 then pass "B3: every key of the clause is offered to joint"
  else
    fail
      (sprintf "B3: offered %s"
         (String.concat ~sep:"," (List.map offered ~f:Ident.name_of_tvar)));
  (* B3b: the same nesting in the general shape (placed by footprints) *)
  let _ =
    case ~one_point:false "B3b nested unit, general shape" ~strat:strat2
      ~uni:[ "x"; "y1"; "y2"; "y3" ] ~rets:[ tv "y1"; tv "y2"; tv "y3" ]
      ~phi:phi3 ~members:[ tv "K1"; tv "K2" ]
      ~rows:[ [ geq_c 0; geq_c 1 ]; [ geq_c 3; geq_c 7 ] ]
      ~strict:true
  in
  (* B4: a chain K1 -> K2 -> K3 (K2's argument K1's result, K3's K2's) and a
     unit {K1, K3} offered: K2 lies between them, so the unit is not convex
     and is merged with K2; the clause is offered the unit's rows times K2's
     terms, the projection of what the classes offer *)
  let phi4 =
    Formula.or_of
      [
        key_lit "K1" [ "x" ] "y1";
        key_lit "K2" [ "y1" ] "y2";
        key_lit "K3" [ "y2" ] "y3";
        papp "P" [ v "y1"; v "y2"; v "y3" ];
      ]
  in
  let nj, np, _ =
    case "B4 non-convex unit merged" ~strat ~uni:[ "x"; "y1"; "y2"; "y3" ]
      ~rets:[ tv "y1"; tv "y2"; tv "y3" ] ~phi:phi4
      ~members:[ tv "K1"; tv "K3" ]
      ~rows:[ [ eq_c 0; eq_c 0 ]; [ eq_c 1; eq_p 1 ] ]
      ~strict:true
  in
  if nj = 4 then
    pass (sprintf "B4: 4 alternatives (2 rows times 2 terms; product placement: %d)" np)
  else fail (sprintf "B4: %d alternatives, expected 4" nj)

(* B5: two units whose order is a cycle -- A1's argument is B1's result and
   B2's argument is A2's result, so {A1, A2} must come after {B1, B2} and
   before it -- are merged into one, offered the product of their rows *)
let part_b5 () =
  let strat5 =
    List.map [ "A1"; "A2"; "B1"; "B2" ] ~f:(fun k ->
        (tv k, (params1, Set.Poly.of_list [ eq_c 0; eq_c 1; eq_p 3 ])))
  in
  let phi5 =
    Formula.or_of
      [
        key_lit "B1" [ "x" ] "b1";
        key_lit "A1" [ "b1" ] "a1";
        key_lit "A2" [ "x" ] "a2";
        key_lit "B2" [ "a2" ] "b2";
        papp "P" [ v "a1"; v "a2"; v "b2" ];
        papp "Q" [ v "b1" ];
      ]
  in
  let nj, np, _ =
    case "B5 cycle of units merged" ~strat:strat5
      ~uni:[ "x"; "a1"; "a2"; "b1"; "b2" ]
      ~rets:[ tv "a1"; tv "a2"; tv "b1"; tv "b2" ] ~phi:phi5
      ~members:[ tv "A1"; tv "A2" ]
      ~rows:[ [ eq_c 0; eq_c 0 ]; [ eq_c 1; eq_p 3 ] ]
      ~second:([ tv "B1"; tv "B2" ], [ [ eq_c 0; eq_c 1 ]; [ eq_p 3; eq_c 0 ] ])
      ~strict:true
  in
  if nj = 4 then
    pass (sprintf "B5: 4 alternatives (2 rows times 2 rows; product placement: %d)" np)
  else fail (sprintf "B5: %d alternatives, expected 4" nj)

(* Part C, [JT.units ~distinct]: on random histories whose refinements list
   a key's terms with repeats (one read-back records a term once per copy of
   the key in the counter-play), the units with each member's list reduced to
   its distinct terms are the units without, the same rows in the same
   order; and on a class of four keys whose one refinement repeats one term
   twelve times per key, the reduced product has one row where the
   unreduced one has 12^4 before its rows are deduplicated. *)
let part_c () =
  let rng = Random.State.make [| 4271 |] in
  let pool = Array.init 5 ~f:(fun i -> term (300 + i)) in
  let units_equal us us' =
    List.equal
      (fun (ms, rows) (ms', rows') ->
        List.equal Ident.tvar_equal ms ms'
        && List.equal (List.equal JT.equal_terms) rows rows')
      us us'
  in
  let same = ref 0 and differ = ref 0 and repeated = ref 0 in
  for _ = 1 to 400 do
    let ks = List.take keys (2 + Random.State.int rng 4) in
    let sets = Hashtbl.Poly.create () in
    let initial = Hashtbl.Poly.create () in
    let refs = Hashtbl.Poly.create () in
    List.iter ks ~f:(fun k ->
        let init = [ pool.(Random.State.int rng 5) ] in
        Hashtbl.set initial ~key:k ~data:init;
        Hashtbl.set sets ~key:k ~data:(Set.Poly.of_list init));
    let nref = 1 + Random.State.int rng 3 in
    for r = 1 to nref do
      List.iter ks ~f:(fun k ->
          if Random.State.int rng 3 > 0 then (
            let ts =
              List.init (1 + Random.State.int rng 6) ~f:(fun _ ->
                  pool.(Random.State.int rng 5))
            in
            if List.contains_dup ts ~compare:Stdlib.compare then incr repeated;
            Hashtbl.update sets k ~f:(fun s ->
                Set.union (Option.value_exn s) (Set.Poly.of_list ts));
            Hashtbl.add_multi refs ~key:k ~data:(r, ts)))
    done;
    let units distinct =
      JT.units ~min_keys:2 ~distinct ~term_set:(Hashtbl.find_exn sets)
        ~initial:(Hashtbl.find initial)
        ~refinements:(fun k -> Option.value ~default:[] (Hashtbl.find refs k))
        ks
    in
    if units_equal (units false) (units true) then incr same else incr differ
  done;
  if !differ = 0 && !repeated > 0 then
    pass
      (sprintf "C1: distinct terms give the same units on %d histories (%d lists with repeats)"
         !same !repeated)
  else
    fail
      (sprintf "C1: %d of %d histories differ (%d lists with repeats)" !differ
         (!same + !differ) !repeated);
  let ks = List.take keys 4 in
  let t0 = term 300 and t1 = term 301 in
  let units distinct =
    JT.units ~min_keys:2 ~distinct
      ~term_set:(fun _ -> Set.Poly.of_list [ t0; t1 ])
      ~initial:(fun _ -> Some [ t0 ])
      ~refinements:(fun _ -> [ (1, List.init 12 ~f:(fun _ -> t1)) ])
      ks
  in
  match (units false, units true) with
  | [ (_, rows) ], [ (_, rows') ]
    when List.equal (List.equal JT.equal_terms) rows rows'
         && List.length rows' = 2 ->
      pass "C2: twelve repeats per key over four keys: the same two rows"
  | us, us' ->
      fail
        (sprintf "C2: units %d / %d, expected one unit of two rows each"
           (List.length us) (List.length us'))

let () =
  part_a ();
  part_b ();
  part_b5 ();
  part_c ();
  printf "%d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
