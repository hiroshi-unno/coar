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
   reference (one row dropped) must be reported as not equivalent.

   Part C, [JT.units ~distinct]; Part D, offers as boxes; Part E, the
   [Bind] placement and its naming (each described where it is defined). *)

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

let valid ?(timeout = 10000) phi =
  match
    Z3Smt.Z3interface.check_valid ~timeout:(Some timeout) ~id:None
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
           JT.Rows
             (List.map offer_rows ~f:(fun row -> List.map pos ~f:(List.nth_exn row))) );
       ])
    @ if List.is_empty members2 then [] else [ (members2, JT.Rows rows2) ]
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


(* Part D, offers as boxes ([JT.classes ~boxes], [JT.Boxes]).
   D1: on clauses of the one-point shape, the general shape, a nested unit
   and a unit merged with a key between its members, a unit offered random
   boxes is placed (split at the clause's root, one placement per box) into
   a clause whose universal closure is equivalent (asked of Z3) to the one
   placed with the boxes listed as rows; with one box dropped the two must be
   told apart wherever that box held a vector no other box holds.
   D2: [JT.block_in_boxes] agrees with enumerating the block on random
   blocks and boxes.
   D3: on random histories, [JT.classes ~boxes:true] offers the vectors
   [JT.units] offers (the same set), and a class of twelve keys each
   refined with two terms is offered as boxes. *)
let project members lone offer =
  let pos =
    List.filter_mapi members ~f:(fun i m ->
        if List.mem lone m ~equal:Ident.tvar_equal then Some i else None)
  in
  if List.length pos < 2 then []
  else
    let proj l = List.map pos ~f:(List.nth_exn l) in
    [
      ( proj members,
        match offer with
        | JT.Rows rows -> JT.Rows (List.map rows ~f:proj)
        | JT.Boxes bxs -> JT.Boxes (List.map bxs ~f:proj) );
    ]

let random_subset rng l =
  match List.filter l ~f:(fun _ -> Random.State.bool rng) with
  | [] -> [ List.nth_exn l (Random.State.int rng (List.length l)) ]
  | s -> s

let vector_set offer =
  Set.Poly.of_list (JT.rows_of_offer offer)

(* Every [t >= c /\ t <= c] rewritten to [t = c]: exact over the integers.
   The footprint shapes write a key's term [py = c] as that pair of bounds,
   and their placements quantify a variable that the pair pins; Z3 removes a
   universal pinned by an equality (destructive equality resolution) but not
   one pinned by two bounds, and left such equivalences undecided at 20 s. *)
let rec pin_bounds phi =
  match phi with
  | Formula.BinaryOp (Formula.And, f1, f2, info) -> (
      let f1 = pin_bounds f1 and f2 = pin_bounds f2 in
      match (f1, f2) with
      | ( Formula.Atom (Atom.App (Predicate.Psym T_int.Geq, [ a; c ], _), _),
          Formula.Atom (Atom.App (Predicate.Psym T_int.Leq, [ a'; c' ], _), _) )
        when String.equal (Term.str_of a) (Term.str_of a')
             && String.equal (Term.str_of c) (Term.str_of c') ->
          Formula.eq a c
      | _ -> Formula.mk_and ~info f1 f2)
  | Formula.BinaryOp (op, f1, f2, info) ->
      Formula.mk_binop ~info op (pin_bounds f1) (pin_bounds f2)
  | Formula.UnaryOp (op, f, info) -> Formula.mk_unop ~info op (pin_bounds f)
  | Formula.Bind (b, senv, f, info) -> Formula.mk_bind ~info b senv (pin_bounds f)
  | _ -> phi

(* [a <=> b] asked as its two implications, each a smaller quantified
   question than the equivalence: valid iff both are, invalid iff one is.
   An undecided direction prints both sides, so that the question can be
   replayed. *)
let valid_iff ~what a b =
  let a = pin_bounds a and b = pin_bounds b in
  let ask dir phi =
    let r = valid ~timeout:20000 phi in
    if Option.is_none r then
      eprintf "undecided %s (%s):\n  lhs: %s\n  rhs: %s\n%!" what dir
        (Formula.str_of a) (Formula.str_of b);
    r
  in
  match ask "lhs => rhs" (Formula.mk_imply a b) with
  | Some false -> Some false
  | r1 -> (
      match (r1, ask "rhs => lhs" (Formula.mk_imply b a)) with
      | _, Some false -> Some false
      | Some true, Some true -> Some true
      | _ -> None)

let part_d1 () =
  let rng = Random.State.make [| 1127 |] in
  let strat_eq =
    [
      (tv "K1", (params1, Set.Poly.of_list [ eq_c 0; eq_c 1; eq_p 2 ]));
      (tv "K2", (params1, Set.Poly.of_list [ eq_c 0; eq_c 5 ]));
      (tv "K3", (params1, Set.Poly.of_list [ eq_c 0; eq_p 1 ]));
    ]
  in
  let strat_geq =
    [
      (tv "K1", (params1, Set.Poly.of_list [ geq_c 0; geq_c 3; geq_c 6 ]));
      (tv "K2", (params1, Set.Poly.of_list [ geq_c 1; geq_c 7 ]));
      (tv "K3", (params1, Set.Poly.of_list [ geq_c 2; geq_c 4 ]));
    ]
  in
  let flat =
    Formula.or_of
      [
        key_lit "K1" [ "x" ] "y1";
        key_lit "K2" [ "x" ] "y2";
        key_lit "K3" [ "x" ] "y3";
        papp "P" [ v "y1"; v "y2"; v "y3" ];
        papp "Q" [ v "x" ];
      ]
  in
  let nested =
    Formula.or_of
      [
        Formula.mk_neg (papp "H" [ v "x" ]);
        key_lit "K1" [ "x" ] "y1";
        key_lit "K2" [ "y1" ] "y2";
        key_lit "K3" [ "x" ] "y3";
        papp "P" [ v "y1"; v "y2"; v "y3" ];
      ]
  in
  let chain =
    Formula.or_of
      [
        Formula.mk_neg (papp "H" [ v "x" ]);
        key_lit "K1" [ "x" ] "y1";
        key_lit "K2" [ "y1" ] "y2";
        key_lit "K3" [ "y2" ] "y3";
        papp "P" [ v "y1"; v "y2"; v "y3" ];
      ]
  in
  let shapes =
    [
      ("D1 one-point", strat_eq, flat, [ tv "K1"; tv "K2"; tv "K3" ]);
      ("D1 general", strat_geq, flat, [ tv "K1"; tv "K2"; tv "K3" ]);
      ("D1 nested unit", strat_eq, nested, [ tv "K1"; tv "K2" ]);
      ("D1 nested unit, general", strat_geq, nested, [ tv "K1"; tv "K2" ]);
      ("D1 merged with a key between", strat_eq, chain, [ tv "K1"; tv "K3" ]);
    ]
  in
  let uni_senv = senv_of [ "x"; "y1"; "y2"; "y3" ] in
  List.iter shapes ~f:(fun (name, strat, phi, members) ->
      let strat = Map.Poly.of_alist_exn strat in
      let phi = Logic.ExtTerm.of_old_formula phi in
      let terms_of k = Set.to_list (snd (Map.Poly.find_exn strat k)) in
      let equiv = ref 0 and split = ref 0 and told = ref 0 and asked = ref 0 in
      for _ = 1 to 5 do
        let bxs =
          List.init (2 + Random.State.int rng 2) ~f:(fun _ ->
              List.map members ~f:(fun m -> random_subset rng (terms_of m)))
        in
        let place offer =
          TA.of_clause ~joint:(fun lone -> project members lone offer) ~dedup strat
            (uni_senv, phi)
        in
        let before = Atomic.get TA.box_splits in
        let ub, tb, _ = place (JT.Boxes bxs) in
        if Atomic.get TA.box_splits > before then incr split;
        let ur, tr, _ = place (JT.Rows (JT.rows_of_offer (JT.Boxes bxs))) in
        let cb = closure ub (TA.to_term tb) and cr = closure ur (TA.to_term tr) in
        (match valid_iff ~what:(name ^ " box vs rows") cb cr with
        | Some true -> incr equiv
        | Some false -> fail (name ^ ": box placement NOT equivalent to the rows' placement")
        | None -> fail (name ^ ": Z3 did not decide"));
        (* one box dropped: told apart iff it held a vector no other box holds *)
        let rest = List.tl_exn bxs in
        if
          not
            (Set.is_subset (vector_set (JT.Boxes [ List.hd_exn bxs ]))
               ~of_:(vector_set (JT.Boxes rest)))
        then (
          incr asked;
          let ud, td, _ = place (JT.Boxes rest) in
          match valid_iff ~what:(name ^ " box dropped vs rows") (closure ud (TA.to_term td)) cr with
          | Some false -> incr told
          | Some true -> fail (name ^ ": a box dropped is NOT told apart")
          | None -> fail (name ^ ": a box dropped: Z3 did not decide"))
      done;
      if !equiv = 5 && !split = 5 then
        pass
          (sprintf "%s: 5 of 5 box placements split and equivalent to rows; %d of %d drops told apart"
             name !told !asked)
      else
        fail (sprintf "%s: %d equivalent, %d split, of 5" name !equiv !split))

let part_d2 () =
  let rng = Random.State.make [| 2711 |] in
  let agree = ref 0 and inside = ref 0 in
  for _ = 1 to 500 do
    let n = 1 + Random.State.int rng 4 in
    let pool = List.init 4 ~f:(fun c -> term c) in
    let str _ t = Logic.ExtTerm.str_of t in
    let bxs =
      List.init (Random.State.int rng 4) ~f:(fun _ ->
          List.init n ~f:(fun _ -> random_subset rng pool))
    in
    let block =
      List.init n ~f:(fun _ -> random_subset rng pool)
      |> List.map ~f:(fun ts -> List.dedup_and_sort ~compare:String.compare (List.map ts ~f:(str 0)))
    in
    let vectors =
      Set.Poly.of_list
        (List.map (JT.rows_of_offer (JT.Boxes bxs)) ~f:(List.map ~f:(str 0)))
    in
    let brute = List.for_all (JT.product block) ~f:(Set.mem vectors) in
    if brute then incr inside;
    if Bool.equal brute (JT.block_in_boxes ~str block bxs) then incr agree
  done;
  if !agree = 500 && !inside > 0 && !inside < 500 then
    pass (sprintf "D2: block_in_boxes agrees with enumeration on 500 cases (%d inside)" !inside)
  else fail (sprintf "D2: %d of 500 agree (%d inside)" !agree !inside)

let part_d3 () =
  let rng = Random.State.make [| 3271 |] in
  let pool = Array.init 5 ~f:(fun i -> term (400 + i)) in
  let same = ref 0 and boxed = ref 0 in
  for _ = 1 to 300 do
    let ks = List.take keys (2 + Random.State.int rng 4) in
    let sets = Hashtbl.Poly.create () in
    let initial = Hashtbl.Poly.create () in
    let refs = Hashtbl.Poly.create () in
    List.iter ks ~f:(fun k ->
        let init = [ pool.(Random.State.int rng 5) ] in
        Hashtbl.set initial ~key:k ~data:init;
        Hashtbl.set sets ~key:k ~data:(Set.Poly.of_list init));
    for r = 1 to 1 + Random.State.int rng 3 do
      List.iter ks ~f:(fun k ->
          if Random.State.int rng 3 > 0 then (
            let ts =
              List.init (1 + Random.State.int rng 3) ~f:(fun _ ->
                  pool.(Random.State.int rng 5))
            in
            Hashtbl.update sets k ~f:(fun s ->
                Set.union (Option.value_exn s) (Set.Poly.of_list ts));
            Hashtbl.add_multi refs ~key:k ~data:(r, ts)))
    done;
    let args = (Hashtbl.find_exn sets, Hashtbl.find initial, fun k ->
        Option.value ~default:[] (Hashtbl.find refs k)) in
    let term_set, initial, refinements = args in
    let rows = JT.units ~min_keys:2 ~term_set ~initial ~refinements ks in
    let offers = JT.classes ~boxes:true ~min_keys:2 ~term_set ~initial ~refinements ks in
    if
      List.exists offers ~f:(fun (_, o) ->
          match o with JT.Boxes _ -> true | JT.Rows _ -> false)
    then incr boxed;
    (* [List.equal] needs both lists at one type: a unit list and an offer
       list are compared pairwise instead *)
    if
      match
        List.for_all2 rows offers ~f:(fun (ms, rows) (ms', o) ->
            List.equal Ident.tvar_equal ms ms'
            && Set.equal (Set.Poly.of_list rows) (vector_set o))
      with
      | List.Or_unequal_lengths.Ok b -> b
      | List.Or_unequal_lengths.Unequal_lengths -> false
    then incr same
  done;
  if !same = 300 && !boxed > 0 then
    pass (sprintf "D3: boxes offer the rows' vectors on 300 histories (%d with boxes)" !boxed)
  else fail (sprintf "D3: %d of 300 the same, %d with boxes" !same !boxed);
  let ks = List.init 12 ~f:(fun i -> tv (sprintf "L%d" i)) in
  let t0 = term 400 and t1 = term 401 and t2 = term 402 in
  match
    JT.classes ~boxes:true ~term_set:(fun _ -> Set.Poly.of_list [ t0; t1; t2 ])
      ~initial:(fun _ -> Some [ t0 ])
      ~refinements:(fun _ -> [ (1, [ t1; t2 ]) ])
      ks
  with
  | [ (_, JT.Boxes [ b0; b1 ]) ]
    when List.for_all b0 ~f:(fun l -> List.length l = 1)
         && List.for_all b1 ~f:(fun l -> List.length l = 2) ->
      pass "D3: twelve keys refined with two terms each: two boxes, 2^12 + 1 vectors unbuilt"
  | _ -> fail "D3: twelve keys refined with two terms each are not offered as two boxes"

(* ------------------------------------------------------------------ *)
(* Part E, the [Bind] placement ([TA.of_clause ~bind:true],
   [bind_term_alternatives]) and its naming ([CheckCnf.name_tree]): on
   random small clauses of the one-point shape, two to four keys of two or
   three terms each, some nested (a key's argument a result of another key),
   the results meeting in one conjunctive body under the keys' literals,
   (a) the [Bind] tree read as a formula is equivalent (Z3, universal
       closures) to the copies' tree placed without [bind];
   (b) a clause with a key of two or more terms gets a [Bind] node, and the
       [Bind] tree has no more alternatives than the copies' tree;
   (c) the named [Bind] tree with each new predicate [N] replaced by the
       negation of its definition's body ([N := not B]) is equivalent to the
       copies' tree (the witness half of exactness);
   (d) the definitions and the named clause imply the copies' tree, the new
       predicates uninterpreted (the soundness half);
   (e) the [Bind] naming draws no more definitions than the copies' naming;
   and a mutant dropping a row of the outermost [Bind] is told apart from
   the copies' tree on at least one clause. *)

module CC = MuStrat.Solver.CheckCnf

(* a nested key's parameters: [p2] is the outer key's result *)
let params2 = [ (tv "p1", lint); (tv "p2", lint); (tv "py", lint) ]
let eq_q c = kterm (Formula.eq (v "py") (T_int.mk_add (v "p2") (n c)))

let rec count_binds = function
  | TA.Leaf _ -> 0
  | TA.And ts | TA.Or ts | TA.Alts ts -> List.sum (module Int) ts ~f:count_binds
  | TA.Bind { TA.body; _ } -> 1 + count_binds body

(* the first [Bind] with two or more rows, reached outermost first, with its
   last row dropped *)
let rec drop_row = function
  | TA.Leaf _ as t -> (t, false)
  | TA.And ts ->
      let ts, d = drop_list ts in
      (TA.And ts, d)
  | TA.Or ts ->
      let ts, d = drop_list ts in
      (TA.Or ts, d)
  | TA.Alts ts ->
      let ts, d = drop_list ts in
      (TA.Alts ts, d)
  | TA.Bind b when List.length b.TA.rows >= 2 ->
      (TA.Bind { b with TA.rows = List.drop_last_exn b.TA.rows }, true)
  | TA.Bind b ->
      let body, d = drop_row b.TA.body in
      (TA.Bind { b with TA.body }, d)

and drop_list ts =
  let d, ts =
    List.fold_map ts ~init:false ~f:(fun d t ->
        if d then (d, t)
        else
          let t, d = drop_row t in
          (d, t))
  in
  (ts, d)

let closure_with exi uni_senv phi =
  Formula.forall
    (List.map (Map.Poly.to_alist uni_senv) ~f:(fun (x, s) ->
         (x, Logic.ExtTerm.to_old_sort s)))
    (Logic.ExtTerm.to_old_fml exi uni_senv phi)

(* [name_tree] with the leaves kept as they are and fresh names [Alt_<i>] *)
let name uni_senv tree =
  let new_senv = ref Map.Poly.empty in
  let c = ref 0 in
  let fresh sort =
    incr c;
    let n = tv (sprintf "Alt_%d" !c) in
    new_senv := Map.Poly.set !new_senv ~key:n ~data:sort;
    n
  in
  let exi_senv_of () =
    Map.Poly.merge preds !new_senv ~f:(fun ~key:_ -> function
      | `Left s | `Right s | `Both (s, _) -> Some s)
  in
  let (_, phi), defs = CC.name_tree ~fresh ~exi_senv_of Fn.id (uni_senv, tree) in
  (phi, defs, exi_senv_of ())

(* every new predicate replaced by the negation of its definition's body,
   inner definitions (listed first) substituted into outer ones *)
let unname news phi defs =
  let sub =
    List.fold defs ~init:Map.Poly.empty ~f:(fun sub (zs, d) ->
        let is_napp t =
          match Logic.Term.let_apps t with
          | Logic.Var (n, _), _ -> Map.Poly.mem news n
          | _ -> false
        in
        let napps, rest = List.partition_tf (Logic.BoolTerm.disjuncts_of d) ~f:is_napp in
        match napps with
        | [ napp ] -> (
            match Logic.Term.let_apps napp with
            | Logic.Var (n, _), args ->
                let params =
                  List.map args ~f:(function
                    | Logic.Var (z, _) -> (z, Map.Poly.find_exn zs z)
                    | _ -> failwith "a definition's argument is not a variable")
                in
                Map.Poly.set sub ~key:n
                  ~data:
                    (Logic.ExtTerm.mk_lambda params
                       (Logic.BoolTerm.neg_of
                          (Logic.ExtTerm.subst sub (Logic.BoolTerm.or_of rest))))
            | _ -> failwith "unreachable")
        | _ -> failwith "a definition without exactly one new atom")
  in
  Logic.ExtTerm.subst sub phi

(* the applications [(N, args)] of a new predicate [N] in [t], outside binders
   (the named clause and the definitions have none) *)
let rec new_apps news t acc =
  match t with
  | Logic.App _ -> (
      let h, args = Logic.Term.let_apps t in
      let acc = List.fold args ~init:acc ~f:(fun acc a -> new_apps news a acc) in
      match h with
      | Logic.Var (n, _) when Map.Poly.mem news n -> (n, args) :: acc
      | Logic.Var _ | Logic.Con _ -> acc
      | h -> new_apps news h acc)
  | _ -> acc

(* The instances of the definitions [N(z) \/ B(z)] at the arguments of every
   application of a new predicate reachable from [phi]: those in [phi], then
   those in each instance drawn (an outer definition's body applies the inner
   predicates).  Finite, since a definition's body applies only predicates
   defined before it.  Each instance follows from its universally closed
   definition, so a clause implied by [phi] and these instances is implied by
   [phi] and the definitions: the same soundness half (d), asked without
   quantifiers over the new predicates, which Z3 decides where the quantified
   question can come back unknown. *)
and def_instances news defs phi =
  let def_of =
    List.fold defs ~init:Map.Poly.empty ~f:(fun m (_, d) ->
        List.fold (Logic.BoolTerm.disjuncts_of d) ~init:m ~f:(fun m a ->
            match Logic.Term.let_apps a with
            | Logic.Var (n, _), args when Map.Poly.mem news n ->
                let params =
                  List.map args ~f:(function
                    | Logic.Var (z, _) -> z
                    | _ -> failwith "a definition's argument is not a variable")
                in
                Map.Poly.set m ~key:n ~data:(params, d)
            | _ -> m))
  in
  let rec go seen insts = function
    | [] -> insts
    | (n, args) :: rest ->
        if List.mem seen (n, args) ~equal:Stdlib.( = ) then go seen insts rest
        else
          let seen = (n, args) :: seen in
          match Map.Poly.find def_of n with
          | None -> go seen insts rest
          | Some (params, d) ->
              let inst =
                Logic.ExtTerm.subst
                  (Map.Poly.of_alist_exn (List.zip_exn params args))
                  d
              in
              go seen (inst :: insts) (new_apps news inst [] @ rest)
  in
  go [] [] (new_apps news phi [])

let part_e () =
  let rng = Random.State.make [| 482 |] in
  let cases = 30 in
  let told_apart = ref 0 and mutants = ref 0 in
  let fails = ref 0 in
  let bad_case what = incr fails; fail what in
  for c = 1 to cases do
    let nk = 2 + Random.State.int rng 3 in
    let ks = List.init nk ~f:(fun i -> sprintf "K%d" (i + 1)) in
    let ys = List.init nk ~f:(fun i -> sprintf "y%d" (i + 1)) in
    (* key [i] nested in a later key [j]: its arguments [x] and [y_j], its
       terms possibly reading [y_j]; every key reads [x], so that no
       universal is inner to a key's choice and the one-point rule applies *)
    let outer =
      List.init nk ~f:(fun i ->
          if i + 1 < nk && Random.State.int rng 3 = 0 then
            Some (List.nth_exn ys (i + 1 + Random.State.int rng (nk - i - 1)))
          else None)
    in
    let strat =
      List.mapi ks ~f:(fun i k ->
          let nt = 1 + Random.State.int rng 3 in
          let nested = Option.is_some (List.nth_exn outer i) in
          let terms =
            List.init nt ~f:(fun j ->
                let c = (10 * i) + j in
                match Random.State.int rng (if nested then 3 else 2) with
                | 0 -> eq_c c
                | 1 -> eq_p c
                | _ -> eq_q c)
          in
          (tv k, ((if nested then params2 else params1), Set.Poly.of_list terms)))
    in
    let lits =
      List.mapi ks ~f:(fun i k ->
          key_lit k
            ("x" :: Option.to_list (List.nth_exn outer i))
            (List.nth_exn ys i))
    in
    let pick () = v (List.nth_exn ("x" :: ys) (Random.State.int rng (nk + 1))) in
    let neg a = Formula.mk_neg a in
    let body =
      Formula.and_of
        ([
           Formula.or_of
             [ neg (papp "P" [ pick (); pick (); pick () ]); neg (papp "Q" [ pick () ]) ];
           neg (papp "Q" [ pick () ]);
           Formula.or_of [ neg (papp "H" [ pick () ]); Formula.geq (pick ()) (pick ()) ];
         ]
        @ List.map ys ~f:(fun y -> Formula.or_of [ neg (papp "Q" [ v y ]); Formula.leq (v y) (v "x") ])
        @ if Random.State.int rng 4 = 0 then [ papp "H" [ pick () ] ] else [])
    in
    let phi =
      Formula.or_of
        (lits @ [ body ] @ if Random.State.bool rng then [ papp "H" [ v "x" ] ] else [])
    in
    let name_c = sprintf "E%d (%d keys)" c nk in
    let uni_senv = senv_of ("x" :: ys) in
    let phi = Logic.ExtTerm.of_old_formula phi in
    let strat = Map.Poly.of_alist_exn strat in
    let ub, tb, _ = TA.of_clause ~bind:true ~dedup strat (uni_senv, phi) in
    let up, tp, _ = TA.of_clause ~dedup strat (uni_senv, phi) in
    let cp = closure up (TA.to_term tp) in
    (* (a) *)
    (match valid (Formula.mk_iff (closure ub (TA.to_term tb)) cp) with
    | Some true -> ()
    | Some false -> bad_case (name_c ^ ": the Bind tree is NOT equivalent to the copies")
    | None -> bad_case (name_c ^ ": (a) Z3 did not decide"));
    (* (b) *)
    let multi =
      Map.Poly.exists strat ~f:(fun (_, ts) -> Set.length ts >= 2)
    in
    if multi && count_binds tb = 0 then
      bad_case (name_c ^ ": a key of two or more terms and no Bind node");
    if TA.num_alternatives tb > TA.num_alternatives tp then
      bad_case
        (sprintf "%s: the Bind tree has more alternatives (%d) than the copies (%d)"
           name_c (TA.num_alternatives tb) (TA.num_alternatives tp));
    (* (c), (d), (e) *)
    let nphi, defs, exi = name ub tb in
    let _, defs_p, _ = name up tp in
    let news = Map.Poly.filter_keys exi ~f:(fun k -> not (Map.Poly.mem preds k)) in
    (match valid (Formula.mk_iff (closure ub (unname news nphi defs)) cp) with
    | Some true -> ()
    | Some false -> bad_case (name_c ^ ": the named Bind tree with N := not B is NOT the clause")
    | None -> bad_case (name_c ^ ": (c) Z3 did not decide"));
    (let by_instances =
       let senv =
         Map.Poly.merge ub up ~f:(fun ~key:_ -> function
           | `Left s | `Right s | `Both (s, _) -> Some s)
       in
       let hyp = Logic.BoolTerm.and_of (nphi :: def_instances news defs nphi) in
       valid
         (closure_with exi senv
            (Logic.BoolTerm.or_of [ Logic.BoolTerm.neg_of hyp; TA.to_term tp ]))
     in
     match by_instances with
     | Some true -> ()
     | _ -> (
         let hyp =
           Formula.and_of
             (closure_with exi ub nphi
             :: List.map defs ~f:(fun (zs, d) -> closure_with exi zs d))
         in
         match valid (Formula.mk_imply hyp cp) with
         | Some true -> ()
         | Some false -> bad_case (name_c ^ ": the named Bind tree does NOT imply the clause")
         | None -> bad_case (name_c ^ ": (d) Z3 did not decide")));
    if List.length defs > List.length defs_p then
      bad_case
        (sprintf "%s: the Bind naming draws %d definitions, the copies' %d" name_c
           (List.length defs) (List.length defs_p));
    (* the mutant *)
    let tm, dropped = drop_row tb in
    if dropped then (
      incr mutants;
      match valid (Formula.mk_iff (closure ub (TA.to_term tm)) cp) with
      | Some false -> incr told_apart
      | _ -> ())
  done;
  if !fails = 0 then
    pass
      (sprintf
         "E: %d random clauses, Bind placement and naming equivalent to the copies \
          (expansion, N := not B, definitions imply the clause), no larger"
         cases);
  if !told_apart > 0 then
    pass (sprintf "E: a row dropped from a Bind is told apart (%d of %d mutants)" !told_apart !mutants)
  else fail (sprintf "E: no mutant of %d with a row dropped was told apart" !mutants)

let () =
  part_a ();
  part_b ();
  part_b5 ();
  part_c ();
  part_d1 ();
  part_d2 ();
  part_d3 ();
  part_e ();
  printf "%d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
