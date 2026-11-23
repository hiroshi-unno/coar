(* The eight generated classes of the Houdini-style pre-pass, its quota for
 * quantified atoms, its wall-clock budget, and the rule that nothing it
 * generates reaches the synthesizer.  What is held:
 *
 *   frame:       every equation equates two terms of one sort reached from
 *                two DIFFERENT parameters (an entry value and a current one),
 *                through single-constructor selectors; the limit bounds it;
 *   membership:  a Boolean relation the unknown carries is applied to the
 *                reached terms of its index sorts, curried arrays included,
 *                and a non-recursive Boolean definition is instantiated at
 *                them; no atom leaves the parameters; the limit bounds it;
 *   inequality:  the sign facts, the orders between two reached integer
 *                terms (sequence lengths included) and the difference bounds
 *                [t1 <= t2 - t3] are produced, the signs first under a small
 *                limit;
 *   quantified:  a quantified subformula of the sources is moved onto the
 *                unknown's reached terms by sort; a one-point existential
 *                ([exists v. v = t /\ ...]) is looked through, not offered;
 *                a formula over a sort no parameter reaches gives nothing;
 *                the input's own group comes before the clauses';
 *   inclusion:   for a Boolean relation of two or more arguments (or a
 *                Boolean definition of two or more formals) and two distinct
 *                reached terms t1, t2 of its first argument's sort,
 *                [forall z. R(t1, z) => R(t2, z)] in both orders, over the
 *                parameters only; a one-argument relation or a single
 *                reached term gives nothing; the limit bounds it and 0 gives
 *                none;
 *   length sum:  [len s + x = t] over a reached sequence, a shift (zero or
 *                a reached integer term) and a reached target, as a produces
 *                relation needs ([len s + a.start = b.start]);
 *   affine:      [forall i. 0 <= i < len s => s[i] = t + i] for a reached
 *                integer sequence and zero or a reached integer term;
 *   three terms: [x = y - z] over three reached integer terms, one of the two
 *                symmetric readings ([n = b.start - it0.start]); each of the
 *                three is bounded by its limit and gives none at 0;
 *   guarded:     [len s = 0 \/ t1 <= t2] over a reached sequence and two
 *                distinct reached integer terms, bounded, none at 0; the
 *                counting quota keeps the other classes' atoms as they are
 *                and adds the counting atoms on top up to its bound;
 *   skip:        with [skip_constructor_equations], a definition whose body
 *                is [x = c(.., a, ..)] for the varied formal [a] gives no
 *                inclusion between two parameters, while one over a proper
 *                function of [a], an inequality and a Boolean array
 *                relation still give theirs;
 *   quota:       with a quota, quantified atoms are kept beside the cap, not
 *                cut first; without one, the single ranking of before; with
 *                an inclusion quota, the atoms the other classes keep are
 *                exactly those kept with no inclusion, and the inclusions
 *                are added after them up to their own quota, while without
 *                one an inclusion competes for the quantified quota; the
 *                affine quota does the same for the affine family, after the
 *                inclusions when both are set;
 *   census:      two atoms differing in bound-variable names, disjunct order
 *                or the sides of an equation share a census key, and
 *                different atoms do not;
 *   budget:      a spent budget asks no question and reports nothing to try,
 *                and a problem with nothing to try asks no question;
 *   isolation:   with every class switched on, the qualifier generator the
 *                synthesizer uses returns the same qualifiers for the
 *                unknown before and after the pre-pass has generated its
 *                candidates, and the problem's declared atoms are unchanged.
 *
 * No solver is asked: the generators are syntactic, a spent budget returns
 * before the first question, and qualifier generation with no example asks
 * nothing.  Build and run from the repository root with
 *   dune build test/houdini_cands2.exe && ./_build/default/test/houdini_cands2.exe *)

open Core
open Ast
open Ast.LogicOld
open Common.Ext
module HC = Houdini.Candidates

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

let parse_exn text =
  let file = Filename_unix.temp_file "houdini_cands2" ".smt2" in
  Out_channel.write_all file ~data:text;
  let res = PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true file in
  Sys_unix.remove file;
  PCSP.Problem.to_cnf res

let strs phis = List.map phis ~f:Formula.str_of
let has phis s = List.exists (strs phis) ~f:(String.equal s)
let v name sort = (Ident.Tvar name, sort)
let var (x, s) = Term.mk_var x s
let int n = T_int.mk_int (Z.of_int n)

(* the parameters an unknown of this signature gets, read from a problem *)
let params_of text pvar =
  let pcsp = parse_exn text in
  let data = Map.Poly.find_exn (PCSP.Problem.senv_of pcsp) (Ident.Tvar pvar) in
  List.mapi (Logic.Sort.args_of data) ~f:(fun i s ->
      (Ident.Tvar (sprintf "x%d" (i + 1)), Logic.ExtTerm.to_old_sort s))

let pair_problem =
  {|(set-logic HORN)
(declare-datatypes ((Pair 0)) (((pair (fst Int) (snd Int)))))
(declare-fun P (Pair Pair) Bool)
(assert (forall ((a Pair) (b Pair)) (=> (= a b) (P a b))))
(assert (forall ((a Pair) (b Pair)) (=> (P a b) true)))
(check-sat)
|}

(* the parameters an atom mentions *)
let params_in pset phi = Set.inter (Formula.tvs_of phi) pset

(* ---- frame ---- *)

let () =
  let ps = params_of pair_problem "P" in
  let pset = Set.Poly.of_list (List.map ps ~f:fst) in
  let fr = HC.frame_equations ~limit:50 ps in
  check "frame: equations are produced over two pair parameters"
    (not (List.is_empty fr));
  check "frame: every one an equation between two different parameters"
    (List.for_all fr ~f:(fun phi ->
         Formula.is_eq phi && Set.length (params_in pset phi) = 2));
  check "frame: a field of one equated with the same field of the other"
    (List.exists (strs fr) ~f:(fun s ->
         String.is_substring s ~substring:"fst"
         && String.is_substring s ~substring:"x1"
         && String.is_substring s ~substring:"x2"));
  check "frame: the limit bounds it"
    (List.length (HC.frame_equations ~limit:2 ps) = 2
    && List.is_empty (HC.frame_equations ~limit:0 ps));
  let a = v "a" T_int.SInt in
  check "frame: one parameter gives nothing"
    (List.is_empty (HC.frame_equations ~limit:10 [ a ]))

(* ---- membership ---- *)

let () =
  let r = v "r" (T_array.SArray (T_int.SInt, T_bool.SBool)) in
  let r2 =
    v "r2"
      (T_array.SArray (T_int.SInt, T_array.SArray (T_int.SInt, T_bool.SBool)))
  in
  let a = v "a" T_int.SInt and b = v "b" T_int.SInt in
  let ps = [ r; a; b ] in
  let m = HC.memberships ~limit:10 ~defs:(FunEnv.mk_empty ()) ps in
  let mem x t =
    Formula.str_of
      (HC.normal
         (Formula.eq (T_array.mk_select_app (var x) t) (T_bool.mk_true ())))
  in
  check "membership: the relation at each reached index"
    (has m (mem r [ var a ]) && has m (mem r [ var b ]));
  let m2 = HC.memberships ~limit:10 ~defs:(FunEnv.mk_empty ()) [ r2; a; b ] in
  check "membership: a curried relation at every pair"
    (List.length m2 = 4 && has m2 (mem r2 [ var a; var b ]));
  check "membership: the limit bounds it"
    (List.length
       (HC.memberships ~limit:2 ~defs:(FunEnv.mk_empty ()) [ r2; a; b ])
    = 2);
  let pcsp =
    parse_exn
      {|(set-logic HORN)
(define-fun bound ((z Int)) Bool (<= z 10))
(declare-fun P (Int) Bool)
(assert (forall ((x Int)) (=> (= x 0) (P x))))
(assert (forall ((x Int)) (=> (P x) (bound x))))
(check-sat)
|}
  in
  ignore pcsp;
  let md = HC.memberships ~limit:10 ~defs:(get_inlined_defs ()) [ a ] in
  check "membership: a Boolean definition instantiated at the parameter"
    (has md (Formula.str_of (HC.normal (Formula.leq (var a) (int 10)))));
  let pset = Set.Poly.of_list [ fst r; fst a; fst b ] in
  check "membership: nothing outside the parameters"
    (List.for_all (m @ md) ~f:(fun phi ->
         Set.is_subset (Formula.tvs_of phi) ~of_:pset))

(* ---- inequality ---- *)

let () =
  let a = v "a" T_int.SInt and b = v "b" T_int.SInt and c = v "c" T_int.SInt in
  let s = v "s" (T_seq.SSeq T_int.SInt) in
  let ps = [ a; b; c; s ] in
  let ineq = HC.inequalities ~limit:500 ps in
  let n phi = Formula.str_of (HC.normal phi) in
  let len = T_seq.mk_len T_int.SInt (var s) in
  check "inequality: a sign fact"
    (has ineq (n (Formula.leq (T_int.zero ()) (var a))));
  check "inequality: an equation with zero"
    (has ineq (n (Formula.eq (var a) (T_int.zero ()))));
  check "inequality: an order" (has ineq (n (Formula.leq (var a) (var b))));
  check "inequality: an order with a length"
    (has ineq (n (Formula.leq len (var b))));
  check "inequality: a difference bound in both readings"
    (has ineq (n (Formula.leq len (T_int.mk_sub (var b) (var c))))
    && has ineq (n (Formula.leq (var c) (T_int.mk_sub (var b) len))));
  let small = HC.inequalities ~limit:3 ps in
  check "inequality: a small limit keeps the sign facts"
    (List.length small = 3
    && List.for_all small ~f:(fun phi -> Set.length (Formula.tvs_of phi) = 1));
  check "inequality: limit 0 gives none"
    (List.is_empty (HC.inequalities ~limit:0 ps))

(* ---- quantified ---- *)

let () =
  let r = v "r" (T_seq.SSeq T_int.SInt) and k = v "k" T_int.SInt in
  let j = v "j" T_int.SInt in
  let nth t = T_seq.mk_nth T_int.SInt t (var j) in
  let post rr kk =
    Formula.forall [ j ]
      (Formula.mk_imply
         (Formula.and_of
            [
              Formula.leq (T_int.zero ()) (var j);
              Formula.lt (var j) (T_seq.mk_len T_int.SInt rr);
            ])
         (Formula.geq (nth rr) kk))
  in
  let out = v "out" (T_seq.SSeq T_int.SInt) and m = v "m" T_int.SInt in
  let ps = [ out; m ] in
  let q =
    HC.quantified_facts ~limit:10 ~sources:[ [ post (var r) (var k) ] ] ps
  in
  check "quantified: a postcondition moved onto the parameters"
    (List.exists q ~f:(fun phi ->
         List.exists (HC.census_keys phi) ~f:(fun key ->
             List.mem
               (HC.census_keys (post (var out) (var m)))
               key ~equal:String.equal)));
  let w = v "w" T_int.SInt in
  let one_point =
    Formula.exists [ w ]
      (Formula.and_of
         [ Formula.eq (var w) (var k); Formula.geq (var w) (var k) ])
  in
  check "quantified: a one-point existential is not offered"
    (List.for_all (HC.quantified_facts ~limit:10 ~sources:[ [ one_point ] ] ps)
       ~f:(fun phi -> not (Formula.is_exists phi)));
  let bset = v "t" T_bool.SBool in
  let foreign =
    Formula.forall [ j ]
      (Formula.or_of
         [ Formula.of_bool_term (var bset); Formula.geq (var j) (var j) ])
  in
  check
    "quantified: a free variable of a sort no parameter reaches gives nothing"
    (List.is_empty (HC.quantified_facts ~limit:10 ~sources:[ [ foreign ] ] ps));
  let small = post (var r) (int 0) and big = post (var r) (var k) in
  let q2 = HC.quantified_facts ~limit:1 ~sources:[ [ big ]; [ small ] ] ps in
  check "quantified: the first group before the second"
    (List.length q2 = 1
    && List.exists
         (HC.census_keys (List.hd_exn q2))
         ~f:(fun key ->
           List.mem
             (HC.census_keys (post (var out) (var m)))
             key ~equal:String.equal));
  let vacuous =
    Formula.forall [ j ]
      (Formula.or_of
         [ Formula.geq (var j) (var j); Formula.geq (var k) (var k) ])
  in
  check "quantified: a quantifier over a literal is not offered"
    (List.is_empty (HC.quantified_facts ~limit:10 ~sources:[ [ vacuous ] ] ps)
    && not (HC.usable ps (Formula.forall [ j ] (Formula.mk_true ()))));
  check "quantified: limit 0 gives none"
    (List.is_empty (HC.quantified_facts ~limit:0 ~sources:[ [ big ] ] ps));
  (* a closed sentence of the first group (the shape of a termination
     clause a preprocessing step dropped as valid) ahead of an open fact *)
  let sentence =
    Formula.forall [ j ]
      (Formula.or_of
         [
           Formula.leq (T_int.zero ()) (T_int.mk_neg (var j));
           Formula.geq (var j) (T_int.zero ());
         ])
  in
  let src = [ [ sentence ]; [ big ] ] in
  let strs = List.map ~f:Formula.str_of in
  let before = HC.quantified_facts ~limit:1 ~sources:src ps in
  let off_in, off_beside =
    HC.quantified_facts_split ~limit:1 ~sources:src ps
  in
  let inside, beside =
    HC.quantified_facts_split ~closed_beside:true ~limit:1 ~sources:src ps
  in
  let closed phi = Set.is_empty (Formula.tvs_of phi) in
  check "quantified: the closed sentence takes the only slot without the switch"
    (List.length before = 1 && closed (List.hd_exn before));
  check "quantified: the split without the switch is the list"
    (List.equal String.equal (strs off_in) (strs before)
    && List.is_empty off_beside);
  check "quantified: with the switch nothing closed is inside"
    (not (List.exists inside ~f:closed));
  check "quantified: with the switch every atom of before is offered"
    (List.for_all (strs before) ~f:(fun s ->
         List.mem (strs (inside @ beside)) s ~equal:String.equal));
  check "quantified: with the switch the displaced open fact is beside"
    (List.count beside ~f:closed = 1
    && List.count beside ~f:(Fn.non closed) = 1)

(* ---- inclusion ---- *)

let () =
  let r2 =
    v "r2"
      (T_array.SArray (T_int.SInt, T_array.SArray (T_int.SInt, T_bool.SBool)))
  in
  let a = v "a" T_int.SInt and b = v "b" T_int.SInt and c = v "c" T_int.SInt in
  let ps = [ r2; a; b ] in
  let defs = FunEnv.mk_empty () in
  let inc = HC.inclusions ~limit:10 ~defs ps in
  let pset = Set.Poly.of_list (List.map ps ~f:fst) in
  let incl t1 t2 =
    let z = v "z" T_int.SInt in
    let mem t =
      Formula.eq
        (T_array.mk_select_app (var r2) [ var t; var z ])
        (T_bool.mk_true ())
    in
    Formula.forall [ z ] (Formula.mk_imply (mem t1) (mem t2))
  in
  let census_has phis phi =
    List.exists phis ~f:(fun p ->
        List.exists (HC.census_keys p) ~f:(fun key ->
            List.mem (HC.census_keys phi) key ~equal:String.equal))
  in
  check "inclusion: forall z. r2[a][z] => r2[b][z] between two reached terms"
    (census_has inc (incl a b));
  check "inclusion: and the other order"
    (census_has inc (incl b a));
  check "inclusion: every atom a universal over the parameters only"
    ((not (List.is_empty inc))
    && List.for_all inc ~f:(fun phi ->
           Formula.is_forall phi && Set.is_subset (Formula.tvs_of phi) ~of_:pset
           && HC.usable ps phi));
  check "inclusion: no term included in itself"
    (not (census_has inc (incl a a)));
  check "inclusion: the limit bounds it"
    (List.length (HC.inclusions ~limit:1 ~defs [ r2; a; b; c ]) = 1
    && List.length (HC.inclusions ~limit:10 ~defs [ r2; a; b; c ]) = 6);
  check "inclusion: limit 0 gives none"
    (List.is_empty (HC.inclusions ~limit:0 ~defs ps));
  let r1 = v "r1" (T_array.SArray (T_int.SInt, T_bool.SBool)) in
  check "inclusion: a relation of one argument gives nothing"
    (List.is_empty (HC.inclusions ~limit:10 ~defs [ r1; a; b ]));
  check "inclusion: one reached term of the first sort gives nothing"
    (List.is_empty (HC.inclusions ~limit:10 ~defs [ r2; a ]));
  let _ =
    parse_exn
      {|(set-logic HORN)
(define-fun below ((u Int) (w Int)) Bool (<= w u))
(declare-fun P (Int Int) Bool)
(assert (forall ((x Int) (y Int)) (=> (= x y) (P x y))))
(assert (forall ((x Int) (y Int)) (=> (P x y) (below x y))))
(check-sat)
|}
  in
  let incd = HC.inclusions ~limit:10 ~defs:(get_inlined_defs ()) [ a; b ] in
  let z = v "z" T_int.SInt in
  check "inclusion: a two-formal Boolean definition, the rest bound"
    (census_has incd
       (Formula.forall [ z ]
          (Formula.mk_imply
             (Formula.leq (var z) (var a))
             (Formula.leq (var z) (var b)))))

(* the skip of constructor-equation relations: [rel]'s body is
   [h2 = mut a h1], so its inclusions are equivalent to [a = b], which the
   frame family offers over two parameters, and are skipped; [relp]'s
   [h2 = mut (a + 1) h1] is only implied by [a = b] and is kept, and
   [below] (an inequality) is kept *)
let () =
  let _ =
    parse_exn
      {|(set-logic HORN)
(declare-datatypes ((M 0)) (((mut (cur Int) (fin Int)))))
(define-fun rel ((a Int) (h1 Int) (h2 M)) Bool (= h2 (mut a h1)))
(define-fun relp ((a Int) (h1 Int) (h2 M)) Bool (= (mut (+ a 1) h1) h2))
(define-fun below ((u Int) (w Int)) Bool (<= w u))
(declare-fun P (Int Int) Bool)
(assert (forall ((x Int) (y Int)) (=> (= x y) (P x y))))
(assert (forall ((x Int) (y Int) (m M)) (=> (and (P x y) (rel x y m) (relp x y m)) (below x y))))
(check-sat)
|}
  in
  let a = v "a" T_int.SInt and b = v "b" T_int.SInt in
  let defs = get_inlined_defs () in
  let off = strs (HC.inclusions ~limit:50 ~defs [ a; b ]) in
  let on =
    strs
      (HC.inclusions ~skip_constructor_equations:true ~limit:50 ~defs [ a; b ])
  in
  let dropped =
    List.filter off ~f:(fun s -> not (List.mem on s ~equal:String.equal))
  in
  let plus s = String.is_substring s ~substring:"+" in
  let mutq s = String.is_substring s ~substring:"mut" in
  check "skip: off, a constructor-equation relation gives inclusions"
    (List.count off ~f:(fun s -> mutq s && not (plus s)) = 2);
  check "skip: on, exactly its two inclusions are dropped"
    (List.length dropped = 2
    && List.for_all dropped ~f:(fun s -> mutq s && not (plus s))
    && List.for_all on ~f:(fun s -> List.mem off s ~equal:String.equal));
  check "skip: on, a constructor over a proper function of the formal is kept"
    (List.count on ~f:(fun s -> mutq s && plus s) = 2);
  check "skip: on, a definition by an inequality is kept"
    (List.exists on ~f:(fun s -> (not (mutq s)) && String.is_substring s ~substring:"<="));
  let r2 =
    v "r2"
      (T_array.SArray (T_int.SInt, T_array.SArray (T_int.SInt, T_bool.SBool)))
  in
  check "skip: on, a Boolean array relation is kept"
    (List.length
       (HC.inclusions ~skip_constructor_equations:true ~limit:50
          ~defs:(FunEnv.mk_empty ()) [ r2; a; b ])
    = 2);
  let a2 = v "a2" T_int.SInt in
  check "skip: the frame test, two parameters of an equatable sort"
    (HC.skip_pair (var a) (var a2) && not (HC.skip_pair (var a) (var a)))

(* ---- quota ---- *)

let () =
  let a = v "a" T_int.SInt and z = v "z" T_int.SInt in
  let ps = [ a ] in
  let qf1 = Formula.leq (var a) (int 1) and qf2 = Formula.leq (var a) (int 2) in
  let qu =
    Formula.forall [ z ]
      (Formula.or_of
         [ Formula.leq (var a) (var z); Formula.gt (var a) (var z) ])
  in
  let merge quota cap =
    HC.merge ~quota ~dtenv:Map.Poly.empty ~cap ~params:ps ~declared:[]
      ~generated:[ qu; qf1; qf2 ] ()
  in
  check "quota: without one, the cap cuts the quantified atom first"
    (List.equal String.equal (strs (merge 0 2)) (strs [ qf1; qf2 ]));
  check "quota: with one, it is kept beside the cap"
    (List.equal String.equal (strs (merge 1 2)) (strs [ qf1; qf2; qu ]));
  check "quota: and the cap still bounds the quantifier-free ones"
    (List.equal String.equal (strs (merge 1 1)) (strs [ qf1; qu ]));
  (* the inclusion quota: an inclusion is smaller than [qu2], so ranked with
     it under quota 1 it displaces it; under a quota of its own the others'
     kept set is the set kept with no inclusion, and inclusions come on top *)
  let b = v "b" T_int.SInt in
  let ps2 = [ a; b ] in
  let incl t1 t2 =
    Formula.forall [ z ]
      (Formula.mk_imply
         (Formula.leq (var z) (var t1))
         (Formula.leq (var z) (var t2)))
  in
  let i1 = incl a b and i2 = incl b a in
  let qu2 =
    Formula.forall [ z ]
      (Formula.or_of
         [
           Formula.leq (var a) (var z);
           Formula.gt (var a) (var z);
           Formula.leq (var b) (var z);
         ])
  in
  let gen = [ qu2; qf1; qf2 ] in
  let merge2 ?inclusion_quota ?inclusions () =
    strs
    @@ HC.merge ~quota:1 ?inclusion_quota ?inclusions ~dtenv:Map.Poly.empty
         ~cap:2 ~params:ps2 ~declared:[] ~generated:gen ()
  in
  let off =
    strs
    @@ HC.merge ~quota:1 ~dtenv:Map.Poly.empty ~cap:2 ~params:ps2 ~declared:[]
         ~generated:[ qu2; qf1; qf2 ] ()
  in
  let shared = merge2 ~inclusions:[ i1 ] () in
  check "inclusion quota: without one, an inclusion takes the quantified quota"
    (not (List.mem shared (Formula.str_of qu2) ~equal:String.equal));
  let own = merge2 ~inclusion_quota:5 ~inclusions:[ i1; i2 ] () in
  check "inclusion quota: the others' kept set is the set kept without inclusions"
    (List.equal String.equal (List.take own (List.length off)) off);
  check "inclusion quota: the inclusions are added on top, each once"
    (List.length own = List.length off + 2
    && Set.equal
         (String.Set.of_list (List.drop own (List.length off)))
         (String.Set.of_list (strs [ i1; i2 ])));
  check "inclusion quota: the quota bounds the inclusions"
    (List.length (merge2 ~inclusion_quota:1 ~inclusions:[ i1; i2 ] ())
    = List.length off + 1);
  (* the affine quota, the same contract for the affine element family *)
  let aff t1 t2 =
    Formula.forall [ z ]
      (Formula.mk_imply
         (Formula.leq (var z) (var t1))
         (Formula.leq (var z) (T_int.mk_add (var t2) (int 1))))
  in
  let f1 = aff a b and f2 = aff b a in
  let merge3 ?affine_quota ?affine ?inclusion_quota ?inclusions () =
    strs
    @@ HC.merge ~quota:1 ?affine_quota ?affine ?inclusion_quota ?inclusions
         ~dtenv:Map.Poly.empty ~cap:2 ~params:ps2 ~declared:[] ~generated:gen
         ()
  in
  let shared_aff = merge3 ~affine:[ f1 ] () in
  check "affine quota: without one, an affine atom competes for the quantified quota"
    (List.length shared_aff = List.length off);
  let own_aff = merge3 ~affine_quota:5 ~affine:[ f1; f2 ] () in
  check "affine quota: the others' kept set is the set kept without them"
    (List.equal String.equal (List.take own_aff (List.length off)) off);
  check "affine quota: the affine atoms are added on top, each once"
    (List.length own_aff = List.length off + 2
    && Set.equal
         (String.Set.of_list (List.drop own_aff (List.length off)))
         (String.Set.of_list (strs [ f1; f2 ])));
  check "affine quota: the quota bounds them"
    (List.length (merge3 ~affine_quota:1 ~affine:[ f1; f2 ] ())
    = List.length off + 1);
  let both =
    merge3 ~affine_quota:5 ~affine:[ f1 ] ~inclusion_quota:5
      ~inclusions:[ i1 ] ()
  in
  check "affine quota: beside an inclusion quota, inclusions then affine"
    (List.equal String.equal both (off @ strs [ i1; f1 ]));
  (* the counting quota: quantifier-free atoms kept apart from the cap *)
  let c1 = Formula.eq (var a) (T_int.mk_sub (var b) (int 1))
  and c2 = Formula.eq (var b) (T_int.mk_sub (var a) (int 2)) in
  let merge4 ?counting_quota ?counting () =
    strs
    @@ HC.merge ~quota:1 ?counting_quota ?counting ~dtenv:Map.Poly.empty ~cap:2
         ~params:ps2 ~declared:[] ~generated:gen ()
  in
  check "counting quota: without one, a counting atom competes for the cap"
    (List.length (merge4 ~counting:[ c1 ] ()) = List.length off);
  let own_c = merge4 ~counting_quota:5 ~counting:[ c1; c2 ] () in
  check "counting quota: the others' kept set is the set kept without them"
    (List.equal String.equal (List.take own_c (List.length off)) off);
  check "counting quota: the counting atoms are added on top, each once"
    (List.length own_c = List.length off + 2
    && Set.equal
         (String.Set.of_list (List.drop own_c (List.length off)))
         (String.Set.of_list (strs [ c1; c2 ])));
  check "counting quota: the quota bounds them"
    (List.length (merge4 ~counting_quota:1 ~counting:[ c1; c2 ] ())
    = List.length off + 1)

(* ---- counting families: length sums, affine elements, three terms ---- *)

let produces_problem =
  {|(set-logic HORN)
(declare-datatypes ((Range 0)) (((range (start Int) (end Int)))))
(declare-fun Q (Range (Seq Int) Range) Bool)
(assert (forall ((a Range) (s (Seq Int))) (=> (= s (as seq.empty (Seq Int))) (Q a s a))))
(assert (forall ((a Range) (s (Seq Int)) (b Range)) (=> (Q a s b) true)))
(check-sat)
|}

let count_problem =
  {|(set-logic HORN)
(declare-datatypes ((Range 0)) (((range (start Int) (end Int)))))
(declare-fun C (Int Range Range) Bool)
(assert (forall ((n Int) (b Range)) (=> (= n 0) (C n b b))))
(assert (forall ((n Int) (b Range) (c Range)) (=> (C n b c) true)))
(check-sat)
|}

(* the reached term of parameter [i] whose printed form mentions [sub] *)
let reached_at ps i sub =
  snd
  @@ List.find_exn (HC.reached ps) ~f:(fun (j, t) ->
         j = i
         && Term.is_int_sort (Term.sort_of t)
         && String.is_substring (Term.str_of t) ~substring:sub)

let census_has phis phi =
  List.exists phis ~f:(fun p ->
      List.exists (HC.census_keys p) ~f:(fun key ->
          List.mem (HC.census_keys phi) key ~equal:String.equal))

let () =
  let ps = params_of produces_problem "Q" in
  let s = List.nth_exn ps 1 in
  let len = T_seq.mk_len T_int.SInt (var s) in
  let a0 = reached_at ps 0 "start" and b0 = reached_at ps 2 "start" in
  let ls = HC.length_sums ~limit:500 ps in
  check "length sum: len s + a.start = b.start"
    (census_has ls (Formula.eq (T_int.mk_add len a0) b0));
  check "length sum: len s = b.start (shift zero)"
    (census_has ls (Formula.eq len b0));
  check "length sum: over the parameters only"
    ((not (List.is_empty ls)) && List.for_all ls ~f:(HC.usable ps));
  check "length sum: the limit bounds it"
    (List.length (HC.length_sums ~limit:3 ps) = 3);
  check "length sum: limit 0 gives none"
    (List.is_empty (HC.length_sums ~limit:0 ps));
  let a = v "a" T_int.SInt and b = v "b" T_int.SInt in
  let sq = v "s" (T_seq.SSeq T_int.SInt) in
  check "length sum: exactly the four over one sequence and two integers"
    (List.length (HC.length_sums ~limit:100 [ sq; a; b ]) = 4);
  check "length sum: no sequence gives nothing"
    (List.is_empty (HC.length_sums ~limit:100 [ a; b ]));
  let af = HC.affine_elements ~limit:500 ps in
  (* the affine atom over [t]: a universal over one integer that reads [s]
     at the bound index and mentions exactly [t]'s parameters besides [s]
     (the printed normal form's orientation of the equation depends on the
     bound name, so the shape is matched rather than the text) *)
  let affine_over sub tvs =
    List.exists af ~f:(fun phi ->
        let str = Formula.str_of phi in
        Formula.is_forall phi
        && String.is_substring str ~substring:"seq.nth x2"
        && String.is_substring str ~substring:"seq.len x2"
        && (match sub with
           | None -> true
           | Some sub -> String.is_substring str ~substring:sub)
        && Set.equal (Formula.tvs_of phi)
             (Set.Poly.of_list (List.map tvs ~f:(fun n -> Ident.Tvar n))))
  in
  ignore a0;
  check "affine: forall i. 0 <= i < len s => s[i] = a.start + i"
    (affine_over (Some "start x1") [ "x1"; "x2" ]);
  check "affine: and s[i] = i" (affine_over None [ "x2" ]);
  check "affine: every atom a universal over the parameters only"
    ((not (List.is_empty af))
    && List.for_all af ~f:(fun phi -> Formula.is_forall phi && HC.usable ps phi));
  check "affine: the limit bounds it"
    (List.length (HC.affine_elements ~limit:2 ps) = 2);
  check "affine: limit 0 gives none"
    (List.is_empty (HC.affine_elements ~limit:0 ps));
  check "affine: exactly the two over one sequence and one integer"
    (List.length (HC.affine_elements ~limit:100 [ sq; a ]) = 2);
  check "affine: a sequence of another element sort gives nothing"
    (List.is_empty
       (HC.affine_elements ~limit:100 [ v "t" (T_seq.SSeq T_bool.SBool); a ]));
  let pc = params_of count_problem "C" in
  let n = List.hd_exn pc in
  let b1 = reached_at pc 1 "start" and c1 = reached_at pc 2 "start" in
  let tt = HC.three_term_equations ~limit:500 pc in
  check "three terms: n = b.start - it0.start"
    (census_has tt (Formula.eq (var n) (T_int.mk_sub b1 c1)));
  check "three terms: over the parameters only"
    ((not (List.is_empty tt)) && List.for_all tt ~f:(HC.usable pc));
  check "three terms: the limit bounds it"
    (List.length (HC.three_term_equations ~limit:2 pc) = 2);
  check "three terms: limit 0 gives none"
    (List.is_empty (HC.three_term_equations ~limit:0 pc));
  let c = v "c" T_int.SInt in
  check "three terms: one of x = y - z and z = y - x (three over three terms)"
    (List.length (HC.three_term_equations ~limit:100 [ a; b; c ]) = 3);
  check "three terms: two terms give nothing"
    (List.is_empty (HC.three_term_equations ~limit:100 [ a; b ]));
  let go = HC.guarded_orders ~limit:500 ps in
  let b1 = reached_at ps 2 "end" in
  check "guarded order: len s = 0 \\/ b.start <= b.end"
    (List.exists go ~f:(fun phi ->
         let str = Formula.str_of phi in
         String.is_substring str ~substring:"seq.len x2"
         && String.is_substring str ~substring:(Term.str_of b0)
         && String.is_substring str ~substring:(Term.str_of b1)
         && Set.equal (Formula.tvs_of phi)
              (Set.Poly.of_list [ Ident.Tvar "x2"; Ident.Tvar "x3" ])));
  check "guarded order: every atom a disjunction over the parameters only"
    ((not (List.is_empty go))
    && List.for_all go ~f:(fun phi ->
           Formula.is_quantifier_free phi && HC.usable ps phi));
  check "guarded order: the limit bounds it"
    (List.length (HC.guarded_orders ~limit:2 ps) = 2);
  check "guarded order: limit 0 gives none"
    (List.is_empty (HC.guarded_orders ~limit:0 ps));
  check "guarded order: exactly the two over one sequence and two integers"
    (List.length (HC.guarded_orders ~limit:100 [ sq; a; b ]) = 2);
  check "guarded order: no sequence gives nothing"
    (List.is_empty (HC.guarded_orders ~limit:100 [ a; b; c ]))

(* ---- shifted elements ---- *)

let () =
  let si = T_seq.SSeq T_int.SInt in
  let a = v "a" si and b = v "b" si and c = v "c" si in
  let n = v "n" T_int.SInt in
  let ps = [ a; b; c; n ] in
  let ints = [ T_int.SInt ] in
  let sh = HC.shifted_elements ~limit:500 ~elem_sorts:ints ps in
  let len t = T_seq.mk_len T_int.SInt (var t) in
  let want =
    let k = v "hshf" T_int.SInt in
    HC.normal
    @@ Formula.forall [ k ]
         (Formula.mk_imply
            (Formula.and_of
               [ Formula.leq (T_int.zero ()) (var k); Formula.lt (var k) (len b) ])
            (Formula.eq
               (T_seq.mk_nth T_int.SInt (var a) (T_int.mk_add (len c) (var k)))
               (T_seq.mk_nth T_int.SInt (var b) (var k))))
  in
  check "shifted: forall i. 0 <= i < len b => a[len c + i] = b[i]"
    (has sh (Formula.str_of want));
  check "shifted: every ordered triple of distinct sequences, once (3 * 2 * 1)"
    (List.length sh = 6);
  check "shifted: every atom a universal over the parameters only"
    (List.for_all sh ~f:(fun phi -> Formula.is_forall phi && HC.usable ps phi));
  check "shifted: the limit bounds it"
    (List.length (HC.shifted_elements ~limit:2 ~elem_sorts:ints ps) = 2);
  check "shifted: limit 0 gives none"
    (List.is_empty (HC.shifted_elements ~limit:0 ~elem_sorts:ints ps));
  check "shifted: no concatenated element sort gives none"
    (List.is_empty (HC.shifted_elements ~limit:500 ~elem_sorts:[] ps));
  check "shifted: an element sort no clause concatenates gives none"
    (List.is_empty
       (HC.shifted_elements ~limit:500 ~elem_sorts:[ T_bool.SBool ] ps));
  check "shifted: two sequences give none"
    (List.is_empty (HC.shifted_elements ~limit:500 ~elem_sorts:ints [ a; b; n ]));
  let push =
    Formula.eq (var a)
      (T_seq.mk_concat T_int.SInt (var c)
         (T_seq.mk_unit T_int.SInt (var n)))
  in
  check "shifted: a push reads as a concatenation of its element sort"
    (match HC.concatenated_elem_sorts [ Formula.mk_neg push ] with
    | [ s ] -> Term.is_int_sort s
    | _ -> false);
  check "shifted: no concatenation, no element sort"
    (List.is_empty
       (HC.concatenated_elem_sorts [ Formula.eq (var a) (var c) ]))

(* ---- affix elements ---- *)

let () =
  let si = T_seq.SSeq T_int.SInt in
  let a = v "a" si and b = v "b" si and c = v "c" si in
  let n = v "n" T_int.SInt in
  let ps = [ a; b; c; n ] in
  let af = HC.affix_elements ~limit:500 ps in
  let len t = T_seq.mk_len T_int.SInt (var t) in
  let k = v "haff" T_int.SInt in
  let in_b =
    Formula.and_of
      [ Formula.leq (T_int.zero ()) (var k); Formula.lt (var k) (len b) ]
  in
  let prefix =
    HC.normal
    @@ Formula.forall [ k ]
         (Formula.mk_imply in_b
            (Formula.eq
               (T_seq.mk_nth T_int.SInt (var a) (var k))
               (T_seq.mk_nth T_int.SInt (var b) (var k))))
  in
  let suffix =
    HC.normal
    @@ Formula.forall [ k ]
         (Formula.mk_imply in_b
            (Formula.eq
               (T_seq.mk_nth T_int.SInt (var a)
                  (T_int.mk_add (T_int.mk_sub (len a) (len b)) (var k)))
               (T_seq.mk_nth T_int.SInt (var b) (var k))))
  in
  check "affix: forall i. 0 <= i < len b => a[i] = b[i]"
    (has af (Formula.str_of prefix));
  check "affix: forall i. 0 <= i < len b => a[len a - len b + i] = b[i]"
    (has af (Formula.str_of suffix));
  check "affix: a prefix and a suffix per ordered pair (2 * 3 * 2)"
    (List.length af = 12);
  check "affix: every atom a universal over the parameters only"
    (List.for_all af ~f:(fun phi -> Formula.is_forall phi && HC.usable ps phi));
  check "affix: the limit bounds it"
    (List.length (HC.affix_elements ~limit:2 ps) = 2);
  check "affix: limit 0 gives none"
    (List.is_empty (HC.affix_elements ~limit:0 ps));
  check "affix: one sequence gives none"
    (List.is_empty (HC.affix_elements ~limit:500 [ a; n ]));
  check "affix: sequences of two element sorts are not related"
    (List.is_empty
       (HC.affix_elements ~limit:500
          [ a; v "d" (T_seq.SSeq T_bool.SBool); n ]))

(* ---- concatenation equations ---- *)

let () =
  let si = T_seq.SSeq T_int.SInt in
  let a = v "a" si and b = v "b" si and c = v "c" si in
  let n = v "n" T_int.SInt in
  let ps = [ a; b; c; n ] in
  let ints = [ T_int.SInt ] in
  let ce = HC.concat_equations ~limit:500 ~elem_sorts:ints ps in
  let want =
    HC.normal
    @@ Formula.eq (var a) (T_seq.mk_concat T_int.SInt (var c) (var b))
  in
  check "concat: a = c ++ b" (has ce (Formula.str_of want));
  check "concat: every ordered triple of distinct sequences, once (3 * 2 * 1)"
    (List.length ce = 6);
  check "concat: every atom quantifier-free over the parameters only"
    (List.for_all ce ~f:(fun phi ->
         Formula.is_quantifier_free phi && HC.usable ps phi));
  check "concat: the limit bounds it"
    (List.length (HC.concat_equations ~limit:2 ~elem_sorts:ints ps) = 2);
  check "concat: limit 0 gives none"
    (List.is_empty (HC.concat_equations ~limit:0 ~elem_sorts:ints ps));
  check "concat: no concatenated element sort gives none"
    (List.is_empty (HC.concat_equations ~limit:500 ~elem_sorts:[] ps));
  check "concat: two sequences give none"
    (List.is_empty (HC.concat_equations ~limit:500 ~elem_sorts:ints [ a; b; n ]))

(* ---- constructor cases ---- *)

let fuse_problem =
  {|(set-logic HORN)
(declare-datatypes ((Range 0)) (((range (start Int) (end Int)))))
(declare-datatypes ((Opt 0)) (((none) (some (val Range)))))
(declare-datatypes ((Fuse 0)) (((fuse (iter Opt)))))
(declare-fun F (Fuse (Seq Int) Fuse) Bool)
(assert (forall ((a Fuse) (s (Seq Int))) (=> (= s (as seq.empty (Seq Int))) (F a s a))))
(assert (forall ((a Fuse) (s (Seq Int)) (b Fuse)) (=> (F a s b) true)))
(check-sat)
|}

let () =
  let ps = params_of fuse_problem "F" in
  let pset = Set.Poly.of_list (List.map ps ~f:fst) in
  let fams view =
    [
      HC.frame_equations ~limit:24 view; HC.three_term_equations ~limit:24 view;
    ]
  in
  let cc = HC.constructor_cases ~limit:24 ~families:fams ps in
  let mentions phi sub =
    String.is_substring (Formula.str_of phi) ~substring:sub
  in
  check "constructor cases: the option in the record is a case term per state"
    (List.length (HC.case_terms ps) = 2);
  check "constructor cases: one opened view (the one constructor with a field)"
    (List.length (HC.opened_views ps) = 1);
  check "constructor cases: limit 0 gives none"
    (List.is_empty (HC.constructor_cases ~limit:0 ~families:fams ps));
  check "constructor cases: no multi-constructor datatype gives none"
    (List.is_empty
       (HC.constructor_cases ~limit:24 ~families:fams
          (params_of produces_problem "Q")));
  check "constructor cases: every atom is over the parameters only"
    (List.for_all cc ~f:(fun phi ->
         Set.is_subset (Formula.tvs_of phi) ~of_:pset));
  check "constructor cases: every atom reading a field is guarded by its tester"
    (List.for_all cc ~f:(fun phi ->
         (not (mentions phi "val"))
         ||
         match phi with
         | Formula.BinaryOp (Formula.Imply, g, _, _) -> mentions g "is_some"
         | _ -> false));
  let t1, t3 =
    match HC.case_terms ps with
    | [ (_, a); (_, b) ] -> (a, b)
    | _ -> assert false
  in
  let dt, none, some =
    match Term.sort_of t1 with
    | T_dt.SDT dt ->
        let c n =
          List.find_exn (Datatype.conses_of dt) ~f:(fun c ->
              String.equal (Datatype.name_of_cons c) n)
        in
        (dt, c "none", c "some")
    | _ -> assert false
  in
  let x2 = List.nth_exn ps 1 in
  check "constructor cases: is_some(x1.iter) => is_some(x3.iter)"
    (has cc
       (Formula.str_of
          (Formula.mk_imply (HC.tester dt some t1) (HC.tester dt some t3))));
  check "constructor cases: is_none(x1.iter) => len x2 = 0"
    (has cc
       (Formula.str_of
          (Formula.mk_imply (HC.tester dt none t1)
             (Formula.eq (T_seq.mk_len T_int.SInt (var x2)) (T_int.zero ())))));
  check "constructor cases: a frame equation between the two states' fields"
    (List.exists cc ~f:(fun phi ->
         match phi with
         | Formula.BinaryOp (Formula.Imply, _, body, _) ->
             Formula.is_eq body && mentions body "x1" && mentions body "x3"
             && mentions body "val"
         | _ -> false))

(* ---- census ---- *)

let () =
  let s = v "s" (T_seq.SSeq T_int.SInt) and k = v "k" T_int.SInt in
  let j = v "j" T_int.SInt and i = v "i" T_int.SInt in
  let body x =
    [
      Formula.lt (var x) (T_int.zero ());
      Formula.geq (var x) (T_seq.mk_len T_int.SInt (var s));
      Formula.geq (T_seq.mk_nth T_int.SInt (var s) (var x)) (var k);
    ]
  in
  let f1 = Formula.forall [ j ] (Formula.or_of (body j)) in
  let f2 = Formula.forall [ i ] (Formula.or_of (List.rev (body i))) in
  let share p q =
    List.exists (HC.census_keys p) ~f:(fun key ->
        List.mem (HC.census_keys q) key ~equal:String.equal)
  in
  check "census: bound names and disjunct order do not matter" (share f1 f2);
  let e1 = Formula.eq (var k) (int 3) and e2 = Formula.eq (int 3) (var k) in
  check "census: the sides of an equation do not matter" (share e1 e2);
  check "census: different atoms do not share a key"
    ((not (share e1 (Formula.eq (var k) (int 4))))
    && not
         (share f1
            (Formula.forall [ j ] (Formula.or_of (List.take (body j) 2)))))

(* ---- the validator: budget and isolation ---- *)

module type HOUDINI = sig
  val houdini_candidate : FunEnv.t -> ClauseSet.t -> CandSol.t option

  val houdini_candidates :
    ?stop:(unit -> bool) ->
    (Ident.tvar, Logic.Sort.t) Map.Poly.t ->
    PCSP.Params.t ->
    (Ident.tvar, sort_env_list * Formula.t list) Map.Poly.t

  val houdini_last_questions : int ref
  val houdini_last_spent : bool ref
end

let gen_cfg =
  match
    Qualifier.Generator.Config.load_ext_file
      (Common.Util.ExtFile.Filename "./config/pcsat/qualifier/tb_cell.json")
  with
  | Ok (Common.Util.ExtFile.Instance c) -> c
  | Ok _ -> failwith "config not loaded"
  | Error e -> failwith (Error.to_string_hum e)

let validator ?(all = false) ?budget pcsp =
  let cfg =
    match
      Validation.Validator.Config.load_ext_file
        (Common.Util.ExtFile.Filename "./config/pcsat/validator/nce.json")
    with
    | Ok (Common.Util.ExtFile.Instance c) -> Houdini_old_defaults.pin c
    | Ok _ -> failwith "config not loaded"
    | Error e -> failwith (Error.to_string_hum e)
  in
  let n = if all then 24 else 0 in
  let module V =
    Validation.Validator.Make
      (struct
        let config = PCSatCommon.RLConfig.disabled
      end)
      (struct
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
                     defined_body_atoms = n;
                     frame_equations = n;
                     contract_memberships = n;
                     oriented_inequalities = n;
                     quantified_facts = n;
                     relation_inclusions = n;
                     length_sums = n;
                     affine_elements = n;
                     three_term_equations = n;
                     guarded_orders = n;
                   };
                 quotas =
                   {
                     h.quotas with
                     quantified = n;
                     candidates = 96;
                   };
                 budget_ms = budget;
                 schedule = HoudiniConfig.Switch.schedule_of ~before_synthesis:(HoudiniConfig.Switch.before_synthesis h) ~in_parallel:(HoudiniConfig.Switch.in_parallel h) ~declared_atoms:true ~after_ms:(HoudiniConfig.Switch.after_ms h) ~parallel_unbounded:(HoudiniConfig.Switch.parallel_unbounded h) ~parallel_budget_ms:(HoudiniConfig.Switch.parallel_budget_ms h);
               });
            houdini_extracted_qualifiers =
              (if all then Some (Common.Util.ExtFile.Instance gen_cfg) else None);
          }
      end)
      (struct
        let problem = pcsp
      end)
  in
  (module V : HOUDINI)

let loop ?(pre = "") decl =
  sprintf
    {|(set-logic HORN)
%s
(declare-fun P (Int Int) Bool)
%s
(assert (forall ((x Int) (n Int)) (=> (and (= x 0) (>= n 0)) (P x n))))
(assert (forall ((x Int) (n Int)) (=> (and (P x n) (< x n)) (P (+ x 1) n))))
(assert (forall ((x Int) (n Int)) (=> (and (P x n) (> x n)) false)))
(check-sat)
|}
    pre decl

let solve (module V : HOUDINI) pcsp =
  V.houdini_candidate (PCSP.Problem.fenv_of pcsp) (PCSP.Problem.clauses_of pcsp)

let () =
  let decl =
    "(set-info :candidates (P ((y Int) (m Int)) ((<= y m) (>= y 0))))"
  in
  let pcsp = parse_exn (loop decl) in
  let v0 = validator ~budget:0 pcsp in
  let (module V0 : HOUDINI) = v0 in
  check "budget: a spent budget reports nothing to try"
    (Option.is_none (solve v0 pcsp));
  check "budget: and asks no question"
    (!V0.houdini_last_questions = 0 && !V0.houdini_last_spent);
  let vall = validator ~all:true ~budget:0 pcsp in
  let (module VA : HOUDINI) = vall in
  check "budget: the same with every class on"
    (Option.is_none (solve vall pcsp) && !VA.houdini_last_questions = 0);
  let plain = parse_exn (loop "") in
  let vp = validator plain in
  let (module VP : HOUDINI) = vp in
  check "nothing to try: no atom gives nothing and asks nothing"
    (Option.is_none (solve vp plain)
    && !VP.houdini_last_questions = 0
    && not !VP.houdini_last_spent)

(* the qualifiers the synthesizer's generator gives P, as the template asks *)
let generator_quals pcsp =
  let module G =
    Qualifier.Generator.Make
      (struct
        let config = gen_cfg
      end)
      (struct
        let problem = pcsp
      end)
  in
  Set.Poly.of_list @@ strs @@ List.map ~f:snd @@ Set.to_list
  @@ G.generate (Ident.Pvar "P")
       [ (Ident.Tvar "x1", T_int.SInt); (Ident.Tvar "x2", T_int.SInt) ]
       Set.Poly.empty
       (Map.Poly.empty, ClauseGraph.create ())
       0

let () =
  let pre = "(define-fun small ((z Int)) Bool (<= z 100))" in
  let decl = "(set-info :candidates (P ((y Int) (m Int)) ((<= y m))))" in
  let pcsp = parse_exn (loop ~pre decl) in
  let declared () =
    Option.map
      (PCSP.Params.candidate_atoms_at
         (PCSP.Problem.params_of pcsp)
         (Ident.Tvar "P") [ T_int.SInt; T_int.SInt ])
      ~f:(fun (xs, atoms) ->
        (List.map xs ~f:(fun (x, _) -> Ident.name_of_tvar x), strs atoms))
  in
  let before = generator_quals pcsp and decl_before = declared () in
  let (module V : HOUDINI) = validator ~all:true pcsp in
  let cands =
    V.houdini_candidates
      (PCSP.Problem.senv_of pcsp)
      (PCSP.Problem.params_of pcsp)
  in
  let generated =
    match Map.Poly.find cands (Ident.Tvar "P") with
    | Some (_, atoms) -> List.length atoms
    | None -> 0
  in
  check "isolation: the pre-pass generated candidates beyond the declared one"
    (generated > 1);
  let after = generator_quals pcsp in
  check "isolation: the synthesizer's qualifiers are unchanged"
    (Set.equal before after);
  check "isolation: the problem's declared atoms are unchanged"
    (Option.equal
       (fun (a, b) (c, d) ->
         List.equal String.equal a c && List.equal String.equal b d)
       decl_before (declared ()))

let () =
  printf "houdini_cands2: %d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
