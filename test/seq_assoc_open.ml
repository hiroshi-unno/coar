(* Does the matching modulo associativity of concatenation, with scalar
   binders left open, keep its contract?
   (SeqInstantiation.assoc_concat_matching and open_scalar_matches, switch
   zero_unknown.matched_instances.assoc_open.)
 *
 * Held here:
 *   - [match_pattern] with the switch: a concatenation pattern matched
 *     against a term whose operands are nested the other way binds a sequence
 *     binder to the run of operands it stands for (never an empty run, never
 *     against a term that is not a concatenation), a bound one
 *     only to its own operands, and fails where an operand differs; every
 *     match it finds makes the instantiated pattern equal to the term in every
 *     model (asked of Z3); off, none of those matches is found;
 *   - [matched_substitutions] with [open_scalars]: where no complete
 *     substitution exists, the maximal ones fixing every sequence binder are
 *     returned (the one the step law needs among them), never one leaving a
 *     sequence binder out, none for an existential over scalars only, and
 *     nothing changes
 *     where a complete one exists;
 *   - the matched-instance form of a piece in the shape of a Rust iterator's
 *     step clause ([P(h ++ [x] ++ y)], [Q([x] ++ y, m)], a law extending [Q] by one element, a step
 *     law [forall s r. P(h ++ s) /\ Q(s ++ [e], r) => P(h ++ s ++ [e])], goal
 *     [P(h ++ [x] ++ y ++ [e])], the end state [r] named by no ground term): on, the form is valid, implies the piece and
 *     binds no sequence; off, it is not valid; on a piece with no
 *     concatenation the form is the switch-off form.
 * Build and run with
 *   dune build test/seq_assoc_open.exe && ./_build/default/test/seq_assoc_open.exe *)
open Core
open Ast
open Ast.LogicOld
module Inst = Coordination.Coordinator.NoUnknownSeqInst

let fenv = Map.Poly.empty
let ok = ref 0
let bad = ref 0
let undecided = ref 0

let check what cond =
  if cond then incr ok
  else (
    incr bad;
    printf "VIOLATION: %s\n" what)

let valid phi =
  match
    Z3Smt.Z3interface.check_sat ~timeout:(Some 10000) ~id:None fenv
      [ Formula.mk_neg phi ]
  with
  | `Unsat -> Some true
  | `Sat _ -> Some false
  | _ -> None

(* a validity the solver leaves undecided is counted apart, not as a
   violation; one it refutes is a violation *)
let valid_or_undecided what phi =
  match valid phi with
  | Some true -> incr ok
  | Some false ->
      incr bad;
      printf "VIOLATION: %s\n" what
  | None -> incr undecided

let int = T_int.SInt
let si = T_seq.SSeq int
let v n s = Term.mk_var (Ident.Tvar n) s
let unit t = T_seq.mk_unit int t
let ( ++ ) a b = T_seq.mk_concat int a b
let h = v "h" si
let y = v "y" si
let x = v "x" int
let e = v "e" int
let m = v "m" int
let sv = Ident.Tvar "s"
let s = Term.mk_var sv si
let ev = Ident.Tvar "e0"
let e0 = Term.mk_var ev int
let vars = Set.Poly.of_list [ sv; ev ]

let set_flags on =
  Inst.assoc_concat_matching := on;
  Inst.open_scalar_matches := on

(* the instantiated pattern equals the term in every model *)
let exact what p t =
  match Inst.match_pattern ~vars Map.Poly.empty p t with
  | None -> check (what ^ ": a match is found") false
  | Some sub ->
      valid_or_undecided (what ^ ": the instance equals the term")
        (Formula.eq (Term.subst sub p) t)

let matching () =
  set_flags true;
  (* left-nested term, right-nested pattern *)
  let t1 = (h ++ unit x) ++ y in
  exact "h ++ s against (h ++ [x]) ++ y" (h ++ s) t1;
  (match Inst.match_pattern ~vars Map.Poly.empty (h ++ s) t1 with
  | Some sub ->
      check "s is bound to [x] ++ y"
        (Stdlib.( = ) (Map.Poly.find sub sv) (Some (unit x ++ y)))
  | None -> ());
  (* no empty run, and no match against a term that is not a concatenation:
     [s1 ++ s2] would otherwise match every sequence term *)
  let p2 = (h ++ s) ++ unit e0 in
  check "(h ++ s) ++ [e0] does not match h ++ [x] (s would be empty)"
    (Option.is_none (Inst.match_pattern ~vars Map.Poly.empty p2 (h ++ unit x)));
  let s2v = Ident.Tvar "s2" in
  let vars2 = Set.add vars s2v in
  check "s ++ s2 does not match a sequence variable"
    (Option.is_none
       (Inst.match_pattern ~vars:vars2 Map.Poly.empty (s ++ Term.mk_var s2v si) y));
  exact "(h ++ s) ++ [e0] against h ++ [x] ++ [e]" p2 (h ++ (unit x ++ unit e));
  (* two runs to fill: the first match found is exact *)
  exact "h ++ s ++ [e0] against h ++ [x] ++ y ++ [e]" ((h ++ s) ++ unit e0)
    (h ++ (unit x ++ (y ++ unit e)));
  (* a bound binder matches only its own operands *)
  check "a bound s matches its own operands"
    (Option.is_some
       (Inst.match_pattern ~vars (Map.Poly.singleton sv (unit x ++ y)) (h ++ s) t1));
  check "a bound s does not match other operands"
    (Option.is_none
       (Inst.match_pattern ~vars (Map.Poly.singleton sv y) (h ++ s) t1));
  check "a differing operand is no match"
    (Option.is_none (Inst.match_pattern ~vars Map.Poly.empty (h ++ s) (y ++ unit x)));
  check "a concatenation pattern is no match for an element"
    (Option.is_none (Inst.match_pattern ~vars Map.Poly.empty (h ++ s) x));
  set_flags false;
  check "off: h ++ s does not match (h ++ [x]) ++ y"
    (Option.is_none (Inst.match_pattern ~vars Map.Poly.empty (h ++ s) t1));
  check "off: (h ++ s) ++ [e0] does not match h ++ ([x] ++ [e])"
    (Option.is_none
       (Inst.match_pattern ~vars Map.Poly.empty ((h ++ s) ++ unit e0)
          (h ++ (unit x ++ unit e))));
  check "off: a syntactic match is still found"
    (Option.is_some
       (Inst.match_pattern ~vars Map.Poly.empty (h ++ s) (h ++ (unit x ++ y))))

(* relations as Bool-valued arrays, as the Thrust encoding writes them *)
let sp = T_array.SArray (si, T_bool.SBool)
let sq = T_array.SArray (si, T_array.SArray (int, T_bool.SBool))
let pa = v "P" sp
let qa = v "Q" sq
let tt = T_bool.mk_true ()
let ff = T_bool.mk_false ()
let p_ t = Formula.eq tt (T_array.mk_select si T_bool.SBool pa t)

let q_ t r =
  Formula.eq tt
    (T_array.mk_select int T_bool.SBool
       (T_array.mk_select si (T_array.SArray (int, T_bool.SBool)) qa t)
       r)

let not_p t = Formula.eq ff (T_array.mk_select si T_bool.SBool pa t)

let not_q t r =
  Formula.eq ff
    (T_array.mk_select int T_bool.SBool
       (T_array.mk_select si (T_array.SArray (int, T_bool.SBool)) qa t)
       r)

let rv = Ident.Tvar "r"
let r = Term.mk_var rv int

(* the step law's negation, a positive existential of the piece *)
let step_body = Formula.and_of [ p_ (h ++ s); q_ (s ++ unit e) r; not_p ((h ++ s) ++ unit e) ]
let step = Formula.exists [ (sv, si); (rv, int) ] step_body

(* the law [Q(a, u) => Q(a ++ [e], u + 1)], negated *)
let extend =
  let av = Ident.Tvar "a" and uv = Ident.Tvar "u" in
  let a = Term.mk_var av si and u = Term.mk_var uv int in
  Formula.exists
    [ (av, si); (uv, int) ]
    (Formula.and_of [ q_ a u; not_q (a ++ unit e) (T_int.mk_add u (T_int.mk_int Z.one)) ])

let piece =
  Formula.or_of
    [
      not_p ((h ++ unit x) ++ y);
      not_q (unit x ++ y) m;
      extend;
      step;
      p_ (((h ++ unit x) ++ y) ++ unit e);
    ]

let substitutions () =
  let ground = Inst.ground_funapps piece in
  let senv = [ (sv, si); (rv, int) ] in
  set_flags true;
  check "a complete substitution of the step law does not exist"
    (List.is_empty
       (Inst.matched_substitutions ~open_scalars:false ~ground senv step_body));
  let subs = Inst.matched_substitutions ~open_scalars:true ~ground senv step_body in
  check "open: every substitution fixes s"
    ((not (List.is_empty subs)) && List.for_all subs ~f:(fun sub -> Map.Poly.mem sub sv));
  check "open: one fixes s at [x] ++ y and leaves r out"
    (List.exists subs ~f:(fun sub ->
         Stdlib.( = ) (Map.Poly.find sub sv) (Some (unit x ++ y))
         && not (Map.Poly.mem sub rv)));
  check "open: no substitution returned is extended by another"
    (List.for_all subs ~f:(fun a ->
         List.for_all subs ~f:(fun b ->
             Map.Poly.equal Stdlib.( = ) a b
             || not
                  (Map.Poly.length b > Map.Poly.length a
                  && Map.Poly.for_alli a ~f:(fun ~key ~data ->
                         Stdlib.( = ) (Map.Poly.find b key) (Some data))))));
  (* a sequence binder nothing fixes is never left out *)
  let tv = Ident.Tvar "t" in
  let t = Term.mk_var tv si in
  check "open: no substitution leaves a sequence binder out"
    (List.is_empty
       (Inst.matched_substitutions ~open_scalars:true ~ground
          [ (tv, si); (rv, int) ]
          (q_ (unit m ++ t) r)));
  (* an existential binding no array or sequence is not opened *)
  let uv = Ident.Tvar "u" in
  check "open: an existential over scalars only gets no partial substitution"
    (List.is_empty
       (Inst.matched_substitutions ~open_scalars:true ~ground
          [ (rv, int); (uv, int) ]
          (Formula.and_of [ q_ (unit x ++ y) r; q_ (unit e) (Term.mk_var uv int) ])));
  (* a complete one is returned as without the fallback *)
  let senv_t = [ (rv, int) ] in
  let body_t = q_ (unit x ++ y) r in
  check "open: a complete substitution is returned as before"
    (List.equal (Map.Poly.equal Stdlib.( = ))
       (Inst.matched_substitutions ~open_scalars:true ~ground senv_t body_t)
       (Inst.matched_substitutions ~open_scalars:false ~ground senv_t body_t));
  set_flags false

let forms () =
  check "the piece is valid" (Stdlib.( = ) (valid piece) (Some true));
  set_flags false;
  let off = Inst.matched_instance_form piece in
  check "off: the matched form does not prove the piece"
    (Stdlib.( <> ) (valid off) (Some true));
  set_flags true;
  let on = Inst.matched_instance_form piece in
  check "on: the matched form is valid" (Stdlib.( = ) (valid on) (Some true));
  valid_or_undecided "on: the matched form implies the piece"
    (Formula.mk_imply on piece);
  check "on: the matched form binds no sequence"
    (not (Z3Smt.Z3interface.may_not_return on));
  (* no concatenation: the switch is inert *)
  let flat =
    Formula.or_of
      [
        not_q (unit x) m;
        Formula.exists [ (rv, int) ] (Formula.and_of [ q_ (unit x) r; not_p (unit e) ]);
        p_ (unit e);
      ]
  in
  set_flags false;
  let flat_off = Inst.matched_instance_form flat in
  set_flags true;
  check "on, no concatenation: the form is the switch-off form"
    (Stdlib.( = ) (Inst.matched_instance_form flat) flat_off);
  set_flags false

let () =
  matching ();
  substitutions ();
  forms ();
  printf "seq_assoc_open: %d ok, %d violations, %d undecided\n" !ok !bad !undecided;
  if !bad > 0 then exit 1
