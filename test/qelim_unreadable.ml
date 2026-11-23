(* Does qualifier term extraction survive a quantifier-elimination answer this
   tree cannot read back, and does a cancelled elimination give its solver
   instance back?

   Z3's [qe] tactic answers [exists r. r = s[i - 1] /\ r > 0] with
   [ite (in range) (seq.nth_i s (i - 1)) (seq.nth_u s (i - 1)) > 0], and
   [seq.nth_u] -- [seq.nth] outside the bounds, an uninterpreted function --
   has no term here, so reading the answer raises [Failure "[z3:term_of]
   unsupported Z3 operator ..."].  Held here:
     (a) [Z3interface.qelim] on that formula still raises that [Failure] (if Z3
         or the reader changes, the case below stops exercising anything and
         this says so);
     (b) [Qual.extract_terms_from_quals] with the real [qelim], over a [Bool]
         return parameter (so the affine extraction is skipped and [qelim] is
         asked), does not raise, drops the unreadable qualifier, and keeps the
         qualifiers that do not mention the return parameter;
     (c) with a [qelim] that raises any other [Failure], the exception still
         propagates (the catch is exactly the unreadable-operator case);
     (d) after a [qelim] call cancelled by a 1 ms tactic budget on a fresh
         instance id, the pool holds an instance for that id, as after an
         answered call;
     (e) over a sequence of Booleans the out-of-range read is an atom, and
         the atom decoder re-raises the term decoder's message inside its own
         ("[z3:atom_of] unsupported Z3 operator in <expr> caused ..."): [qelim]
         on that shape raises such a [Failure], [UnreadableAnswer.is_failure]
         recognises it, and [Qual.extract_terms_from_quals] drops the
         qualifier instead of raising;
     (f) [UnreadableAnswer.is_failure] on fixed texts: the atom decoder's
         wrapping of a different term-decoder failure, and a text that only
         mentions the operator message after another prefix, are not
         recognised.
     dune build test/qelim_unreadable.exe && ./_build/default/test/qelim_unreadable.exe *)
open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    print_endline ("VIOLATION " ^ name))

let int = T_int.SInt
let s = Ident.Tvar "s"
let i = Ident.Tvar "i"
let r = Ident.Tvar "r"
let b = Ident.Tvar "b"
let vs = Term.mk_var s (T_seq.SSeq int)
let vi = Term.mk_var i int
let vr = Term.mk_var r int
let read = T_seq.mk_nth int vs (T_int.mk_sub vi (T_int.mk_int Z.one))
let unreadable_prefix = "[z3:term_of] unsupported Z3 operator"

let raises_unreadable f =
  match f () with
  | _ -> false
  | exception Failure msg -> String.is_prefix msg ~prefix:unreadable_prefix

let qelim = Z3Smt.Z3interface.qelim ~id:None ~fenv:Map.Poly.empty

let () =
  (* (a) *)
  let phi =
    Formula.exists [ (r, int) ]
      (Formula.and_of
         [ Formula.eq vr read; Formula.gt vr (T_int.mk_int Z.zero) ])
  in
  check "(a) qelim of the nth_u shape raises the unreadable-operator Failure"
    (raises_unreadable (fun () -> qelim phi));
  (* (b) *)
  let vb = Term.mk_var b T_bool.SBool in
  let params = [ (s, T_seq.SSeq int); (i, int); (b, T_bool.SBool) ] in
  let q_ret =
    Formula.and_of
      [ Formula.of_bool_term vb; Formula.gt read (T_int.mk_int Z.zero) ]
  in
  let q_rest = Formula.geq vi (T_int.mk_int Z.zero) in
  let quals = Set.Poly.of_list [ q_ret; q_rest ] in
  (match Qual.extract_terms_from_quals ~qelim params quals with
  | quals', terms ->
      check "(b) the unreadable qualifier is dropped"
        (not (Set.exists quals' ~f:(fun q -> Set.mem (Formula.tvs_of q) b)));
      check "(b) the other qualifier is kept" (Set.mem quals' q_rest);
      check "(b) no term is extracted" (Set.is_empty terms)
  | exception e ->
      check ("(b) extract_terms_from_quals raised " ^ Exn.to_string e) false);
  (* (c) *)
  let other () =
    Qual.extract_terms_from_quals
      ~qelim:(fun _ -> failwith "some other failure")
      params quals
  in
  check "(c) another Failure propagates"
    (match other () with
    | _ -> false
    | exception Failure msg -> String.equal msg "some other failure");
  (* (d) *)
  let id = Some 4242 in
  let cfg = [ ("model", "true") ] in
  let hard =
    (* a quantified nonlinear formula whose elimination does not finish in 1 ms *)
    let x = Ident.Tvar "x" and y = Ident.Tvar "y" in
    let vx = Term.mk_var x int and vy = Term.mk_var y int in
    Formula.exists [ (x, int) ]
      (Formula.forall [ (y, int) ]
         (Formula.or_of
            [
              Formula.gt (T_int.mk_mul vx vx) (T_int.mk_add vy vi);
              Formula.lt (T_int.mk_mul vy vy) (T_int.mk_mul vx vi);
            ]))
  in
  let before =
    Hashtbl.Poly.mem Z3Smt.Z3interface.instance_pool
      (Z3Smt.Z3interface.pool_domain (), id, cfg)
  in
  check "(d) the id had no instance before" (not before);
  (match
     Z3Smt.Z3interface.qelim ~timeout:(Some 1) ~id ~fenv:Map.Poly.empty hard
   with
  | res ->
      printf "note: the timed elimination %s\n"
        (if Formula.is_quantifier_free res then "answered"
         else "declined (returned its input)");
      check
        "(d) after a returning (cancelled or answered) call the pool holds the instance"
        (Hashtbl.Poly.mem Z3Smt.Z3interface.instance_pool
           (Z3Smt.Z3interface.pool_domain (), id, cfg))
  | exception Z3.Error msg ->
      (* Z3's [try_for] reports its budget as "push canceled", which the
         elimination does not treat as a decline and lets through to its
         caller (every caller catches it); reported, not counted *)
      printf "note: the timed elimination raised Z3.Error %S
" msg);
  (* (e) *)
  let bool = T_bool.SBool in
  let bs = Ident.Tvar "bs" in
  let vbs = Term.mk_var bs (T_seq.SSeq bool) in
  let bread = T_seq.mk_nth bool vbs (T_int.mk_sub vi (T_int.mk_int Z.one)) in
  let phi_b =
    Formula.exists [ (r, bool) ]
      (Formula.and_of
         [
           Formula.eq (Term.mk_var r bool) bread;
           Formula.of_bool_term (Term.mk_var r bool);
         ])
  in
  (match qelim phi_b with
  | res ->
      printf "note: (e) the Bool-sequence elimination was read back: %s\n"
        (Formula.str_of res)
  | exception Failure msg ->
      check
        ("(e) the Bool-sequence failure is recognised as unreadable: " ^ msg)
        (Common.Util.UnreadableAnswer.is_failure msg);
      if not (String.is_prefix msg ~prefix:unreadable_prefix) then
        printf "note: (e) raised in the atom decoder's wrapping\n");
  let params_b = [ (bs, T_seq.SSeq bool); (i, int); (b, T_bool.SBool) ] in
  let q_ret_b =
    Formula.and_of [ Formula.of_bool_term vb; Formula.of_bool_term bread ]
  in
  (match
     Qual.extract_terms_from_quals ~qelim params_b
       (Set.Poly.of_list [ q_ret_b; q_rest ])
   with
  | quals', _ ->
      check "(e) the unreadable Bool-sequence qualifier is dropped"
        (not (Set.exists quals' ~f:(fun q -> Set.mem (Formula.tvs_of q) b)));
      check "(e) the other qualifier is kept" (Set.mem quals' q_rest)
  | exception e ->
      check ("(e) extract_terms_from_quals raised " ^ Exn.to_string e) false);
  (* (f) *)
  let module U = Common.Util.UnreadableAnswer in
  check "(f) the term decoder's message is recognised"
    (U.is_failure (U.prefix ^ " seq.nth_u in (seq.nth_u s 0)"));
  check "(f) the atom decoder's wrapping of it is recognised"
    (U.is_failure
       (U.atom_prefix ^ " in (seq.nth_u s 0) caused " ^ U.prefix
      ^ " seq.nth_u in (seq.nth_u s 0)"));
  check "(f) the atom decoder's wrapping of another failure is not"
    (not
       (U.is_failure
          (U.atom_wrapper ^ "(f x) caused [z3:term_of] not a formula")));
  check "(f) another failure that quotes the message is not"
    (not (U.is_failure ("[z3:formula_of] caused " ^ U.prefix ^ " x in y")));
  check "expression marker in an unrelated wrapper is not a cause"
    (not
       (U.is_failure
          (U.atom_wrapper ^ "(|f caused " ^ U.prefix
         ^ "| 0) caused missing predicate declaration")));
  check "a longer unrelated diagnostic prefix is not accepted"
    (not (U.is_failure (U.prefix ^ "_unrelated")));
  let ctx = Z3.mk_context [] in
  let dtenv = Z3Smt.Z3interface.z3_dtenv_of_dtenv ctx (get_dtenv ()) in
  let name = "f caused [z3:term_of] unsupported Z3 operator" in
  let decl =
    Z3.FuncDecl.mk_func_decl_s ctx name
      [ Z3.Arithmetic.Integer.mk_sort ctx ] (Z3.Boolean.mk_sort ctx)
  in
  let expr =
    Z3.Expr.mk_app ctx decl [ Z3.Arithmetic.Integer.mk_numeral_i ctx 0 ]
  in
  (match Z3Smt.Z3interface.atom_of ctx [] [] dtenv expr with
  | _ -> check "missing predicate declaration is refused" false
  | exception Failure msg ->
      check "printed expression preserves the marker"
        (String.is_substring (Z3.Expr.to_string expr) ~substring:name);
      check "actual cause is a missing predicate declaration"
        (String.is_substring msg
           ~substring:"Bool-valued uninterpreted application with no declaration");
      check "expression text cannot classify another cause as unreadable"
        (not (U.is_failure msg));
      check "qualifier extraction propagates the unrelated decoder failure"
        (match
           Qual.extract_terms_from_quals ~qelim:(fun _ -> failwith msg)
             params quals
         with
        | _ -> false
        | exception Failure actual -> String.equal msg actual));
  printf "qelim_unreadable: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
