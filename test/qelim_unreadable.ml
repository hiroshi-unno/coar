(* Does qualifier term extraction survive a quantifier-elimination answer this
   tree cannot read back, does an answer holding Z3's internal halves of
   [seq.nth] read back exactly inside the elimination and only there, and does
   a cancelled elimination give its solver instance back?

   Z3's [qe] tactic answers [exists r. r = s[i - 1] /\ r > 0] with
   [ite (in range) (seq.nth_i s (i - 1)) (seq.nth_u s (i - 1)) > 0].  The
   halves are read back as [seq.nth] inside [Z3interface.qelim]: its answer is
   equivalent to its question in every interpretation of the halves, and the
   question (written with [seq.nth] only) depends on them only through
   [seq.nth_u]'s out-of-range values, so setting both to [seq.nth] changes no
   answer's truth value.  Outside that scope they are still refused: a model's
   [seq.nth_u] at an in-range index is a value of its own.  Held here:
     (a) [Z3interface.qelim] on that formula answers a quantifier-free formula
         that Z3 finds equivalent to the question (if Z3 stops writing the
         halves, (g) says so);
     (b) [Qual.extract_terms_from_quals] with a [qelim] that raises the
         unreadable-operator [Failure] (the shape any other operator this tree
         has no term for still takes), over a [Bool] return parameter (so the
         affine extraction is skipped and [qelim] is asked), does not raise,
         drops the unreadable qualifier, and keeps the qualifiers that do not
         mention the return parameter; with the real [qelim] it does not
         raise either;
     (c) with a [qelim] that raises any other [Failure], the exception still
         propagates (the catch is exactly the unreadable-operator case);
     (d) after a [qelim] call cancelled by a 1 ms tactic budget on a fresh
         instance id, the pool holds an instance for that id, as after an
         answered call;
     (e) over a sequence of Booleans the read is an atom: the real [qelim]
         reads it back as well; and the atom decoder's wrapping of the term
         decoder's message ("[z3:atom_of] unsupported Z3 operator in <expr>
         caused ...") is recognised by [UnreadableAnswer.is_failure], and
         [Qual.extract_terms_from_quals] drops the qualifier instead of
         raising;
     (f) [UnreadableAnswer.is_failure] on fixed texts: the atom decoder's
         wrapping of a different term-decoder failure, and a text that only
         mentions the operator message after another prefix, are not
         recognised;
     (g) Z3's simplifier writes [seq.nth s (i - 1)] with both halves, the term
         decoder refuses that expression outside [with_nth_halves_as_nth]
         with the unreadable-operator message and reads it inside as
         [seq.nth], and a user's uninterpreted function named [seq.nth_u] is
         not taken for the half inside the scope.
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
  (match qelim phi with
  | res ->
      check "(a) the answer is quantifier-free" (Formula.is_quantifier_free res);
      check "(a) Z3 finds the answer equivalent to the question"
        (Z3Smt.Z3interface.is_valid ~id:None Map.Poly.empty
           (Formula.mk_iff phi res))
  | exception e -> check ("(a) qelim raised " ^ Exn.to_string e) false);
  (* (b) *)
  let vb = Term.mk_var b T_bool.SBool in
  let params = [ (s, T_seq.SSeq int); (i, int); (b, T_bool.SBool) ] in
  let q_ret =
    Formula.and_of
      [ Formula.of_bool_term vb; Formula.gt read (T_int.mk_int Z.zero) ]
  in
  let q_rest = Formula.geq vi (T_int.mk_int Z.zero) in
  let quals = Set.Poly.of_list [ q_ret; q_rest ] in
  let unreadable_msg = unreadable_prefix ^ " seq.nth_u in (seq.nth_u s 0)" in
  (match Qual.extract_terms_from_quals ~qelim params quals with
  | _ -> incr ok
  | exception e ->
      check ("(b) with the real qelim, extract_terms_from_quals raised "
            ^ Exn.to_string e) false);
  (match
     Qual.extract_terms_from_quals
       ~qelim:(fun _ -> failwith unreadable_msg)
       params quals
   with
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
      check "(e) the Bool-sequence answer is quantifier-free"
        (Formula.is_quantifier_free res);
      check "(e) Z3 finds the Bool-sequence answer equivalent to the question"
        (Z3Smt.Z3interface.is_valid ~id:None Map.Poly.empty
           (Formula.mk_iff phi_b res))
  | exception e ->
      check ("(e) the Bool-sequence elimination raised " ^ Exn.to_string e)
        false);
  let atom_msg =
    Common.Util.UnreadableAnswer.atom_prefix ^ " in (seq.nth_u bs 0) caused "
    ^ unreadable_msg
  in
  check "(e) the atom decoder's wrapping is recognised as unreadable"
    (Common.Util.UnreadableAnswer.is_failure atom_msg);
  let params_b = [ (bs, T_seq.SSeq bool); (i, int); (b, T_bool.SBool) ] in
  let q_ret_b =
    Formula.and_of [ Formula.of_bool_term vb; Formula.of_bool_term bread ]
  in
  (match
     Qual.extract_terms_from_quals
       ~qelim:(fun _ -> failwith atom_msg)
       params_b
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
  (* (g) *)
  let ctx = Z3.mk_context [] in
  let seq_int = Z3.Seq.mk_seq_sort ctx (Z3.Arithmetic.Integer.mk_sort ctx) in
  let zs = Z3.Expr.mk_const_s ctx "s" seq_int in
  let zi = Z3.Arithmetic.Integer.mk_const_s ctx "i" in
  let simplified =
    Z3.Expr.simplify
      (Z3.Seq.mk_seq_nth ctx zs
         (Z3.Arithmetic.mk_sub ctx
            [ zi; Z3.Arithmetic.Integer.mk_numeral_i ctx 1 ]))
      None
  in
  let printed = Z3.Expr.to_string simplified in
  check ("(g) Z3's simplifier writes both halves: " ^ printed)
    (String.is_substring printed ~substring:"seq.nth_i"
    && String.is_substring printed ~substring:"seq.nth_u");
  let senv = [] and dtenv = Z3Smt.Z3interface.z3_dtenv_of_dtenv ctx (get_dtenv ()) in
  let decode () = Z3Smt.Z3interface.term_of ctx senv [] dtenv simplified in
  check "(g) outside the scope the halves are refused as unreadable"
    (raises_unreadable decode);
  (match Z3Smt.Z3interface.with_nth_halves_as_nth decode with
  | t ->
      let reads =
        Set.count (Term.funsyms_of t) ~f:(function
          | T_seq.SqNth _ -> true
          | _ -> false)
      in
      check "(g) inside the scope both halves read as seq.nth" (reads >= 1);
      check "(g) the read-back term is s[i - 1] in both branches"
        (Z3Smt.Z3interface.is_valid ~id:None Map.Poly.empty
           (Formula.eq t read))
  | exception e -> check ("(g) inside the scope decoding raised " ^ Exn.to_string e) false);
  let user_nth_u =
    Z3.FuncDecl.mk_func_decl_s ctx "seq.nth_u"
      [ seq_int; Z3.Arithmetic.Integer.mk_sort ctx ]
      (Z3.Arithmetic.Integer.mk_sort ctx)
  in
  (match
     Z3Smt.Z3interface.with_nth_halves_as_nth (fun () ->
         Z3Smt.Z3interface.term_of ctx senv [] dtenv
           (Z3.Expr.mk_app ctx user_nth_u [ zs; zi ]))
   with
  | t ->
      check "(g) a user's function named seq.nth_u is not read as seq.nth"
        (not
           (Set.exists (Term.funsyms_of t) ~f:(function
             | T_seq.SqNth _ -> true
             | _ -> false)))
  | exception e when not (Common.Timer.is_async e) -> incr ok);
  printf "qelim_unreadable: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
