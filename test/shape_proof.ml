(* Do the rewrites behind [PCSatCommon.ShapeProof] keep their contracts?
 *
 * - [Evaluator.constructor_point_testers]: a bound variable fixed through a
 *   constructor application of a datatype with several constructors (nested,
 *   or under arithmetic) is removed, the tester kept; an equivalence;
 * - [Evaluator.merge_guarded_definitions]: a bound variable defined by cases
 *   on one term's constructor becomes a conditional and is then removed; an
 *   equivalence; a definition whose cases miss a constructor, or mention
 *   another variable of the block, is left as it is;
 * - [Evaluator.split_single_cons_equations]: an equation with an application
 *   of a single-constructor type is split into its fields wherever it is;
 * - [Evaluator.abstract_seq_reads_and_functions]: a weakening (a valid form
 *   proves the input; an invalid input never becomes valid);
 * - [Evaluator.relevant_premises]: the restriction implies the input;
 * - [Evaluator.literal_closures]: every closure implies the input, is a strict
 *   sub-disjunction, the conclusion of a shape of its own is tried first, and
 *   a closure with a disjunct the input lacks (a mutant) is caught by the
 *   implication test; [PCSatCommon.ShapeProof.with_refutation_only] sets its
 *   flag and restores it on return and on raise.
 * Each equivalence is asked of Z3 as [input <=> output] (an invalid answer is
 * a violation, an undecided one is reported apart); two mutants are checked to
 * be caught.
 *
 * Build and run with
 *   dune build test/shape_proof.exe && ./_build/default/test/shape_proof.exe
 *)

open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0
let undecided = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

let valid phi =
  match
    Z3Smt.Z3interface.check_valid ~timeout:(Some 20000) ~fresh_solver:true
      ~id:None (get_fenv ()) phi
  with
  | `Valid -> `Valid
  | `Invalid _ -> `Invalid
  | _ -> `Undecided

let equivalent name phi phi' =
  match valid (Formula.mk_iff phi phi') with
  | `Valid ->
      incr ok;
      printf "ok   %s: equivalent\n" name
  | `Invalid ->
      incr bad;
      printf "FAIL %s: NOT equivalent\n  in:  %s\n  out: %s\n" name
        (Formula.str_of phi) (Formula.str_of phi')
  | `Undecided ->
      incr undecided;
      printf "UNDECIDED %s\n  out: %s\n" name (Formula.str_of phi')

let rec bound_of_formula phi =
  match phi with
  | Formula.Atom _ -> []
  | Formula.UnaryOp (_, p, _) -> bound_of_formula p
  | Formula.BinaryOp (_, p1, p2, _) -> bound_of_formula p1 @ bound_of_formula p2
  | Formula.Bind (_, senv, p, _) -> senv @ bound_of_formula p
  | Formula.LetRec (_, p, _) | Formula.LetFormula (_, _, _, p, _) ->
      bound_of_formula p

let binds_var phi x =
  List.exists (bound_of_formula phi) ~f:(fun (y, _) -> Ident.tvar_equal x y)

let iv name = Ident.Tvar name
let int_var name = Term.mk_var (iv name) T_int.SInt
let int n = T_int.from_int n
let bvar name sort = Term.mk_var (iv name) sort

let mk_dt name conses =
  List.fold conses
    ~init:(Datatype.make name [ Datatype.mk_dt name [] ] Datatype.FDt)
    ~f:(fun dt (c, sels) ->
      Datatype.add_cons dt
        (Datatype.mk_cons c
           ~sels:(List.map sels ~f:(fun (s, srt) -> Datatype.mk_sel s srt))))

let pair_dt = mk_dt "P2" [ ("p2", [ ("p2.0", T_int.SInt); ("p2.1", T_int.SInt) ]) ]
let pair_sort = T_dt.SDT pair_dt
let wrap_dt = mk_dt "W1" [ ("w1", [ ("w1.0", T_int.SInt) ]) ]
let wrap_sort = T_dt.SDT wrap_dt

let res_dt =
  mk_dt "Res" [ ("Ok", [ ("Ok.0", T_int.SInt) ]); ("Err", [ ("Err.0", T_int.SInt) ]) ]

let res_sort = T_dt.SDT res_dt
let opt_dt = mk_dt "OptP" [ ("NoneP", []); ("SomeP", [ ("SomeP.0", pair_sort) ]) ]
let opt_sort = T_dt.SDT opt_dt
let is_ dt c t = Formula.mk_atom (T_dt.mk_is_cons dt c t)
let cons dt c ts = T_dt.mk_cons dt c ts
let sel dt s t = T_dt.mk_sel dt s t

let with_switches f =
  Evaluator.constructor_point_testers := true;
  Evaluator.merge_guarded_definitions := true;
  Evaluator.split_single_cons_equations := true;
  Evaluator.isolate_through_ite := true;
  Evaluator.lift_spine_blocks := true;
  let r = f () in
  Evaluator.constructor_point_testers := false;
  Evaluator.merge_guarded_definitions := false;
  Evaluator.split_single_cons_equations := false;
  Evaluator.isolate_through_ite := false;
  Evaluator.lift_spine_blocks := false;
  r

let rewrite phi = with_switches (fun () -> Evaluator.elim_onepoint_and_split_binders phi)

let () =
  let y = int_var "y" and v = int_var "v" and w = int_var "w" and p = int_var "p" in
  let a = int_var "a" and b = int_var "b" in
  let r = bvar "r" res_sort and q = bvar "q" res_sort and o = bvar "o" opt_sort in

  (* 1-2: the tester one-point, both quantifiers *)
  let phi =
    Formula.mk_exists [ (iv "v", T_int.SInt) ]
      (Formula.and_of [ Formula.eq r (cons res_dt "Ok" [ v ]); Formula.gt v (int 0) ])
  in
  let phi' = rewrite phi in
  equivalent "tester point, exists" phi phi';
  check "tester point, exists: v eliminated" (not (binds_var phi' (iv "v")));
  let phi =
    Formula.mk_forall [ (iv "v", T_int.SInt) ]
      (Formula.or_of [ Formula.neq r (cons res_dt "Ok" [ v ]); Formula.gt v y ])
  in
  let phi' = rewrite phi in
  equivalent "tester point, forall" phi phi';
  check "tester point, forall: v eliminated" (not (binds_var phi' (iv "v")));
  (* 3: nested under a single-constructor field *)
  let phi =
    Formula.mk_exists [ (iv "a", T_int.SInt); (iv "b", T_int.SInt) ]
      (Formula.and_of
         [ Formula.eq o (cons opt_dt "SomeP" [ cons pair_dt "p2" [ a; b ] ]);
           Formula.gt a b ])
  in
  let phi' = rewrite phi in
  equivalent "tester point, nested" phi phi';
  check "tester point, nested: a, b eliminated"
    (not (binds_var phi' (iv "a") || binds_var phi' (iv "b")));
  (* 4: an arithmetic leaf *)
  let phi =
    Formula.mk_exists [ (iv "p", T_int.SInt) ]
      (Formula.and_of
         [ Formula.eq r (cons res_dt "Ok" [ T_int.mk_sub p (int 3) ]); Formula.gt p y ])
  in
  let phi' = rewrite phi in
  (* Z3 does not build the witness of the existential itself: the two
     directions are asked apart, the second at the witness [Ok.0 r + 3] *)
  let body = Formula.and_of
      [ Formula.eq r (cons res_dt "Ok" [ T_int.mk_sub p (int 3) ]); Formula.gt p y ] in
  let w3 = T_int.mk_add (sel res_dt "Ok.0" r) (int 3) in
  check "tester point, arithmetic leaf: equivalent"
    (match
       ( valid (Formula.mk_imply body phi'),
         valid (Formula.mk_imply phi' (Formula.subst (Map.Poly.singleton (iv "p") w3) body)) )
     with
    | `Valid, `Valid -> true
    | _ -> false);
  check "tester point, arithmetic leaf: p eliminated" (not (binds_var phi' (iv "p")));
  (* mutation: without the tester the result is not the same formula *)
  check "tester point, mutation detected"
    (match valid (Formula.mk_imply (Formula.gt w3 y) phi) with
     | `Invalid -> true | _ -> false);

  (* 5-6: the merge of a definition by cases *)
  let cases x =
    Formula.or_of
      [ Formula.and_of [ is_ res_dt "Ok" r; Formula.eq x (T_int.mk_add (sel res_dt "Ok.0" r) (int 1)) ];
        Formula.and_of [ is_ res_dt "Err" r; Formula.eq x (int 0) ] ]
  in
  let phi =
    Formula.mk_exists [ (iv "w", T_int.SInt) ] (Formula.and_of [ cases w; Formula.gt w y ])
  in
  let phi' = rewrite phi in
  equivalent "case merge, exists" phi phi';
  check "case merge, exists: w eliminated" (not (binds_var phi' (iv "w")));
  let phi =
    Formula.mk_forall [ (iv "w", T_int.SInt) ]
      (Formula.or_of [ Formula.mk_neg (cases w); Formula.leq w y ])
  in
  let phi' = rewrite (Formula.nnf_of phi) in
  equivalent "case merge, forall" phi phi';
  check "case merge, forall: w eliminated" (not (binds_var phi' (iv "w")));
  (* 7: guards on two different terms: no definition *)
  let phi =
    Formula.mk_exists [ (iv "w", T_int.SInt) ]
      (Formula.and_of
         [ Formula.or_of
             [ Formula.and_of [ is_ res_dt "Ok" r; Formula.eq w (int 1) ];
               Formula.and_of [ is_ res_dt "Ok" q; Formula.eq w (int 2) ] ];
           Formula.gt w y ])
  in
  let phi' = with_switches (fun () ->
      Evaluator.merge_guarded_definitions := true;
      Evaluator.elim_onepoint_and_split_binders phi) in
  equivalent "case merge, guards on two terms" phi phi';
  check "case merge, guards on two terms: w left bound" (binds_var phi' (iv "w"));
  (* 8: two definitions, one in terms of the other: both eliminated *)
  let phi =
    Formula.mk_exists [ (iv "w", T_int.SInt); (iv "p", T_int.SInt) ]
      (Formula.and_of
         [ Formula.or_of
             [ Formula.and_of [ is_ res_dt "Ok" r; Formula.eq w (T_int.mk_add p (int 1)) ];
               Formula.and_of [ is_ res_dt "Err" r; Formula.eq w p ] ];
           Formula.or_of
             [ Formula.and_of [ is_ res_dt "Ok" q; Formula.eq p (int 5) ];
               Formula.and_of [ Formula.mk_neg (is_ res_dt "Ok" q); Formula.eq p (int 7) ] ];
           Formula.gt w y ])
  in
  let phi' = rewrite phi in
  equivalent "case merge, chained" phi phi';
  check "case merge, chained: w, p eliminated"
    (not (binds_var phi' (iv "w") || binds_var phi' (iv "p")));
  (* mutation: the cases' values swapped are not the same formula *)
  let wrong =
    Formula.gt (T_bool.ifte (is_ res_dt "Ok" r) (int 0)
                  (T_int.mk_add (sel res_dt "Ok.0" r) (int 1))) y
  in
  check "case merge, mutation detected"
    (match valid (Formula.mk_iff
                    (Formula.mk_exists [ (iv "w", T_int.SInt) ]
                       (Formula.and_of [ cases w; Formula.gt w y ])) wrong)
     with `Invalid -> true | _ -> false);

  (* 8b: a variable isolated through a conditional both branches mention *)
  let phi =
    Formula.mk_exists [ (iv "w", T_int.SInt) ]
      (Formula.and_of
         [ Formula.eq
             (T_bool.ifte (is_ res_dt "Ok" r) (T_int.mk_sub w (int 1)) (T_int.mk_sub w (int 2)))
             (int 0);
           Formula.gt w y ])
  in
  let phi' = rewrite phi in
  equivalent "isolation through a conditional" phi phi';
  check "isolation through a conditional: w eliminated" (not (binds_var phi' (iv "w")));

  (* 9: the single-constructor split everywhere *)
  let u = bvar "u" wrap_sort and pp = bvar "pp" pair_sort in
  let phi =
    Formula.or_of
      [ Formula.eq u (cons wrap_dt "w1" [ T_int.mk_add y (int 1) ]);
        Formula.and_of [ Formula.neq pp (cons pair_dt "p2" [ y; int 2 ]); Formula.gt y (int 0) ] ]
  in
  let phi' = rewrite phi in
  equivalent "single-constructor split" phi phi';
  check "single-constructor split: no constructor left"
    (not (String.is_substring (Formula.str_of phi') ~substring:"w1 ("
          || String.is_substring (Formula.str_of phi') ~substring:"p2 ("));

  (* 10-11: the abstraction is a weakening *)
  let si = T_seq.SSeq T_int.SInt in
  let s = bvar "s" si and t = bvar "t" si in
  let nth x i = T_seq.mk_nth T_int.SInt x i in
  let i = int_var "i" in
  let valid_in =
    Formula.mk_imply
      (Formula.mk_forall [ (iv "i", T_int.SInt) ] (Formula.eq (nth s i) (nth t i)))
      (Formula.eq (nth s (int 0)) (nth t (int 0)))
  in
  check "abstraction of a valid instance stays valid"
    (match valid (Evaluator.abstract_seq_reads_and_functions valid_in) with
     | `Valid -> true | _ -> false);
  let invalid_in = Formula.gt (nth s (int 0)) (int 0) in
  check "abstraction of an invalid formula is not valid"
    (match valid (Evaluator.abstract_seq_reads_and_functions invalid_in) with
     | `Valid -> false | _ -> true);
  check "abstraction removes every read"
    (not (String.is_substring
            (Formula.str_of (Evaluator.abstract_seq_reads_and_functions valid_in))
            ~substring:"nth"));

  (* 12: the restriction implies its input *)
  let goal = Formula.and_of [ Formula.gt a (int 0); Formula.gt b a ] in
  let phi =
    Formula.or_of
      [ Formula.leq a (int 0); Formula.leq b a; Formula.gt y (int 3); goal ]
  in
  (match Evaluator.relevant_premises ~k:2 phi with
   | None -> check "restriction drops an unrelated premise" false
   | Some phi' ->
       check "restriction drops an unrelated premise"
         (not (String.is_substring (Formula.str_of phi') ~substring:"y"));
       check "restriction implies its input"
         (match valid (Formula.mk_imply phi' phi) with `Valid -> true | _ -> false));

  (* 13: with [linked], the premises about the goal's subject are kept
     however many there are *)
  let z = int_var "z" and x = int_var "x" and y2 = int_var "y2" in
  let phi =
    Formula.or_of
      [ Formula.leq z (int 1); Formula.leq z (int 2); Formula.leq y z;
        Formula.leq y2 (int 0);
        Formula.and_of [ Formula.eq x z; Formula.gt x (int 0) ] ]
  in
  (match Evaluator.relevant_premises ~linked:true ~k:0 phi with
   | None -> check "linked restriction keeps the subject's premises" false
   | Some phi' ->
       let str = Formula.str_of phi' in
       check "linked restriction keeps the subject's premises"
         (String.is_substring str ~substring:"z <= 2"
          && not (String.is_substring str ~substring:"y2"));
       check "linked restriction implies its input"
         (match valid (Formula.mk_imply phi' phi) with `Valid -> true | _ -> false));

  (* A moved Boolean binder must not capture a sibling's nullary alias.
     The outer binder closes the question; the inner binder shadows it.
     Without the scope check the universal question (false) becomes a
     tautology, and the existential dual (true) becomes a contradiction. *)
  let bx = iv "shape_shadow_bool" and ax = iv "shape_unused_int" in
  let alias =
    Formula.mk_atom (Atom.mk_pvar_app (Ident.tvar_to_pvar bx) [] [])
  in
  List.iter [Formula.Forall; Formula.Exists] ~f:(fun binder ->
      let label, join =
        match binder with
        | Formula.Forall -> ("forall", Formula.or_of)
        | _ -> ("exists", Formula.and_of)
      in
      let body =
        join
          [ Formula.mk_bind binder [bx, T_bool.SBool] alias;
            Formula.mk_neg alias ]
      in
      let changed = ref false in
      let senv', _ =
        Evaluator.lift_spine_blocks_of changed binder [ax, T_int.SInt] body
      in
      check ("spine Bool alias capture refused, " ^ label)
        (not !changed && List.length senv' = 1);
      let phi =
        Formula.mk_bind binder [bx, T_bool.SBool]
          (Formula.mk_bind binder [ax, T_int.SInt] body)
      in
      (* The old tvs-only gate moved the shadowing binder over the sibling.
         Construct that exact mutant, independently of the repaired gate. *)
      let mutant =
        Formula.mk_bind binder [bx, T_bool.SBool]
          (Formula.mk_bind binder [ax, T_int.SInt; bx, T_bool.SBool]
             (join [alias; Formula.mk_neg alias]))
      in
      check ("spine old-gate mutant detected, " ^ label)
        (match binder, valid phi, valid mutant with
         | Formula.Forall, `Invalid, `Valid
         | Formula.Exists, `Valid, `Invalid -> true
         | _ -> false);
      let phi' =
        Evaluator.with_shape_rewrites (fun () ->
            Evaluator.elim_onepoint_and_split_binders phi)
      in
      equivalent ("spine Bool alias shadowing, " ^ label) phi phi';
      check ("spine Bool alias truth retained, " ^ label)
        (match binder, valid phi' with
         | Formula.Forall, `Invalid | Formula.Exists, `Valid -> true
         | _ -> false));
  (* A scalar Bool binder does not bind a same-spelled unary relation. *)
  let unary =
    Formula.mk_atom
      (Atom.mk_pvar_app (Ident.tvar_to_pvar bx) [T_int.SInt] [int 0])
  in
  let changed = ref false in
  let moved, _ =
    Evaluator.lift_spine_blocks_of changed Formula.Forall [ax, T_int.SInt]
      (Formula.or_of
         [Formula.mk_forall [bx, T_bool.SBool] alias; unary])
  in
  check "spine Bool binder leaves unary relation namespace independent"
    (!changed && List.length moved = 2);

  (* A generator draw is not fresh against a raw API input (or a replayed
     name). The old abstraction captured its new function-array variable. *)
  let scope = "shape_abstraction_replay_" in
  let hx = iv (scope ^ "0") in
  let array_sort = T_array.SArray (T_int.SInt, T_int.SInt) in
  let h = Term.mk_var hx array_sort in
  let read = T_array.mk_select T_int.SInt T_int.SInt h (int 0) in
  let call =
    Term.mk_fsym_app (FVar (iv "shape_fresh_function", [T_int.SInt], T_int.SInt))
      [int 0]
  in
  let original = Formula.mk_forall [hx, array_sort] (Formula.eq call read) in
  let mutant = Formula.mk_forall [hx, array_sort] (Formula.eq read read) in
  check "abstraction captured-array mutant detected"
    (match valid original, valid mutant with
     | `Invalid, `Valid -> true | _ -> false);
  let abstracted =
    Ident.with_replayed_fresh_names ~scope (fun () ->
        Evaluator.abstract_seq_reads_and_functions original)
  in
  check "abstraction avoids spelled binder under replay"
    (Set.mem (Formula.tvs_of abstracted) (iv (scope ^ "1")));
  check "abstraction does not prove captured-array invalid input"
    (match valid abstracted with `Invalid -> true | _ -> false);
  let overloaded = iv "shape_overloaded_function" in
  let f_int =
    Term.mk_fsym_app (FVar (overloaded, [T_int.SInt], T_int.SInt)) [int 0]
  and f_bool =
    Term.mk_fsym_app (FVar (overloaded, [T_bool.SBool], T_int.SInt))
      [T_bool.mk_true ()]
  in
  let signature_form =
    Evaluator.abstract_seq_reads_and_functions (Formula.eq f_int f_bool)
  in
  check "abstraction separates complete function signatures"
    (Set.length (Formula.tvs_of signature_form) = 2);

  (* literal closures: three copies of a premise shape (one per iteration),
     the conclusion [r >= f] a shape of its own, tied to its premises through
     the rare variables [r] and [f] *)
  let r = int_var "lc_r" and f = int_var "lc_f" and s0 = int_var "lc_s" in
  let cs = List.init 3 ~f:(fun i -> int_var (sprintf "lc_c%d" i)) in
  let premises =
    (* validity form: a premise P appears as its negation *)
    List.map cs ~f:(fun c -> Formula.leq c (int 0))
    @ [ Formula.lt r s0; (* premise r >= s *)
        Formula.gt f s0 (* premise f <= s *) ]
  in
  let concl = Formula.geq r f in
  let phi = Formula.or_of (premises @ [ concl ]) in
  let cls = Evaluator.literal_closures ~k:2 ~hops:2 ~max:3 phi in
  check "literal closures: at most max" (List.length cls <= 3 && not (List.is_empty cls));
  (match cls with
   | q :: _ ->
       check "literal closure of the unique-shape conclusion first and valid"
         (String.is_substring (Formula.str_of q) ~substring:"lc_f"
          && (match valid q with `Valid -> true | _ -> false))
   | [] -> check "literal closure of the unique-shape conclusion first and valid" false);
  (* the implication test is asked of an invalid input (without the premise
     [f <= s]), where it can fail: every closure implies it, and a closure
     with a disjunct the input lacks (a mutant: a premise read with the
     wrong polarity, here a fresh literal) is caught *)
  let phi_inv =
    Formula.or_of
      (List.map cs ~f:(fun c -> Formula.leq c (int 0))
       @ [ Formula.lt r s0; Formula.leq f (int 5); concl ])
  in
  let n = List.length (Formula.disjuncts_list_of phi_inv) in
  let cls_inv = Evaluator.literal_closures ~k:2 ~hops:2 ~max:8 phi_inv in
  check "literal closures of an invalid input exist" (not (List.is_empty cls_inv));
  List.iteri cls_inv ~f:(fun i q ->
      check (sprintf "literal closure %d is a strict sub-disjunction" i)
        (List.length (Formula.disjuncts_list_of q) < n);
      check (sprintf "literal closure %d implies its input" i)
        (match valid (Formula.mk_imply q phi_inv) with `Valid -> true | _ -> false);
      let mutant = Formula.or_of [ q; Formula.gt (int_var "lc_extra") (int 0) ] in
      check (sprintf "literal closure %d mutant (foreign disjunct) caught" i)
        (match valid (Formula.mk_imply mutant phi_inv) with
         | `Invalid -> true | _ -> false));
  check "literal closures: none with max 0"
    (List.is_empty (Evaluator.literal_closures ~k:2 ~hops:2 ~max:0 phi));
  (* the refutation-only flag of the shape stage's skip rule *)
  let module SP = PCSatCommon.ShapeProof in
  let before = SP.refutation_only_here () in
  let inside = SP.with_refutation_only SP.refutation_only_here in
  check "refutation-only set inside and restored after"
    (inside && Bool.equal (SP.refutation_only_here ()) before);
  (try SP.with_refutation_only (fun () -> failwith "raised") with _ -> ());
  check "refutation-only restored after a raise"
    (Bool.equal (SP.refutation_only_here ()) before);

  printf "%d ok, %d violations, %d undecided\n" !ok !bad !undecided;
  if !bad > 0 then exit 1
