(* Does [IntBinderSplit.rewrite] keep every formula's meaning, act where it
   should, and leave the answers of the validity checks that use it
   ([Z3interface.with_split_int_binders]) as they were?

   The rewrite replaces [Q x. B] (an integer [x] whose body holds an [ite] on
   [x < c] or [x >= c], [c] free of [x]) by the part below [c] and the part at
   or above it, the latter with [x := x + c] and guard [x >= 0].  Checked:
   - hand cases, every comparison form of the condition ([<], [<=], [>], [>=],
     a negation, the threshold on either side), [forall] and [exists], two
     variables in one block, a threshold over the block's other variable, two
     [ite]s of one threshold, a nested binder: each rewritten (the counter of
     splits moves) and equivalent to its input, asked of Z3 over linear integer
     arithmetic, where Z3 decides quantified formulas;
   - cases it must leave alone: a coefficient of two, a condition not linear
     in [x], an [ite] reached only through an inner binder that rebinds [x]
     (the result is the input itself);
   - 400 random quantified formulas of linear atoms over [ite]s whose
     conditions are random comparisons: equivalent after the rewrite, with how
     many were rewritten printed (so the check is not vacuous), and the same
     Z3 check reporting the branch-swapped variant of a rewritten formula as
     not equivalent at least once (so it can fail);
   - through [Z3interface.check_valid] with the switch on and off, on the
     random formulas and on the shape that motivated it (a goal [exists x]
     whose upper branch reads [g (x - m1)] against a hypothesis that yields a
     [k] with [g k = j]): never [`Valid] on one side and [`Invalid] on the
     other, and the motivating shape and its invalid twin (without [0 <= m1])
     answered [`Valid] and never [`Valid] with the switch on;
   - the ladder's cvc5 retry (the prover the coordinator installs from
     [zero_unknown.external.cvc5_retry]) is handed the question as the
     ladder's Z3 checks are: inside [with_split_int_binders true] the text cvc5
     is given (written by [COAR_CVC5_RETRY_DUMP]) is the text of the rewritten
     question and the counter of splits moves, outside it the text is that of
     the question as given and the counter stays; the invalid twin is never
     proved.  cvc5's answer on the valid shape is printed, not required.
   Prints one line per failure and a tally; exits 1 on a failure.  Run from
   the repository root:
     dune build test/int_binder_split.exe && ./_build/default/test/int_binder_split.exe *)
open Core
open Ast
open Ast.LogicOld

let fenv = Map.Poly.empty
let ok = ref 0
let bad = ref 0
let undecided = ref 0

let fail fmt =
  Printf.ksprintf
    (fun s ->
      incr bad;
      printf "FAIL: %s\n" s)
    fmt

let v name = Term.mk_var (Ident.Tvar name) T_int.SInt
let i n = T_int.mk_int (Z.of_int n)
let ( +! ) = T_int.mk_add
let ( -! ) = T_int.mk_sub
let ( *! ) n t = T_int.mk_mul (i n) t
let ite c a b = T_bool.ifte c a b
let int_ite c a b = T_bool.mk_if_then_else (T_bool.of_formula c) a b

let x = v "x"
and y = v "y"
and z = v "z"
and w = v "w"

let tx = Ident.Tvar "x"
and ty = Ident.Tvar "y"

(* [phi] and [psi] agree in every model, as Z3 decides it *)
let equivalent ?(quiet = false) what phi psi =
  match
    Z3Smt.Z3interface.check_sat ~timeout:(Some 10000) ~id:None fenv
      [ Formula.mk_neg (Formula.mk_iff phi psi) ]
  with
  | `Unsat ->
      incr ok;
      true
  | `Sat _ ->
      if not quiet then
        fail "%s: not equivalent\n  %s\n  became %s" what (Formula.str_of phi)
          (Formula.str_of psi);
      false
  | _ ->
      incr undecided;
      printf "UNDECIDED (%s): %s\n" what (Formula.str_of phi);
      false

let splits () = Atomic.get IntBinderSplit.splits_done

let rewritten what phi =
  let before = splits () in
  let psi = IntBinderSplit.rewrite phi in
  if splits () = before then fail "%s: not rewritten" what else incr ok;
  ignore (equivalent what phi psi)

let left_alone what phi =
  let before = splits () in
  let psi = IntBinderSplit.rewrite phi in
  if
    splits () <> before
    || not (phys_equal psi phi || try Stdlib.( = ) psi phi with _ -> false)
  then fail "%s: rewritten, should not be" what
  else incr ok

let hand_cases () =
  let body c = Formula.eq (int_ite c (x +! z) (x -! (3 *! z))) (w +! i 1) in
  let block q = Formula.mk_bind q [ (tx, T_int.SInt) ] in
  List.iter [ Formula.Forall; Formula.Exists ] ~f:(fun q ->
      let qs = match q with Formula.Forall -> "forall" | _ -> "exists" in
      rewritten (qs ^ " x < z") (block q (body (Formula.lt x z)));
      rewritten (qs ^ " x <= z") (block q (body (Formula.leq x z)));
      rewritten (qs ^ " x > z") (block q (body (Formula.gt x z)));
      rewritten (qs ^ " x >= z + 2") (block q (body (Formula.geq x (z +! i 2))));
      rewritten (qs ^ " z - 1 - x >= 0")
        (block q (body (Formula.geq (z -! i 1 -! x) (i 0))));
      rewritten (qs ^ " not (x < z)")
        (block q (body (Formula.mk_neg (Formula.lt x z))));
      rewritten
        (qs ^ " z > x (threshold on the left)")
        (block q (body (Formula.gt z x)));
      rewritten
        (qs ^ " two variables, threshold over the other")
        (Formula.mk_bind q
           [ (tx, T_int.SInt); (ty, T_int.SInt) ]
           (Formula.mk_and
              (Formula.leq (i 0) y)
              (Formula.eq (int_ite (Formula.lt x y) (x +! y) (i 0)) w)));
      rewritten
        (qs ^ " two ites of one threshold, a Bool ite")
        (block q
           (Formula.mk_or
              (Formula.eq (int_ite (Formula.lt x z) x z) w)
              (Formula.mk_atom
                 (T_bool.mk_eq (T_bool.mk_true ())
                    (ite (Formula.lt x z)
                       (T_bool.of_formula (Formula.leq x w))
                       (T_bool.of_formula (Formula.geq (x -! z) w)))))));
      rewritten
        (qs ^ " nested binder, threshold over the outer one")
        (block q
           (Formula.mk_exists
              [ (ty, T_int.SInt) ]
              (Formula.mk_and
                 (Formula.eq y (x +! i 1))
                 (Formula.eq (int_ite (Formula.lt y (z +! x)) y (y -! z)) w)))));
  left_alone "coefficient two"
    (Formula.mk_forall [ (tx, T_int.SInt) ] (body (Formula.lt (2 *! x) z)));
  left_alone "not linear in x"
    (Formula.mk_forall
       [ (tx, T_int.SInt) ]
       (body (Formula.lt (T_int.mk_mul x x) z)));
  left_alone "ite on x only under an inner binder of another variable"
    (Formula.mk_forall
       [ (tx, T_int.SInt) ]
       (Formula.mk_exists
          [ (ty, T_int.SInt) ]
          (Formula.eq (int_ite (Formula.lt x z) y (i 0)) w)))

(* random linear terms over x, y and the free z, w *)
let rand_term st vars =
  let pick = List.nth_exn vars (Random.State.int st (List.length vars)) in
  let k = Random.State.int st 5 - 2 in
  match Random.State.int st 3 with
  | 0 -> pick
  | 1 -> pick +! i k
  | _ -> pick -! List.nth_exn vars (Random.State.int st (List.length vars))

let rand_cond st b vars =
  let coeff = List.nth_exn [ -2; -1; 1; 1; 1; 2 ] (Random.State.int st 6) in
  let lhs = coeff *! b and rhs = rand_term st vars in
  match Random.State.int st 4 with
  | 0 -> Formula.lt lhs rhs
  | 1 -> Formula.leq rhs lhs
  | 2 -> Formula.geq (lhs -! rhs) (i 0)
  | _ -> Formula.mk_neg (Formula.gt lhs rhs)

let rand_atom st b vars =
  let t =
    if Random.State.bool st then
      int_ite (rand_cond st b vars) (rand_term st vars) (rand_term st vars)
    else rand_term st vars
  in
  if Random.State.bool st then Formula.leq t (rand_term st vars)
  else Formula.eq t (rand_term st vars)

let rec rand_body st depth b vars =
  if depth = 0 then rand_atom st b vars
  else
    match Random.State.int st 4 with
    | 0 ->
        Formula.mk_and
          (rand_body st (depth - 1) b vars)
          (rand_body st (depth - 1) b vars)
    | 1 ->
        Formula.mk_or
          (rand_body st (depth - 1) b vars)
          (rand_body st (depth - 1) b vars)
    | 2 when Stdlib.( = ) b x ->
        Formula.mk_bind
          (if Random.State.bool st then Formula.Forall else Formula.Exists)
          [ (ty, T_int.SInt) ]
          (rand_body st (depth - 1) y (y :: vars))
    | _ -> rand_atom st b vars

let rand_formula st =
  Formula.mk_bind
    (if Random.State.bool st then Formula.Forall else Formula.Exists)
    [ (tx, T_int.SInt) ]
    (rand_body st 3 x [ x; z; w ])

(* every [ite]'s branches exchanged: a formula that differs in some model
   whenever a condition matters *)
let swapped phi =
  Formula.map_term phi ~f:(function
    | Term.FunApp (T_bool.IfThenElse, [ c; a; b ], info) ->
        Term.mk_fsym_app ~info T_bool.IfThenElse [ c; b; a ]
    | t -> t)

let random_cases () =
  let st = Random.State.make [| 20261009 |] in
  let changed = ref 0 and caught = ref 0 and disagreements = ref 0 in
  for _ = 1 to 400 do
    let phi = rand_formula st in
    let before = splits () in
    let psi = IntBinderSplit.rewrite phi in
    if splits () > before then (
      incr changed;
      if equivalent "random" phi psi then
        if not (equivalent ~quiet:true "swapped" phi (swapped psi)) then
          incr caught);
    let ask on =
      Z3Smt.Z3interface.with_split_int_binders on (fun () ->
          Z3Smt.Z3interface.check_valid ~timeout:(Some 5000) ~id:None fenv phi)
    in
    match (ask false, ask true) with
    | `Valid, `Invalid _ | `Invalid _, `Valid ->
        incr disagreements;
        fail "check_valid disagrees with and without the split: %s"
          (Formula.str_of phi)
    | _ -> incr ok
  done;
  printf
    "random: %d of 400 rewritten, branch swap caught %d times, %d disagreements\n"
    !changed !caught !disagreements;
  if !changed < 100 then fail "fewer than 100 random formulas rewritten";
  if !caught = 0 then fail "the equivalence check never caught a swap"

(* the motivating shape: from [p (j0 - n1)] with [n1 <= j0 < n1 + n2] and a
   hypothesis giving, for [p j], a [k] with [g k = j], the goal [exists x] in
   [0, m1 + m2) with [ite (x < m1) (f x = j0) (n1 + g (x - m1) = j0)] holds at
   [x = k + m1], which needs [0 <= m1] *)
let motivating ~m1_nonneg =
  let arr = T_array.SArray (T_int.SInt, T_int.SInt) in
  let parr = T_array.SArray (T_int.SInt, T_bool.SBool) in
  let a name s = Term.mk_var (Ident.Tvar name) s in
  let f = a "f" arr and g = a "g" arr and p = a "p" parr in
  let sel arr idx = T_array.mk_select T_int.SInt T_int.SInt arr idx in
  let psel idx =
    Formula.mk_atom
      (Atom.of_bool_term (T_array.mk_select T_int.SInt T_bool.SBool p idx))
  in
  let m1 = v "m1"
  and m2 = v "m2"
  and n1 = v "n1"
  and n2 = v "n2"
  and j0 = v "j0"
  and j = v "j"
  and k = v "k" in
  let hyp =
    Formula.mk_forall
      [ (Ident.Tvar "j", T_int.SInt) ]
      (Formula.mk_imply
         (Formula.and_of [ Formula.leq (i 0) j; Formula.lt j n2; psel j ])
         (Formula.mk_exists
            [ (Ident.Tvar "k", T_int.SInt) ]
            (Formula.and_of
               [ Formula.leq (i 0) k; Formula.lt k m2; Formula.eq (sel g k) j ])))
  in
  let facts =
    Formula.and_of
      ((if m1_nonneg then [ Formula.leq (i 0) m1 ] else [])
      @ [ Formula.leq n1 j0; Formula.lt j0 (n1 +! n2); psel (j0 -! n1) ])
  in
  let goal =
    Formula.mk_exists
      [ (tx, T_int.SInt) ]
      (Formula.and_of
         [
           Formula.leq (i 0) x;
           Formula.lt x (m1 +! m2);
           Formula.mk_atom
             (T_bool.mk_eq (T_bool.mk_true ())
                (ite (Formula.lt x m1)
                   (T_bool.of_formula (Formula.eq (sel f x) j0))
                   (T_bool.of_formula (Formula.eq (n1 +! sel g (x -! m1)) j0))));
         ])
  in
  Formula.mk_imply (Formula.mk_and hyp facts) goal

let motivating_cases () =
  let ask on phi =
    Z3Smt.Z3interface.with_split_int_binders on (fun () ->
        Z3Smt.Z3interface.check_valid ~timeout:(Some 5000) ~id:None fenv phi)
  in
  let show = function
    | `Valid -> "valid"
    | `Invalid _ -> "invalid"
    | `Unknown r -> "undecided (" ^ r ^ ")"
    | `Timeout -> "undecided (timeout)"
    | _ -> "undecided"
  in
  let valid = motivating ~m1_nonneg:true
  and twin = motivating ~m1_nonneg:false in
  (match ask true valid with
  | `Valid -> incr ok
  | r ->
      fail "motivating shape with the split: %s, expected valid\n  %s" (show r)
        (Formula.str_of (IntBinderSplit.rewrite valid)));
  (match ask true twin with
  | `Valid -> fail "invalid twin answered valid with the split"
  | _ -> incr ok);
  (match ask false twin with
  | `Valid -> fail "invalid twin answered valid without the split"
  | _ -> incr ok);
  printf "motivating shape without the split: %s (printed, not required)\n"
    (show (ask false valid))

(* compound conditions: the range tests reading a concatenation [a ++ b] at
   [x] is rewritten with, [0 <= x /\ x < m1] for [a] and
   [m1 <= x /\ x < m1 + m2] for [b] (read at [x - m1]) *)
let concat_read ~m1 ~m2 ~f ~g ~h =
  int_ite
    (Formula.mk_and (Formula.lt x m1) (Formula.geq x (i 0)))
    f
    (int_ite (Formula.mk_and (Formula.lt x (m1 +! m2)) (Formula.geq x m1)) g h)

let compound_hand_cases () =
  let arr = T_array.SArray (T_int.SInt, T_int.SInt) in
  let a name = Term.mk_var (Ident.Tvar name) arr in
  let sel arr idx = T_array.mk_select T_int.SInt T_int.SInt arr idx in
  let f = a "f" and g = a "g" and h = a "h" in
  let m1 = v "m1" and m2 = v "m2" and j = v "j" in
  let read =
    concat_read ~m1 ~m2 ~f:(sel f x) ~g:(sel g (x -! m1)) ~h:(sel h x)
  in
  let range = Formula.mk_and (Formula.leq (i 0) x) (Formula.lt x (m1 +! m2)) in
  let block q body = Formula.mk_bind q [ (tx, T_int.SInt) ] body in
  rewritten "forall, concatenation read in range tests"
    (block Formula.Forall
       (Formula.mk_imply range (Formula.mk_neg (Formula.eq read j))));
  rewritten "exists, concatenation read in range tests"
    (block Formula.Exists (Formula.mk_and range (Formula.eq read j)));
  rewritten "a disjunction and a negated conjunction"
    (block Formula.Forall
       (Formula.eq
          (int_ite
             (Formula.mk_or (Formula.lt x z) (Formula.eq w (i 3)))
             (x +! i 1)
             (int_ite
                (Formula.mk_neg
                   (Formula.mk_and (Formula.geq x z) (Formula.leq w x)))
                (x -! z) w))
          (y +! i 2)));
  (* only a threshold at the literal zero inside a compound condition: a
     split there would move no read *)
  left_alone "compound condition, threshold zero only"
    (block Formula.Forall
       (Formula.eq
          (int_ite
             (Formula.mk_and (Formula.geq x (i 0)) (Formula.eq w (i 3)))
             x z)
          y))

(* random compound conditions: a conjunction or disjunction of two random
   comparisons, maybe negated *)
let rand_compound_cond st b vars =
  let c1 = rand_cond st b vars and c2 = rand_cond st b vars in
  let c =
    if Random.State.bool st then Formula.mk_and c1 c2 else Formula.mk_or c1 c2
  in
  if Random.State.int st 4 = 0 then Formula.mk_neg c else c

let rand_compound_atom st b vars =
  let t =
    int_ite
      (rand_compound_cond st b vars)
      (rand_term st vars)
      (if Random.State.bool st then
         int_ite
           (rand_compound_cond st b vars)
           (rand_term st vars) (rand_term st vars)
       else rand_term st vars)
  in
  if Random.State.bool st then Formula.leq t (rand_term st vars)
  else Formula.eq t (rand_term st vars)

let random_compound_cases () =
  let st = Random.State.make [| 20261013 |] in
  let changed = ref 0 and caught = ref 0 in
  for _ = 1 to 300 do
    let body =
      if Random.State.bool st then rand_compound_atom st x [ x; z; w ]
      else
        Formula.mk_or
          (rand_compound_atom st x [ x; z; w ])
          (rand_atom st x [ x; z; w ])
    in
    let phi =
      Formula.mk_bind
        (if Random.State.bool st then Formula.Forall else Formula.Exists)
        [ (tx, T_int.SInt) ]
        body
    in
    let before = splits () in
    let psi = IntBinderSplit.rewrite phi in
    if splits () > before then (
      incr changed;
      if equivalent "random compound" phi psi then
        if not (equivalent ~quiet:true "swapped" phi (swapped psi)) then
          incr caught)
  done;
  printf "random compound: %d of 300 rewritten, branch swap caught %d times\n"
    !changed !caught;
  if !changed < 100 then
    fail "fewer than 100 random compound formulas rewritten";
  if !caught = 0 then fail "the compound equivalence check never caught a swap"

(* the shape of a recorded sequence question: a hypothesis that no element
   of [a ++ b] (read through the range tests) satisfies [p], against a fact
   [p (g k)] for an index [k] of [b].  Refuting it needs the hypothesis at
   [x := k + m1], which matching finds only after the split shifted the read
   of [g] to [x]; its twin without [0 <= m1] is not valid *)
let compound_motivating ~m1_nonneg =
  let arr = T_array.SArray (T_int.SInt, T_int.SInt) in
  let parr = T_array.SArray (T_int.SInt, T_bool.SBool) in
  let a name s = Term.mk_var (Ident.Tvar name) s in
  let f = a "f" arr and g = a "g" arr and h = a "h" arr and p = a "p" parr in
  let sel arr idx = T_array.mk_select T_int.SInt T_int.SInt arr idx in
  let psel t =
    Formula.mk_atom
      (Atom.of_bool_term (T_array.mk_select T_int.SInt T_bool.SBool p t))
  in
  let m1 = v "m1" and m2 = v "m2" and k = v "k" in
  let read =
    concat_read ~m1 ~m2 ~f:(sel f x) ~g:(sel g (x -! m1)) ~h:(sel h x)
  in
  let hyp =
    Formula.mk_forall
      [ (tx, T_int.SInt) ]
      (Formula.mk_imply
         (Formula.mk_and (Formula.leq (i 0) x) (Formula.lt x (m1 +! m2)))
         (Formula.mk_neg (psel read)))
  in
  let facts =
    Formula.and_of
      ((if m1_nonneg then [ Formula.leq (i 0) m1 ] else [])
      @ [ Formula.leq (i 0) k; Formula.lt k m2; psel (sel g k) ])
  in
  Formula.mk_neg (Formula.mk_and hyp facts)

let compound_motivating_cases () =
  let ask on phi =
    Z3Smt.Z3interface.with_split_int_binders on (fun () ->
        Z3Smt.Z3interface.check_valid ~timeout:(Some 5000) ~id:None fenv phi)
  in
  let valid = compound_motivating ~m1_nonneg:true
  and twin = compound_motivating ~m1_nonneg:false in
  (match ask true valid with
  | `Valid -> incr ok
  | _ ->
      fail "compound motivating shape with the split: not valid\n  %s"
        (Formula.str_of (IntBinderSplit.rewrite valid)));
  (match ask true twin with
  | `Valid -> fail "compound invalid twin answered valid with the split"
  | _ -> incr ok);
  printf
    "compound motivating shape without the split: %s (printed, not required)\n"
    (match ask false valid with
    | `Valid -> "valid"
    | `Invalid _ -> "invalid"
    | _ -> "undecided")

(* the text [Cvc5Proof.valid_within] hands cvc5 for [phi], built as it builds
   it *)
let cvc5_text_of phi =
  PCSatCommon.Cvc5Proof.cvc5_text
    (Z3Smt.Z3interface.elimination_query_text ~id:None
       (Z3Smt.Z3interface.fenv_reached_by (LogicOld.get_fenv ()) phi)
       [ Formula.negate phi ])

let cvc5_retry_cases () =
  let module Coord = Coordination.Coordinator in
  let config =
    match
      Coord.Config.load_ext_file
        (Common.Util.ExtFile.Filename "./config/pcsat/coordinator/tbq_ar.json")
    with
    | Ok (Common.Util.ExtFile.Instance c) -> c
    | Ok _ -> failwith "coordinator configuration not an instance"
    | Error e -> failwith (Error.to_string_hum e)
  in
  Coord.LadderSwitches.set
    {
      config with
      zero_unknown =
        {
          config.zero_unknown with
          external_ =
            {
              config.zero_unknown.external_ with
              cvc5_retry = Some { ms = 5000; rlimit = Coordination.ZeroUnknownConfig.Switch.ladder_cvc5_rlimit config.zero_unknown; on_undecided_form = Coordination.ZeroUnknownConfig.Switch.ladder_cvc5_on_undecided_form config.zero_unknown };
            };
        };
    };
  (* no recorded answer may stand in for a call: every call must write its
     text.  The coordinator installed this domain's cvc5 policy from the
     configuration, and that policy, not the process-wide [ref], is read *)
  PCSatCommon.Cvc5Proof.shortcuts := false;
  Option.iter (PCSatCommon.Cvc5Proof.configured_policy ()) ~f:(fun p ->
      PCSatCommon.Cvc5Proof.set_policy { p with shortcuts = false });
  (* the coordinator installs its provers into this domain's proof-route
     policy, not into the process-wide default the [ref] holds *)
  match PCSatCommon.SeqInstantiation.undecided_piece_prover_here () with
  | None -> fail "the coordinator installed no cvc5 retry"
  | Some prove ->
      let dir = Core_unix.mkdtemp "/tmp/int_binder_split_cvc5" in
      Core_unix.putenv ~key:"COAR_CVC5_RETRY_DUMP" ~data:dir;
      (* the answer and the one text written by one call, with how far the
         counter of splits moved *)
      let asked on phi =
        let before = Sys_unix.ls_dir dir and splits0 = splits () in
        let r =
          Z3Smt.Z3interface.with_split_int_binders on (fun () -> prove phi)
        in
        let moved = splits () - splits0 in
        match
          List.filter (Sys_unix.ls_dir dir) ~f:(fun f ->
              not (List.mem before f ~equal:String.equal))
        with
        | [ f ] -> Some (r, In_channel.read_all (dir ^/ f), moved)
        | _ -> None
      in
      let valid = motivating ~m1_nonneg:true
      and twin = motivating ~m1_nonneg:false in
      (* the answers with the switch on and off ([false] where no text was
         handed over) *)
      let check what phi =
        let split_text = cvc5_text_of (IntBinderSplit.rewrite phi)
        and plain_text = cvc5_text_of phi in
        if Option.equal String.equal split_text plain_text then
          fail "%s: the rewrite leaves cvc5's text as it is (vacuous)" what;
        let one on expected =
          let side = if on then "on" else "off" in
          match asked on phi with
          | None ->
              fail "%s, switch %s: not exactly one text handed to cvc5" what
                side;
              false
          | Some (r, text, moved) ->
              if not (Option.equal String.equal (Some text) expected) then
                fail "%s, switch %s: cvc5 handed another question" what side
              else incr ok;
              if Bool.equal on (moved = 0) then
                fail "%s, switch %s: %d splits made" what side moved
              else incr ok;
              printf "%s, cvc5 retry, switch %s: %s\n" what side
                (if r then "proved" else "not proved");
              r
        in
        let r_on = one true split_text in
        let r_off = one false plain_text in
        (r_on, r_off)
      in
      ignore (check "motivating shape" valid : bool * bool);
      (match check "invalid twin" twin with
      | false, false -> incr ok
      | _ -> fail "invalid twin proved by the cvc5 retry");
      List.iter (Sys_unix.ls_dir dir) ~f:(fun f -> Core_unix.unlink (dir ^/ f));
      Core_unix.rmdir dir

let () =
  hand_cases ();
  compound_hand_cases ();
  random_cases ();
  random_compound_cases ();
  motivating_cases ();
  compound_motivating_cases ();
  cvc5_retry_cases ();
  printf "%d ok, %d failures, %d undecided\n" !ok !bad !undecided;
  if !bad > 0 then exit 1
