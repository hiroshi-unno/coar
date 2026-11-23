(* Do the sites that read an integer out of a term or a model keep working when
   the integer does not fit a native int?  Each check takes a value beyond 2^62
   to one function that used to narrow it with [Z.to_int] (and so raised
   [Z.Overflow], or fell to a catch-all that refused the term), and beside it a
   control whose value fits, which must give what the narrowing version gave.
   No solver is asked.

   Build and run with
     dune build test/z_beyond_int.exe && ./_build/default/test/z_beyond_int.exe
   Expected output: "z beyond int: N ok, 0 violations"; the exit status is 1 on
   a violation. *)
open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let check name b =
  if b then incr ok
  else (
    incr bad;
    printf "VIOLATION: %s\n" name)

(* [f ()] must not raise [Z.Overflow]; any other outcome is reported by [k] *)
let no_overflow name f k =
  match f () with
  | v -> check name (k (Ok v))
  | exception Z.Overflow -> check (name ^ " (raised Z.Overflow)") false
  | exception exn_ when not (Common.Timer.is_async exn_) ->
      check name (k (Error exn_))

let big = Z.(pow (of_int 2) 70)
let zi = Z.of_int
let i n = T_int.mk_int (zi n)
let x = Term.mk_var (Ident.Tvar "x") T_int.SInt
let is_int z = function Ok (Value.Int z') -> Z.equal z z' | _ -> false
let is_bv z = function Ok (Value.BV (_, z')) -> Z.equal z z' | _ -> false
let raised = function Error _ -> true | Ok _ -> false

let evaluator () =
  (* [case] on a selector of any size: out of range is refused as before, never
     an overflow escaping the guard *)
  let case sel = Term.mk_fsym_app (T_int.Case 2) [ sel; i 10; i 20 ] in
  no_overflow "evaluator: case at 2^70 is refused"
    (fun () -> Evaluator.eval_term (case (T_int.mk_int big)))
    raised;
  no_overflow "evaluator: case at -2^70 is refused"
    (fun () -> Evaluator.eval_term (case (T_int.mk_int (Z.neg big))))
    raised;
  no_overflow "evaluator: case at 1 is the second branch"
    (fun () -> Evaluator.eval_term (case (i 1)))
    (is_int (zi 20));
  (* bit-vector shifts by an amount beyond a native int, at width 128 *)
  let size = Some 128 in
  let num z = T_bv.mk_bvnum ~size z in
  let top = Z.shift_left Z.one 127 in
  let all_ones = Z.(shift_left one 128 - one) in
  List.iter
    [
      ("bvlshr 5 by 2^70", T_bv.mk_bvlshr ~size (num (zi 5)) (num big), Z.zero);
      ("bvshl 5 by 2^70", T_bv.mk_bvshl ~size (num (zi 5)) (num big), Z.zero);
      ("bvashr 2^127 by 2^70", T_bv.mk_bvashr ~size (num top) (num big), all_ones);
      ("bvlshr 40 by 3", T_bv.mk_bvlshr ~size (num (zi 40)) (num (zi 3)), zi 5);
      ("bvshl 5 by 3", T_bv.mk_bvshl ~size (num (zi 5)) (num (zi 3)), zi 40);
      ( "bvashr 2^127 by 1",
        T_bv.mk_bvashr ~size (num top) (num Z.one),
        Z.(top + shift_left one 126) );
    ]
    ~f:(fun (name, t, v) ->
      no_overflow ("evaluator: " ^ name)
        (fun () -> Evaluator.eval_term t)
        (is_bv v));
  (* integer powers with an exponent beyond a native int *)
  let pow b e = T_int.mk_power (T_int.mk_int b) (T_int.mk_int e) in
  List.iter
    [
      ("1 ^ 2^70", pow Z.one big, Some Z.one);
      ("0 ^ 2^70", pow Z.zero big, Some Z.zero);
      ("-1 ^ 2^70", pow Z.minus_one big, Some Z.one);
      ("-1 ^ (2^70 + 1)", pow Z.minus_one (Z.succ big), Some Z.minus_one);
      ("2 ^ 10", pow (zi 2) (zi 10), Some (zi 1024));
      ("0 ^ 0", pow Z.zero Z.zero, Some Z.one);
      ("2 ^ 2^70 is refused", pow (zi 2) big, None);
    ]
    ~f:(fun (name, t, v) ->
      no_overflow ("evaluator: " ^ name)
        (fun () -> Evaluator.eval_term t)
        (match v with Some v -> is_int v | None -> raised));
  (* a large constant survives the simplifier *)
  let phi = Formula.geq (T_int.mk_add x (T_int.mk_int big)) (T_int.mk_int big) in
  no_overflow "evaluator: simplify of x + 2^70 >= 2^70"
    (fun () -> Evaluator.simplify phi)
    (function
      | Ok phi' ->
          Evaluator.eval
            (Formula.subst (Map.Poly.singleton (Ident.Tvar "x") (i 0)) phi')
      | Error _ -> false)

let value () =
  let pow_is name b e v =
    no_overflow ("value: " ^ name)
      (fun () -> Value.pow_of b e)
      (function Ok r -> Stdlib.(r = v) | Error _ -> false)
  in
  pow_is "pow_of 3 ^ 4" (zi 3) (zi 4) (Some (zi 81));
  pow_is "pow_of 1 ^ 2^70" Z.one big (Some Z.one);
  pow_is "pow_of 7 ^ 2^70 is None" (zi 7) big None;
  pow_is "pow_of 2 ^ -1 is None" (zi 2) Z.minus_one None

let util () =
  let lshr_is name a b v =
    no_overflow ("util: " ^ name)
      (fun () -> Common.Util.bvlshr a b)
      (function Ok r -> Z.equal r v | Error _ -> false)
  in
  lshr_is "bvlshr 5 by 2^70 = 0" (zi 5) big Z.zero;
  lshr_is "bvlshr 40 by 3 = 5" (zi 40) (zi 3) (zi 5);
  lshr_is "bvlshr 2^200 by 199 = 2" (Z.shift_left Z.one 200) (zi 199) (zi 2)

let ext () =
  List.iter [ 1e300; 0.1; -2.5; 1e-300 ] ~f:(fun f ->
      no_overflow
        (sprintf "ext: rat_of_float %g" f)
        (fun () -> Common.Ext.Float.rat_of_float f)
        (function
          | Ok (n, d) -> Q.equal (Q.make n d) (Q.of_float f) | Error _ -> false))

let numerals () =
  let read s sort = T_num.fsym_of_num_fsym (T_num.Value (s, Ident.mk_fresh_svar ())) sort in
  let s = Z.to_string big ^ ".0" in
  no_overflow "numeral: 2^70.0 at Int"
    (fun () -> read s T_int.SInt)
    (function Ok (T_int.Int z) -> Z.equal z big | _ -> false);
  no_overflow "numeral: 7.0 at Int"
    (fun () -> read "7.0" T_int.SInt)
    (function Ok (T_int.Int z) -> Z.equal z (zi 7) | _ -> false);
  no_overflow "numeral: -7.5 at Int truncates toward zero"
    (fun () -> read "-7.5" T_int.SInt)
    (function Ok (T_int.Int z) -> Z.equal z (zi (-7)) | _ -> false)

let qual () =
  (* [x rem 2^70 = 0] gains [x rem 2 = 0], since 2 divides 2^70 *)
  let rem m = T_int.mk_rem Value.Euclidean x (T_int.mk_int m) in
  let q = Formula.eq (rem big) (i 0) in
  no_overflow "qual: mod qualifiers over a modulus of 2^70"
    (fun () -> fst (Qual.add_mod_quals_terms (Set.Poly.singleton q) Set.Poly.empty))
    (function
      | Ok qs ->
          Set.exists qs ~f:(fun q' ->
              String.equal (Formula.str_of q') (Formula.str_of (Formula.eq (rem (zi 2)) (i 0))))
      | Error _ -> false)

let mbp () =
  (* the model falsifies [d | x]; the projection keeps [d | x + i] for the one
     [i] in [1, d-1] the model satisfies *)
  let model = Map.Poly.singleton (Ident.Tvar "x") (i 5) in
  let sign d =
    Mbp.sign ~print:(fun _ -> ()) model (T_int.mk_pdiv (T_int.mk_int d) x)
  in
  let holds = function
    | Formula.Atom (atom, _) -> Evaluator.eval_atom (Atom.subst model atom)
    | _ -> false
  in
  let d = Z.(big + of_int 3) in
  no_overflow "mbp: not (2^70+3 | x) at x = 5"
    (fun () -> sign d)
    (function
      | Ok phi -> holds phi && String.is_substring (Formula.str_of phi) ~substring:(Z.to_string d)
      | Error _ -> false);
  (* the control: the atom the enumeration of [1, 6] picks for [d = 7] *)
  let expected =
    Normalizer.normalize_atom
    @@ T_int.mk_pdiv (i 7) (Evaluator.simplify_term (T_int.mk_add x (i 2)))
  in
  no_overflow "mbp: not (7 | x) at x = 5 is 7 | x + 2"
    (fun () -> sign (zi 7))
    (function
      | Ok (Formula.Atom (atom, _)) ->
          String.equal (Atom.str_of atom) (Atom.str_of expected)
      | _ -> false)

let mcmc () =
  no_overflow "mcmc: uniform integers in [2^70, 2^70 + 5]"
    (fun () -> Mcmc.int_uniform_samp big Z.(big + of_int 5))
    (function
      | Ok s ->
          (not (Set.is_empty s))
          && Set.for_all s ~f:(fun z -> Z.(leq big z && leq z (big + of_int 5)))
      | Error _ -> false);
  no_overflow "mcmc: uniform integers in [-3, 3]"
    (fun () -> Mcmc.int_uniform_samp (zi (-3)) (zi 3))
    (function
      | Ok s -> Set.for_all s ~f:(fun z -> Z.(leq (of_int (-3)) z && leq z (of_int 3)))
      | Error _ -> false)

let smtlib2 () =
  no_overflow "smtlib2: a 20-digit width is refused with its context"
    (fun () -> SMT.Smtlib2.index_numeral ~what:"(_ BitVec n)" "99999999999999999999")
    (function
      | Error (Failure msg) -> String.is_substring msg ~substring:"BitVec"
      | _ -> false);
  no_overflow "smtlib2: width 32"
    (fun () -> SMT.Smtlib2.index_numeral ~what:"(_ BitVec n)" "32")
    (function Ok 32 -> true | _ -> false)

let () =
  evaluator ();
  value ();
  util ();
  ext ();
  numerals ();
  qual ();
  mbp ();
  mcmc ();
  smtlib2 ();
  printf "z beyond int: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
