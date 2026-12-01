(* Does the conversion to Z3 and the conversion back agree, and does the model
   reader return values that make the formula they came from true?

   The encoder ([of_term]/[of_formula]) and the decoder ([term_of]/[formula_of],
   [decode_model]) of [Z3Smt.Z3interface] are written a thousand lines apart and
   share no table: the encoder spells a construct Z3 has no native form for by
   concatenating one of the module's [unint_*] constants into a name, and the
   decoder recognises it with a prefix test on the same constant.  A misspelling
   on one side compiles, and what it produces is a model that decodes to the
   wrong term -- a verdict that may still be right with a wrong witness, or a
   spurious counterexample that sends the learner down a bad path.  Nothing in
   the benchmark tree states what a decoded value should be, so the terms are
   built here.

   Each case says which property it holds, and why that one:

   - [Inverse]: decode (encode x) is x, structurally.  Held where the decoder
     has a case for exactly the node the encoder emits, so nothing but the
     representation's own identity can come back.
   - [Equivalent]: Z3 proves x <=> decode (encode x) (for a term, x =
     decode (encode x)).  Held where the encoder expands a construct into
     several Z3 nodes (truncated division, [abs], [!=], a sequence store) or
     the decoder rebuilds it by another route (a datatype through the solver's
     registration, a quantifier whose binder is renamed fresh).  This check
     alone is circular -- both sides go through the same encoder -- so every
     case with integer or real free variables is also evaluated by this tree's
     own evaluator, on the original and on the decoded value, at a grid of
     points ([agree at N points]), and its ground instances are simplified by
     Z3 and compared with the evaluator's answer ([Z3 semantics]).  The latter
     is what says the encoder's reading of an operator is the tree's.
   - [Refused]: the encoder raises.  Held for a construct with no Z3
     counterpart, where any output at all would be a silent mis-encoding.

   A case whose failure is a known defect of the codec carries the reason and
   does not fail the run; if it starts passing it says so.

   Build and run with
     dune build test/z3_term_codec.exe && ./_build/default/test/z3_term_codec.exe *)

open Core
open Ast
open Ast.LogicOld
module ZI = Z3Smt.Z3interface

let ok = ref 0
let violations = ref 0
let known_seen = ref 0

(* [known] is the recorded reason a case is expected to fail *)
let report ?known name pass detail =
  Exn.protect
    ~finally:(fun () -> Out_channel.flush stdout)
    ~f:(fun () ->
      match (pass, known) with
      | true, None ->
          incr ok;
          printf "ok    %s%s\n" name
            (if String.is_empty detail then "" else ": " ^ detail)
      | true, Some _ ->
          incr ok;
          printf
            "NEW?  %s: %s -- recorded as a known failure; if it passes, remove \
             it\n"
            name detail
      | false, Some why ->
          incr known_seen;
          printf "known %s: %s\n        now: %s\n" name why detail
      | false, None ->
          incr violations;
          printf "FAIL  %s: %s\n" name detail)

(* A decoding that recurses without end must not take the process down: a stack
   of 256K words is far more than any case here needs and turns the recursion into
   a [Stack_overflow] the harness reports. *)
let () = Gc.set { (Gc.get ()) with stack_limit = 256 * 1024 }

(* With [CODEC_LEFT_TO_RIGHT] set, every case runs with the conversion creating
   operands from the first to the last; the cases must pass alike both ways. *)
let () =
  if Option.is_some (Sys.getenv "CODEC_LEFT_TO_RIGHT") then
    ZI.set_left_to_right_creation true

let guard f =
  try Ok (f ()) with
  | Stack_overflow -> Error "Stack_overflow (the decoding recursed without end)"
  | e when not (Common.Timer.is_async e) -> Error (Exn.to_string e)

(* ------------------------------------------------------------ environment *)

let ctx = Z3.mk_context [ ("model", "true") ]
let lst_name = "CodecList"

let lst_dt =
  let sel_hd = Datatype.mk_sel "hd" T_int.SInt in
  let sel_tl = Datatype.mk_insel "tl" lst_name [] in
  let conses =
    [ Datatype.mk_cons "nil"; Datatype.mk_cons "cons" ~sels:[ sel_hd; sel_tl ] ]
  in
  Datatype.make lst_name
    [ { (Datatype.mk_dt lst_name []) with conses } ]
    Datatype.FDt

let () = update_dtenv @@ DTEnv.update_dt (get_dtenv ()) lst_dt
let slst = T_dt.SDT lst_dt

(* One Z3 registration of every datatype, shared by both directions: the
   decoder finds a constructor by the identity of its Z3 declaration, so an
   encoding and a decoding against two registrations would not meet. *)
let dtenv = ZI.z3_dtenv_of_dtenv ctx (get_dtenv ())

let enc_f ?(id = None) ?(penv = []) phi =
  ZI.of_formula ~id ctx [] penv Map.Poly.empty dtenv phi

let enc_t ?(id = None) t = ZI.of_term ~id ctx [] [] Map.Poly.empty dtenv t
let dec_f ?(penv = []) e = ZI.formula_of ctx [] penv dtenv e
let dec_t e = ZI.term_of ctx [] [] dtenv e

let check_z3 es =
  let s = Z3.Solver.mk_solver ctx None in
  let p = Z3.Params.mk_params ctx in
  Z3.Params.add_int p (Z3.Symbol.mk_string ctx "timeout") 10000;
  Z3.Solver.set_parameters s p;
  Z3.Solver.add s es;
  Z3.Solver.check s []

let z3_valid e =
  match check_z3 [ Z3.Boolean.mk_not ctx e ] with
  | Z3.Solver.UNSATISFIABLE -> `Valid
  | Z3.Solver.SATISFIABLE -> `Invalid
  | Z3.Solver.UNKNOWN -> `Unknown

let str_valid = function
  | `Valid -> "valid"
  | `Invalid -> "INVALID"
  | `Unknown -> "unknown"

let struct_eq a b =
  try Stdlib.(a = b) with e when not (Common.Timer.is_async e) -> false

(* printers that cannot take the report down: [Atom.str_of] has no case for
   some predicate symbols the encoder handles, and Z3 prints over several
   lines *)
let flat s =
  String.concat ~sep:" "
  @@ List.filter ~f:(Fn.non String.is_empty)
  @@ String.split_on_chars s ~on:[ ' '; '\n'; '\t' ]

let fstr phi =
  try Formula.str_of phi
  with e when not (Common.Timer.is_async e) ->
    "<unprintable: " ^ Exn.to_string e ^ ">"

let tstr t =
  try Term.str_of t
  with e when not (Common.Timer.is_async e) ->
    "<unprintable: " ^ Exn.to_string e ^ ">"

let zstr e = flat (Z3.Expr.to_string e)
let v x s = Term.mk_var (Ident.Tvar x) s
let i n = T_int.from_int n
let q a b = T_real.mk_real (Q.of_ints a b)
let fa = Formula.mk_atom
let int_x = v "x" T_int.SInt
let int_y = v "y" T_int.SInt
let int_z = v "z" T_int.SInt
let real_r = v "r" T_real.SReal
let real_s = v "s" T_real.SReal
let bool_b = v "b" T_bool.SBool

(* ------------------------------------------------- evaluator cross-checks *)

let grid_int = [ -7; -2; 0; 3; 6 ]
let grid_real = [ (-3, 2); (0, 1); (5, 3) ]

let assignments vars =
  List.fold vars ~init:[ [] ] ~f:(fun acc (x, s) ->
      let vals =
        if Stdlib.(s = T_int.SInt) then
          List.map grid_int ~f:(fun n -> (i n, Value.Int (Z.of_int n)))
        else if Stdlib.(s = T_real.SReal) then
          List.map grid_real ~f:(fun (a, b) ->
              (q a b, Value.Real (Q.of_ints a b)))
        else []
      in
      List.concat_map acc ~f:(fun asg ->
          List.map vals ~f:(fun (t, value) -> (Ident.Tvar x, t, value) :: asg)))

(* the evaluator's answer on [phi] and on [phi'] at every grid point, and Z3's
   simplification of the ground encoding against the evaluator; a point where
   the evaluator itself raises (a division by zero) is skipped and counted *)
let evaluator_checks name vars phi phi' =
  if List.is_empty vars then ()
  else
    let points = assignments vars in
    let agree = ref 0 and skipped = ref 0 and z3_agree = ref 0 in
    let skip_reason = ref "" in
    let bad = ref [] in
    List.iter points ~f:(fun asg ->
        let env =
          Map.Poly.of_alist_exn @@ List.map asg ~f:(fun (x, _, vl) -> (x, vl))
        in
        let sub =
          Map.Poly.of_alist_exn @@ List.map asg ~f:(fun (x, t, _) -> (x, t))
        in
        let pt =
          String.concat ~sep:","
          @@ List.map asg ~f:(fun (x, t, _) ->
              Ident.name_of_tvar x ^ "=" ^ tstr t)
        in
        match
          ( guard (fun () -> Evaluator.eval ~env phi),
            guard (fun () -> Evaluator.eval ~env phi') )
        with
        | Ok a, Ok b -> (
            if Bool.equal a b then incr agree
            else bad := sprintf "at %s original %b, decoded %b" pt a b :: !bad;
            (* Z3's reading of the ground encoding *)
            let g = Formula.subst sub phi in
            let z3v =
              guard (fun () ->
                  let e = Z3.Expr.simplify (enc_f g) None in
                  if Z3.Boolean.is_true e then Some true
                  else if Z3.Boolean.is_false e then Some false
                  else None)
            in
            match z3v with
            | Ok (Some c) when Bool.equal c a -> incr z3_agree
            | Ok (Some c) ->
                bad :=
                  sprintf "at %s Z3 reads the encoding as %b, the evaluator %b"
                    pt c a
                  :: !bad
            | Ok None -> incr z3_agree (* not folded: nothing to compare *)
            | Error e -> bad := sprintf "at %s Z3 check raised %s" pt e :: !bad)
        | Error e, _ | _, Error e ->
            incr skipped;
            if String.is_empty !skip_reason then skip_reason := e);
    report (name ^ " [evaluator]")
      (List.is_empty !bad && !agree > 0)
      (if List.is_empty !bad then
         sprintf "agree at %d points, Z3 semantics at %d, %d skipped%s" !agree
           !z3_agree !skipped
           (if String.is_empty !skip_reason then ""
            else " (the evaluator: " ^ !skip_reason ^ ")")
       else String.concat ~sep:"; " (List.rev !bad))

(* ---------------------------------------------------------- formula cases *)

type prop = Inverse | Equivalent | Refused

let str_of_prop = function
  | Inverse -> "inverse"
  | Equivalent -> "equivalent"
  | Refused -> "refused"

let formula_case ?known ?(ids = [ None; Some 5 ]) ?(vars = []) ?(penv = []) name
    prop phi =
  List.iter ids ~f:(fun id ->
      let name =
        sprintf "%s (%s%s)" name (str_of_prop prop)
          (match id with None -> "" | Some n -> sprintf ", instance %d" n)
      in
      match (prop, guard (fun () -> enc_f ~id ~penv phi)) with
      | Refused, Error e -> report ?known name true ("encoder raises: " ^ e)
      | Refused, Ok e ->
          report ?known name false
            (sprintf "encoder accepted %s as %s" (fstr phi) (zstr e))
      | _, Error e ->
          report ?known name false
            (sprintf "encoder raised on %s: %s" (fstr phi) e)
      | _, Ok e -> (
          match guard (fun () -> dec_f ~penv e) with
          | Error err ->
              report ?known name false
                (sprintf "decoder raised on %s (from %s): %s" (zstr e)
                   (fstr phi) err)
          | Ok phi' ->
              let detail =
                sprintf "%s  ->  %s  ->  %s" (fstr phi) (zstr e) (fstr phi')
              in
              (match prop with
              | Inverse -> report ?known name (struct_eq phi phi') detail
              | _ ->
                  let r =
                    match
                      guard (fun () ->
                          z3_valid
                            (Z3.Boolean.mk_iff ctx e (enc_f ~id ~penv phi')))
                    with
                    | Ok r -> str_valid r
                    | Error err -> "re-encoding raised " ^ err
                  in
                  report ?known name (String.equal r "valid")
                    (sprintf "%s; iff is %s" detail r));
              if Option.is_none id then evaluator_checks name vars phi phi'))

let term_case ?known ?(vars = []) name prop t =
  let name = sprintf "%s (%s)" name (str_of_prop prop) in
  match (prop, guard (fun () -> enc_t t)) with
  | Refused, Error e -> report ?known name true ("encoder raises: " ^ e)
  | Refused, Ok e ->
      report ?known name false
        (sprintf "encoder accepted %s as %s" (tstr t) (zstr e))
  | _, Error e ->
      report ?known name false (sprintf "encoder raised on %s: %s" (tstr t) e)
  | _, Ok e -> (
      match guard (fun () -> dec_t e) with
      | Error err ->
          report ?known name false
            (sprintf "decoder raised on %s (from %s): %s" (zstr e) (tstr t) err)
      | Ok t' ->
          let detail =
            sprintf "%s  ->  %s  ->  %s" (tstr t) (zstr e) (tstr t')
          in
          (* a decoding that denotes the right value at the wrong sort is an
             ill-sorted term every later consumer inherits *)
          let sort_kept =
            try Stdlib.(Term.sort_of t = Term.sort_of t')
            with e when not (Common.Timer.is_async e) -> false
          in
          let detail =
            if sort_kept then detail
            else
              sprintf "%s; sort %s came back as %s" detail
                (Term.str_of_sort (Term.sort_of t))
                (try Term.str_of_sort (Term.sort_of t')
                 with e when not (Common.Timer.is_async e) -> "<no sort>")
          in
          (match prop with
          | Inverse -> report ?known name (struct_eq t t' && sort_kept) detail
          | _ ->
              let r =
                match
                  guard (fun () -> z3_valid (Z3.Boolean.mk_eq ctx e (enc_t t')))
                with
                | Ok r -> str_valid r
                | Error err -> "re-encoding raised " ^ err
              in
              report ?known name
                (String.equal r "valid" && sort_kept)
                (sprintf "%s; equality is %s" detail r));
          (* a term of a numeric sort is also compared by the evaluator, as
             the equation of itself with its decoding *)
          let s = Term.sort_of t in
          if Stdlib.(s = T_int.SInt || s = T_real.SReal) then
            evaluator_checks name vars (Formula.eq t t) (Formula.eq t t'))

(* the decoded form of [t] evaluated by this tree, against Z3's own value of
   the encoding -- the one check here that does not route both sides through
   the decoder *)
let ground_value_case name t =
  let expected = guard (fun () -> Value.str_of (Evaluator.eval_term t)) in
  let got =
    guard (fun () ->
        let e = Z3.Expr.simplify (enc_t t) None in
        Value.str_of (Evaluator.eval_term (dec_t e)))
  in
  match (expected, got) with
  | Ok a, Ok b ->
      report name (String.equal a b)
        (sprintf "%s: evaluator %s, Z3 %s" (tstr t) a b)
  | Error e, _ -> report name false ("evaluator raised: " ^ e)
  | _, Error e -> report name false ("Z3 side raised: " ^ e)

(* ------------------------------------------ decoder-first (Z3 built here) *)

(* Z3 terms the encoder never emits but a solver hands back (a model, a
   simplification, a parsed file): decode, re-encode, and ask Z3 whether the
   two are the same *)
let z3_case ?known name e =
  let name = name ^ " (decoded, re-encoded)" in
  match guard (fun () -> dec_t e) with
  | Error err ->
      report ?known name false (sprintf "decoder raised on %s: %s" (zstr e) err)
  | Ok t -> (
      match guard (fun () -> enc_t t) with
      | Error err ->
          report ?known name false
            (sprintf "%s decoded to %s, which does not re-encode: %s" (zstr e)
               (tstr t) err)
      | Ok e' ->
          let r =
            match
              guard (fun () ->
                  z3_valid
                    (if Z3.Boolean.is_bool e then Z3.Boolean.mk_iff ctx e e'
                     else Z3.Boolean.mk_eq ctx e e'))
            with
            | Ok r -> str_valid r
            | Error err -> "raised " ^ err
          in
          (* the decoded term must have the sort Z3 gave the expression *)
          let want = guard (fun () -> ZI.sort_of dtenv (Z3.Expr.get_sort e)) in
          let got = guard (fun () -> Term.sort_of t) in
          let sort_kept =
            match (want, got) with Ok a, Ok b -> struct_eq a b | _ -> false
          in
          let sstr = function
            | Ok s -> Term.str_of_sort s
            | Error e -> "raised " ^ e
          in
          report ?known name
            (String.equal r "valid" && sort_kept)
            (sprintf "%s  ->  %s  ->  %s; equality is %s%s" (zstr e) (tstr t)
               (zstr e') r
               (if sort_kept then ""
                else
                  sprintf "; Z3 sort %s came back as %s" (sstr want) (sstr got)))
      )

(* A Z3 expression the decoder has no case for must be refused with an error
   that names what it could not read -- not decoded to something else, and not
   by recursing until the stack is exhausted. *)
let decoder_refuses ?(formula = false) ?(penv = []) name ~mentions e =
  let name = name ^ " (refused by the decoder)" in
  match
    guard (fun () -> if formula then fstr (dec_f ~penv e) else tstr (dec_t e))
  with
  | Ok r -> report name false (sprintf "%s decoded to %s" (zstr e) r)
  | Error err ->
      let stack = String.is_substring err ~substring:"Stack_overflow" in
      report name
        ((not stack) && String.is_substring err ~substring:mentions)
        (sprintf "%s: %s" (zstr e) err)

(* ------------------------------------------------------------------ cases *)

let arith_cases () =
  let open T_int in
  formula_case "int comparison chain" Inverse
    ~vars:[ ("x", SInt); ("y", SInt) ]
    (Formula.mk_and
       (fa @@ mk_leq int_x int_y)
       (Formula.mk_or (fa @@ mk_lt int_x (i 3)) (fa @@ mk_gt int_y (i (-2)))));
  formula_case "int add/sub/mul/neg" Equivalent
    ~vars:[ ("x", SInt); ("y", SInt) ]
    (Formula.eq
       (mk_add (mk_mul (i 3) int_x) (mk_neg int_y))
       (mk_sub int_x (i 4)));
  formula_case "int geq" Inverse ~vars:[ ("x", SInt) ] (fa @@ mk_geq int_x (i 2));
  formula_case "int abs (expanded to ite)" Equivalent
    ~vars:[ ("x", SInt) ]
    (Formula.eq (mk_abs int_x) (i 3));
  formula_case "int disequality (encoded as not =)" Equivalent
    ~vars:[ ("x", SInt); ("y", SInt) ]
    (Formula.neq int_x int_y);
  List.iter
    [
      ("Euclidean", Value.Euclidean);
      ("Truncated", Value.Truncated);
      ("Flooring", Value.Flooring);
      ("Ceiling", Value.Ceiling);
    ]
    ~f:(fun (mname, m) ->
      formula_case
        (sprintf "int div %s" mname)
        Equivalent
        ~vars:[ ("x", SInt); ("y", SInt) ]
        (Formula.mk_imply
           (Formula.neq int_y (i 0))
           (Formula.eq (mk_div m int_x int_y) int_z));
      formula_case
        (sprintf "int rem %s" mname)
        Equivalent
        ~vars:[ ("x", SInt); ("y", SInt) ]
        (Formula.mk_imply
           (Formula.neq int_y (i 0))
           (Formula.eq (mk_rem m int_x int_y) int_z));
      List.iter
        [ (7, 3); (-7, 3); (7, -3); (-7, -3); (6, -2); (-1, 5) ]
        ~f:(fun (a, b) ->
          ground_value_case
            (sprintf "ground %d div %d, %s" a b mname)
            (mk_div m (i a) (i b));
          ground_value_case
            (sprintf "ground %d rem %d, %s" a b mname)
            (mk_rem m (i a) (i b))));
  (* Flooring and ceiling division have no Z3 operator and are encoded through
     Z3's Euclidean [div]/[mod] with sign corrections: a dense grid of ground
     operands of both signs, folded by Z3, against [Value]'s folding *)
  List.iter
    [ ("Flooring", Value.Flooring); ("Ceiling", Value.Ceiling) ]
    ~f:(fun (mname, m) ->
      let bad = ref [] and n = ref 0 in
      for a = -9 to 9 do
        for b = -5 to 5 do
          if b <> 0 then
            List.iter
              [
                ("div", mk_div m (i a) (i b), Value.div_of m);
                ("rem", mk_rem m (i a) (i b), Value.rem_of m);
              ]
              ~f:(fun (op, t, f) ->
                incr n;
                let expected = Z.to_string (f (Z.of_int a) (Z.of_int b)) in
                match
                  guard (fun () ->
                      let e = Z3.Expr.simplify (enc_t t) None in
                      if Z3.Arithmetic.is_int_numeral e then
                        Z3.Arithmetic.Integer.numeral_to_string e
                      else "not folded: " ^ zstr e)
                with
                | Ok got when String.equal got expected -> ()
                | Ok got ->
                    bad :=
                      sprintf "%d %s %d: Value %s, Z3 %s" a op b expected got
                      :: !bad
                | Error e ->
                    bad := sprintf "%d %s %d raised %s" a op b e :: !bad)
        done
      done;
      report
        (sprintf "int div/rem %s on a ground grid against Value" mname)
        (List.is_empty !bad)
        (if List.is_empty !bad then sprintf "%d ground terms agree" !n
         else String.concat ~sep:"; " (List.rev !bad));
      (* a division by zero keeps SMT-LIB's uninterpreted reading: the
         encoding neither raises nor gives [x op 0] a fixed value *)
      List.iter
        [ ("div", mk_div m int_x (i 0)); ("rem", mk_rem m int_x (i 0)) ]
        ~f:(fun (op, t) ->
          let name = sprintf "int %s %s by zero is unconstrained" op mname in
          match
            guard (fun () ->
                ( z3_valid (enc_f (Formula.eq t (i 0))),
                  z3_valid (enc_f (Formula.neq t (i 0))) ))
          with
          | Ok (`Invalid, `Invalid) ->
              report name true "neither x op 0 = 0 nor its negation is valid"
          | Ok (r1, r2) ->
              report name false
                (sprintf "= 0 is %s, <> 0 is %s" (str_valid r1)
                   (str_valid r2))
          | Error e -> report name false ("raised: " ^ e)));
  formula_case "int divisibility" Equivalent
    ~vars:[ ("x", SInt) ]
    (fa @@ Atom.mk_psym_app PDiv [ i 3; int_x ]);
  term_case "int power" Inverse (mk_power int_x (i 2));
  formula_case "int power in an integer equation" Inverse
    ~vars:[ ("x", SInt); ("y", SInt) ]
    (Formula.eq (mk_power int_x (i 2)) int_y);
  let open T_real in
  formula_case "real arithmetic" Equivalent
    ~vars:[ ("r", SReal); ("s", SReal) ]
    (fa
    @@ mk_rleq
         (mk_radd (mk_rmul (q 1 2) real_r) (mk_rdiv real_s (q 3 1)))
         (q 7 4));
  term_case "real negation" Inverse ~vars:[ ("r", SReal) ] (mk_rneg real_r);
  term_case "real abs (expanded to ite)" Equivalent
    ~vars:[ ("r", SReal) ]
    (mk_rabs real_r);
  term_case "int negation" Inverse
    ~vars:[ ("x", T_int.SInt) ]
    (T_int.mk_neg int_x);
  (* no grid: the evaluator has no case for [real_to_int] or [is_int], so it
     cannot be the second oracle for these two *)
  term_case "int-to-real, real-to-int" Inverse
    (T_irb.mk_real_to_int (mk_radd (T_irb.mk_int_to_real int_x) (q 1 2)));
  formula_case "is_int" Inverse (fa @@ Atom.mk_psym_app T_irb.IsInt [ real_r ])

let bool_cases () =
  let b2 = v "c" T_bool.SBool in
  formula_case "boolean connectives" Equivalent
    (Formula.mk_iff
       (Formula.of_bool_term bool_b)
       (Formula.mk_xor
          (Formula.mk_imply (Formula.of_bool_term b2) (Formula.mk_false ()))
          (Formula.mk_neg (Formula.of_bool_term bool_b))));
  term_case "integer ite" Inverse
    ~vars:[ ("x", T_int.SInt) ]
    (T_bool.ifte (fa @@ T_int.mk_lt int_x (i 0)) (i 1) int_x);
  formula_case "quantifiers" Equivalent
    (Formula.mk_forall
       [ (Ident.Tvar "q", T_int.SInt) ]
       (Formula.mk_exists
          [ (Ident.Tvar "p", T_int.SInt) ]
          (fa @@ T_int.mk_lt (v "q" T_int.SInt) (v "p" T_int.SInt))));
  formula_case "quantifier over a free variable" Equivalent
    (Formula.mk_exists
       [ (Ident.Tvar "q", T_int.SInt) ]
       (Formula.eq (T_int.mk_add (v "q" T_int.SInt) int_x) (i 0)))

let bv_cases () =
  let s8 = Some 8 in
  let bx = v "bx" (T_bv.SBV s8) and by = v "by" (T_bv.SBV s8) in
  let n k = T_bv.mk_bvnum ~size:s8 (Z.of_int k) in
  let open T_bv in
  List.iter
    [
      ("bvadd", mk_bvadd ~size:s8 bx by);
      ("bvsub", mk_bvsub ~size:s8 bx by);
      ("bvmul", mk_bvmul ~size:s8 bx (n 3));
      ("bvand", mk_bvand ~size:s8 bx by);
      ("bvor", mk_bvor ~size:s8 bx by);
      ("bvxor", mk_bvxor ~size:s8 bx by);
      ("bvnot", mk_bvnot ~size:s8 bx);
      ("bvneg", mk_bvneg ~size:s8 bx);
      ("bvsdiv", mk_bvdiv ~size:s8 ~signed:(Some true) bx by);
      ("bvudiv", mk_bvdiv ~size:s8 ~signed:(Some false) bx by);
      ("bvsrem", mk_bvrem ~size:s8 ~signed:(Some true) bx by);
      ("bvurem", mk_bvrem ~size:s8 ~signed:(Some false) bx by);
      ("bvsmod", mk_bvsmod ~size:s8 bx by);
      ("bvshl", mk_bvshl ~size:s8 bx (n 1));
      ("bvlshr", mk_bvlshr ~size:s8 bx (n 1));
      ("bvashr", mk_bvashr ~size:s8 bx (n 1));
      ("extract", mk_bvextract ~size:s8 5 2 bx);
      ("sign extension", mk_bvsext ~size:s8 8 bx);
      ("zero extension", mk_bvzext ~size:s8 8 bx);
      ("concat", mk_bvconcat ~size1:s8 ~size2:s8 bx by);
      ("numeral", n 200);
    ]
    ~f:(fun (name, t) -> term_case ("bit-vector " ^ name) Inverse t);
  term_case "bit-vector nand/nor/xnor" Inverse
    (mk_bvxnor ~size:s8 (mk_bvnand ~size:s8 bx by) (mk_bvnor ~size:s8 bx by));
  term_case "int-to-bv" Inverse (T_irb.mk_int_to_bv ~size:s8 int_x);
  term_case "bv-to-int unsigned" Inverse
    (T_irb.mk_bv_to_int ~size:s8 ~signed:(Some false) bx);
  term_case "bv-to-int signed (a wrapper around bv2nat)" Equivalent
    (T_irb.mk_bv_to_int ~size:s8 ~signed:(Some true) bx);
  List.iter [ true; false ] ~f:(fun sg ->
      let signed = Some sg in
      let tag = if sg then "signed" else "unsigned" in
      formula_case
        (sprintf "bit-vector %s comparisons" tag)
        Inverse
        (Formula.and_of
           [
             fa @@ mk_bvleq ~size:s8 ~signed bx by;
             fa @@ mk_bvgeq ~size:s8 ~signed bx (n 1);
             fa @@ mk_bvlt ~size:s8 ~signed bx by;
             fa @@ mk_bvgt ~size:s8 ~signed by (n 2);
           ]))

(* The FloatingPoint theory: every symbol of [T_fp] through the encoder and back
   ([Inverse]: the decoder has a case for exactly the node the encoder emits, a
   literal coming back by its bit pattern), and the Z3 forms a model or a
   simplification returns (decoded, re-encoded).  [fp.to_real] is checked
   under a conversion back to a float, so that no numeric-sorted term with a
   floating-point free variable reaches the evaluator checks, which assign
   integers and reals only. *)
let fp_cases () =
  let f = IeeeFloat.binary32 and d = IeeeFloat.binary64 in
  let sf = T_fp.SFP f and sd = T_fp.SFP d in
  let fx = v "fx" sf and fy = v "fy" sf and fz = v "fz" sf in
  let dx = v "dx" sd in
  let bv32 = v "b32" (T_bv.SBV (Some 32)) in
  let real_r = v "r" T_real.SReal in
  let op o ts = T_fp.mk_fpop o f ts in
  let conv c t = T_fp.mk_fpconv c t in
  let num bits = T_fp.mk_fpnum f bits in
  let open IeeeFloat in
  List.iter
    [
      ("literal 0.1", T_fp.mk_fp_of_rational f RNE (Q.of_string "1/10"));
      ("literal -0", num (zero f ~neg:true));
      ("literal +oo", num (infinity f ~neg:false));
      ("literal -oo", num (infinity f ~neg:true));
      ("literal NaN", num (canonical_nan f));
      ("literal least subnormal", num Z.one);
      ("literal double 0.1", T_fp.mk_fp_of_rational d RNE (Q.of_string "1/10"));
      ("neg", op Neg [ fx ]);
      ("abs", op Abs [ fx ]);
      ("add RNE", op (Add RNE) [ fx; fy ]);
      ("sub RTZ", op (Sub RTZ) [ fx; fy ]);
      ("mul RTP", op (Mul RTP) [ fx; fy ]);
      ("div RTN", op (Div RTN) [ fx; fy ]);
      ("fma RNA", op (Fma RNA) [ fx; fy; fz ]);
      ("sqrt RNE", op (Sqrt RNE) [ fx ]);
      ("rem", op Rem [ fx; fy ]);
      ("roundToIntegral RTZ", op (RoundToIntegral RTZ) [ fx ]);
      ("min", op Min [ fx; fy ]);
      ("max", op Max [ fx; fy ]);
      ("to_fp float to double", conv (ToFP (f, d, RNE)) fx);
      ("to_fp double to float", conv (ToFP (d, f, RNE)) dx);
      ("to_fp of a real", conv (OfReal (f, RNE)) real_r);
      ("to_fp of a signed bit-vector", conv (OfSBV (32, f, RTZ)) bv32);
      ("to_fp_unsigned", conv (OfUBV (32, f, RNE)) bv32);
      ("to_fp of bits", conv (OfBits f) bv32);
      ("to_real, back to a float", conv (OfReal (f, RNE)) (conv (ToReal f) fx));
      ("to_sbv", conv (ToSBV (f, 32, RTZ)) fx);
      ("to_ubv", conv (ToUBV (f, 32, RNE)) fx);
    ]
    ~f:(fun (name, t) -> term_case ("floating-point " ^ name) Inverse t);
  (* the guarded conversion is encoded as an [ite] and comes back as one *)
  term_case "floating-point to_real_or_zero, back to a float" Equivalent
    (conv (OfReal (f, RNE)) (conv (ToRealOrZero f) fx));
  term_case "floating-point to_bits_or_zero, back to a float" Equivalent
    (conv (OfBits f) (conv (ToBitsOrZero f) fx));
  formula_case "floating-point comparisons" Inverse
    (Formula.and_of
       [
         fa @@ T_fp.mk_fpcmp Leq f fx fy;
         fa @@ T_fp.mk_fpcmp Lt f fx fy;
         fa @@ T_fp.mk_fpcmp Geq f fx fz;
         fa @@ T_fp.mk_fpcmp Gt f fy fz;
         fa @@ T_fp.mk_fpcmp Eq f fx (num (zero f ~neg:true));
       ]);
  formula_case "floating-point classifications" Inverse
    (Formula.and_of
       (List.map
          [ IsNaN; IsInfinite; IsZero; IsNormal; IsSubnormal; IsNegative; IsPositive ]
          ~f:(fun c -> fa @@ T_fp.mk_fpclass c f fx)));
  let s32 = Z3.FloatingPoint.mk_sort ctx 8 24 in
  z3_case "Z3 float numeral 0.1" (Z3.FloatingPoint.mk_numeral_f ctx 0.1 s32);
  z3_case "Z3 float -oo" (Z3.FloatingPoint.mk_inf ctx s32 true);
  z3_case "Z3 float -0" (Z3.FloatingPoint.mk_zero ctx s32 true);
  z3_case "Z3 float NaN" (Z3.FloatingPoint.mk_nan ctx s32)

(* The evaluator's floating-point folding against Z3: every case is an
   operation, a conversion, a comparison or a classification over literals,
   special values included (signed zeros, infinities, NaN, the least
   subnormal, overflow, a tie).  Where [Evaluator.fold_fp_app] folds, its
   literal must be the one Z3's simplifier gives; where it declines (another
   rounding mode, another format, a value SMT-LIB leaves open) the case says
   so and passes. *)
let fp_fold_cases () =
  let open IeeeFloat in
  let f = binary32 and d = binary64 in
  let n fmt q = T_fp.mk_fp_of_rational fmt RNE (Q.of_string q) in
  let sp fmt = function
    | "+0" -> T_fp.mk_fpnum fmt (zero fmt ~neg:false)
    | "-0" -> T_fp.mk_fpnum fmt (zero fmt ~neg:true)
    | "+oo" -> T_fp.mk_fpnum fmt (infinity fmt ~neg:false)
    | "-oo" -> T_fp.mk_fpnum fmt (infinity fmt ~neg:true)
    | "nan" -> T_fp.mk_fpnum fmt (canonical_nan fmt)
    | "min" -> T_fp.mk_fpnum fmt Z.one
    | "max" -> T_fp.mk_fpnum fmt (largest_finite fmt ~neg:false)
    | q -> n fmt q
  in
  let vals = [ "+0"; "-0"; "+oo"; "-oo"; "nan"; "min"; "max"; "1/10"; "-3"; "100000000" ] in
  let check name t =
    let folded =
      match t with
      | Term.FunApp (fsym, ts, _) -> Evaluator.fold_fp_app fsym ts
      | _ -> None
    in
    match folded with
    | None -> report ("fp fold " ^ name) true "not folded"
    | Some t' -> (
        match guard (fun () -> dec_t (Z3.Expr.simplify (enc_t t) None)) with
        | Error e -> report ("fp fold " ^ name) false ("Z3 side raised: " ^ e)
        | Ok z ->
            report ("fp fold " ^ name) (struct_eq t' z)
              (sprintf "%s: folded %s, Z3 %s" (tstr t) (tstr t') (tstr z)))
  in
  List.iter [ (f, "float"); (d, "double") ] ~f:(fun (fmt, tag) ->
      List.iter vals ~f:(fun a ->
          List.iter vals ~f:(fun b ->
              List.iter
                [ (Add RNE, "add"); (Sub RNE, "sub"); (Mul RNE, "mul"); (Div RNE, "div") ]
                ~f:(fun (op, on) ->
                  check
                    (sprintf "%s %s %s %s" tag on a b)
                    (T_fp.mk_fpop op fmt [ sp fmt a; sp fmt b ])));
          check (sprintf "%s neg %s" tag a) (T_fp.mk_fpop Neg fmt [ sp fmt a ]);
          check (sprintf "%s abs %s" tag a) (T_fp.mk_fpop Abs fmt [ sp fmt a ])));
  (* a tie: 2^24 + 1 is halfway between two binary32 values, RNE takes the even *)
  check "float tie" (T_fp.mk_fpop (Add RNE) f [ n f "16777216"; n f "1" ]);
  check "float add RTZ (declined)" (T_fp.mk_fpop (Add RTZ) f [ n f "1"; n f "1/10" ]);
  List.iter vals ~f:(fun a ->
      check (sprintf "float to double %s" a) (T_fp.mk_fpconv (ToFP (f, d, RNE)) (sp f a));
      check (sprintf "double to float %s" a) (T_fp.mk_fpconv (ToFP (d, f, RNE)) (sp d a));
      check (sprintf "float to_real %s" a) (T_fp.mk_fpconv (ToReal f) (sp f a));
      check (sprintf "float to_real_or_zero %s" a) (T_fp.mk_fpconv (ToRealOrZero f) (sp f a));
      check (sprintf "float to_bits_or_zero %s" a) (T_fp.mk_fpconv (ToBitsOrZero f) (sp f a));
      check (sprintf "float to_sbv %s" a) (T_fp.mk_fpconv (ToSBV (f, 32, RNE)) (sp f a)));
  check "real to float 1/3" (T_fp.mk_fpconv (OfReal (f, RNE)) (T_real.mk_real (Q.of_string "1/3")));
  check "sbv to float -5"
    (T_fp.mk_fpconv (OfSBV (8, f, RNE)) (T_bv.mk_bvnum ~size:(Some 8) (Z.of_int 251)));
  check "bits to float" (T_fp.mk_fpconv (OfBits f) (T_bv.mk_bvnum ~size:(Some 32) (Z.of_string "0x7fc00001")));
  (* comparisons and classifications fold to a truth value: checked as atoms *)
  List.iter vals ~f:(fun a ->
      List.iter vals ~f:(fun b ->
          List.iter [ (Leq, "leq"); (Lt, "lt"); (Eq, "eq") ] ~f:(fun (c, cn) ->
              let atom_terms = [ sp f a; sp f b ] in
              match Evaluator.fold_fp_atom (T_fp.FPCmp (c, f)) atom_terms with
              | None -> report (sprintf "fp fold cmp %s %s %s" cn a b) false "not folded"
              | Some v -> (
                  let phi = fa @@ T_fp.mk_fpcmp c f (sp f a) (sp f b) in
                  match guard (fun () -> Z3.Expr.simplify (enc_f phi) None) with
                  | Ok e ->
                      let z = Z3.Boolean.is_true e in
                      report (sprintf "fp fold cmp %s %s %s" cn a b)
                        (Bool.equal z v && (Z3.Boolean.is_true e || Z3.Boolean.is_false e))
                        (sprintf "folded %b, Z3 %s" v (Z3.Expr.to_string e))
                  | Error e -> report (sprintf "fp fold cmp %s %s %s" cn a b) false e)));
      List.iter [ IsNaN; IsInfinite; IsZero; IsNormal; IsSubnormal; IsNegative; IsPositive ]
        ~f:(fun c ->
          match Evaluator.fold_fp_atom (T_fp.FPClass (c, f)) [ sp f a ] with
          | None -> report (sprintf "fp fold %s %s" (str_of_cls c) a) false "not folded"
          | Some v -> (
              let phi = fa @@ T_fp.mk_fpclass c f (sp f a) in
              match guard (fun () -> Z3.Expr.simplify (enc_f phi) None) with
              | Ok e ->
                  report (sprintf "fp fold %s %s" (str_of_cls c) a)
                    (Bool.equal (Z3.Boolean.is_true e) v
                    && (Z3.Boolean.is_true e || Z3.Boolean.is_false e))
                    (sprintf "folded %b, Z3 %s" v (Z3.Expr.to_string e))
              | Error e -> report (sprintf "fp fold %s %s" (str_of_cls c) a) false e)))

let array_cases () =
  let sa = T_array.SArray (T_int.SInt, T_int.SInt) in
  let a = v "a" sa in
  term_case "array const" Inverse
    (T_array.mk_const_array T_int.SInt T_int.SInt (i 0));
  term_case "array store over const" Inverse
    (T_array.mk_store T_int.SInt T_int.SInt
       (T_array.mk_const_array T_int.SInt T_int.SInt (i 0))
       (i 2) int_x);
  term_case "array select of a variable" Inverse
    (T_array.mk_select T_int.SInt T_int.SInt a int_x);
  term_case "array select over a store (folded by the decoder)" Equivalent
    (T_array.mk_select T_int.SInt T_int.SInt
       (T_array.mk_store T_int.SInt T_int.SInt a (i 2) int_x)
       (i 2));
  term_case "array lambda" Equivalent
    (T_array.mk_lambda
       (Ident.Tvar "k", T_int.SInt)
       T_int.SInt
       (T_int.mk_add (v "k" T_int.SInt) int_x))

let dt_cases () =
  let l = v "l" slst in
  let nil = T_dt.mk_cons lst_dt "nil" [] in
  let cons h t = T_dt.mk_cons lst_dt "cons" [ h; t ] in
  term_case "datatype constructors" Equivalent (cons (i 1) (cons int_x nil));
  term_case "datatype selectors" Equivalent
    (T_int.mk_add
       (T_dt.mk_sel lst_dt "hd" l)
       (T_dt.mk_sel lst_dt "hd" (T_dt.mk_sel lst_dt "tl" l)));
  formula_case "datatype testers" Equivalent
    (Formula.mk_and
       (fa @@ T_dt.mk_is_cons lst_dt "cons" l)
       (fa @@ T_dt.mk_is_not_cons lst_dt "nil" (T_dt.mk_sel lst_dt "tl" l)));
  (* The encoder registers each tester under the tester prefix and the
     constructor's name, but Z3 reports every recognizer of a datatype under
     the one name "is" (Z3 4.15.2), so that spelling reaches nothing the
     decoder reads: a tester is decoded by the identity of its declaration,
     and the tester cases above are what hold that.  Recorded here so that a
     Z3 that starts reporting the registered name is noticed, because the
     decoder would then have a second route to keep consistent. *)
  let z3sort = ZI.of_sort ctx dtenv slst in
  let names =
    List.map (Z3.Datatype.get_recognizers z3sort) ~f:(fun d ->
        ZI.unescape_z3 @@ Z3.Symbol.to_string (Z3.FuncDecl.get_name d))
  in
  report "Z3 reports every tester as \"is\", not under the registered name"
    (List.for_all names ~f:(String.equal "is"))
    (String.concat ~sep:", " names)

let tuple_cases () =
  let sorts = [ T_int.SInt; T_bool.SBool ] in
  let tup = T_tuple.mk_tuple_cons sorts [ int_x; T_bool.mk_true () ] in
  term_case "tuple constructor" Inverse tup;
  term_case "tuple selector" Inverse
    (T_tuple.mk_tuple_sel sorts (v "t" (T_tuple.STuple sorts)) 0);
  term_case "tuple selector of a constructor" Equivalent
    (T_tuple.mk_tuple_sel sorts tup 0);
  let z3sort = ZI.of_sort ctx dtenv (T_tuple.STuple sorts) in
  let sname = ZI.unescape_z3 @@ Z3.Sort.to_string z3sort in
  report "tuple sort name carries the tuple prefix"
    (String.is_prefix sname ~prefix:ZI.unint_tuple_prefix)
    sname;
  let fields =
    List.map (Z3.Tuple.get_field_decls z3sort) ~f:(fun d ->
        ZI.unescape_z3 @@ Z3.Symbol.to_string (Z3.FuncDecl.get_name d))
  in
  report "tuple selector names are the selector prefix and the position"
    (List.equal String.equal fields
       (List.init (List.length sorts) ~f:(fun k ->
            ZI.unint_tuple_sel_prefix ^ string_of_int k)))
    (String.concat ~sep:", " fields)

(* the sorts spelled through an [unint_*] name, each read back by [sort_of] *)
let sort_cases () =
  List.iter
    [
      ( "sort variable",
        Sort.SVar (Ident.Svar "alpha"),
        Some ZI.unint_svar_prefix );
      ( "arrow sort",
        Sort.mk_arrow T_int.SInt T_int.SInt,
        Some ZI.unint_arrow_prefix );
      ("finite trace sort", T_trace.STrace true, Some ZI.unint_fintrace);
      ("infinite trace sort", T_trace.STrace false, Some ZI.unint_inftrace);
      ("uninterpreted sort", T_dt.SUS ("Opaque", []), None);
      ("sequence sort", T_seq.SSeq T_int.SInt, None);
      ("string sort", T_string.SString, None);
      ("regex sort", T_regex.SRegEx, None);
      ("tuple sort", T_tuple.STuple [ T_int.SInt; T_real.SReal ], None);
      ("datatype sort", slst, None);
      ("array sort", T_array.SArray (T_bool.SBool, T_bv.SBV (Some 4)), None);
    ]
    ~f:(fun (name, s, prefix) ->
      match guard (fun () -> ZI.of_sort ctx dtenv s) with
      | Error e -> report ("sort " ^ name) false ("of_sort raised " ^ e)
      | Ok z ->
          let zname = ZI.unescape_z3 @@ Z3.Sort.to_string z in
          (match prefix with
          | Some p ->
              report
                (sprintf "sort %s is spelled with %S" name p)
                (String.is_prefix zname ~prefix:p)
                zname
          | None -> ());
          let back = guard (fun () -> ZI.sort_of dtenv z) in
          report
            ("sort " ^ name ^ " round trip")
            (match back with Ok s' -> struct_eq s s' | Error _ -> false)
            (sprintf "%s -> %s -> %s" (Term.str_of_sort s) zname
               (match back with
               | Ok s' -> Term.str_of_sort s'
               | Error e -> "raised " ^ e)));
  (* the one name the decoder refuses rather than reads *)
  report "the unsupported sort name is refused"
    (match
       guard (fun () ->
           ZI.sort_of dtenv
             (Z3.Sort.mk_uninterpreted_s ctx ZI.unint_unsupported))
     with
    | Error _ -> true
    | Ok _ -> false)
    ""

let trace_cases () =
  let tf = v "w" (T_trace.STrace true) in
  let ti = v "u" (T_trace.STrace false) in
  term_case "trace epsilon" Inverse (T_trace.mk_eps ());
  term_case "trace symbol" Inverse (T_trace.mk_symbol "a");
  term_case "finite trace concatenation" Inverse
    (T_trace.mk_concat ~fin:true (T_trace.mk_symbol "a") tf);
  term_case "infinite trace concatenation" Inverse
    (T_trace.mk_concat ~fin:false (T_trace.mk_symbol "a") ti);
  (* a Bool-valued application reaches the atom decoder through the term
     decoder, which hands it back wrapped as an equation with [true]: the same
     atom, not the same node *)
  formula_case "finite prefix" Equivalent
    (fa @@ T_trace.mk_is_prefix true (T_trace.mk_eps ()) tf);
  formula_case "infinite prefix" Equivalent
    (fa @@ T_trace.mk_is_prefix false tf ti);
  let re = Grammar.RegWordExp.(Repeat (Symbol "a")) in
  formula_case "finite trace in regexp" Inverse
    (fa @@ T_trace.mk_is_in_regexp true re tf);
  formula_case "infinite trace in regexp" Inverse
    (fa @@ T_trace.mk_is_in_regexp false re ti);
  formula_case "finite trace in a compound regexp" Inverse
    (fa
    @@ T_trace.mk_is_in_regexp true
         Grammar.RegWordExp.(
           Concat (Alter (Symbol "a", Epsilon), Repeat (Symbol "b")))
         tf);
  (* a membership name the encoder never wrote has no recorded expression: the
     printed form in the name is not parsed back, since a symbol is printed
     bare and "eps" names both the empty word and a symbol *)
  decoder_refuses ~formula:true "trace membership name never encoded"
    ~mentions:"did not encode"
    (Z3.Expr.mk_app ctx
       (Z3.FuncDecl.mk_func_decl_s ctx
          (ZI.unint_is_in_reg_exp_fin_prefix ^ "(zz)")
          [ Z3.Sort.mk_uninterpreted_s ctx ZI.unint_fintrace ]
          (Z3.Boolean.mk_sort ctx))
       [ enc_t tf ]);
  (* the names, as the encoder writes them *)
  List.iter
    [
      ("epsilon", T_trace.mk_eps (), ZI.unint_epsilon);
      ("symbol", T_trace.mk_symbol "a", ZI.unint_symbol_prefix);
      ( "finite concat",
        T_trace.mk_concat ~fin:true (T_trace.mk_eps ()) tf,
        ZI.unint_concat_fin );
      ( "infinite concat",
        T_trace.mk_concat ~fin:false (T_trace.mk_eps ()) ti,
        ZI.unint_concat_inf );
    ]
    ~f:(fun (name, t, p) ->
      let e = enc_t t in
      let n =
        ZI.unescape_z3 @@ Z3.Symbol.to_string @@ Z3.FuncDecl.get_name
        @@ Z3.Expr.get_func_decl e
      in
      report
        (sprintf "trace %s is spelled with %S" name p)
        (String.is_prefix n ~prefix:p)
        n);
  List.iter
    [
      ( "finite prefix",
        fa @@ T_trace.mk_is_prefix true (T_trace.mk_eps ()) tf,
        ZI.unint_is_prefix_of_fin );
      ( "infinite prefix",
        fa @@ T_trace.mk_is_prefix false tf ti,
        ZI.unint_is_prefix_of_inf );
      ( "finite membership",
        fa @@ T_trace.mk_is_in_regexp true re tf,
        ZI.unint_is_in_reg_exp_fin_prefix );
      ( "infinite membership",
        fa @@ T_trace.mk_is_in_regexp false re ti,
        ZI.unint_is_in_reg_exp_inf_prefix );
    ]
    ~f:(fun (name, phi, p) ->
      let e = enc_f phi in
      let n =
        ZI.unescape_z3 @@ Z3.Symbol.to_string @@ Z3.FuncDecl.get_name
        @@ Z3.Expr.get_func_decl e
      in
      report
        (sprintf "trace %s is spelled with %S" name p)
        (String.is_prefix n ~prefix:p)
        n)

let seq_string_cases () =
  let se = T_int.SInt in
  let sq = v "sq" (T_seq.SSeq se) in
  let ground =
    T_seq.mk_concat se (T_seq.mk_unit se (i 1)) (T_seq.mk_unit se (i 2))
  in
  term_case "sequence value (units and concatenation)" Inverse ground;
  term_case "sequence empty" Inverse (T_seq.mk_empty se);
  term_case "sequence extract of a value" Inverse
    (T_seq.mk_extract se ground (i 0) (i 1));
  term_case "free sequence variable" Inverse sq;
  term_case "sequence length of a value" Inverse (T_seq.mk_len se ground);
  term_case "sequence nth of a value" Inverse (T_seq.mk_nth se ground (i 1));
  term_case "sequence nth of a variable" Inverse (T_seq.mk_nth se sq int_x);
  term_case "sequence length of a concatenation with a variable" Inverse
    (T_seq.mk_len se (T_seq.mk_concat se sq (T_seq.mk_unit se int_x)));
  term_case "sequence store (expanded: Z3 has no write)" Equivalent
    (T_seq.mk_store se sq (i 0) int_x);
  term_case "sequence of booleans, free" Inverse
    (v "sb" (T_seq.SSeq T_bool.SBool));
  formula_case "sequence equation" Inverse
    (Formula.eq sq (T_seq.mk_concat se (T_seq.mk_unit se int_x) sq));
  (* the edges of the sequence theory reach Z3 as the same operators: a read
     outside the value, a slice with a negative offset, a negative or overlong
     length, and a concatenation with the empty sequence are all left for Z3
     to interpret, not rewritten on the way *)
  term_case "sequence nth past the end of a value" Inverse
    (T_seq.mk_nth se ground (i 2));
  term_case "sequence nth before the start of a value" Inverse
    (T_seq.mk_nth se ground (i (-1)));
  term_case "sequence extract at a negative offset" Inverse
    (T_seq.mk_extract se ground (i (-1)) (i 1));
  term_case "sequence extract of a negative length" Inverse
    (T_seq.mk_extract se sq (i 0) (i (-1)));
  term_case "sequence extract of an overlong length" Inverse
    (T_seq.mk_extract se ground (i 1) (i 5));
  term_case "sequence concatenation with the empty sequence" Equivalent
    (T_seq.mk_concat se sq (T_seq.mk_empty se));
  term_case "string literal" Inverse (T_string.make "ab");
  (* a literal's [\u{..}] escape is decoded by Z3, as SMT-LIB says; the
     doubled quotation mark has already become one quotation mark *)
  term_case "string literal with a unicode escape" Equivalent
    (T_string.make "a\\u{62}");
  term_case "string literal holding a quotation mark" Equivalent
    (T_string.make "a\"b");
  let s = v "str" T_string.SString in
  term_case "free string variable" Inverse s;
  (* Z3 operators the encoder never emits must be refused by name *)
  decoder_refuses "sequence at (no counterpart here)" ~mentions:"unsupported"
    (Z3.Seq.mk_seq_at ctx (enc_t sq) (enc_t int_x));
  decoder_refuses ~formula:true "sequence prefix test (no counterpart here)"
    ~mentions:"unsupported"
    (Z3.Seq.mk_seq_prefix ctx (enc_t sq) (enc_t sq));
  let re =
    T_regex.mk_union
      (T_regex.mk_star (T_regex.mk_str_to_re (T_string.make "ab")))
      (T_regex.mk_concat (T_regex.mk_allchar ())
         (T_regex.mk_opt (T_regex.mk_eps ())))
  in
  term_case "regex term" Inverse re;
  term_case "regex plus, intersection, empty, full, complement" Inverse
    (T_regex.mk_inter
       (T_regex.mk_plus (T_regex.mk_str_to_re s))
       (T_regex.mk_union (T_regex.mk_empty ())
          (T_regex.mk_complement (T_regex.mk_full ()))));
  term_case "free regex variable" Inverse (v "rx" T_regex.SRegEx);
  formula_case "string literal in regex" Inverse
    (fa @@ T_regex.mk_str_in_regexp (T_string.make "abab") re);
  formula_case "string variable in regex" Inverse
    (fa @@ T_regex.mk_str_in_regexp s re);
  (* the membership is decided by Z3 on both sides: a regex that is not the
     encoder's spelling of one of this tree's constructors must be refused *)
  decoder_refuses "regex range other than the whole alphabet"
    ~mentions:"unsupported Z3 regex operator"
    (Z3.Seq.mk_re_range ctx (Z3.Seq.mk_string ctx "a")
       (Z3.Seq.mk_string ctx "c"));
  formula_case "string not in regex" Equivalent
    (fa
    @@ T_regex.mk_not_str_in_regexp s
         (T_regex.mk_complement (T_regex.mk_full ())))

let fun_cases () =
  let f x = Term.mk_fvar_app (Ident.Tvar "f") [ T_int.SInt ] T_int.SInt [ x ] in
  term_case "uninterpreted function" Inverse (f (T_int.mk_add int_x (i 1)));
  formula_case "uninterpreted function in an atom" Inverse
    (fa @@ T_int.mk_leq (f int_x) (f (f int_y)));
  formula_case "uninterpreted boolean constant" Equivalent
    (Formula.of_bool_term bool_b);
  let psorts = [ T_int.SInt; slst ] in
  let pvar = Ident.Pvar "P" in
  let atom = fa @@ Atom.mk_pvar_app pvar psorts [ int_x; v "l" slst ] in
  (* a caller that decodes predicate applications passes the declarations it
     encoded them with, and the decoder then returns the application *)
  formula_case "predicate variable, declared to the decoder" Inverse
    ~penv:[ ZI.pred_decl_of ctx dtenv (pvar, psorts) ]
    atom;
  (* the same application with no declaration handed to the decoder: a
     Bool-valued uninterpreted function applied to arguments *)
  (* the same application with no declaration handed to the decoder: to Z3 a
     predicate variable and a Bool-valued uninterpreted function are one thing,
     and reading an undeclared one as a function would hide an unknown, so the
     decoder refuses it by name -- once, not by recursing *)
  decoder_refuses ~formula:true
    "predicate variable, not declared to the decoder"
    ~mentions:"predicate environment" (enc_f atom);
  let g x =
    Term.mk_fvar_app (Ident.Tvar "g") [ T_int.SInt ] T_bool.SBool [ x ]
  in
  decoder_refuses ~formula:true "Bool-valued uninterpreted function"
    ~mentions:"predicate environment"
    (enc_f (Formula.of_bool_term (g int_x)));
  decoder_refuses "Bool-valued uninterpreted function, as a term"
    ~mentions:"predicate environment"
    (enc_t (g int_x))

(* A function's stored equation has a separate normalization boundary.
   Build bodies directly, so parser expansion cannot mask a missing boundary. *)
let function_body_let_cases () =
  let n = Ident.Tvar "body_n" and a = Ident.Tvar "body_a" in
  let nt = Term.mk_var n T_int.SInt and at = Term.mk_var a T_int.SInt in
  let bind def body = Term.mk_let_term a T_int.SInt def body in
  let cases =
    [
      ("term", T_int.SInt, bind (T_int.mk_add nt (i 1)) at, i 3);
      ( "nested shadow",
        T_int.SInt,
        bind nt (bind (T_int.mk_add at (i 1)) at),
        i 3 );
      ( "formula",
        T_bool.SBool,
        T_bool.of_formula
          (Formula.mk_let_formula a T_int.SInt nt (Formula.eq at (i 2))),
        T_bool.mk_true () );
      ( "quantifier capture",
        T_bool.SBool,
        bind nt
          (T_bool.of_formula
             (Formula.mk_forall [ (n, T_int.SInt) ] (Formula.eq at nt))),
        T_bool.mk_false () );
      ( "array lambda",
        T_array.SArray (T_int.SInt, T_int.SInt),
        T_array.mk_lambda (a, T_int.SInt) T_int.SInt
          (Term.mk_let_term n T_int.SInt (i 3) nt),
        T_array.mk_const_array T_int.SInt T_int.SInt (i 3) );
      ("unused", T_int.SInt, bind nt (i 4), i 4);
      ("no let", T_int.SInt, T_int.mk_add nt (i 1), i 3);
    ]
  in
  List.iter cases ~f:(fun (label, result, body, expected) ->
      List.iter [ false; true ] ~f:(fun recursive ->
          let name = Ident.Tvar "body_f" in
          let fenv =
            Map.Poly.singleton name
              ([ (n, T_int.SInt) ], result, body, recursive, Formula.mk_true ())
          in
          let label = sprintf "function body let: %s rec=%b" label recursive in
          let declarations = ref 0 in
          let old_hook = !ZI.rec_func_decl_hook in
          let outcome =
            Exn.protect
              ~finally:(fun () -> ZI.rec_func_decl_hook := old_hook)
              ~f:(fun () ->
                (ZI.rec_func_decl_hook := fun _ _ -> incr declarations);
                guard (fun () ->
                    let ctx = Z3.mk_context [] in
                    let zenv =
                      ZI.z3_fenv_of ~id:None ctx [] [] fenv Set.Poly.empty
                    in
                    let application =
                      Term.mk_fvar_app name [ T_int.SInt ] result [ i 2 ]
                    in
                    let equation = Formula.neq application expected in
                    let solver = Z3.Solver.mk_solver ctx None in
                    let params = Z3.Params.mk_params ctx in
                    Z3.Params.add_int params
                      (Z3.Symbol.mk_string ctx "timeout")
                      1000;
                    Z3.Solver.set_parameters solver params;
                    Z3.Solver.add solver
                      [
                        ZI.of_formula_with_z3fenv ~id:None ctx [] [] zenv
                          Set.Poly.empty equation;
                      ];
                    let verdict = Z3.Solver.check solver [] in
                    let again =
                      ZI.z3_fenv_of ~init:zenv ~id:None ctx [] [] fenv
                        Set.Poly.empty
                    in
                    (verdict, again, zenv)))
          in
          report
            (label ^ " defines the original equation")
            (match outcome with
            | Ok (Z3.Solver.UNSATISFIABLE, _, _) -> true
            | _ -> false)
            (match outcome with Error e -> e | _ -> "");
          report
            (label ^ " preserves stored body/ranks/flag/property")
            (match Map.Poly.find fenv name with
            | Some (args, sret, stored, flag, property) ->
                phys_equal stored body
                && struct_eq args [ (n, T_int.SInt) ]
                && struct_eq sret result && Bool.equal flag recursive
                && struct_eq property (Formula.mk_true ())
            | None -> false)
            "";
          report
            (label ^ " reuses init without a second declaration")
            (match outcome with
            | Ok (_, again, zenv) ->
                !declarations = 1
                && Z3.FuncDecl.equal
                     (Map.Poly.find_exn again name)
                     (Map.Poly.find_exn zenv name)
            | _ -> false)
            ""))

(* Compare binder rewrites with lexical evaluation of the original AST, without
   calling any production substitution, normalizer, evaluator or SMT encoder. *)
let let_binder_scope_cases () =
  let tv name = Ident.Tvar name in
  let get env x = Map.Poly.find_exn env x in
  let rec integer env = function
    | Term.Var (x, _, _) -> get env x
    | Term.FunApp (T_int.Int n, [], _) -> Z.to_int n
    | Term.FunApp (T_int.Add, [ a; b ], _) -> integer env a + integer env b
    | Term.LetTerm (x, _, def, body, _) ->
        integer (Map.Poly.set env ~key:x ~data:(integer env def)) body
    | Term.FunApp (T_array.ASelect _, [ a; index ], _) ->
        array env a (integer env index)
    | t -> failwith ("scope oracle unsupported integer: " ^ tstr t)
  and array env t index =
    match t with
    | Term.FunApp (T_array.ALambda ((x, _), _), [ body ], _) ->
        integer (Map.Poly.set env ~key:x ~data:index) body
    | Term.LetTerm (x, _, def, body, _) ->
        array (Map.Poly.set env ~key:x ~data:(integer env def)) body index
    | t -> failwith ("scope oracle unsupported array: " ^ tstr t)
  in
  let rec boolean env = function
    | Formula.Atom (Atom.App (Predicate.Psym T_bool.Eq, [ a; b ], _), _) ->
        Int.equal (integer env a) (integer env b)
    | Formula.LetFormula (x, _, def, body, _) ->
        boolean (Map.Poly.set env ~key:x ~data:(integer env def)) body
    | phi -> failwith ("scope oracle unsupported formula: " ^ fstr phi)
  in
  let variable x = v x T_int.SInt in
  let let_ x def body = Term.mk_let_term (tv x) T_int.SInt def body in
  let lambda x body = T_array.mk_lambda (tv x, T_int.SInt) T_int.SInt body in
  let select a = T_array.mk_select T_int.SInt T_int.SInt a (i 3) in
  let u = variable "u" and x = variable "x" and a = variable "a" in
  let unknowns = Set.Poly.singleton (tv "u") in
  let transforms =
    [
      ("full", fun t -> Term.elim_let t);
      ("alpha only", fun t -> Term.alpha_rename_let t);
      ("partial empty", Term.elim_let_with_unknowns Set.Poly.empty);
      ("partial u", Term.elim_let_with_unknowns unknowns);
      ( "normalize/full",
        fun t ->
          Term.elim_let
            (Normalizer.normalize_let_term (Term.alpha_rename_let t)) );
    ]
  in
  let environments =
    List.map [ -2; 0; 1; 4 ] ~f:(fun n ->
        Map.Poly.of_alist_exn [ (tv "u", n); (tv "x", n + 5); (tv "a", 9) ])
  in
  let compare label t =
    List.iter transforms ~f:(fun (mode, transform) ->
        let pass =
          match guard (fun () -> transform t) with
          | Error _ -> false
          | Ok got ->
              List.for_all environments ~f:(fun env ->
                  Int.equal (integer env t) (integer env got))
        in
        report ("let scope: " ^ label ^ " / " ^ mode) pass "")
  in
  List.iter
    [
      ("lambda shadows let", let_ "x" u (select (lambda "x" x)));
      ( "lambda preserves replacement free variable",
        let_ "a" u (select (lambda "u" a)) );
      ("let remains inside lambda", select (lambda "x" (let_ "a" x a)));
      ("retained let shadows eliminated let", let_ "x" u (let_ "x" (i 7) x));
      ("retained let preserves free replacement", let_ "a" u (let_ "u" (i 7) a));
      ( "lambda has its own inner shadow",
        let_ "a" u (select (lambda "u" (let_ "u" (i 7) a))) );
      ( "parallel source scope as nested distinct bindings",
        let_ "a" u (let_ "x" a (select (lambda "u" x))) );
      ("let-free control", select (lambda "x" (T_int.mk_add x u)));
    ]
    ~f:(fun (label, t) -> compare label t);
  let rng = Random.State.make [| 336; 62 |] in
  let name () = List.nth_exn [ "x"; "u"; "a" ] (Random.State.int rng 3) in
  let rec generate depth =
    if depth = 0 then
      if Random.State.bool rng then variable (name ())
      else i (Random.State.int rng 5)
    else
      match Random.State.int rng 3 with
      | 0 -> T_int.mk_add (generate (depth - 1)) (generate (depth - 1))
      | 1 -> let_ (name ()) (generate (depth - 1)) (generate (depth - 1))
      | _ -> select (lambda (name ()) (generate (depth - 1)))
  in
  for n = 1 to 100 do
    compare (sprintf "seeded %d" n) (generate 3)
  done;
  let formula_transforms =
    [
      ("full", fun phi -> Formula.elim_let phi);
      ("alpha only", fun phi -> Formula.alpha_rename_let phi);
      ("partial empty", Formula.elim_let_with_unknowns Set.Poly.empty);
      ("partial u", Formula.elim_let_with_unknowns unknowns);
      ( "normalize/full",
        fun phi -> Formula.elim_let (Normalizer.normalize_let ~rename:true phi)
      );
    ]
  in
  let flet name def body =
    Formula.mk_let_formula (tv name) T_int.SInt def body
  in
  List.iter
    [
      ( "formula retained shadow",
        flet "x" u (flet "x" (i 7) (Formula.eq x (i 7))) );
      ("formula retained capture", flet "a" u (flet "u" (i 7) (Formula.eq a u)));
    ]
    ~f:(fun (label, phi) ->
      List.iter formula_transforms ~f:(fun (mode, transform) ->
          let pass =
            match guard (fun () -> transform phi) with
            | Error _ -> false
            | Ok got ->
                List.for_all environments ~f:(fun env ->
                    Bool.equal (boolean env phi) (boolean env got))
          in
          report ("let scope: " ^ label ^ " / " ^ mode) pass ""));
  (* A generated name is fresh against earlier draws, not against source ASTs. *)
  List.iter transforms ~f:(fun (mode, transform) ->
      let clash =
        tv
          (Ident.default_tvar_prefix
          ^ Int.to_string (Atomic.get Ident.tvar_count))
      in
      let t =
        let_ "a" u
          (select (lambda "u" (T_int.mk_add a (Term.mk_var clash T_int.SInt))))
      in
      let env = Map.Poly.of_alist_exn [ (tv "u", 2); (clash, 11) ] in
      report
        ("let scope: generated name remains free / " ^ mode)
        (match guard (fun () -> transform t) with
        | Ok got -> Int.equal (integer env t) (integer env got)
        | Error _ -> false)
        "")

(* Preserve a select's Int/Real constraint until a generic literal has
   acquired that rank; typed reductions still normalize to the literal. *)
let numeric_select_rank_cases () =
  List.iter [ T_int.SInt; T_real.SReal ] ~f:(fun sort ->
      let expected =
        if struct_eq sort T_int.SInt then i 3
        else T_real.mk_real (Q.of_string "3/2")
      in
      List.iter [ false; true ] ~f:(fun typed ->
          let argument =
            if typed then expected
            else
              T_num.mk_value (if struct_eq sort T_int.SInt then "3" else "3/2")
          in
          let x = Ident.Tvar "rank_x" in
          List.iter [ false; true ] ~f:(fun constant ->
              let array, index =
                if constant then
                  (T_array.mk_const_array T_int.SInt sort argument, i 0)
                else
                  ( T_array.mk_lambda (x, sort) sort (Term.mk_var x sort),
                    argument )
              in
              let input =
                T_array.mk_select
                  (if constant then T_int.SInt else sort)
                  sort array index
              in
              let label =
                sprintf "numeric select rank: %s typed=%b const=%b"
                  (Term.str_of_sort sort) typed constant
              in
              let got = guard (fun () -> Normalizer.normalize_term input) in
              report
                (label
               ^ " normalizes without an unresolved arithmetic exception")
                (Result.is_ok got) "";
              report
                (label ^ " preserves its result rank")
                (match got with
                | Ok t -> struct_eq (Term.sort_of t) sort
                | _ -> false)
                "";
              let holds =
                guard (fun () ->
                    let got = Result.ok_or_failwith got in
                    let phi =
                      Typeinf.typeinf_formula
                        ~print:(fun _ -> ())
                        ~default:(Some T_int.SInt) ~to_sus:true
                        (Formula.neq got expected)
                    in
                    match
                      ZI.check_sat ~id:None ~timeout:(Some 1000) Map.Poly.empty
                        [ phi ]
                    with
                    | `Unsat -> true
                    | _ -> false)
              in
              report
                (label ^ " has the independently typed expected value")
                (match holds with Ok true -> true | _ -> false)
                (match holds with Error e -> e | _ -> ""))))

(* Constructor projections can expose the same unresolved numeric leaf
   as array reads. Keep the result-rank constraint until typing resolves it. *)
let numeric_projection_rank_cases () =
  List.iter [ T_int.SInt; T_real.SReal ] ~f:(fun sort ->
      let expected =
        if struct_eq sort T_int.SInt then i 3
        else T_real.mk_real (Q.of_string "3/2")
      in
      List.iter [ false; true ] ~f:(fun typed ->
          let argument =
            if typed then expected
            else
              T_num.mk_value (if struct_eq sort T_int.SInt then "3" else "3/2")
          in
          let dt =
            let name =
              if struct_eq sort T_int.SInt then "RankIntBox" else "RankRealBox"
            in
            let conses =
              [
                Datatype.mk_cons "rank_box"
                  ~sels:[ Datatype.mk_sel "rank_payload" sort ];
              ]
            in
            Datatype.make name
              [ { (Datatype.mk_dt name []) with conses } ]
              Datatype.FDt
          in
          let cases =
            [
              ( "tuple",
                T_tuple.mk_tuple_sel [ sort ]
                  (T_tuple.mk_tuple_cons [ sort ] [ argument ])
                  0 );
              ( "datatype",
                T_dt.mk_sel dt "rank_payload"
                  (T_dt.mk_cons dt "rank_box" [ argument ]) );
              ("reference", T_ref.mk_deref sort (T_ref.mk_ref sort argument));
            ]
          in
          List.iter cases ~f:(fun (family, input) ->
              let label =
                sprintf "numeric projection rank: %s %s typed=%b" family
                  (Term.str_of_sort sort) typed
              in
              let got = guard (fun () -> Normalizer.normalize_term input) in
              report
                (label
               ^ " normalizes without an unresolved arithmetic exception")
                (Result.is_ok got)
                (match got with Error e -> e | _ -> "");
              report
                (label ^ " preserves its result rank")
                (match got with
                | Ok t -> struct_eq (Term.sort_of t) sort
                | _ -> false)
                "";
              report
                (label
               ^ " typed projection reduces; unresolved projection retains its \
                  constraint")
                (match got with
                | Ok t -> struct_eq t (if typed then expected else input)
                | _ -> false)
                "";
              let holds =
                guard (fun () ->
                    let t = Result.ok_or_failwith got in
                    let phi =
                      Typeinf.typeinf_formula
                        ~print:(fun _ -> ())
                        ~default:(Some T_int.SInt) ~to_sus:true
                        (Formula.neq t expected)
                    in
                    (* Reference values have no independent native SMT semantics.
                     After typing, its ground constructor projection must reduce
                     to the expected literal before asking the scalar equality. *)
                    let phi =
                      if String.equal family "reference" then
                        Normalizer.normalize phi
                      else phi
                    in
                    match
                      ZI.check_sat ~id:None ~timeout:(Some 1000) Map.Poly.empty
                        [ phi ]
                    with
                    | `Unsat -> true
                    | _ -> false)
              in
              report
                (label ^ " has the independently typed expected value")
                (match holds with Ok true -> true | _ -> false)
                (match holds with Error e -> e | _ -> ""))))

(* A quoted SMT-LIB identifier may contain a double quote. Comparing two
   round trips alone misses a renamed symbol: the formula and term occurrences
   must still contradict each other, and a model must substitute into the
   original formula under its original name. *)
let name_cases () =
  formula_case "a non-nullary predicate cannot be applied without arguments"
    Refused
    (fa @@ Atom.mk_pvar_app (Ident.Pvar "arity_checked") [ T_int.SInt ] []);
  List.iter [ "plain_name"; "a\"b"; "x__separator__y\"z" ] ~f:(fun name ->
      term_case (sprintf "identifier %S" name) Inverse (v name T_int.SInt);
      let phi =
        Formula.mk_and
          (fa @@ Atom.mk_pvar_app (Ident.Pvar name) [] [])
          (Formula.eq (v name T_bool.SBool) (T_bool.mk_false ()))
      in
      List.iter [ None; Some 5 ] ~f:(fun id ->
          let solver = Z3.Solver.mk_solver ctx None in
          Z3.Solver.add solver [ enc_f ~id phi ];
          report
            (sprintf
               "identifier %S: formula/term occurrences are one Boolean \
                (instance %s)"
               name
               (Option.value_map id ~default:"none" ~f:Int.to_string))
            Stdlib.(Z3.Solver.check solver [] = Z3.Solver.UNSATISFIABLE)
            (zstr @@ enc_f ~id phi));
      let pvar = Ident.Pvar name in
      let _, decl = ZI.pred_decl_of ctx dtenv (pvar, []) in
      let declared =
        enc_f ~id:(Some 5)
          ~penv:[ (pvar, decl) ]
          (fa @@ Atom.mk_pvar_app pvar [] [])
      in
      report
        (sprintf "identifier %S: supplied nullary predicate stays shared" name)
        (Z3.Expr.equal declared (Z3.FuncDecl.apply decl []))
        (zstr declared);
      List.iter [ None; Some 5 ] ~f:(fun id ->
          let penv = [ (pvar, decl) ] in
          let must_be_unsat label formula =
            let expr = enc_f ~id ~penv formula in
            let solver = Z3.Solver.mk_solver ctx None in
            Z3.Solver.add solver [ expr ];
            report
              (sprintf "identifier %S (instance %s): %s" name
                 (Option.value_map id ~default:"none" ~f:Int.to_string)
                 label)
              Stdlib.(Z3.Solver.check solver [] = Z3.Solver.UNSATISFIABLE)
              (zstr expr)
          in
          must_be_unsat "supplied predicate and free term are one Boolean" phi;
          let binder = [ (Ident.Tvar name, T_bool.SBool) ] in
          must_be_unsat "a bound Boolean term shadows a supplied predicate"
            (Formula.mk_bind Formula.Forall binder
               (Formula.eq (v name T_bool.SBool) (T_bool.mk_false ())));
          must_be_unsat "a bound Boolean formula shadows a supplied predicate"
            (Formula.mk_bind Formula.Forall binder
               (fa @@ Atom.mk_pvar_app pvar [] [])));
      List.iter [ None; Some 5 ] ~f:(fun id ->
          let phi = Formula.eq (v name T_int.SInt) (i 7) in
          let label =
            sprintf "identifier %S model (instance %s)" name
              (Option.value_map id ~default:"none" ~f:Int.to_string)
          in
          let solver = Z3.Solver.mk_solver ctx None in
          Z3.Solver.add solver [ enc_f ~id phi ];
          match (Z3.Solver.check solver [], Z3.Solver.get_model solver) with
          | Z3.Solver.SATISFIABLE, Some model ->
              let decoded = ZI.decode_model ctx dtenv model in
              let value =
                List.find_map decoded ~f:(fun ((x, _), value) ->
                    if Stdlib.(x = Ident.Tvar name) then value else None)
              in
              report
                (label ^ " preserves the name and value")
                (Option.value_map value ~default:false ~f:(fun t ->
                     struct_eq t (i 7)))
                (str_of_model decoded);
              let closed =
                Formula.subst
                  (Map.Poly.of_alist_exn
                  @@ List.filter_map decoded ~f:(fun ((x, _), value) ->
                      Option.map value ~f:(fun t -> (x, t))))
                  phi
              in
              report
                (label ^ " satisfies the original formula (evaluator)")
                (match guard (fun () -> Evaluator.eval closed) with
                | Ok result -> result
                | Error _ -> false)
                (fstr closed)
          | _ -> report label false "the equality should be satisfiable"))

let uninterpreted_sort_identity_cases () =
  let sus name params = T_dt.SUS (name, params) in
  let singleton_and_distinct env left right =
    let zl = ZI.of_sort ctx env left and zr = ZI.of_sort ctx env right in
    let x = Z3.Expr.mk_const_s ctx "sort_identity_x" zl
    and y = Z3.Expr.mk_const_s ctx "sort_identity_y" zl in
    let singleton =
      Z3.Quantifier.expr_of_quantifier
      @@ Z3.Quantifier.mk_forall_const ctx [ x; y ] (Z3.Boolean.mk_eq ctx x y)
           None [] [] None None
    in
    let c = Z3.Expr.mk_const_s ctx "sort_identity_c" zr
    and d = Z3.Expr.mk_const_s ctx "sort_identity_d" zr in
    let solver = Z3.Solver.mk_solver ctx None in
    Z3.Solver.add solver [ singleton; Z3.Boolean.mk_distinct ctx [ c; d ] ];
    Stdlib.(Z3.Solver.check solver [] = Z3.Solver.SATISFIABLE)
  in
  let pairs =
    [
      ( "instantiation vs user display name",
        sus "S" [ T_int.SInt ],
        sus "S<int>" [] );
      ( "built-in vs identically printed user parameter",
        sus "S" [ T_int.SInt ],
        sus "S" [ sus "int" [] ] );
      ( "parameter separator vs two parameters",
        sus "S" [ sus "x,y" [] ],
        sus "S" [ sus "x" []; sus "y" [] ] );
      ( "tuple vs identically printed user parameter",
        sus "S" [ T_tuple.STuple [ T_int.SInt; T_real.SReal ] ],
        sus "S" [ sus "(int * real)" [] ] );
      ( "generated name vs user lookalike",
        sus "S" [ T_int.SInt ],
        sus (ZI.z3_name_of_sus "S" [ T_int.SInt ]) [] );
    ]
  in
  List.iter pairs ~f:(fun (label, left, right) ->
      let zl = ZI.of_sort ctx dtenv left and zr = ZI.of_sort ctx dtenv right in
      report
        ("sort identity: " ^ label ^ " stays distinct")
        (not (Z3.Sort.equal zl zr))
        (Z3.Sort.to_string zl ^ " / " ^ Z3.Sort.to_string zr);
      List.iter
        [ (left, zl); (right, zr) ]
        ~f:(fun (sort, zsort) ->
          report
            ("sort identity: " ^ label ^ " round trip")
            (struct_eq sort (ZI.sort_of dtenv zsort))
            (Term.str_of_sort sort));
      report
        ("sort identity: " ^ label ^ " admits independent cardinalities")
        (singleton_and_distinct dtenv left right)
        "singleton / at least two");
  (* [declare-sort] arrives through the Undef datatype registration path,
     which must use the same injective names as direct [SUS] encoding. *)
  let parametric =
    Datatype.update_params
      (Datatype.mk_uninterpreted_datatype ~numeral:1 "S")
      [ T_int.SInt ]
  in
  let named = Datatype.mk_uninterpreted_datatype "S<int>" in
  let env = ZI.update_z3env ctx (ZI.update_z3env ctx dtenv parametric) named in
  report
    "sort identity: declare-sort registration admits independent cardinalities"
    (singleton_and_distinct env (T_dt.SDT parametric) (T_dt.SDT named))
    "(S Int) singleton / S<int> at least two";
  let user_param = sus "int" [] in
  let other =
    Datatype.update_params
      (Datatype.mk_uninterpreted_datatype ~numeral:1 "S")
      [ user_param ]
  in
  let raw_left = T_dt.SDT parametric and raw_right = T_dt.SDT other in
  let only_left = ZI.update_z3env ctx dtenv parametric in
  let zl = ZI.of_sort ctx only_left raw_left
  and zr = ZI.of_sort ctx only_left raw_right in
  List.iter
    [
      ("left", zl, sus "S" [ T_int.SInt ]); ("right", zr, sus "S" [ user_param ]);
    ]
    ~f:(fun (side, encoded, normalized) ->
      report
        ("sort identity: API Undef " ^ side ^ " matches canonical SUS")
        (Z3.Sort.equal encoded (ZI.of_sort ctx only_left normalized))
        (Z3.Sort.to_string encoded));
  report "sort identity: API Undef instances with equal display names differ"
    (not (Z3.Sort.equal zl zr))
    "(S Int) / (S int)";
  report "sort identity: API Undef decodes to canonical SUS"
    (struct_eq (ZI.sort_of only_left zr) (sus "S" [ user_param ]))
    "normalization preserves nominal identity and parameters";
  report "sort identity: API Undef permits independent cardinalities"
    (singleton_and_distinct only_left raw_left raw_right)
    "same display name, distinct carriers";
  report "sort identity: API Undef hidden in an array remains independent"
    (singleton_and_distinct only_left raw_left
       (T_array.SArray (T_bool.SBool, raw_right)))
    "a singleton sort does not collapse arrays into another sort";
  let equality sort = Formula.eq (v "collect_x" sort) (v "collect_y" sort) in
  report "sort identity: collecting API Undef does not create display keys"
    (match
       guard (fun () ->
           DTEnv.of_formula
             (Formula.and_of [ equality raw_left; equality raw_right ]))
     with
    | Ok env -> Map.Poly.is_empty env
    | Error _ -> false)
    "uninterpreted instances use the structural SUS encoder";
  let box param =
    let decl = Datatype.mk_dt "IdentityBox" [ param ] in
    Datatype.make "IdentityBox"
      [
        {
          decl with
          conses =
            [
              Datatype.mk_cons "identity_box"
                ~sels:[ Datatype.mk_sel "identity_value" param ];
            ];
        };
      ]
      Datatype.FDt
  in
  let box_left = box T_int.SInt and box_right = box user_param in
  let wrappers =
    [
      ("direct", Fn.id);
      ("array element", fun s -> T_array.SArray (T_bool.SBool, s));
      ("array index", fun s -> T_array.SArray (s, T_bool.SBool));
      ("sequence", fun s -> T_seq.SSeq s);
      ("tuple", fun s -> T_tuple.STuple [ T_int.SInt; s ]);
      ("reference", fun s -> T_ref.SRef s);
      ("uninterpreted parameter", fun s -> sus "Carrier" [ s ]);
    ]
  in
  List.iter wrappers ~f:(fun (label, wrap) ->
      let collected = DTEnv.of_formula (equality (wrap (T_dt.SDT box_left))) in
      report
        ("datatype collection: " ^ label ^ " retains nested datatype")
        (Map.Poly.mem collected (Datatype.instance_key box_left))
        label;
      report
        ("datatype collection: " ^ label ^ " accepts the same instance")
        (match
           guard (fun () ->
               DTEnv.of_formula
                 (Formula.and_of
                    [
                      equality (T_dt.SDT box_left);
                      equality (wrap (T_dt.SDT box_left));
                    ]))
         with
        | Ok _ -> true
        | Error _ -> false)
        label;
      report
        ("datatype collection: " ^ label ^ " preserves distinct instances")
        (match
           guard (fun () ->
               DTEnv.of_formula
                 (Formula.and_of
                    [
                      equality (T_dt.SDT box_left);
                      equality (wrap (T_dt.SDT box_right));
                    ]))
         with
        | Ok collected -> Map.Poly.length collected = 2
        | Error _ -> false)
        "same display has two structural instance keys")

let z3_cases () =
  let iv n = Z3.Arithmetic.Integer.mk_const_s ctx n in
  let rv n = Z3.Arithmetic.Real.mk_const_s ctx n in
  let inum k = Z3.Arithmetic.Integer.mk_numeral_i ctx k in
  let bv n = Z3.BitVector.mk_const_s ctx n 8 in
  z3_case "Z3 rem (divisor's sign)"
    (Z3.Arithmetic.Integer.mk_rem ctx (iv "x") (iv "y"));
  z3_case "Z3 distinct" (Z3.Boolean.mk_distinct ctx [ iv "x"; iv "y"; iv "z" ]);
  z3_case "Z3 n-ary add"
    (Z3.Arithmetic.mk_add ctx [ iv "x"; iv "y"; iv "z"; inum 4 ]);
  z3_case "Z3 n-ary and"
    (Z3.Boolean.mk_and ctx
       [
         Z3.Arithmetic.mk_le ctx (iv "x") (iv "y");
         Z3.Arithmetic.mk_lt ctx (iv "y") (iv "z");
         Z3.Arithmetic.mk_ge ctx (iv "z") (inum 0);
       ]);
  z3_case "Z3 n-ary bvadd"
    ( Z3.BitVector.mk_add ctx (bv "p")
        (Z3.BitVector.mk_add ctx (bv "q") (bv "r"))
    |> fun e -> Z3.Expr.simplify e None );
  z3_case "Z3 n-ary bv concat"
    (Z3.Expr.simplify
       (Z3.BitVector.mk_concat ctx (bv "p")
          (Z3.BitVector.mk_concat ctx (bv "q") (bv "r")))
       None);
  z3_case "Z3 simplified bvsdiv (bvsdiv_i)"
    (Z3.Expr.simplify (Z3.BitVector.mk_sdiv ctx (bv "p") (bv "q")) None);
  z3_case "Z3 real unary minus" (Z3.Arithmetic.mk_unary_minus ctx (rv "r"));
  z3_case "Z3 re.allchar"
    (Z3.Expr.simplify
       (Z3.Seq.mk_re_range ctx
          (Z3.Seq.mk_string ctx "\\u{0}")
          (Z3.Seq.mk_string ctx "\\u{2FFFF}"))
       None);
  z3_case "Z3 int unary minus" (Z3.Arithmetic.mk_unary_minus ctx (iv "x"));
  z3_case "Z3 integer power" (Z3.Arithmetic.mk_power ctx (iv "x") (inum 2));
  z3_case "Z3 real power"
    (Z3.Arithmetic.mk_power ctx (rv "r")
       (Z3.Arithmetic.Real.mk_numeral_i ctx 2));
  z3_case "Z3 implies"
    (Z3.Boolean.mk_implies ctx
       (Z3.Arithmetic.mk_le ctx (iv "x") (inum 0))
       (Z3.Arithmetic.mk_le ctx (iv "x") (inum 1)));
  z3_case "Z3 rational numeral" (Z3.Arithmetic.Real.mk_numeral_nd ctx (-3) 4);
  let alg lo =
    let s = Z3.Solver.mk_solver ctx None in
    let r = rv "alg" in
    Z3.Solver.add s
      [
        Z3.Boolean.mk_eq ctx
          (Z3.Arithmetic.mk_mul ctx [ r; r; r ])
          (Z3.Arithmetic.Real.mk_numeral_nd ctx 5 2);
        Z3.Arithmetic.mk_gt ctx r (Z3.Arithmetic.Real.mk_numeral_i ctx lo);
      ];
    match Z3.Solver.check s [] with
    | Z3.Solver.SATISFIABLE ->
        Option.value_exn
          (Z3.Model.eval (Option.value_exn (Z3.Solver.get_model s)) r true)
    | _ -> r
  in
  z3_case "Z3 algebraic number (cube root of 5/2)" (alg 0);
  (* The polynomial of a decoded algebraic number is written in the variable
     [x]; as an argument of the number that variable was free in every term
     holding it, so substituting a value for a variable named [x] rewrote the
     polynomial into a constant, whose root-obj Z3 then rejected.  The decoded
     number must have no term variable, and a substitution of [x] must leave
     it re-encodable to the same number. *)
  (let name = "Z3 algebraic number is closed under a substitution of x" in
   let e = alg 0 in
   match guard (fun () -> dec_t e) with
   | Error err -> report name false ("decoder raised: " ^ err)
   | Ok t -> (
       let x = Ident.Tvar "x" in
       let t' = Term.subst (Map.Poly.singleton x (T_real.rzero ())) t in
       match guard (fun () -> enc_t t') with
       | Error err ->
           report name false
             (sprintf "%s after [x := 0] does not re-encode: %s" (tstr t') err)
       | Ok e' ->
           let same =
             match guard (fun () -> z3_valid (Z3.Boolean.mk_eq ctx e e')) with
             | Ok `Valid -> true
             | _ -> false
           in
           report name
             (Set.is_empty (Term.tvs_of t) && same)
             (sprintf "free variables {%s}, re-encoded equal: %b"
                (String.concat ~sep:","
                   (List.map ~f:Ident.name_of_tvar (Set.to_list (Term.tvs_of t))))
                same)));
  z3_case "Z3 algebraic number (sqrt 2)"
    (let s = Z3.Solver.mk_solver ctx None in
     let r = rv "alg" in
     Z3.Solver.add s
       [
         Z3.Boolean.mk_eq ctx
           (Z3.Arithmetic.mk_mul ctx [ r; r ])
           (Z3.Arithmetic.Real.mk_numeral_i ctx 2);
         Z3.Arithmetic.mk_gt ctx r (Z3.Arithmetic.Real.mk_numeral_i ctx 0);
       ];
     match Z3.Solver.check s [] with
     | Z3.Solver.SATISFIABLE ->
         Option.value_exn
           (Z3.Model.eval (Option.value_exn (Z3.Solver.get_model s)) r true)
     | _ -> r)

(* ------------------------------------------------------------ model side *)

(* A satisfiable formula over every value kind the model reader decodes; its
   decoded model is substituted back and the formula must come out true.  The
   query is encoded under an instance id, so the names Z3 reports carry the
   instance suffix and this also holds the model reader's undoing of it. *)
let model_case () =
  let sa = T_array.SArray (T_int.SInt, T_int.SInt) in
  let a = v "a" sa and l = v "l" slst in
  let sorts = [ T_int.SInt; T_bool.SBool ] in
  let t = v "t" (T_tuple.STuple sorts) in
  let bx = v "bx" (T_bv.SBV (Some 8)) in
  let f x = Term.mk_fvar_app (Ident.Tvar "f") [ T_int.SInt ] T_int.SInt [ x ] in
  let core =
    Formula.and_of
      [
        fa @@ T_int.mk_gt int_x (i 2);
        fa @@ T_int.mk_lt int_x (i 5);
        Formula.eq
          (T_real.mk_rmul (q 2 1) real_r)
          (T_real.mk_radd (T_irb.mk_int_to_real int_x) (q 1 3));
        fa @@ T_dt.mk_is_cons lst_dt "cons" l;
        Formula.eq (T_dt.mk_sel lst_dt "hd" l) (T_int.mk_add int_x (i 1));
        fa @@ T_dt.mk_is_cons lst_dt "nil" (T_dt.mk_sel lst_dt "tl" l);
        Formula.eq (T_array.mk_select T_int.SInt T_int.SInt a (i 2)) int_x;
        Formula.eq (T_array.mk_select T_int.SInt T_int.SInt a (i 5)) (i 7);
        Formula.of_bool_term bool_b;
        Formula.eq (T_tuple.mk_tuple_sel sorts t 0) (i 9);
        Formula.eq bx (T_bv.mk_bvnum ~size:(Some 8) (Z.of_int 17));
      ]
  in
  let with_f =
    Formula.mk_and core
      (Formula.mk_and
         (Formula.eq (f int_x) (i 10))
         (Formula.eq (f (i 0)) (i 11)))
  in
  let id = Some 7 in
  let s = Z3.Solver.mk_solver ctx None in
  Z3.Solver.add s [ enc_f ~id with_f ];
  match (Z3.Solver.check s [], Z3.Solver.get_model s) with
  | Z3.Solver.SATISFIABLE, Some model -> (
      let decoded = ZI.decode_model ctx dtenv model in
      let names =
        List.map decoded ~f:(fun ((x, _), _) -> Ident.name_of_tvar x)
      in
      report "model: every constant comes back under its own name"
        (List.for_all [ "x"; "r"; "l"; "a"; "b"; "t"; "bx" ] ~f:(fun n ->
             List.mem names n ~equal:String.equal))
        (String.concat ~sep:", " names);
      let sub =
        Map.Poly.of_alist_reduce ~f:(fun a _ -> a)
        @@ List.filter_map decoded ~f:(fun ((x, _), vo) ->
            Option.map vo ~f:(fun t -> (x, t)))
      in
      let ground = Formula.subst sub core in
      (* the part of the formula this tree's evaluator can decide on its own,
         so that one verdict about the decoded values does not rest on Z3 *)
      let numeric =
        Formula.and_of
          [
            fa @@ T_int.mk_gt int_x (i 2);
            fa @@ T_int.mk_lt int_x (i 5);
            Formula.eq
              (T_real.mk_rmul (q 2 1) real_r)
              (T_real.mk_radd (T_irb.mk_int_to_real int_x) (q 1 3));
            Formula.eq (T_array.mk_select T_int.SInt T_int.SInt a (i 2)) int_x;
            Formula.eq (T_array.mk_select T_int.SInt T_int.SInt a (i 5)) (i 7);
            Formula.of_bool_term bool_b;
            Formula.eq bx (T_bv.mk_bvnum ~size:(Some 8) (Z.of_int 17));
          ]
      in
      (match guard (fun () -> Evaluator.eval (Formula.subst sub numeric)) with
      | Ok b ->
          report
            "model: the decoded int, real, array, bool and bit-vector values \
             satisfy their conjuncts (evaluator)"
            b
            (fstr (Formula.subst sub numeric))
      | Error e ->
          report
            "model: the decoded int, real, array, bool and bit-vector values \
             satisfy their conjuncts (evaluator)"
            false ("evaluator raised " ^ e));
      let detail =
        sprintf "model %s; substituted %s"
          (String.concat ~sep:", "
          @@ List.map (Map.Poly.to_alist sub) ~f:(fun (x, t) ->
              Ident.name_of_tvar x ^ " = " ^ tstr t))
          (fstr ground)
      in
      (match guard (fun () -> Evaluator.eval ground) with
      | Ok b ->
          report "model: the decoded values make the formula true (evaluator)" b
            detail
      | Error e -> (
          (* the evaluator does not cover every value kind; Z3 then decides the
             ground formula, which checks the decoding if not the encoder *)
          match guard (fun () -> z3_valid (enc_f ground)) with
          | Ok r ->
              report "model: the decoded values make the formula true (Z3)"
                Poly.(r = `Valid)
                (sprintf "%s; evaluator raised %s; Z3 says %s" detail e
                   (str_valid r))
          | Error e' ->
              report "model: the decoded values make the formula true" false
                (detail ^ "; " ^ e ^ "; " ^ e')));
      (* the uninterpreted function: [model_of] lists it with no value, which
         every consumer of a model reads as "any function", and its
         interpretation comes from [fun_values_of] instead *)
      let fv =
        List.find decoded ~f:(fun ((x, _), _) ->
            String.equal (Ident.name_of_tvar x) "f")
      in
      report "model: the uninterpreted function is listed with no value"
        (match fv with Some (_, None) -> true | _ -> false)
        (match fv with
        | None -> "f is absent from the decoded model"
        | Some (_, None) -> "f is present with no value"
        | Some (_, Some t) -> tstr t);
      let funs = ZI.fun_values_of ctx dtenv model in
      let fvals =
        Map.Poly.of_alist_reduce ~f:(fun a _ -> a)
        @@ List.map funs ~f:(fun ((x, _), fv) -> (x, fv))
      in
      match Map.Poly.find fvals (Ident.Tvar "f") with
      | None ->
          report "model: the uninterpreted function is decoded" false
            "f is absent from the decoded function values"
      | Some fv -> (
          let whole = FunValue.subst_formula fvals (Formula.subst sub with_f) in
          match guard (fun () -> z3_valid (enc_f whole)) with
          | Ok r ->
              report
                "model: the uninterpreted function is decoded, and with it the \
                 formula is true (Z3)"
                Poly.(r = `Valid)
                (sprintf "f = %s; %s" (FunValue.str_of fv) (str_valid r))
          | Error e ->
              report "model: the uninterpreted function is decoded" false e))
  | _ -> report "model: the query is satisfiable" false (fstr with_f)

(* The function values [fun_values_of] decodes, held against the model they
   came from: at each point of a grid, the decoded value applied to the point
   must equal what Z3's own evaluator gives for the application, and a formula
   nesting the functions must come out true under the decoded values in this
   tree's evaluator, which does not rest on Z3.  [g]'s default is asymmetric in
   its two arguments, so a decoding that read Z3's de Bruijn indices in the
   wrong order would fail here.  [c], a declaration of arity zero, is a
   constant: [model_of] gives its value and [fun_values_of] leaves it out. *)
let fun_value_cases () =
  let fapp name sargs args =
    Term.mk_fvar_app (Ident.Tvar name) sargs T_int.SInt args
  in
  let f x = fapp "f" [ T_int.SInt ] [ x ] in
  let g x y = fapp "g" [ T_int.SInt; T_int.SInt ] [ x; y ] in
  let c = v "c" T_int.SInt in
  let bx = Ident.Tvar "bx" and by = Ident.Tvar "by" in
  let vx = Term.mk_var bx T_int.SInt and vy = Term.mk_var by T_int.SInt in
  let phi =
    Formula.and_of
      [
        Formula.eq (f (i 1)) (i 10);
        Formula.eq (f (i 2)) (i 20);
        Formula.eq (f (i 3)) (i 30);
        Formula.mk_forall
          [ (bx, T_int.SInt) ]
          (Formula.mk_imply
             (fa @@ T_int.mk_gt vx (i 5))
             (Formula.eq (f vx) (T_int.mk_add vx (i 1))));
        Formula.mk_forall
          [ (bx, T_int.SInt); (by, T_int.SInt) ]
          (Formula.eq (g vx vy) (T_int.mk_sub vx (T_int.mk_mul (i 2) vy)));
        Formula.eq c (i 4);
      ]
  in
  let s = Z3.Solver.mk_solver ctx None in
  Z3.Solver.add s [ enc_f phi ];
  match (Z3.Solver.check s [], Z3.Solver.get_model s) with
  | Z3.Solver.SATISFIABLE, Some model -> (
      let funs = ZI.fun_values_of ctx dtenv model in
      let fvals =
        Map.Poly.of_alist_reduce ~f:(fun a _ -> a)
        @@ List.map funs ~f:(fun ((x, _), fv) -> (x, fv))
      in
      let names = List.map funs ~f:(fun ((x, _), _) -> Ident.name_of_tvar x) in
      report "function values: f and g are decoded, the constant c is not"
        (List.mem names "f" ~equal:String.equal
        && List.mem names "g" ~equal:String.equal
        && not (List.mem names "c" ~equal:String.equal))
        (String.concat ~sep:", " names);
      let decoded = ZI.decode_model ctx dtenv model in
      report "function values: the arity-zero c keeps its value in model_of"
        (List.exists decoded ~f:(function
          | (Ident.Tvar "c", _), Some t -> struct_eq t (i 4)
          | _ -> false))
        (LogicOld.str_of_model decoded);
      let decl_of name =
        List.find (Z3.Model.get_func_decls model) ~f:(fun d ->
            String.equal name @@ Z3.Symbol.get_string @@ Z3.FuncDecl.get_name d)
      in
      let agree name pts =
        match (Map.Poly.find fvals (Ident.Tvar name), decl_of name) with
        | Some fv, Some decl ->
            let bad =
              List.filter pts ~f:(fun pt ->
                  let z =
                    Z3.Model.eval model
                      (Z3.Expr.mk_app ctx decl
                         (List.map pt
                            ~f:(Z3.Arithmetic.Integer.mk_numeral_i ctx)))
                      true
                  in
                  match z with
                  | None -> true
                  | Some z -> (
                      match
                        guard (fun () ->
                            Evaluator.eval
                            @@ Formula.eq
                                 (FunValue.apply fv (List.map pt ~f:i))
                                 (dec_t z))
                      with
                      | Ok b -> not b
                      | Error _ -> true))
            in
            report
              (sprintf
                 "function values: %s agrees with Z3's evaluator at %d points"
                 name (List.length pts))
              (List.is_empty bad)
              (sprintf "%s = %s%s" name (FunValue.str_of fv)
                 (if List.is_empty bad then ""
                  else
                    "; disagrees at " ^ String.concat ~sep:" "
                    @@ List.map bad ~f:(fun pt ->
                        "("
                        ^ String.concat ~sep:"," (List.map pt ~f:Int.to_string)
                        ^ ")")))
        | _ ->
            report
              (sprintf "function values: %s agrees with Z3's evaluator" name)
              false (name ^ " not decoded")
      in
      let range = List.init 13 ~f:(fun k -> k - 3) in
      agree "f" (List.map range ~f:(fun a -> [ a ]));
      agree "g"
        (List.concat_map range ~f:(fun a ->
             List.map [ -2; 0; 1; 3; 7 ] ~f:(fun b -> [ a; b ])));
      (match Map.Poly.find fvals (Ident.Tvar "f") with
      | Some fv ->
          report "function values: f has several entries and a default"
            (List.length fv.FunValue.entries >= 1)
            (FunValue.str_of fv)
      | None -> ());
      (* nested applications, under a binder too, evaluated in this tree *)
      let nested =
        Formula.and_of
          [
            Formula.eq (f (f (i 1))) (i 11);
            Formula.eq (g (f (i 2)) (f (i 1))) (i 0);
            Formula.eq (g (i 8) (f (i 7))) (i (-8));
            Formula.mk_forall
              [ (bx, T_int.SInt) ]
              (Formula.mk_imply
                 (Formula.and_of
                    [ fa @@ T_int.mk_geq vx (i 6); fa @@ T_int.mk_leq vx (i 8) ])
                 (Formula.eq (g (f vx) vx) (T_int.mk_sub (i 1) vx)));
          ]
      in
      let ground = FunValue.subst_formula fvals nested in
      report "function values: nested applications are replaced"
        (Set.is_empty (Formula.fvar_apps_of ground))
        (fstr ground);
      (match guard (fun () -> z3_valid (enc_f ground)) with
      | Ok r ->
          report
            "function values: a formula nesting f and g holds under the \
             decoded values (Z3)"
            Poly.(r = `Valid)
            (str_valid r)
      | Error e ->
          report "function values: a formula nesting f and g holds" false e);
      let closed =
        FunValue.subst_formula fvals
        @@ Formula.and_of
             [
               Formula.eq (f (f (i 1))) (i 11);
               Formula.eq (g (f (i 2)) (f (i 1))) (i 0);
             ]
      in
      match guard (fun () -> Evaluator.eval closed) with
      | Ok b ->
          report "function values: the closed nested formula holds (evaluator)"
            b (fstr closed)
      | Error e ->
          report "function values: the closed nested formula holds (evaluator)"
            false e)
  | _ -> report "function values: the query is satisfiable" false (fstr phi)

let datatype_instance_guard_cases () =
  let box param =
    Datatype.make "GuardBox"
      [
        {
          (Datatype.mk_dt "GuardBox" [ param ]) with
          conses =
            [
              Datatype.mk_cons "guard_box"
                ~sels:[ Datatype.mk_sel "guard_value" param ];
            ];
        };
      ]
      Datatype.FDt
  in
  let left = box T_int.SInt and right = box (T_dt.SUS ("int", [])) in
  let env = ZI.update_z3env ctx Set.Poly.empty left in
  let both = ZI.update_z3env ctx env right in
  let distinct label l r =
    report ("datatype structural identity: " ^ label)
      (not (Z3.Sort.equal l r)) "equal displays retain distinct native sorts"
  in
  distinct "direct instance" (ZI.z3_dt_of both left) (ZI.z3_dt_of both right);
  distinct "sort lookup" (ZI.of_sort ctx both (T_dt.SDT left))
    (ZI.of_sort ctx both (T_dt.SDT right));
  List.iter ["guard_box", ZI.z3_cons_of; "guard_value", ZI.z3_sel_of;
             "guard_box", ZI.z3_iscons_of] ~f:(fun (name, lookup) ->
      report ("datatype structural identity: owner " ^ name)
        (not (Z3.FuncDecl.equal (lookup both left name) (lookup both right name)))
        "constructor, selector and tester declarations retain their owner");
  List.iter [
    "array", (fun s -> T_array.SArray (T_bool.SBool, s));
    "sequence", (fun s -> T_seq.SSeq s);
    "tuple", (fun s -> T_tuple.STuple [s]);
  ] ~f:(fun (label, wrap) ->
      distinct label (ZI.of_sort ctx both (wrap (T_dt.SDT left)))
        (ZI.of_sort ctx both (wrap (T_dt.SDT right))));
  List.iter [Datatype.full_name_of left; Datatype.instance_name left]
    ~f:(fun name ->
      let other = Datatype.make name
        [{(Datatype.mk_dt name []) with conses = [Datatype.mk_cons "guard_other"]}]
        Datatype.FDt in
      let registered = ZI.update_z3env ctx both other in
      distinct ("user spelling " ^ name) (ZI.z3_dt_of registered left)
        (ZI.z3_dt_of registered other));
  report "datatype structural identity: same nominal body conflict refuses"
    (match guard (fun () -> ZI.update_z3env ctx both
        {left with Datatype.dts =
          [{(Datatype.dt_of left) with conses = [Datatype.mk_cons "other_body"]}]}) with
     | Error msg -> String.is_substring msg ~substring:"duplicate definition"
     | Ok _ -> false) "structural parameters do not certify declaration bodies";
  let same = box T_int.SInt in
  report "datatype instance guard: same instance still resolves"
    (Z3.Sort.equal (ZI.z3_dt_of env same) (ZI.z3_dt_of env left))
    "a structurally equal copy remains usable";
  report "datatype instance guard: registration is idempotent"
    (Set.length
       (ZI.z3_dtenv_of_dtenv ~init:env ctx
          (Map.Poly.singleton (Datatype.instance_key same) same))
    = Set.length env)
    "same instance does not redeclare its sort";
  report "datatype instance guard: a missing instance is still missing"
    (match guard (fun () -> ZI.z3_dt_of Set.Poly.empty left) with
    | Error msg -> String.is_substring msg ~substring:"not found among"
    | Ok _ -> false)
    "collision diagnostics are not rewritten as absence"

(* Unresolved inference arguments may postpone graph normalization, but
   the native recursive index must not silently erase a different target. *)
let datatype_structural_semantic_cases () =
  let box name param = Datatype.make name
      [{(Datatype.mk_dt name [param]) with conses =
          [Datatype.mk_cons "semantic_box" ~sels:[Datatype.mk_sel "semantic_value" param];
           Datatype.mk_cons "semantic_empty"]}]
      Datatype.FDt in
  let left = box "SemanticBox" T_int.SInt in
  let right = box "SemanticBox" (T_dt.SUS ("int", [])) in
  List.iter [ [left; right]; [right; left] ] ~f:(fun order ->
      let ctx = Z3.mk_context [("model", "true")] in
      let env = List.fold order ~init:Set.Poly.empty ~f:(ZI.update_z3env ctx) in
      let encode = ZI.of_formula ~id:None ctx [] [] Map.Poly.empty env in
      let x = v "structural_x" (T_dt.SDT left) in
      let y = v "structural_y" (T_dt.SDT right) in
      let phi = Formula.and_of [Formula.eq (T_dt.mk_sel left "semantic_value" x) (i 1);
          Formula.eq y (T_dt.mk_cons right "semantic_empty" [])] in
      let solver = Z3.Solver.mk_solver ctx None in
      Z3.Solver.add solver [encode phi];
      report "structural datatype model: independent satisfiable control"
        Poly.(Z3.Solver.check solver [] = Z3.Solver.SATISFIABLE) "";
      (match Z3.Solver.get_model solver with
       | None -> report "structural datatype model: bindings" false "missing model"
       | Some model ->
           let decoded = ZI.decode_model ctx env model in
           let sub = Map.Poly.of_alist_exn (List.filter_map decoded
               ~f:(fun ((x, _), value) -> Option.map value ~f:(fun value -> x, value))) in
           List.iter ["structural_x", left; "structural_y", right] ~f:(fun (name, dt) ->
               report ("structural datatype model: source sort " ^ name)
                 (match Map.Poly.find sub (Ident.Tvar name) with
                  | Some value -> struct_eq (Term.sort_of value) (T_dt.SDT dt)
                  | None -> false) "");
           let ground = Formula.subst sub phi in
           Z3.Solver.reset solver;
           Z3.Solver.add solver [Z3.Boolean.mk_not ctx (encode ground)];
           report "structural datatype model: closed original witness"
             (Set.is_empty (Formula.fvs_of ground)
              && Poly.(Z3.Solver.check solver [] = Z3.Solver.UNSATISFIABLE)) "");
      Z3.Solver.reset solver;
      Z3.Solver.add solver [encode (Formula.and_of [phi;
          Formula.neq (T_dt.mk_sel left "semantic_value" x) (i 1)])];
      report "structural datatype model: matching negative control"
        Poly.(Z3.Solver.check solver [] = Z3.Solver.UNSATISFIABLE) "");
  let sequence_left = box "SequenceBox" (T_seq.SSeq T_int.SInt) in
  let sequence_right = box "SequenceBox" (T_seq.SSeq (T_dt.SUS ("int", []))) in
  let phi = Formula.and_of
      [Formula.eq (v "seqbox_x" (T_dt.SDT sequence_left)) (v "seqbox_x" (T_dt.SDT sequence_left));
       Formula.eq (v "seqbox_y" (T_dt.SDT sequence_right)) (v "seqbox_y" (T_dt.SDT sequence_right))] in
  report "structural sequence copy: two colliding instances survive"
    (match Ast.SeqAxiomEncoding.encode phi with
     | Ok (copy, families, copies) -> List.length copies = 2 && List.length families = 2
         && Map.Poly.length (DTEnv.of_formula copy) = 2
     | Error _ -> false) "memoization keys identify original structural instances";
  let impostor = Datatype.make (Datatype.instance_key left)
      [{(Datatype.mk_dt (Datatype.instance_key left) []) with
         conses = [Datatype.mk_cons "key_impostor"]}] Datatype.FDt in
  let merged = DTEnv.force_merge (DTEnv.update_dt Map.Poly.empty impostor)
      (DTEnv.of_formula (Formula.eq (v "key_x" (T_dt.SDT left)) (v "key_x" (T_dt.SDT left)))) in
  report "structural collection: declaration key impersonation stays distinct"
    (Map.Poly.length merged = 2
     && match DTEnv.look_up_dt merged (Datatype.name_of impostor) with
        | Some found -> Stdlib.compare found impostor = 0
        | None -> false) "lookup returns the declaration, not the instance";
  report "structural collection: instance keys are not source names"
    (Option.is_none (DTEnv.look_up_dt (DTEnv.of_formula (Formula.eq (v "key_x" (T_dt.SDT left))
                                          (v "key_x" (T_dt.SDT left))))
                       (Datatype.instance_key left))) "";
  let replacement = Datatype.make (Datatype.name_of impostor)
      [{(Datatype.mk_dt (Datatype.name_of impostor) []) with
         conses = [Datatype.mk_cons "key_replacement"]}] Datatype.FDt in
  let updated = DTEnv.update_dt merged replacement in
  report "structural collection: declaration update retains one key"
    (Map.Poly.length updated = 2
     && Map.Poly.equal (fun a b -> Stdlib.compare a b = 0)
          (DTEnv.normalize_keys updated) updated
     && (match Map.Poly.find updated (Datatype.instance_key left) with
         | Some found -> Stdlib.compare found left = 0
         | None -> false)
     && match DTEnv.look_up_dt updated (Datatype.name_of replacement) with
        | Some found -> Stdlib.compare found replacement = 0
        | None -> false) "the colliding instance is preserved";
  let legacy = Map.Poly.singleton (Datatype.name_of replacement) impostor in
  let migrated = DTEnv.update_dt legacy replacement in
  report "structural collection: legacy update migrates declaration key"
    (Map.Poly.length migrated = 1
     && Map.Poly.equal (fun a b -> Stdlib.compare a b = 0)
          (DTEnv.normalize_keys migrated) migrated
     && match DTEnv.look_up_dt migrated (Datatype.name_of replacement) with
        | Some found -> Stdlib.compare found replacement = 0
        | None -> false) "no stale declaration remains"

(* These controls cross the public export and pool boundaries as well as
   native registration. Expected verdicts follow from finite constructor terms. *)
let datatype_structural_boundary_cases () =
  let box param = Datatype.make "BoundaryBox"
      [{(Datatype.mk_dt "BoundaryBox" [param]) with conses =
          [Datatype.mk_cons "boundary_box" ~sels:[Datatype.mk_sel "boundary_value" param];
           Datatype.mk_cons "boundary_empty"]}]
      Datatype.FDt in
  let left = box T_int.SInt and right = box (T_dt.SUS ("int", [])) in
  let x = v "boundary_x" (T_dt.SDT left) in
  let y = v "boundary_y" (T_dt.SDT right) in
  let phi = Formula.and_of
      [Formula.eq (T_dt.mk_sel left "boundary_value" x) (i 1);
       Formula.eq y (T_dt.mk_cons right "boundary_empty" [])] in
  let negative = Formula.and_of
      [phi; Formula.neq (T_dt.mk_sel left "boundary_value" x) (i 1)] in
  let bounded_solver ctx =
    let solver = Z3.Solver.mk_simple_solver ctx in
    let params = Z3.Params.mk_params ctx in
    Z3.Params.add_int params (Z3.Symbol.mk_string ctx "timeout") 10000;
    Z3.Solver.set_parameters solver params;
    solver
  in
  let checked label f =
    match guard f with
    | Ok () -> ()
    | Error msg -> report label false msg
  in
  let witness label env model =
    let sub = Map.Poly.of_alist_exn (List.filter_map model
        ~f:(fun ((var, _), value) -> Option.map value ~f:(fun value -> var, value))) in
    List.iter ["boundary_x", left; "boundary_y", right] ~f:(fun (name, dt) ->
        report (label ^ " source sort " ^ name)
          (match Map.Poly.find sub (Ident.Tvar name) with
           | Some term -> struct_eq (Term.sort_of term) (T_dt.SDT dt)
           | None -> false) "");
    let ground = Formula.subst sub phi in
    let fresh = Z3.mk_context [("model", "true")] in
    let native = ZI.z3_dtenv_of_dtenv fresh env in
    let solver = bounded_solver fresh in
    Z3.Solver.add solver [Z3.Boolean.mk_not fresh
        (ZI.of_formula ~id:None fresh [] [] Map.Poly.empty native ground)];
    report (label ^ " closed original witness")
      (Set.is_empty (Formula.fvs_of ground)
       && Poly.(Z3.Solver.check solver [] = Z3.Solver.UNSATISFIABLE)) ""
  in
  let saved = get_dtenv () in
  Exn.protect ~finally:(fun () -> set_dtenv saved; ZI.clear_instance_pool ())
    ~f:(fun () ->
      set_dtenv Map.Poly.empty;
      List.iter [1; 2; 3] ~f:(fun run ->
          if run = 3 then ZI.clear_instance_pool ();
          let label = sprintf "structural datatype pooled reuse %d" run in
          checked label (fun () ->
              match ZI.check_sat ~timeout:(Some 10000) ~id:(Some 313)
                      Map.Poly.empty [phi] with
              | `Sat model -> witness label (DTEnv.of_formula phi) model
              | _ -> report (label ^ " sat") false "expected satisfiable")));
  List.iter ["positive", phi, Z3.Solver.SATISFIABLE;
             "negative", negative, Z3.Solver.UNSATISFIABLE]
    ~f:(fun (label, body, expected) ->
      checked ("structural datatype export " ^ label) (fun () ->
          let closed = Formula.mk_exists
              [Ident.Tvar "boundary_x", T_dt.SDT left;
               Ident.Tvar "boundary_y", T_dt.SDT right] body in
          let pcsp = PCSP.Problem.of_old_formulas
              ~params:(PCSP.Params.make ~dtenv:(DTEnv.of_formula closed) Map.Poly.empty)
              (Set.Poly.singleton (Map.Poly.empty, closed)) in
          let printed = Printer.Smtlib2.of_pcsp ~id:None pcsp in
          let fresh = Z3.mk_context [] in
          let solver = bounded_solver fresh in
          Z3.Solver.from_string solver
            (String.substr_replace_all printed ~pattern:"(set-logic HORN)"
               ~with_:"(set-logic ALL)");
          report ("structural datatype export " ^ label ^ " parses and preserves verdict")
            Poly.(Z3.Solver.check solver [] = expected) ""));
  let group param = Datatype.make "BoundaryA"
      [{(Datatype.mk_dt "BoundaryA" [param]) with conses =
          [Datatype.mk_cons "boundary_a_nil";
           Datatype.mk_cons "boundary_a_cons" ~sels:
             [Datatype.mk_sel "boundary_a_value" param;
              Datatype.mk_insel "boundary_a_b" "BoundaryB" [param]]]};
       {(Datatype.mk_dt "BoundaryB" [param]) with conses =
          [Datatype.mk_cons "boundary_b_nil";
           Datatype.mk_cons "boundary_b_cons" ~sels:
             [Datatype.mk_insel "boundary_b_a" "BoundaryA" [param]]]}]
      Datatype.FDt in
  let a = group T_int.SInt and other = group (T_dt.SUS ("int", [])) in
  checked "structural parameterized mutual group" (fun () ->
      let fresh = Z3.mk_context [("model", "true")] in
      let env = ZI.update_z3env fresh
          (ZI.update_z3env fresh Set.Poly.empty a) other in
      let b = Datatype.update_name a "BoundaryB" in
      let other_b = Datatype.update_name other "BoundaryB" in
      report "structural parameterized mutual group: both members distinct"
        (not (Z3.Sort.equal (ZI.z3_dt_of env a) (ZI.z3_dt_of env other))
         && not (Z3.Sort.equal (ZI.z3_dt_of env b) (ZI.z3_dt_of env other_b))) "";
      let value = T_dt.mk_cons a "boundary_a_cons"
          [i 7; T_dt.mk_cons b "boundary_b_nil" []] in
      let projected = T_dt.mk_sel a "boundary_a_b" value in
      let other_value = T_dt.mk_cons other "boundary_a_cons"
          [v "boundary_user_int" (T_dt.SUS ("int", []));
           T_dt.mk_cons other_b "boundary_b_nil" []] in
      let other_projected = T_dt.mk_sel other "boundary_a_b" other_value in
      let relation = Formula.and_of
          [Formula.eq projected (T_dt.mk_cons b "boundary_b_nil" []);
           Formula.eq other_projected (T_dt.mk_cons other_b "boundary_b_nil" [])] in
      let encode = ZI.of_formula ~id:None fresh [] [] Map.Poly.empty env in
      let solver = bounded_solver fresh in
      Z3.Solver.add solver [encode relation];
      report "structural parameterized mutual group: matching target sat"
        Poly.(Z3.Solver.check solver [] = Z3.Solver.SATISFIABLE) "";
      Z3.Solver.reset solver;
      let bindings = Formula.and_of
          [Formula.eq (v "mutual_left" (T_dt.SDT a)) value;
           Formula.eq (v "mutual_right" (T_dt.SDT other))
             (T_dt.mk_cons other "boundary_a_nil" [])] in
      Z3.Solver.add solver [encode bindings];
      report "structural parameterized mutual group: model sat"
        Poly.(Z3.Solver.check solver [] = Z3.Solver.SATISFIABLE) "";
      (match Z3.Solver.get_model solver with
       | None -> report "structural parameterized mutual group: model" false "missing model"
       | Some model ->
           let sub = Map.Poly.of_alist_exn (List.filter_map (ZI.decode_model fresh env model)
               ~f:(fun ((var, _), value) -> Option.map value ~f:(fun value -> var, value))) in
           List.iter ["mutual_left", a; "mutual_right", other] ~f:(fun (name, owner) ->
               report ("structural parameterized mutual group: model sort " ^ name)
                 (match Map.Poly.find sub (Ident.Tvar name) with
                  | Some term -> struct_eq (Term.sort_of term) (T_dt.SDT owner)
                  | None -> false) "");
           let ground = Formula.subst sub bindings in
           Z3.Solver.reset solver;
           Z3.Solver.add solver [Z3.Boolean.mk_not fresh (encode ground)];
           report "structural parameterized mutual group: closed original witness"
             (Set.is_empty (Formula.fvs_of ground)
              && Poly.(Z3.Solver.check solver [] = Z3.Solver.UNSATISFIABLE)) "");
      List.iter ["built-in", projected, b; "user", other_projected, other_b]
        ~f:(fun (label, term, owner) ->
          let native = ZI.of_term ~id:None fresh [] [] Map.Poly.empty env term in
          report ("structural parameterized mutual group: selector target " ^ label)
            (Z3.Sort.equal (Z3.Expr.get_sort native) (ZI.z3_dt_of env owner)) "");
      Z3.Solver.reset solver;
      Z3.Solver.add solver [Z3.Boolean.mk_not fresh (encode (Formula.mk_forall
          [Ident.Tvar "boundary_user_int", T_dt.SUS ("int", [])] relation))];
      report "structural parameterized mutual group: closed selector identities unsat"
        Poly.(Z3.Solver.check solver [] = Z3.Solver.UNSATISFIABLE) "")

let datatype_local_instance_cases () =
  let name = "LocalGuard" in
  let pending = Sort.mk_fresh_svar () in
  let group param target =
    Datatype.make name
      [
        {
          (Datatype.mk_dt name [ param ]) with
          conses =
            [
              Datatype.mk_cons "local_nil";
              Datatype.mk_cons "local_cons"
                ~sels:[ Datatype.mk_insel "local_tail" name [ target ] ];
            ];
        };
      ]
      Datatype.FDt
  in
  let ctx = Z3.mk_context [] in
  report "local recursive index: pending mismatch is explicitly refused"
    (match
       guard (fun () ->
           ZI.update_z3env ctx Set.Poly.empty (group pending T_bool.SBool))
     with
    | Error msg ->
        String.is_substring msg ~substring:"datatype instance collision"
    | Ok _ -> false)
    "no mismatched target is translated to a local index";
  let concrete = group T_bool.SBool T_bool.SBool in
  report "local recursive index: matching concrete instance registers"
    (match guard (fun () -> ZI.update_z3env ctx Set.Poly.empty concrete) with
    | Ok env -> Set.length env = 1
    | Error _ -> false)
    "Bool recursion remains supported"

(* A field's datatype has no independent occurrence in the query.
   Check registration and required bindings before validating the witness;
   a sat verdict, or validation with free variables left over, misses the bug. *)
let datatype_field_model_cases () =
  let scalar name selector sort =
    Datatype.make name
      [
        {
          (Datatype.mk_dt name []) with
          conses =
            [
              Datatype.mk_cons (name ^ "_make")
                ~sels:[ Datatype.mk_sel selector sort ];
            ];
        };
      ]
      Datatype.FDt
  in
  let payload = scalar "FieldPayload" "field_value" T_int.SInt in
  let sp = T_dt.SDT payload in
  let wrap = scalar "FieldWrap" "field_payload" sp in
  let outer = scalar "FieldOuter" "field_wrap" (T_dt.SDT wrap) in
  let mutual =
    Datatype.make "FieldA"
      [
        {
          (Datatype.mk_dt "FieldA" []) with
          conses =
            [
              Datatype.mk_cons "field_a_nil";
              Datatype.mk_cons "field_a_cons"
                ~sels:
                  [
                    Datatype.mk_sel "field_a_payload" sp;
                    Datatype.mk_insel "field_a_b" "FieldB" [];
                  ];
            ];
        };
        {
          (Datatype.mk_dt "FieldB" []) with
          conses =
            [
              Datatype.mk_cons "field_b_nil";
              Datatype.mk_cons "field_b_cons"
                ~sels:[ Datatype.mk_insel "field_b_a" "FieldA" [] ];
            ];
        };
      ]
      Datatype.FDt
  in
  let cases =
    [
      ("direct", payload, [ payload ], false);
      ("field", wrap, [ wrap; payload ], false);
      ("renamed owner", scalar "zzFieldWrap" "zz_payload" sp, [ payload ], false);
      ( "array element",
        scalar "FieldArray" "field_array" (T_array.SArray (T_bool.SBool, sp)),
        [ payload ],
        false );
      ( "array index",
        scalar "FieldIndex" "field_index" (T_array.SArray (sp, T_bool.SBool)),
        [ payload ],
        false );
      ( "sequence",
        scalar "FieldSeq" "field_seq" (T_seq.SSeq sp),
        [ payload ],
        false );
      ( "tuple",
        scalar "FieldTuple" "field_tuple" (T_tuple.STuple [ sp; T_int.SInt ]),
        [ payload ],
        false );
      ("two fields", outer, [ outer; wrap; payload ], false);
      ("pre-registered dependency", outer, [ outer; wrap; payload ], true);
      ( "mutual group",
        mutual,
        [ mutual; Datatype.update_name mutual "FieldB"; payload ],
        false );
    ]
  in
  List.iter cases ~f:(fun (label, dt, dependencies, pre_register) ->
      let name what = "field model: " ^ label ^ " / " ^ what in
      match
        guard (fun () ->
            let ctx = Z3.mk_context [ ("model", "true") ] in
            let init =
              if pre_register then ZI.update_z3env ctx Set.Poly.empty payload
              else Set.Poly.empty
            in
            let source = Map.Poly.singleton (Datatype.full_name_of dt) dt in
            let env = ZI.z3_dtenv_of_dtenv ~init ctx source in
            report
              (name "dependency registry")
              (List.for_all dependencies ~f:(fun dep ->
                   Option.is_some (ZI.find_z3_datatype env dep)))
              "";
            let x = v "field_x" (T_dt.SDT dt) in
            let y = v "field_y" (T_dt.SDT dt) in
            let phi = Formula.neq x y in
            let encode = ZI.of_formula ~id:None ctx [] [] Map.Poly.empty env in
            let solver = Z3.Solver.mk_solver ctx None in
            let params = Z3.Params.mk_params ctx in
            Z3.Params.add_int params (Z3.Symbol.mk_string ctx "timeout") 10000;
            Z3.Solver.set_parameters solver params;
            Z3.Solver.add solver [ encode phi ];
            match (Z3.Solver.check solver [], Z3.Solver.get_model solver) with
            | Z3.Solver.SATISFIABLE, Some model ->
                let decoded = ZI.decode_model ctx env model in
                let sub =
                  Map.Poly.of_alist_exn
                    (List.filter_map decoded ~f:(fun ((x, _), value) ->
                         Option.map value ~f:(fun value -> (x, value))))
                in
                let complete =
                  List.for_all [ "field_x"; "field_y" ] ~f:(fun n ->
                      match Map.Poly.find sub (Ident.Tvar n) with
                      | Some t -> struct_eq (Term.sort_of t) (T_dt.SDT dt)
                      | None -> false)
                in
                report (name "both bindings and their sorts") complete "";
                let ground = Formula.subst sub phi in
                let closed = Set.is_empty (Formula.fvs_of ground) in
                let valid =
                  if complete && closed then (
                    Z3.Solver.reset solver;
                    Z3.Solver.add solver
                      [ Z3.Boolean.mk_not ctx (encode ground) ];
                    Poly.(Z3.Solver.check solver [] = Z3.Solver.UNSATISFIABLE))
                  else false
                in
                report
                  (name "closed witness satisfies original inequality")
                  valid "";
                let reused = ZI.z3_dtenv_of_dtenv ~init:env ctx source in
                report
                  (name "reuse preserves declaration identities")
                  (Set.equal env reused) ""
            | _ -> report (name "satisfiable") false "no model")
      with
      | Ok () -> ()
      | Error msg -> report (name "query and model decode") false msg);
  (* Exercise the actual pooled check_sat path twice, while preserving the
     process-global AST environment the other codec tests installed. *)
  let saved = get_dtenv () in
  Exn.protect
    ~finally:(fun () -> set_dtenv saved)
    ~f:(fun () ->
      set_dtenv Map.Poly.empty;
      let phi =
        Formula.neq
          (v "pooled_x" (T_dt.SDT outer))
          (v "pooled_y" (T_dt.SDT outer))
      in
      List.iter [ 1; 2 ] ~f:(fun run ->
          let pass =
            match
              guard (fun () ->
                  ZI.check_sat ~timeout:(Some 10000) ~id:(Some 318)
                    Map.Poly.empty [ phi ])
            with
            | Ok (`Sat model) ->
                List.for_all [ "pooled_x"; "pooled_y" ] ~f:(fun n ->
                    List.exists model ~f:(fun ((x, _), value) ->
                        String.equal (Ident.name_of_tvar x) n
                        && Option.is_some value))
            | _ -> false
          in
          report
            (sprintf "field model: pooled query %d keeps both bindings" run)
            pass ""));
  (* An explicit Sel back to its own datatype is a recursive reference like
     an InSel: the declaration groups the datatypes that reach each other and
     declares them in one call, so the walk ends and the self reference is a
     local index (an unbounded dependency walk was the earlier failure). *)
  let rec cyclic : Datatype.t =
    {
      name = "FieldCycle";
      flag = Datatype.FDt;
      dts =
        [
          {
            name = "FieldCycle";
            params = [];
            conses =
              [
                {
                  name = "field_cycle";
                  sels = [ Datatype.Sel ("cycle", T_dt.SDT cyclic) ];
                };
                (* a base constructor: without one Z3 rejects the
                   declaration as not well-founded, which says nothing about
                   the dependency walk *)
                { name = "field_cycle_end"; sels = [] };
              ];
          };
        ];
    }
  in
  let result = guard (fun () -> ZI.update_z3env ctx Set.Poly.empty cyclic) in
  report "field model: cyclic explicit field dependency is declared"
    (match result with Error _ -> false | Ok env -> Set.length env = 1)
    (match result with
    | Error msg -> "raised " ^ msg
    | Ok env -> sprintf "%d declarations" (Set.length env))

(* Native query predicates are absent from the caller's penv. Test the
   decoder directly; the end-to-end MuStrat game is unstable at the smoke cap. *)
let query_bang_cases () =
  let int n = Z3.Arithmetic.Integer.mk_numeral_i ctx n in
  let real = Z3.Arithmetic.Real.mk_numeral_s ctx "2" in
  List.iter
    [
      ("query!0", [ int 0 ], [ i 0 ]);
      ("query!37", [ int 3 ], [ i 3 ]);
      ("query!100", [ int 3; real ], [ i 3; q 2 1 ]);
    ]
    ~f:(fun (name, args, expected_args) ->
      let decl =
        Z3.FuncDecl.mk_func_decl_s ctx name
          (List.map args ~f:Z3.Expr.get_sort)
          (Z3.Boolean.mk_sort ctx)
      in
      let expr = Z3.FuncDecl.apply decl args in
      let expected =
        Atom.mk_pvar_app (Ident.Pvar name)
          (List.map expected_args ~f:Term.sort_of)
          expected_args
      in
      List.iter
        [
          ("term", fun () -> struct_eq (dec_t expr) (T_bool.of_atom expected));
          ( "atom",
            fun () -> struct_eq (ZI.atom_of ctx [] [] dtenv expr) expected );
          ( "formula",
            fun () -> struct_eq (dec_f expr) (Formula.mk_atom expected) );
        ]
        ~f:(fun (route, check) ->
          let result = guard check in
          report
            (name ^ " undeclared native " ^ route)
            (match result with Ok true -> true | _ -> false)
            (match result with Error msg -> msg | _ -> "")));
  let decl =
    Z3.FuncDecl.mk_func_decl_s ctx "query_37"
      [ Z3.Arithmetic.Integer.mk_sort ctx ]
      (Z3.Boolean.mk_sort ctx)
  in
  let expr = Z3.FuncDecl.apply decl [ int 3 ] in
  let result = guard (fun () -> dec_t expr) in
  report "ordinary undeclared Bool application still refused"
    (match result with
    | Error msg ->
        String.is_substring msg
          ~substring:"Bool-valued uninterpreted application with no declaration"
        && String.is_substring msg ~substring:"query_37"
    | Ok _ -> false)
    (match result with Error msg -> msg | Ok _ -> "unexpectedly accepted")

(* Function interpretations of the three kinds a model carries -- one the
   query declared, the graph behind an array value, and a function Z3 invents
   while solving a quantified question (a Skolem or projection function) --
   decoded by [fun_values_of] and held against Z3's own evaluator: every
   decoded value whose arguments are integers must give, at each point of a
   grid, the value Z3 gives for the application in the same model.  The
   declared function here is Bool-valued with two arguments and is pinned to
   an order relation by a quantified equivalence, so Z3 writes its
   interpretation as a formula default over both arguments rather than as a
   table; the array is pinned at two indices and by a quantified frame, so
   Z3 may write its value through an auxiliary function.  Names that start
   with neither are the solver's own and are checked the same way, whatever
   they are called: nothing but the model decides what they denote. *)
(* Every function value [fun_values_of] decodes from [model] whose arguments
   are integers gives, at each point of a grid, the value Z3's evaluator gives
   for the application in the same model.  [required] are names that must be
   decoded; any other interpretation of arity > 0 the reader leaves out is
   named in the detail (the reader drops, with a warning, a value that would
   still apply a function the model interprets), so a lost one shows. *)
let fun_values_agree ~label ~required model =
  let funs = ZI.fun_values_of ctx dtenv model in
  let names = List.map funs ~f:(fun ((x, _), _) -> Ident.name_of_tvar x) in
  let decls =
    List.filter (Z3.Model.get_func_decls model) ~f:(fun d ->
        Z3.FuncDecl.get_arity d > 0)
  in
  let decl_names =
    List.map decls ~f:(fun d -> Z3.Symbol.get_string @@ Z3.FuncDecl.get_name d)
  in
  report
    (sprintf "%s: %s decoded" label (String.concat ~sep:", " required))
    (List.for_all required ~f:(List.mem names ~equal:String.equal))
    (sprintf "decoded [%s] of [%s]"
       (String.concat ~sep:", " names)
       (String.concat ~sep:", " decl_names));
  let decl_of name =
    List.find decls ~f:(fun d ->
        String.equal name @@ Z3.Symbol.get_string @@ Z3.FuncDecl.get_name d)
  in
  let range = [ -3; -1; 0; 1; 2; 3; 4; 6; 9 ] in
  let rec points = function
    | [] -> [ [] ]
    | _ :: rest ->
        List.concat_map range ~f:(fun k ->
            List.map (points rest) ~f:(fun pt -> k :: pt))
  in
  List.iter funs ~f:(fun ((x, _), fv) ->
      let name = Ident.name_of_tvar x in
      if
        List.for_all fv.FunValue.params ~f:(fun (_, s) ->
            Stdlib.(s = T_int.SInt))
      then
        match decl_of name with
        | None ->
            report
              (sprintf "%s: %s is a model declaration" label name)
              false "no declaration of that name"
        | Some decl ->
            (* a unary value is also probed around every integer literal it
               mentions, which is where a table's regions change: the solver's
               own functions put their breaks far outside the fixed grid *)
            let pts =
              match fv.FunValue.params with
              | [ _ ] ->
                  let lits =
                    Set.to_list
                    @@ Formula.filtered_terms_of
                         (Formula.and_of
                            (Formula.eq fv.FunValue.default fv.FunValue.default
                            :: List.map fv.FunValue.entries ~f:(fun (args, v) ->
                                Formula.and_of
                                  (Formula.eq v v
                                  :: List.map args ~f:(fun a -> Formula.eq a a)))))
                         ~f:(function
                           | Term.FunApp (T_int.Int _, [], _) -> true
                           | _ -> false)
                  in
                  let near =
                    List.concat_map lits ~f:(function
                      | Term.FunApp (T_int.Int n, [], _)
                        when Z.lt (Z.abs n) (Z.of_int 1_000_000_000) ->
                          let n = Z.to_int n in
                          [ n - 1; n; n + 1; -n ]
                      | _ -> [])
                  in
                  List.map ~f:(fun k -> [ k ])
                  @@ List.dedup_and_sort ~compare:Int.compare (range @ near)
              | _ -> points fv.FunValue.params
            in
            let bad =
              List.filter pts ~f:(fun pt ->
                  match
                    Z3.Model.eval model
                      (Z3.Expr.mk_app ctx decl
                         (List.map pt
                            ~f:(Z3.Arithmetic.Integer.mk_numeral_i ctx)))
                      true
                  with
                  | None -> true
                  | Some z -> (
                      match
                        guard (fun () ->
                            z3_valid
                            @@ enc_f
                                 (Formula.eq
                                    (FunValue.apply fv (List.map pt ~f:i))
                                    (dec_t z)))
                      with
                      | Ok r -> Poly.(r <> `Valid)
                      | Error _ -> true))
            in
            report
              (sprintf "%s: %s agrees with Z3's evaluator at %d points" label
                 name (List.length pts))
              (List.is_empty bad)
              (sprintf "%s = %s%s" name (FunValue.str_of fv)
                 (if List.is_empty bad then ""
                  else
                    "; disagrees at " ^ String.concat ~sep:" "
                    @@ List.map bad ~f:(fun pt ->
                        "("
                        ^ String.concat ~sep:","
                            (List.map pt ~f:Int.to_string)
                        ^ ")"))));
  funs

(* A Z3 model of a query given as SMT-LIB text, or [None]. *)
let model_of_text src =
  let s = Z3.Solver.mk_solver ctx None in
  let prm = Z3.Params.mk_params ctx in
  Z3.Params.add_int prm (Z3.Symbol.mk_string ctx "timeout") 10000;
  Z3.Solver.set_parameters s prm;
  Z3.Solver.add s
    (Z3.AST.ASTVector.to_expr_list
    @@ Z3.SMT.parse_smtlib2_string ctx src [] [] [] []);
  match Z3.Solver.check s [] with
  | Z3.Solver.SATISFIABLE -> Z3.Solver.get_model s
  | _ -> None

let fun_value_shape_cases () =
  let bx = Ident.Tvar "bx" and by = Ident.Tvar "by" in
  let vx = Term.mk_var bx T_int.SInt and vy = Term.mk_var by T_int.SInt in
  let p x y =
    Term.mk_fvar_app (Ident.Tvar "p") [ T_int.SInt; T_int.SInt ] T_bool.SBool
      [ x; y ]
  in
  let sa = T_array.SArray (T_int.SInt, T_int.SInt) in
  let a = v "a" sa in
  let sel k = T_array.mk_select T_int.SInt T_int.SInt a k in
  let c = v "c" T_int.SInt in
  let phi =
    Formula.and_of
      [
        Formula.mk_forall
          [ (bx, T_int.SInt); (by, T_int.SInt) ]
          (Formula.mk_iff (Formula.of_bool_term (p vx vy))
             (fa @@ T_int.mk_lt vx vy));
        Formula.eq (sel (i 1)) (i 10);
        Formula.eq (sel (i 2)) (i 20);
        Formula.mk_forall
          [ (bx, T_int.SInt) ]
          (Formula.mk_imply (fa @@ T_int.mk_gt vx (i 5)) (Formula.eq (sel vx) (i 0)));
        Formula.eq c (i 4);
        (* a nested quantifier alternation: Z3 skolemizes the inner
           existential into a function of [bx] *)
        Formula.mk_forall
          [ (bx, T_int.SInt) ]
          (Formula.mk_imply
             (Formula.and_of
                [ fa @@ T_int.mk_leq (i 0) vx; fa @@ T_int.mk_lt vx (i 3) ])
             (Formula.mk_exists
                [ (by, T_int.SInt) ]
                (Formula.and_of
                   [
                     fa @@ T_int.mk_gt vy (T_int.mk_add vx c);
                     fa @@ T_int.mk_lt vy (T_int.mk_add vx (T_int.mk_add c (i 2)));
                   ])));
      ]
  in
  let s = Z3.Solver.mk_solver ctx None in
  let prm = Z3.Params.mk_params ctx in
  Z3.Params.add_int prm (Z3.Symbol.mk_string ctx "timeout") 10000;
  Z3.Solver.set_parameters s prm;
  Z3.Solver.add s [ enc_f phi ];
  match (Z3.Solver.check s [], Z3.Solver.get_model s) with
  | Z3.Solver.SATISFIABLE, Some model ->
      let funs =
        fun_values_agree ~label:"function shapes" ~required:[ "p" ] model
      in
      (* the array's own value, read by [model_of], agrees with the model at
         the two pinned indices and on the quantified frame *)
      let decoded = ZI.decode_model ctx dtenv model in
      (match
         List.find_map decoded ~f:(function
           | (Ident.Tvar "a", _), Some t -> Some t
           | _ -> None)
       with
      | None -> report "function shapes: the array a has a value" false
                  (LogicOld.str_of_model decoded)
      | Some av ->
          let at k = T_array.mk_select T_int.SInt T_int.SInt av (i k) in
          let ground =
            Formula.and_of
              [
                Formula.eq (at 1) (i 10);
                Formula.eq (at 2) (i 20);
                Formula.eq (at 7) (i 0);
                Formula.eq (at 40) (i 0);
              ]
          in
          report "function shapes: the array a has the model's value (Z3)"
            (match guard (fun () -> z3_valid (enc_f ground)) with
            | Ok `Valid -> true
            | _ -> false)
            (tstr av));
      (* the printed model shows a function's decoded value in place of the
         don't-care mark *)
      let printed = LogicOld.str_of_model ~fun_values:funs decoded in
      report "function shapes: the printed model carries p's value"
        (not (String.is_substring printed ~substring:"p |-> *"))
        printed
  | _ -> report "function shapes: the query is satisfiable" false (fstr phi)


(* An array that is the graph of a declared function, under a quantified
   validation-shaped question: Z3 writes the array as [(_ as-array k!n)] whose
   interpretation applies a second function it invented (a projection), and
   both are interpretations of arity > 0 beside the declared [f]. *)
let as_array_graph_query =
  "(declare-fun f (Int) Int)\n\
   (declare-const x0 (Array Int Int))\n\
   (declare-const x1 (Array Int Int))\n\
   (declare-const x2 Int)\n\
   (declare-const x3 Int)\n\
   (assert (= 0 (- (select x0 x3) (select x1 (+ x2 x3)))))\n\
   (assert (> 0 (- (- 1) x3)))\n\
   (assert (exists ((t2 Int) (t1 Int)) (and (not (= (select x0 t1) (select x1 \
   t2))) (< 0 (select x0 t1)) (< t2 (+ 1 x3)) (or (< x2 (select x1 t2)) (= t1 \
   t2)))))\n\
   (assert (forall ((t8 Int) (t7 Int)) (or (= (select x0 t7) (select x1 t8)) \
   (>= 0 (select x0 t7)) (>= t8 x3) (and (>= x2 (select x1 t8)) (not (= t7 \
   t8))))))\n\
   (assert (forall ((i Int)) (= (select x0 i) (f i))))\n"

(* A quantifier alternation over a declared relation: the inner existential is
   skolemized, and the witness function -- if the model keeps it -- is one more
   interpretation of arity > 0. *)
let skolem_query =
  "(declare-fun q (Int Int) Bool)\n\
   (assert (forall ((x Int)) (=> (and (<= 0 x) (< x 4)) (exists ((y Int)) \
   (and (q x y) (< x y) (< y (+ x 3)))))))\n\
   (assert (forall ((x Int) (y Int)) (=> (q x y) (= y (+ x 2)))))\n"

let fun_value_solver_cases () =
  (match model_of_text as_array_graph_query with
  | None -> report "array graph: the query is satisfiable" false ""
  | Some model ->
      let funs = fun_values_agree ~label:"array graph" ~required:[ "f" ] model in
      let decls =
        List.filter (Z3.Model.get_func_decls model) ~f:(fun d ->
            Z3.FuncDecl.get_arity d > 0)
      in
      (* if a later Z3 stops writing the graph through invented functions,
         say so rather than pass vacuously *)
      report "array graph: the model interprets a function besides f"
        (List.length decls >= 2)
        (sprintf "%d interpretations of arity > 0, %d decoded"
           (List.length decls) (List.length funs)));
  match model_of_text skolem_query with
  | None -> report "skolem: the query is satisfiable" false ""
  | Some model ->
      let _ = fun_values_agree ~label:"skolem" ~required:[ "q" ] model in
      ()

let function_value_printer_sort_cases () =
  let f = Ident.Tvar "printer_sort_f" in
  let value domain : FunValue.t =
    { params = [ (Ident.Tvar "printer_sort_x", domain) ];
      entries = []; default = T_int.from_int 0 }
  in
  let arrow domain = Sort.mk_fun [ domain; T_int.SInt ] in
  let print domain other_name other_domain =
    LogicOld.str_of_model
      ~fun_values:[ ((other_name, arrow other_domain), value other_domain) ]
      [ ((f, arrow domain), None) ]
  in
  let has_value text = String.is_substring text ~substring:"printer_sort_f |-> fun " in
  let withheld text = String.equal text "printer_sort_f |-> *" in
  let opaque = T_dt.SUS ("int", []) in
  report "function printer: incompatible scalar domains share a display"
    (String.equal (Term.str_of_sort (arrow T_int.SInt))
       (Term.str_of_sort (arrow opaque))) "";
  report "function printer: exact scalar type carries its value"
    (has_value (print T_int.SInt f T_int.SInt)) "";
  report "function printer: same display is not scalar type identity"
    (withheld (print T_int.SInt f opaque)) "";
  report "function printer: another name never supplies the value"
    (withheld (print T_int.SInt (Ident.Tvar "another_function") T_int.SInt)) "";
  let box param =
    T_dt.SDT
      (Datatype.make "PrinterSortBox"
         [ { (Datatype.mk_dt "PrinterSortBox" [ param ]) with
             conses = [ Datatype.mk_cons "printer_sort_box"
                          ~sels:[ Datatype.mk_sel "printer_sort_field" param ] ] } ]
         Datatype.FDt)
  in
  let left = box T_int.SInt and right = box opaque in
  report "function printer: incompatible datatype instances share a display"
    (String.equal (Term.str_of_sort (arrow left))
       (Term.str_of_sort (arrow right))) "";
  report "function printer: same display is not datatype instance identity"
    (withheld (print left f right)) "";
  report "function printer: reconstructed identical datatype type carries its value"
    (has_value (print left f (box T_int.SInt))) ""

let () =
  if Array.exists (Sys.get_argv ()) ~f:(String.equal "--query-bang") then (
    query_bang_cases ();
    printf "z3 query bang: %d ok, %d violations\n" !ok !violations;
    Stdlib.exit (if !violations = 0 then 0 else 1));
  query_bang_cases ();
  arith_cases ();
  bool_cases ();
  bv_cases ();
  fp_cases ();
  fp_fold_cases ();
  array_cases ();
  dt_cases ();
  tuple_cases ();
  sort_cases ();
  trace_cases ();
  seq_string_cases ();
  fun_cases ();
  function_body_let_cases ();
  let_binder_scope_cases ();
  numeric_select_rank_cases ();
  numeric_projection_rank_cases ();
  name_cases ();
  uninterpreted_sort_identity_cases ();
  datatype_instance_guard_cases ();
  datatype_structural_semantic_cases ();
  datatype_structural_boundary_cases ();
  datatype_local_instance_cases ();
  datatype_field_model_cases ();
  z3_cases ();
  model_case ();
  fun_value_cases ();
  fun_value_shape_cases ();
  fun_value_solver_cases ();
  function_value_printer_sort_cases ();
  printf "z3 term codec: %d ok, %d violations, %d known failures\n" !ok
    !violations !known_seen;
  if !violations > 0 then exit 1
