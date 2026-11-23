(* Does the witness form of the zero-unknown verdict's sequence instantiation
 * appear exactly when its switch is on, last, and leave every other form as
 * it was?  A piece
 *   exists y n. b[n - 1] = 5 /\ c = (lam j. ite (j < k) d[j] y)
 * has [y] only inside an array lambda and [n] read through [n - 1] in an
 * array index outside every lambda, so its witness form is
 *   exists m. b[m] = 5 /\ c = (lam j. ite (j < k) d[j] y')
 * with [y'] a fresh free variable (a strengthening: its validity is that of
 * the body for every [y']) and [n := m + 1] (exact: a bijection of the
 * integers).  Checked below, nothing asked of a solver (every form the
 * verdict would ask is recorded by a stub):
 *   - [witness_form] gives that shape: one integer existential, read as a
 *     variable in the index, and [y] no longer bound;
 *   - switch on: the forms asked are the switch-off forms followed by exactly
 *     the witness form; switch off: no form is the witness form;
 *   - a piece with no lambda and no offset read: its witness form binds what
 *     it bound.
 *
 * Build and run with
 *   dune build test/seq_witness_form.exe && ./_build/default/test/seq_witness_form.exe *)

open Core
open Ast
open Ast.LogicOld
module Inst = Coordination.Coordinator.NoUnknownSeqInst

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

let ii = T_int.SInt
let ai = T_array.SArray (ii, ii)
let ivar n = Term.mk_var (Ident.Tvar n) ii
let avar n = Term.mk_var (Ident.Tvar n) ai
let int n = T_int.mk_int (Z.of_int n)
let sel a i = T_array.mk_select ii ii a i

let piece =
  Formula.mk_exists
    [ (Ident.Tvar "y", ii); (Ident.Tvar "n", ii) ]
    (Formula.mk_and
       (Formula.eq (sel (avar "b") (T_int.mk_sub (ivar "n") (int 1))) (int 5))
       (Formula.eq (avar "c")
          (T_array.mk_lambda (Ident.Tvar "j", ii) ii
             (T_bool.mk_if_then_else
                (T_bool.of_formula (Formula.lt (ivar "j") (ivar "k")))
                (sel (avar "d") (ivar "j"))
                (ivar "y")))))

let plain_piece =
  Formula.mk_exists
    [ (Ident.Tvar "n", ii) ]
    (Formula.eq (sel (avar "b") (ivar "n")) (int 5))

(* every form [prove_valid] asks *)
let forms_asked ~switch c =
  Inst.witness_forms := switch;
  let asked = ref [] in
  let r =
    Inst.prove_valid ~enabled:true
      ~already_valid:(fun _ -> false)
      ~ask:(fun f ->
        asked := f :: !asked;
        `Undecided)
      [ c ]
  in
  Inst.witness_forms := false;
  (r, List.rev !asked)

let rec binders = function
  | Formula.Bind (_, senv, body, _) -> senv @ binders body
  | Formula.BinaryOp (_, p, q, _) -> binders p @ binders q
  | Formula.UnaryOp (_, p, _) -> binders p
  | _ -> []

let () =
  let w = Inst.witness_form piece in
  printf "witness form: %s\n" (Formula.str_of w);
  let bs = binders w in
  check "one integer binder is left"
    (match bs with [ (_, s) ] -> Stdlib.( = ) s ii | _ -> false);
  check "y is no longer bound"
    (not
       (List.exists bs ~f:(fun (x, _) ->
            String.equal (Ident.name_of_tvar x) "y")));
  check "y is replaced by a fresh free variable"
    (let fvs = Set.Poly.map ~f:Ident.name_of_tvar (Formula.fvs_of w) in
     Set.length fvs = 5
     && List.for_all [ "b"; "c"; "d"; "k" ] ~f:(Set.mem fvs)
     && not (Set.mem fvs "y"));
  check "the index of the read of b is the bound variable"
    (match bs with
    | [ (m, _) ] ->
        Set.exists (Formula.terms_of w) ~f:(fun t ->
            Stdlib.( = ) t (sel (avar "b") (Term.mk_var m ii)))
    | _ -> false);
  let r_on, on = forms_asked ~switch:true piece in
  let r_off, off = forms_asked ~switch:false piece in
  check "answers are Undecided (nothing proved)"
    (Stdlib.( = ) r_on `Undecided && Stdlib.( = ) r_off `Undecided);
  check "on: one more form than off"
    (List.length on = List.length off + 1);
  check "on: the forms before the last are the off forms"
    (List.equal Stdlib.( = ) (List.drop_last_exn on) off);
  check "on: the last form has the witness form's shape"
    (match List.last on with
    | Some f ->
        List.length (binders f) = 1
        && Set.length (Formula.fvs_of f) = 5
    | None -> false);
  check "off: no form leaves y unbound and free"
    (List.for_all off ~f:(fun f ->
         Set.length (Formula.fvs_of f) = 4 || List.length (binders f) <> 1));
  let wp = Inst.witness_form plain_piece in
  check "no lambda and no offset read: the binder is kept"
    (match binders wp with
    | [ (x, s) ] ->
        String.equal (Ident.name_of_tvar x) "n" && Stdlib.( = ) s ii
    | _ -> false);
  printf "seq_witness_form: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
