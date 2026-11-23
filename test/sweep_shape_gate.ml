(* Which questions the preprocessor's sweep of unknown-free clauses asks in
   this process ([PCSatCommon.UnknownFreeSweep.ask_gated] with the solver
   boundary's [Z3interface.may_not_return] as its test).

   A sweep question whose quantifier binds a sequence can keep Z3's sequence
   theory in a loop that reads neither the 500 ms timeout nor a resource
   limit; the sweep asked such questions in process and one stayed open for a
   minute while the run grew to its memory cap.  So the gate must FIRE on that
   shape (the shape of the question met: a clause with a disjunct existentially
   binding a sequence), and must NOT fire on a question without it, which is
   asked exactly as before.  And a refused question must refute nothing even
   when the in-process answer would have been a refutation: that is what makes
   the skip sound -- the sweep reads only a refutation, so a question not asked
   leaves the problem as it was. *)

open Core
open Ast
open Ast.LogicOld

let checks = ref 0
let failures = ref 0

let report name ok detail =
  Int.incr checks;
  if ok then printf "ok    %-58s %s\n" name detail
  else (
    Int.incr failures;
    printf "FAIL  %-58s %s\n" name detail)

let () =
  let x = Ident.Tvar "x" and s = Ident.Tvar "s" and j = Ident.Tvar "j" in
  let int_ v = Term.mk_var v T_int.SInt in
  let atom_x = Formula.geq (int_ x) (T_int.zero ()) in
  (* the shape of the sweep question that did not return: a clause, one
     disjunct of which binds a sequence existentially *)
  let seq_clause =
    Formula.or_of
      [
        atom_x;
        Formula.mk_exists
          [ (s, T_seq.SSeq T_int.SInt) ]
          (Formula.eq (Term.mk_var s (T_seq.SSeq T_int.SInt))
             (Term.mk_var s (T_seq.SSeq T_int.SInt)));
      ]
  in
  (* a clause that mentions a FREE sequence and binds only an integer: asked *)
  let plain_clause =
    Formula.or_of
      [
        Formula.eq
          (Term.mk_var s (T_seq.SSeq T_int.SInt))
          (Term.mk_var s (T_seq.SSeq T_int.SInt));
        Formula.mk_exists [ (j, T_int.SInt) ] (Formula.geq (int_ j) (int_ x));
      ]
  in
  let asked = ref [] and refused = ref 0 in
  (* an in-process answer that would refute every clause it is given *)
  let here phi =
    asked := phi :: !asked;
    `Invalid []
  in
  let ask =
    PCSatCommon.UnknownFreeSweep.ask_gated
      ~refuse:Z3Smt.Z3interface.may_not_return
      ~on_refused:(fun () -> Int.incr refused)
      ~here
  in
  let sweep formulas =
    asked := [];
    refused := 0;
    PCSatCommon.UnknownFreeSweep.sweep
      ~pieces:(fun c -> [ c ])
      ~expired:(fun () -> false)
      ~ask formulas
  in
  let r = sweep [ seq_clause ] in
  report "a clause binding a sequence is not asked"
    (List.is_empty !asked && !refused = 1)
    (sprintf "asked %d, refused %d" (List.length !asked) !refused);
  report "  and refutes nothing though the answer would refute"
    (Option.is_none r)
    (if Option.is_none r then "no refutation" else "refuted");
  let r = sweep [ plain_clause ] in
  report "a clause with a free sequence and an int binder is asked"
    (List.length !asked = 1 && !refused = 0)
    (sprintf "asked %d, refused %d" (List.length !asked) !refused);
  report "  and its refutation is read as before"
    (match r with Some (0, _, _) -> true | _ -> false)
    (match r with Some (i, _, _) -> sprintf "clause %d refuted" i | None -> "none");
  let r = sweep [ seq_clause; plain_clause ] in
  report "the sweep goes past a refused clause to the next"
    (List.length !asked = 1 && !refused = 1
    && match r with Some (1, _, _) -> true | _ -> false)
    (sprintf "asked %d, refused %d, %s" (List.length !asked) !refused
       (match r with
       | Some (i, _, _) -> sprintf "clause %d refuted" i
       | None -> "none"));
  printf "\n%d checks, %d failures\n" !checks !failures;
  if !failures > 0 then exit 1
