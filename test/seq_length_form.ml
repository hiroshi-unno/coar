(* Does [PCSatCommon.SeqLengthForm.decide] (behind
   PCSat's [simplifier.truth_table_seq_length_form]) keep its contract?

   A validity question over free sequence variables, read only through
   [seq.len] and [seq.nth] of concatenations of variables, units, empties and
   [seq.extract] of a variable, or compared by an equality at a positive
   occurrence, is asked over a length and an array per variable.  Held here:
     - the questions a truth table was observed hanging on (Z3 builds a long
       sequence model element by element) are answered "not valid" at once;
     - valid questions that need the lengths' non-negativity or a read at an
       in-range index are answered valid;
     - a question whose only countermodels read out of range is left
       undecided (the second question, reads in range, finds none);
     - an equality of two suffixes of one sequence at large constant offsets
       (a truth table was observed growing past 6 GB on it) is answered "not
       valid" at once, and valid equalities and extract lengths are answered
       valid;
     - a formula outside the fragment (a sequence equality at a negative
       occurrence, a quantifier, a store, an extract of a concatenation) is
       refused, and a formula with no free sequence is not touched;
     - on random small formulas, wherever Z3 decides the untranslated question
       within 5 s, an answer [decide] gives is the same;
     - a mutant [ask] that drops every side constraint (the lengths'
       non-negativity and the reads' range) is told apart by disagreeing.

   Build and run with
     dune build test/seq_length_form.exe && ./_build/default/test/seq_length_form.exe
   Expected output ends with "0 violations". *)
open Core
open Ast
open Ast.LogicOld
module S = PCSatCommon.SeqLengthForm

let se = T_int.SInt
let i n = T_int.mk_int (Z.of_int n)
let sv name = Term.mk_var (Ident.Tvar name) (T_seq.mk_seq_sort se)
let d = sv "d"
let e = sv "e"
let unit_ t = T_seq.mk_unit se t
let cat a b = T_seq.mk_concat se a b
let len s = T_seq.mk_len se s
let ext s k n = T_seq.mk_extract se s k n
let nth s k = T_seq.mk_nth se s k
let fenv = Map.Poly.empty
let violations = ref 0
let oks = ref 0

let check name b =
  if b then incr oks
  else (
    incr violations;
    Printf.printf "VIOLATION %s\n%!" name)

let z3_ask phis =
  match Z3Smt.Z3interface.check_sat ~timeout:(Some 5000) ~id:None fenv phis with
  | `Unsat -> `Unsat
  | `Sat _ -> `Sat
  | _ -> `Other

let decide phi = S.decide ~ask:z3_ask phi

let str = function
  | Some true -> "valid"
  | Some false -> "invalid"
  | None -> "none"

let expect name phi want =
  let t0 = Time_ns.now () in
  let got = decide phi in
  let secs = Time_ns.Span.to_sec (Time_ns.diff (Time_ns.now ()) t0) in
  Printf.printf "%-40s %-8s (%.2f s)\n%!" name (str got) secs;
  check name (Option.equal Bool.equal got want);
  check (name ^ " fast") Float.(secs < 10.)

(* the untranslated question asked of Z3; [None] when undecided in 5 s *)
let z3_valid phi =
  match
    Z3Smt.Z3interface.check_sat ~timeout:(Some 5000) ~id:None fenv
      [ Formula.mk_neg phi ]
  with
  | `Unsat -> Some true
  | `Sat _ -> Some false
  | _ -> None

let () =
  (* observed: [0 <= 13705 - len (d ++ [0] ++ [0])] asked valid, and the
     read at 40084 of [d ++ [0] ++ [40084]] *)
  expect "long length"
    (Formula.leq (i 0)
       (T_int.mk_sub (i 13705) (len (cat (cat d (unit_ (i 0))) (unit_ (i 0))))))
    (Some false);
  expect "long read"
    (Formula.neq (i 0)
       (T_int.mk_sub (i 40084)
          (nth (cat (cat d (unit_ (i 0))) (unit_ (i 40084))) (i 40084))))
    (Some false);
  expect "two variables long"
    (Formula.lt (T_int.mk_add (len d) (len e)) (i 5000))
    (Some false);
  expect "nonneg length" (Formula.leq (i 0) (len d)) (Some true);
  expect "read after variable"
    (Formula.eq (nth (cat d (unit_ (i 5))) (len d)) (i 5))
    (Some true);
  expect "read inside variable"
    (Formula.mk_imply
       (Formula.lt (i 3) (len d))
       (Formula.eq (nth (cat d (unit_ (i 5))) (i 2)) (nth d (i 2))))
    (Some true);
  expect "only out of range refutes"
    (Formula.mk_imply
       (Formula.eq (len d) (i 0))
       (Formula.eq (nth d (i 0)) (i 7)))
    None;
  expect "sequence equality invalid" (Formula.eq d e) (Some false);
  expect "negative sequence equality refused" (Formula.mk_neg (Formula.eq d e))
    None;
  expect "sequence disequality refused" (Formula.neq d e) None;
  (* observed: two suffixes of one sequence at 12279 and 24388 *)
  expect "long suffix equality"
    (Formula.eq
       (ext d (i 12279) (T_int.mk_sub (len d) (i 12279)))
       (ext d (i 24388) (T_int.mk_sub (len d) (i 24388))))
    (Some false);
  expect "whole extract is the sequence"
    (Formula.eq (ext d (i 0) (len d)) d)
    (Some true);
  expect "extract length bounded"
    (Formula.leq (len (ext d (i 3) (i 5))) (i 5))
    (Some true);
  expect "extract out of range is empty"
    (Formula.mk_imply
       (Formula.leq (len d) (i 4))
       (Formula.eq (len (ext d (i 4) (i 2))) (i 0)))
    (Some true);
  expect "extract read"
    (Formula.mk_imply
       (Formula.lt (i 5) (len d))
       (Formula.eq (nth (ext d (i 2) (i 3)) (i 1)) (nth d (i 3))))
    (Some true);
  expect "extract of a concatenation refused"
    (Formula.leq (i 0) (len (ext (cat d e) (i 1) (i 1))))
    None;
  expect "quantifier refused"
    (Formula.forall
       [ (Ident.Tvar "k", T_int.SInt) ]
       (Formula.mk_and
          (Formula.leq (Term.mk_var (Ident.Tvar "k") T_int.SInt) (len d))
          (Formula.leq (i 0) (len d))))
    None;
  expect "store refused"
    (Formula.leq (i 0) (len (T_seq.mk_store se d (i 0) (i 1))))
    None;
  expect "no free sequence untouched"
    (Formula.leq (i 0) (len (cat (unit_ (i 1)) (unit_ (i 2)))))
    None;
  check "off by default" (not (Atomic.get S.enabled))

(* random small formulas *)
let rnd = Random.State.make [| 20261013 |]
let pick l = List.nth_exn l (Random.State.int rnd (List.length l))

let small () = i (Random.State.int rnd 4 - 1)

let rand_seq () =
  let piece () =
    pick
      [
        (fun () -> d);
        (fun () -> e);
        (fun () -> unit_ (i (Random.State.int rnd 3)));
        (fun () ->
          ext d (small ())
            (pick [ small; (fun () -> T_int.mk_sub (len d) (small ())) ] ()));
      ]
      ()
  in
  let n = 1 + Random.State.int rnd 3 in
  List.fold (List.init (n - 1) ~f:(fun _ -> piece ())) ~init:(piece ()) ~f:cat

let rec rand_int depth =
  match Random.State.int rnd (if depth > 1 then 2 else 5) with
  | 0 -> i (Random.State.int rnd 4 - 1)
  | 1 -> len (rand_seq ())
  | 2 -> nth (rand_seq ()) (rand_int (depth + 1))
  | 3 -> T_int.mk_add (rand_int (depth + 1)) (rand_int (depth + 1))
  | _ -> len d

let rand_atom () =
  let a = rand_int 0 and b = rand_int 0 in
  pick
    [
      Formula.eq a b;
      Formula.leq a b;
      Formula.lt a b;
      Formula.eq (rand_seq ()) (rand_seq ());
    ]

let rec rand_fml depth =
  match Random.State.int rnd (if depth > 1 then 1 else 4) with
  | 0 -> rand_atom ()
  | 1 -> Formula.mk_neg (rand_fml (depth + 1))
  | 2 -> Formula.mk_and (rand_fml (depth + 1)) (rand_fml (depth + 1))
  | _ -> Formula.mk_or (rand_fml (depth + 1)) (rand_fml (depth + 1))

let () =
  let n = 300 in
  let decided = ref 0 and compared = ref 0 and mutant_disagree = ref 0 in
  let mutant_ask phis = z3_ask [ List.hd_exn phis ] in
  for _ = 1 to n do
    let phi = rand_fml 0 in
    let got = decide phi in
    if Option.is_some got then incr decided;
    let want = z3_valid phi in
    (match (got, want) with
    | Some g, Some w ->
        incr compared;
        check
          (sprintf "random agrees: %s (got %b, z3 %b)" (Formula.str_of phi) g w)
          (Bool.equal g w)
    | _ -> ());
    match (S.decide ~ask:mutant_ask phi, want) with
    | Some g, Some w when not (Bool.equal g w) -> incr mutant_disagree
    | _ -> ()
  done;
  Printf.printf "random: %d formulas, %d decided, %d compared with Z3\n" n
    !decided !compared;
  check "random decides most" (!decided * 2 > n);
  Printf.printf "mutant (side constraints dropped): %d disagreements\n"
    !mutant_disagree;
  check "mutant told apart" (!mutant_disagree > 0);
  Printf.printf "%d ok, %d violations\n" !oks !violations;
  if !violations > 0 then exit 1
