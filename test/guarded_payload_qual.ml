(* Are the guarded payload qualifiers decided at every ground argument, and do
   they separate two values of one constructor that differ only in the payload?

   A qualifier [is_C(t) /\ (sel_C(t) <cmp> u)] over a datatype with more than
   one constructor mentions a selector the theory leaves open on the other
   constructors.  Its truth value is nevertheless fixed: where [t] is built by
   [C] the selector reads the argument, and elsewhere the tester makes the
   conjunction false.  The truth table decides a qualifier at an example by
   simplifying it and, failing that, by asking a solver whether it or its
   negation is valid; this test holds the first route to the claim, since a
   cell the evaluator alone cannot decide costs a solver call per example and a
   cell nobody can decide is a qualifier that separates nothing.

   The shape is the one met in a Rust-derived input: a predicate over a mutable
   borrow of a [Result<Int, Int>], i.e. a single-constructor pair
   [mut(current, final)] of a two-constructor [Result].  The solver's unsat
   core there was a negative example at [mut(Ok 10, Ok 4)] against a positive
   one at [mut(Ok 10, Ok 11)], which the four tester qualifiers cannot tell
   apart.  No benchmark can state which qualifiers the hypothesis space holds,
   so they are generated directly.

   Build and run with
     dune build test/guarded_payload_qual.exe && ./_build/default/test/guarded_payload_qual.exe *)

open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

let result_dt =
  let dt = Datatype.make "Result" [ Datatype.mk_dt "Result" [] ] Datatype.FDt in
  let okc = Datatype.mk_cons "Ok" ~sels:[ Datatype.mk_sel "Ok.0" T_int.SInt ] in
  let errc =
    Datatype.mk_cons "Err" ~sels:[ Datatype.mk_sel "Err.0" T_int.SInt ]
  in
  Datatype.add_cons (Datatype.add_cons dt okc) errc

let result_sort = T_dt.SDT result_dt

let mut_dt =
  let dt = Datatype.make "Mut" [ Datatype.mk_dt "Mut" [] ] Datatype.FDt in
  let m =
    Datatype.mk_cons "mut"
      ~sels:
        [ Datatype.mk_sel "cur" result_sort; Datatype.mk_sel "fin" result_sort ]
  in
  Datatype.add_cons dt m

let mut_sort = T_dt.SDT mut_dt
let ok_ n = T_dt.mk_cons result_dt "Ok" [ T_int.from_int n ]
let err_ n = T_dt.mk_cons result_dt "Err" [ T_int.from_int n ]
let mut_ a b = T_dt.mk_cons mut_dt "mut" [ a; b ]
let x = Ident.Tvar "x"
let n = Ident.Tvar "n"
let params = [ (x, mut_sort); (n, T_int.SInt) ]

let quals =
  Set.to_list
  @@ QualDT.guarded_payload_quals ~consts:[ T_int.from_int 10 ] params

(* Every selector of the multi-constructor datatype must sit beside its own
   tester as a conjunct: that is the property the argument for fixedness rests
   on, stated syntactically. *)
let guarded phi =
  let conjs = Set.to_list (Formula.conjuncts_of phi) in
  let testers =
    List.filter_map conjs ~f:(function
      | Formula.Atom (Atom.App (Predicate.Psym (T_dt.IsCons (c, _)), [ t ], _), _)
        ->
          Some (c, t)
      | _ -> None)
  in
  Set.for_all (Formula.funsyms_of phi) ~f:(function
    | T_dt.DTSel (sel, dt, _) when String.(Datatype.name_of dt = "Result") -> (
        match Datatype.look_up_cons_of_sel dt sel with
        | None -> false
        | Some cons ->
            List.exists testers ~f:(fun (c, _) ->
                String.(c = Datatype.name_of_cons cons)))
    | _ -> true)

(* decided by the evaluator alone: a solver call here fails the check *)
let decide phi arg =
  let phi = Formula.subst (Map.Poly.singleton x arg) phi in
  let phi = Formula.subst (Map.Poly.singleton n (T_int.from_int 7)) phi in
  try
    Evaluator.check
      (fun _ -> failwith "the evaluator did not decide it")
      phi
  with Failure _ -> None

let args =
  [
    ("mut(Ok 10, Ok 4)", mut_ (ok_ 10) (ok_ 4));
    ("mut(Ok 10, Ok 11)", mut_ (ok_ 10) (ok_ 11));
    ("mut(Err 3, Ok 4)", mut_ (err_ 3) (ok_ 4));
    ("mut(Err 3, Err 5)", mut_ (err_ 3) (err_ 5));
  ]

let () =
  printf "%d qualifiers generated\n" (List.length quals);
  check "some qualifiers are generated" (not @@ List.is_empty quals);
  check "every Result selector is conjoined with its own tester"
    (List.for_all quals ~f:guarded);
  check "no qualifier conjoins two testers of one term"
    (List.for_all quals ~f:(fun phi ->
         let testers =
           List.filter_map (Set.to_list (Formula.conjuncts_of phi)) ~f:(function
             | Formula.Atom
                 (Atom.App (Predicate.Psym (T_dt.IsCons (c, _)), [ t ], _), _) ->
                 Some (c, t)
             | _ -> None)
         in
         not
         @@ List.exists testers ~f:(fun (c1, t1) ->
                List.exists testers ~f:(fun (c2, t2) ->
                    Stdlib.(t1 = t2) && String.(c1 <> c2)))));
  check "the integer parameter is a comparand"
    (List.exists quals ~f:(fun phi ->
         Set.mem (Formula.tvs_of phi) n));
  List.iter args ~f:(fun (name, arg) ->
      let undecided =
        List.filter quals ~f:(fun phi -> Option.is_none (decide phi arg))
      in
      List.iter (List.take undecided 3) ~f:(fun phi ->
          printf "     undecided at %s: %s\n" name (Formula.str_of phi));
      check
        (sprintf "every qualifier is decided by the evaluator at %s" name)
        (List.is_empty undecided));
  (* on Err the guarded qualifiers over Ok.0 are all false *)
  let over_ok_cur =
    List.filter quals ~f:(fun phi ->
        String.is_substring (Formula.str_of phi) ~substring:"Ok.0"
        && not (String.is_substring (Formula.str_of phi) ~substring:"Err"))
  in
  check "a qualifier over an Ok payload is false where the value is Err"
    (List.exists over_ok_cur ~f:(fun phi ->
         Stdlib.(decide phi (mut_ (err_ 3) (err_ 5)) = Some false)));
  check "the Ok payload qualifiers are never true at mut(Err, Err)"
    (List.for_all over_ok_cur ~f:(fun phi ->
         not Stdlib.(decide phi (mut_ (err_ 3) (err_ 5)) = Some true)));
  let separating =
    List.filter quals ~f:(fun phi ->
        match
          ( decide phi (mut_ (ok_ 10) (ok_ 4)),
            decide phi (mut_ (ok_ 10) (ok_ 11)) )
        with
        | Some a, Some b -> Bool.(a <> b)
        | _ -> false)
  in
  List.iter (List.take separating 4) ~f:(fun phi ->
      printf "     separates the pair: %s\n" (Formula.str_of phi));
  check "some qualifier separates mut(Ok 10, Ok 4) from mut(Ok 10, Ok 11)"
    (not @@ List.is_empty separating);
  (* The offsets: [mut(Ok 10, Ok 11)] and [mut(Ok 10, Ok 12)] agree on every
     offset-free comparison with the comparands here (the other payload, 10;
     [n] = 7; the constants 0 and 10), and are told apart by
     [Ok.0(fin) <= Ok.0(cur) + 1]. *)
  let quals_off =
    Set.to_list
    @@ QualDT.guarded_payload_quals ~offset:1 ~consts:[ T_int.from_int 10 ]
         params
  in
  let separates qs a b =
    List.exists qs ~f:(fun phi ->
        match (decide phi a, decide phi b) with
        | Some a, Some b -> Bool.(a <> b)
        | _ -> false)
  in
  let a = mut_ (ok_ 10) (ok_ 11) and b = mut_ (ok_ 10) (ok_ 12) in
  printf "%d qualifiers generated with offset 1\n" (List.length quals_off);
  check "without offsets nothing separates mut(Ok 10, Ok 11) from mut(Ok 10, Ok 12)"
    (not @@ separates quals a b);
  check "with offset 1 some qualifier separates them" (separates quals_off a b);
  check "with offset 1 every selector is still guarded by its own tester"
    (List.for_all quals_off ~f:guarded);
  check "with offset 1 every qualifier is decided by the evaluator"
    (List.for_all quals_off ~f:(fun phi ->
         List.for_all args ~f:(fun (_, arg) -> Option.is_some (decide phi arg))));
  printf "%d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
