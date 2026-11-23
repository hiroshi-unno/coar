(* The schedule of the zero-unknown verdict behind
 * zero_unknown.pieces.remember_proved.  No solver is asked: [ask] is a
 * stub that answers by which variable a question mentions.  Checked:
 *
 * [ClausePieces.ask_by_pieces] with [unproved]:
 *   - every piece is asked, the undecided ones are given to [unproved] in
 *     their order, and the whole clause is asked last and its answer
 *     returned; without [unproved] the pass stops at the first undecided
 *     piece and asks the whole clause, as before;
 *   - [unproved] is not called when no piece or sub-piece was proved (what
 *     is left is then the clause again), and a coarse piece refined into
 *     sub-pieces is replaced by its undecided sub-pieces, every one asked;
 *   - a refuted piece refutes at once, the later pieces unasked and
 *     [unproved] not called; every piece proved gives [`Valid] without the
 *     whole clause;
 *   - exhaustively over four pieces, each truly valid or not and each
 *     answered correctly or left undecided, and the whole clause answered
 *     correctly or left undecided: with or without [unproved], [`Valid] only
 *     when every piece is truly valid and [`Invalid] only when one is not;
 *     the pieces given to [unproved] are truly valid exactly when the clause
 *     is; and whenever the pass without [unproved] decides, the pass with it
 *     decides the same way.
 *
 * [SeqInstantiation.prove_valid] with [schedule]:
 *   - without it, a clause not proved ends the pass and the later clauses
 *     are not asked; with it, every open clause is asked, smallest first,
 *     [proved] is called for exactly the clauses proved, and the result is
 *     still [`Undecided];
 *   - an [already_valid] clause is not asked and not reported;
 *   - exhaustively over three clauses, each provable or not: [`Valid]
 *     exactly when every clause is provable, with and without [schedule].
 *
 * Mutation checks: making the [unproved] pass stop at an undecided piece
 * fails the first group; letting [schedule] stop at the first clause not
 * proved fails the second.
 *
 *   dune build test/ladder_schedule.exe && ./_build/default/test/ladder_schedule.exe *)

open Core
open Ast
open Ast.LogicOld
module Pieces = Coordination.Coordinator.ClausePieces
module Inst = PCSatCommon.SeqInstantiation

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    printf "FAIL %s\n" name)

let ivar n = Term.mk_var (Ident.Tvar n) T_int.SInt
let atom n = Formula.gt (ivar n) (T_int.zero ())
let mentions n phi = Set.mem (Formula.tvs_of phi) (Ident.Tvar n)
let piece_names = [ "a1"; "a2"; "a3"; "a4" ]

(* the clause a1 > 0 /\ ... /\ a4 > 0, whose pieces are its conjuncts *)
let clause = Formula.and_of (List.map piece_names ~f:atom)

(* [answers]: per piece, `V, `U or `I; [whole]: the whole clause's answer.
   Returns the result, the questions asked (names, the whole as "whole") and
   what [unproved] was given (None when not called). *)
let run ?max ~remember ~answers ~whole () =
  let asked = ref [] in
  let given = ref None in
  let ask phi =
    match List.findi piece_names ~f:(fun _ n -> mentions n phi) with
    | Some _ when Set.length (Formula.tvs_of phi) > 1 ->
        asked := "whole" :: !asked;
        whole
    | Some (k, n) -> (
        asked := n :: !asked;
        match List.nth_exn answers k with
        | `V -> `Valid
        | `U -> `Timeout
        | `I -> `Invalid k)
    | None -> `Timeout
  in
  let unproved =
    if remember then
      Some
        (fun ps ->
          given :=
            Some
              (List.map ps ~f:(fun p ->
                   List.find_exn piece_names ~f:(fun n -> mentions n p))))
    else None
  in
  let r =
    Pieces.ask_by_pieces ?max ?unproved ~enabled:true ~note:(fun _ -> ()) ~ask
      clause
  in
  (r, List.rev !asked, !given)

let is_valid = function `Valid -> true | _ -> false
let is_invalid = function `Invalid _ -> true | _ -> false

let () =
  check "the clause has four pieces"
    (List.length (Pieces.of_clause clause) = 4);
  (* without: stops at the first undecided piece *)
  let r, asked, given =
    run ~remember:false ~answers:[ `V; `U; `V; `V ] ~whole:`Timeout ()
  in
  check "off: asks up to the undecided piece, then the whole"
    (Stdlib.( = ) asked [ "a1"; "a2"; "whole" ]);
  check "off: the whole clause's answer" (Stdlib.( = ) r `Timeout);
  check "off: unproved not called" (Option.is_none given);
  (* with: every piece, then the whole *)
  let r, asked, given =
    run ~remember:true ~answers:[ `V; `U; `V; `U ] ~whole:`Timeout ()
  in
  check "on: every piece asked, then the whole"
    (Stdlib.( = ) asked [ "a1"; "a2"; "a3"; "a4"; "whole" ]);
  check "on: the undecided pieces, in order"
    (Stdlib.( = ) given (Some [ "a2"; "a4" ]));
  check "on: the whole clause's answer" (Stdlib.( = ) r `Timeout);
  let r, _, _ = run ~remember:true ~answers:[ `V; `U; `V; `U ] ~whole:`Valid () in
  check "on: the whole clause's proof is returned" (is_valid r);
  (* a refuted piece *)
  let r, asked, given =
    run ~remember:true ~answers:[ `V; `U; `I; `V ] ~whole:`Timeout ()
  in
  check "on: a refuted piece refutes" (is_invalid r);
  check "on: nothing after the refuted piece"
    (Stdlib.( = ) asked [ "a1"; "a2"; "a3" ]);
  check "on: unproved not called on a refutation" (Option.is_none given);
  (* all proved *)
  let r, asked, given =
    run ~remember:true ~answers:[ `V; `V; `V; `V ] ~whole:`Timeout ()
  in
  check "on: all pieces proved is valid" (is_valid r);
  check "on: the whole clause not asked"
    (not (List.mem asked "whole" ~equal:String.equal));
  check "on: unproved not called when valid" (Option.is_none given);
  (* nothing proved: what is left is the clause again, not given *)
  let r, asked, given =
    run ~remember:true ~answers:[ `U; `U; `U; `U ] ~whole:`Timeout ()
  in
  check "on, nothing proved: every piece asked, then the whole"
    (Stdlib.( = ) asked [ "a1"; "a2"; "a3"; "a4"; "whole" ]);
  check "on, nothing proved: unproved not called" (Option.is_none given);
  check "on, nothing proved: the whole clause's answer" (Stdlib.( = ) r `Timeout);
  (* coarse pieces: (p1 /\ p2) \/ (q1 /\ q2) split into at most two pieces
     is [p1 \/ (q1 /\ q2); p2 \/ (q1 /\ q2)], each refined into two
     sub-pieces over two variables; the stub answers a question by the set of
     variables it mentions, and leaves the coarse pieces (three variables)
     and the whole clause (four) undecided *)
  let coarse_clause =
    Formula.mk_or
      (Formula.and_of [ atom "p1"; atom "p2" ])
      (Formula.and_of [ atom "q1"; atom "q2" ])
  in
  let run_coarse table =
    let asked = ref [] and given = ref None in
    let names phi =
      List.sort ~compare:String.compare
        (List.map (Set.to_list (Formula.tvs_of phi)) ~f:Ident.name_of_tvar)
    in
    let ask phi =
      let ns = names phi in
      asked := ns :: !asked;
      match List.Assoc.find table ns ~equal:(List.equal String.equal) with
      | Some `V -> `Valid
      | Some `U | None -> `Timeout
    in
    let unproved = Some (fun ps -> given := Some (List.map ps ~f:names)) in
    let r =
      Pieces.ask_by_pieces ~max:2 ?unproved ~enabled:true
        ~note:(fun _ -> ()) ~ask coarse_clause
    in
    (r, List.rev !asked, !given)
  in
  check "coarse: two coarse pieces"
    (List.length (Pieces.of_clause ~max:2 coarse_clause) = 2);
  let _, asked, given =
    run_coarse
      [ ([ "p1"; "q1" ], `V); ([ "p1"; "q2" ], `U); ([ "p2"; "q1" ], `U);
        ([ "p2"; "q2" ], `V) ]
  in
  check "on, coarse: the undecided sub-pieces are given in their pieces' place"
    (Stdlib.( = ) given (Some [ [ "p1"; "q2" ]; [ "p2"; "q1" ] ]));
  check "on, coarse: every sub-piece asked"
    (List.for_all [ [ "p1"; "q1" ]; [ "p1"; "q2" ]; [ "p2"; "q1" ]; [ "p2"; "q2" ] ]
       ~f:(fun ns -> List.mem asked ns ~equal:(List.equal String.equal)));
  let _, _, given = run_coarse [] in
  check "on, coarse, nothing proved: unproved not called" (Option.is_none given);
  (* exhaustive: truth and answers *)
  let per_piece = [ (true, true); (true, false); (false, true); (false, false) ] in
  let rec tuples n =
    if n = 0 then [ [] ]
    else
      List.concat_map per_piece ~f:(fun x ->
          List.map (tuples (n - 1)) ~f:(fun rest -> x :: rest))
  in
  let cases = ref 0 in
  List.iter (tuples 4) ~f:(fun ps ->
      List.iter [ true; false ] ~f:(fun whole_decided ->
          incr cases;
          let truth = List.for_all ps ~f:fst in
          let answers =
            List.map ps ~f:(fun (valid, decided) ->
                if not decided then `U else if valid then `V else `I)
          in
          let whole =
            if not whole_decided then `Timeout
            else if truth then `Valid
            else `Invalid (-1)
          in
          let off, _, _ = run ~remember:false ~answers ~whole () in
          let on, _, given = run ~remember:true ~answers ~whole () in
          let sound r =
            ((not (is_valid r)) || truth) && ((not (is_invalid r)) || not truth)
          in
          check "off sound" (sound off);
          check "on sound" (sound on);
          (match given with
          | None -> ()
          | Some names ->
              let rest_valid =
                List.for_all names ~f:(fun n ->
                    let k, _ =
                      List.findi_exn piece_names ~f:(fun _ m -> String.equal m n)
                    in
                    fst (List.nth_exn ps k))
              in
              check "the given pieces are valid exactly when the clause is"
                (Bool.equal rest_valid truth));
          check "on decides whenever off does, the same way"
            (((not (is_valid off)) || is_valid on)
            && ((not (is_invalid off)) || is_invalid on))));
  check "64 x 2 cases" (!cases = 512)

(* prove_valid: clause [k] is a disjunction over variables "c<k>_<j>" of
   [size] disjuncts; the stub proves every form that mentions no variable of
   a clause marked bad *)
let pclause k size =
  Formula.or_of
    (List.init size ~f:(fun j -> atom (sprintf "c%d_%d" k j)))

let clause_of phi =
  Set.find_map (Formula.tvs_of phi) ~f:(fun (Ident.Tvar n) ->
      match String.split n ~on:'_' with
      | c :: _ when String.is_prefix c ~prefix:"c" ->
          Int.of_string_opt (String.drop_prefix c 1)
      | _ -> None)

let prove ~schedule ~bad_clauses ~already sizes =
  let asked = ref [] in
  let proved = ref [] in
  let ask phi =
    let k = clause_of phi in
    asked := k :: !asked;
    match k with
    | Some k when List.mem bad_clauses k ~equal:Int.equal -> `Timeout
    | _ -> `Valid
  in
  let r =
    Inst.prove_valid ~schedule
      ~proved:(fun i -> proved := i :: !proved)
      ~enabled:true
      ~already_valid:(fun i -> List.mem already i ~equal:Int.equal)
      ~ask
      (List.mapi sizes ~f:pclause)
  in
  let asked = List.filter_map (List.rev !asked) ~f:Fn.id in
  (r, List.remove_consecutive_duplicates asked ~equal:Int.equal, List.rev !proved)

let () =
  (* clause 0 large and unprovable, clause 1 small and provable *)
  let r, asked, proved =
    prove ~schedule:false ~bad_clauses:[ 0 ] ~already:[] [ 5; 2 ]
  in
  check "off: undecided" (Stdlib.( = ) r `Undecided);
  check "off: the later clause is not asked"
    (not (List.mem asked 1 ~equal:Int.equal));
  check "off: proved not called" (List.is_empty proved);
  let r, asked, proved =
    prove ~schedule:true ~bad_clauses:[ 0 ] ~already:[] [ 5; 2 ]
  in
  check "on: undecided" (Stdlib.( = ) r `Undecided);
  check "on: smallest first, both asked" (Stdlib.( = ) asked [ 1; 0 ]);
  check "on: the provable clause reported" (Stdlib.( = ) proved [ 1 ]);
  let r, asked, proved =
    prove ~schedule:true ~bad_clauses:[] ~already:[ 1 ] [ 5; 2; 3 ]
  in
  check "on, one already valid: valid" (Stdlib.( = ) r `Valid);
  check "on: an already valid clause is not asked"
    (Stdlib.( = ) asked [ 2; 0 ]);
  check "on: an already valid clause is not reported"
    (Stdlib.( = ) proved [ 2; 0 ]);
  (* exhaustive over three clauses *)
  List.iter [ []; [ 0 ]; [ 1 ]; [ 2 ]; [ 0; 1 ]; [ 0; 2 ]; [ 1; 2 ]; [ 0; 1; 2 ] ]
    ~f:(fun bad_clauses ->
      List.iter [ false; true ] ~f:(fun schedule ->
          let r, _, proved =
            prove ~schedule ~bad_clauses ~already:[] [ 3; 1; 2 ]
          in
          check "valid exactly when every clause is provable"
            (Bool.equal (Stdlib.( = ) r `Valid) (List.is_empty bad_clauses));
          if schedule then
            check "reported exactly the provable clauses"
              (Stdlib.( = )
                 (List.sort proved ~compare:Int.compare)
                 (List.filter [ 0; 1; 2 ] ~f:(fun k ->
                      not (List.mem bad_clauses k ~equal:Int.equal))))));
  printf "ladder_schedule: %d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
