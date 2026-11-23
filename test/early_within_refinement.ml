(* The early rewritten pass's skip of a clause past its refinement budget
 * ([ClausePieces.early_question ~within_refinement],
 * zero_unknown.early_stage.rewritten.within_refinement).  Checked on random
 * clauses (nested conjunctions and disjunctions of distinct integer atoms,
 * up to a few hundred pieces) under the piece bounds None, 2, 4 and 8:
 *
 *   - [refinement_size ?max c] is what it says: with an oracle that leaves
 *     every question undecided, [ask_by_pieces ~refine:true ?max ~unproved]
 *     refines every piece of [of_clause ?max c] that splits (asks each of its
 *     sub-pieces right after it) exactly when [refinement_size] is at most
 *     [refinement_budget]; past it some splitting piece is asked only whole;
 *   - [refinement_size <= leaf_count];
 *   - with [within_refinement], [early_question] asks [ask_pieces] exactly
 *     when [refinement_size <= refinement_budget] (and the bound
 *     [max_pieces], when given, allows it), and then exactly the questions it
 *     asks without the switch, with the same answer; a skipped clause asks
 *     [ask_pieces] nothing, and [ask_whole] once only with [refute_skipped];
 *   - with the switch off, [early_question] is what it was: the bound alone.
 *
 * Both sides of the budget are reached (the counts are printed).  Mutation
 * check: comparing [leaf_count] instead of [refinement_size] in
 * [early_question] fails the directed case (eight coarse pieces, one
 * splitting into 60, seven unsplit: [leaf_count] 67, [refinement_size] 60),
 * which the random clauses do not reach.
 *
 *   dune build test/early_within_refinement.exe \
 *     && ./_build/default/test/early_within_refinement.exe *)

open Core
open Ast
open Ast.LogicOld
module Pieces = Coordination.Coordinator.ClausePieces

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    printf "FAIL %s\n" name)

let fresh = ref 0

let atom () =
  incr fresh;
  Formula.lt
    (Term.mk_var (Ident.Tvar (sprintf "x%d" !fresh)) T_int.SInt)
    (T_int.zero ())

(* a random formula in negation normal form; [depth] bounds the nesting *)
let rec gen depth =
  if depth = 0 || Random.int 4 = 0 then atom ()
  else
    let n = 2 + Random.int 4 in
    let parts = List.init n ~f:(fun _ -> gen (depth - 1)) in
    if Random.bool () then Formula.and_of parts else Formula.or_of parts

let key phi = Formula.str_of phi

(* the questions [ask_by_pieces] asks with every answer undecided *)
let undecided_asks ?max c =
  let asked = ref [] in
  let ask phi =
    asked := key phi :: !asked;
    `Unknown "undecided"
  in
  ignore
    (Pieces.ask_by_pieces ~refine:true ?max ~unproved:(fun _ -> ())
       ~enabled:true ~note:(fun _ -> ()) ~ask c);
  List.rev !asked

let () =
  Random.init 20261020;
  let within = ref 0 and past = ref 0 in
  for trial = 1 to 600 do
    let c = gen (2 + Random.int 3) in
    List.iter [ None; Some 2; Some 4; Some 8 ] ~f:(fun max ->
        let name s =
          sprintf "trial %d max %s: %s" trial
            (Option.value_map max ~default:"none" ~f:string_of_int)
            s
        in
        let size = Pieces.refinement_size ?max c in
        let fits = size <= Pieces.refinement_budget in
        if fits then incr within else incr past;
        check (name "refinement_size <= leaf_count")
          (size <= Pieces.leaf_count ?max c);
        (* every splitting coarse piece refined iff the size fits *)
        let asked = undecided_asks ?max c in
        let coarse = Pieces.of_clause ?max c in
        let refined_all =
          match coarse with
          | [] | [ _ ] -> true
          | _ ->
              List.for_all coarse ~f:(fun p ->
                  match Pieces.pieces p with
                  | [] | [ _ ] -> true
                  | sub ->
                      (* the piece's question is followed by its sub-pieces' *)
                      let rec after = function
                        | x :: rest when String.equal x (key p) ->
                            List.is_prefix rest ~prefix:(List.map sub ~f:key)
                            ~equal:String.equal
                            || after rest
                        | _ :: rest -> after rest
                        | [] -> false
                      in
                      after asked)
        in
        (match coarse with
        | [] | [ _ ] -> ()
        | _ -> check (name "refined all iff it fits") (Bool.equal refined_all fits));
        (* early_question with and without the switch *)
        List.iter [ None; Some 32; Some 1000 ] ~f:(fun bound ->
            List.iter [ false; true ] ~f:(fun refute_skipped ->
                let run within_refinement =
                  let st = Random.State.make [| trial; 7 |] in
                  let pieces_asked = ref 0 and whole_asked = ref 0 in
                  let log = ref [] in
                  let r =
                    Pieces.early_question ?max ~within_refinement
                      ~max_pieces:bound ~refute_skipped
                      ~ask_whole:(fun _ ->
                        incr whole_asked;
                        `Unknown "w")
                      ~ask_pieces:(fun c ->
                        incr pieces_asked;
                        Pieces.ask_by_pieces ~refine:true ?max
                          ~unproved:(fun _ -> ())
                          ~enabled:true ~note:(fun _ -> ())
                          ~ask:(fun phi ->
                            log := key phi :: !log;
                            if Random.State.int st 3 = 0 then `Valid
                            else `Unknown "u")
                          c)
                      c
                  in
                  (r, !pieces_asked, !whole_asked, List.rev !log)
                in
                let bound_allows =
                  match bound with
                  | None -> true
                  | Some n -> Pieces.leaf_count ?max c <= n
                in
                let r_off, p_off, w_off, log_off = run false in
                let r_on, p_on, w_on, log_on = run true in
                let nm s =
                  name
                    (sprintf "bound %s refute %b: %s"
                       (Option.value_map bound ~default:"none"
                          ~f:string_of_int)
                       refute_skipped s)
                in
                check (nm "off asks pieces iff the bound allows")
                  (Bool.equal (p_off = 1) bound_allows);
                check (nm "on asks pieces iff bound and budget allow")
                  (Bool.equal (p_on = 1) (bound_allows && fits));
                if bound_allows && fits then
                  check (nm "within: same questions and answer")
                    (List.equal String.equal log_off log_on
                    &&
                    match (r_off, r_on) with
                    | `Asked `Valid, `Asked `Valid -> true
                    | `Asked (`Unknown _), `Asked (`Unknown _) -> true
                    | _ -> false)
                else
                  check (nm "skipped: no piece asked, whole once iff refute")
                    (p_on = 0
                    && w_on = (if refute_skipped then 1 else 0)
                    &&
                    match r_on with `Skipped None -> true | _ -> false);
                ignore w_off)))
  done;
  (* a directed case the random clauses do not reach: eight coarse pieces
     under the bound 8, one of which splits into 60 sub-pieces and seven of
     which do not, so [leaf_count] is 67, past the budget, while
     [refinement_size] is 60, within it; the pass refines every splitting
     piece and must not be skipped *)
  let p1 =
    Formula.or_of [ atom (); Formula.and_of (List.init 60 ~f:(fun _ -> atom ())) ]
  in
  let c = Formula.and_of (p1 :: List.init 7 ~f:(fun _ -> atom ())) in
  let max = Some 8 in
  check "directed: leaf_count past the budget"
    (Pieces.leaf_count ?max c > Pieces.refinement_budget);
  check "directed: refinement_size within it"
    (Pieces.refinement_size ?max c <= Pieces.refinement_budget);
  check "directed: the switch asks it"
    (match
       Pieces.early_question ?max ~within_refinement:true ~max_pieces:None
         ~refute_skipped:false
         ~ask_whole:(fun _ -> `Unknown "w")
         ~ask_pieces:(fun _ -> `Valid)
         c
     with
    | `Asked `Valid -> true
    | _ -> false);
  printf "clauses within the refinement budget %d, past it %d\n" !within !past;
  check "both sides of the budget reached" (!within > 0 && !past > 0);
  printf "early_within_refinement: %d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
