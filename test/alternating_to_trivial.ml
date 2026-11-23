(* Checks of [HOMC.AlternatingToTrivial] on hand-made automata.

   - Exactness: on every finite tree over the ranked alphabet up to a depth,
     every state of the alternating automaton accepts exactly the trees the
     same state of the translated trivial automaton accepts (the fresh
     universal state accepts every tree).
   - The shape of the translation on a disjunct leaving a child free, on
     [true] and on [false], and the fresh names avoiding the input's.
   - Refusals: two states on one child, a child beyond the rank, a terminal
     without a rank; each message names what is refused.
   - Eta-expansion of a rule whose body is a function, and a parameter
     spelled as a terminal.
   - [TTA.nondeterministic_pair], which decides whether a translation may
     go to a checker of deterministic trivial automata, on a deterministic
     automaton, a nondeterministic one, and the translation of a
     disjunction.

   Prints one line per failed check and a tally; exits 1 on a failure. *)
open Core
open Ast
open Automata
open HOMC

let failures = ref 0
let checks = ref 0

let check name b =
  incr checks;
  if not b then (
    incr failures;
    printf "FAIL %s\n" name)

type tree = Node of string * tree list

(* every tree of depth at most [d] over [ranks] *)
let rec trees ranks d =
  if d = 0 then []
  else
    let sub = trees ranks (d - 1) in
    List.concat_map ranks ~f:(fun (a, n) ->
        let rec tuples k =
          if k = 0 then [ [] ]
          else
            List.concat_map sub ~f:(fun t ->
                List.map (tuples (k - 1)) ~f:(fun ts -> t :: ts))
        in
        List.map (tuples n) ~f:(fun ts -> Node (a, ts)))

let rec ata_accepts (ata : ATA.trs) q (Node (a, ts)) =
  let body =
    Option.value ~default:[] (List.Assoc.find ~equal:String.equal ata q)
  in
  List.exists body ~f:(fun (a', dest) ->
      String.equal a a'
      && List.exists dest ~f:(fun conj ->
          List.for_all conj ~f:(fun (i, q') ->
              ata_accepts ata q' (List.nth_exn ts (i - 1)))))

let rec tta_accepts (tta : TTA.trs) q (Node (a, ts)) =
  let body =
    Option.value ~default:[] (List.Assoc.find ~equal:String.equal tta q)
  in
  List.exists body ~f:(fun (a', qs) ->
      String.equal a a'
      && List.length qs = List.length ts
      && List.for_all2_exn qs ts ~f:(tta_accepts tta))

let s_rule = (Ident.Tvar "S", ([], RSFD.Term (Ident.Tvar "e")))

let problem ?(rules = [ s_rule ]) ranks ata =
  Problem.RSFD ([], rules, TreeAutomaton.ATA (ranks, ata))

let convert p =
  match AlternatingToTrivial.convert p with
  | Problem.RSFD (_, rules, TreeAutomaton.TTA tta) -> (rules, tta)
  | _ -> failwith "not a trivial automaton"

let exact name ranks ata =
  let leaf = fst (List.find_exn ranks ~f:(fun (_, n) -> n = 0)) in
  let rules = [ (Ident.Tvar "S", ([], RSFD.Term (Ident.Tvar leaf))) ] in
  let _, tta = convert (problem ~rules ranks ata) in
  let ts = trees ranks 3 in
  List.iter ata ~f:(fun (q, _) ->
      check
        (sprintf "%s: state %s accepts the same trees" name q)
        (List.for_all ts ~f:(fun t ->
             Bool.equal (ata_accepts ata q t) (tta_accepts tta q t))));
  tta

let refuses name p ~mentions =
  match AlternatingToTrivial.convert p with
  | _ -> check (name ^ ": refused") false
  | exception Failure msg ->
      check
        (sprintf "%s: message names %S (got %S)" name mentions msg)
        (String.is_substring msg ~substring:mentions)

let () =
  let ranks = [ ("f", 2); ("g", 1); ("e", 0); ("d", 0) ] in
  (* a disjunct leaving a child free, [true], [false], a missing transition *)
  let ata =
    [
      ( "q0",
        [
          ("f", [ [ (1, "q1") ]; [ (2, "q1"); (1, "q0") ] ]);
          ("g", [ [] ]);
          ("e", []);
        ] );
      ("q1", [ ("d", [ [] ]); ("g", [ [ (1, "q1") ] ]) ]);
    ]
  in
  let tta = exact "free child" ranks ata in
  let top =
    List.find_map tta ~f:(fun (q, _) ->
        if List.mem [ "q0"; "q1" ] q ~equal:String.equal then None else Some q)
  in
  check "free child: one fresh state" (Option.is_some top);
  let top = Option.value_exn top in
  check "free child: the fresh state is no input name"
    (not
       (List.mem
          [ "q0"; "q1"; "f"; "g"; "e"; "d"; "S" ]
          top ~equal:String.equal));
  check "free child: q0 f has one transition per disjunct"
    (List.equal
       (fun (a, qs) (a', qs') ->
         String.equal a a' && List.equal String.equal qs qs')
       (List.filter (List.Assoc.find_exn ~equal:String.equal tta "q0")
          ~f:(fun (a, _) -> String.equal a "f"))
       [ ("f", [ "q0"; "q1" ]); ("f", [ "q1"; top ]) ]);
  check "true: the all-universal transition"
    (List.mem (List.Assoc.find_exn ~equal:String.equal tta "q0") ("g", [ top ])
       ~equal:(fun (a, qs) (a', qs') ->
         String.equal a a' && List.equal String.equal qs qs'));
  check "false: no transition"
    (not
       (List.exists (List.Assoc.find_exn ~equal:String.equal tta "q0")
          ~f:(fun (a, _) -> String.equal a "e")));
  check "the universal state reads every terminal at its rank"
    (List.equal
       (fun (a, qs) (a', qs') ->
         String.equal a a' && List.equal String.equal qs qs')
       (List.Assoc.find_exn ~equal:String.equal tta top)
       (List.map ranks ~f:(fun (a, n) -> (a, List.init n ~f:(fun _ -> top)))));
  (* the boolean part of an effect program's specification *)
  let bool_ranks =
    [ ("tt", 0); ("ff", 0); ("not", 1); ("and", 2); ("or", 2); ("if", 3) ]
  in
  let bool_ata =
    [
      ( "q0",
        [
          ("if", [ [ (1, "qT"); (2, "q0") ]; [ (1, "qF"); (3, "q0") ] ]);
          ("tt", [ [] ]);
          ("ff", [ [] ]);
        ] );
      ( "qT",
        [
          ("tt", [ [] ]);
          ("ff", []);
          ("not", [ [ (1, "qF") ] ]);
          ("and", [ [ (1, "qT"); (2, "qT") ] ]);
          ("or", [ [ (1, "qT") ]; [ (2, "qT") ] ]);
        ] );
      ( "qF",
        [
          ("ff", [ [] ]);
          ("not", [ [ (1, "qT") ] ]);
          ("and", [ [ (1, "qF") ]; [ (2, "qF") ] ]);
          ("or", [ [ (1, "qF"); (2, "qF") ] ]);
        ] );
    ]
  in
  ignore (exact "booleans" bool_ranks bool_ata : TTA.trs);
  (* an initial state without transitions stays first *)
  let _, tta =
    convert (problem ranks [ ("q0", [ ("e", []) ]); ("q1", [ ("d", [ [] ]) ]) ])
  in
  check "no transition from the initial state: it stays first"
    (match tta with
    | ("q0", [ (a, []) ]) :: _ ->
        not (List.mem [ "f"; "g"; "e"; "d"; "q0"; "q1" ] a ~equal:String.equal)
    | _ -> false);
  (* refusals *)
  refuses "two states on one child"
    (problem ranks [ ("q0", [ ("f", [ [ (1, "q1"); (1, "q2") ] ]) ]) ])
    ~mentions:"q0 f -> (1,q1) /\\ (1,q2).";
  refuses "a child beyond the rank"
    (problem ranks [ ("q0", [ ("g", [ [ (2, "q0") ] ]) ]) ])
    ~mentions:"names child 2 of g";
  refuses "a terminal without a rank"
    (problem
       ~rules:[ (Ident.Tvar "S", ([], RSFD.Term (Ident.Tvar "h"))) ]
       ranks
       [ ("q0", [ ("e", [ [] ]) ]) ])
    ~mentions:"terminal h";
  (* eta-expansion, and a parameter spelled as a terminal *)
  let x = Ident.Tvar "x" and k = Ident.Tvar "k" in
  let rules =
    [
      ( Ident.Tvar "S",
        ( [],
          RSFD.apps (RSFD.Nonterm (Ident.Tvar "F"))
            [ RSFD.Term (Ident.Tvar "e"); RSFD.Term (Ident.Tvar "d") ] ) );
      ( Ident.Tvar "F",
        ([ x ], RSFD.App (RSFD.Term (Ident.Tvar "f"), RSFD.Var x)) );
      ( Ident.Tvar "G",
        ([ k ], RSFD.App (RSFD.Term k, RSFD.Term (Ident.Tvar "e"))) );
    ]
  in
  let rules', _ =
    convert (problem ~rules ranks [ ("q0", [ ("f", [ [] ]) ]) ])
  in
  check "eta: F gains one parameter"
    (match List.Assoc.find ~equal:Ident.tvar_equal rules' (Ident.Tvar "F") with
    | Some ([ _; y ], RSFD.App (RSFD.App (RSFD.Term _, RSFD.Var _), RSFD.Var y'))
      ->
        Ident.tvar_equal y y'
        && not
             (List.mem
                [ "x"; "k"; "S"; "F"; "G"; "f"; "g"; "e"; "d"; "q0" ]
                (Ident.name_of_tvar y) ~equal:String.equal)
    | _ -> false);
  check "eta: S and G unchanged"
    (List.for_all [ "S"; "G" ] ~f:(fun n ->
         match
           ( List.Assoc.find ~equal:Ident.tvar_equal rules' (Ident.Tvar n),
             List.Assoc.find ~equal:Ident.tvar_equal rules (Ident.Tvar n) )
         with
         | Some (xs', _), Some (xs, _) -> List.length xs' = List.length xs
         | _ -> false));
  (* nondeterministic_pair *)
  let nd =
    [
      ("q0", [ ("g", [ "q1" ]) ]);
      ("q1", [ ("f", [ "q1"; "q2" ]); ("b", []); ("f", [ "q2"; "q1" ]) ]);
      ("q2", [ ("a", []) ]);
    ]
  in
  check "nondeterministic_pair: names the state and terminal"
    (match TTA.nondeterministic_pair nd with
    | Some (q, a) -> String.equal q "q1" && String.equal a "f"
    | None -> false);
  let det =
    [
      ("q0", [ ("f", [ "q1"; "q2" ]); ("g", [ "q1" ]) ]);
      ("q1", [ ("b", []) ]);
      ("q2", [ ("a", []) ]);
    ]
  in
  check "nondeterministic_pair: none on a deterministic automaton"
    (Option.is_none (TTA.nondeterministic_pair det));
  (* a disjunction becomes two transitions for one state and terminal; a
     conjunction stays one *)
  let ranks2 = [ ("h", 2); ("c", 0) ] in
  let rules2 = [ (Ident.Tvar "S", ([], RSFD.Term (Ident.Tvar "c"))) ] in
  let tta_of ata = snd (convert (problem ~rules:rules2 ranks2 ata)) in
  check "nondeterministic_pair: a translated disjunction is nondeterministic"
    (match
       TTA.nondeterministic_pair
         (tta_of [ ("p", [ ("h", [ [ (1, "p") ]; [ (2, "p") ] ]); ("c", [ [] ]) ]) ])
     with
    | Some (q, a) -> String.equal q "p" && String.equal a "h"
    | None -> false);
  check "nondeterministic_pair: a translated conjunction is deterministic"
    (Option.is_none
       (TTA.nondeterministic_pair
          (tta_of [ ("p", [ ("h", [ [ (1, "p"); (2, "p") ] ]); ("c", [ [] ]) ]) ])));
  printf "%d checks, %d failures\n" !checks !failures;
  if !failures > 0 then exit 1
