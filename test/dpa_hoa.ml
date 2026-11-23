(* Does the parity automaton CoAR reads from Spot accept exactly the words its
   LTL formula holds on?

   [OmegaAutomata.Dpa] reads the HOA Spot prints for a deterministic min-even
   parity automaton and converts colours to the translation's priorities.  A
   wrong reading (an edge attached to the wrong state, a label mis-parsed, the
   colour shift off by one, so that accepting and rejecting swap) would make
   every QFL system built from it compute the probability of a different
   property, with nothing downstream able to notice.

   Checks: (1) a fixed HOA text reads to the expected states, priorities and
   successors; (2) a text outside the subset (transition-based colours, max
   parity) is refused; (3) for eight formulas over three events, Spot's
   automaton is deterministic and complete on the event letters, and on 300
   random ultimately periodic words each its verdict equals the formula's
   value computed directly on the word.  (3) needs Spot's [ltl2tgba] in the
   current directory or on PATH; without it the run says so and fails.

   Run with:  dune build test/dpa_hoa.exe && ./_build/default/test/dpa_hoa.exe *)

open Core
module Dpa = OmegaAutomata.Dpa

let checks = ref 0
let failures = ref 0

let check name ok =
  incr checks;
  if not ok then (
    incr failures;
    printf "FAIL %s\n" name)

let fixed =
  {|HOA: v1
name: "F(GFb | G!a)"
States: 3
Start: 0
AP: 2 "b" "a"
acc-name: parity min even 3
Acceptance: 3 Inf(0) | (Fin(1) & Inf(2))
properties: trans-labels explicit-labels state-acc colored complete
properties: deterministic stutter-invariant
--BODY--
State: 0 {0}
[0] 0
[!0&1] 1
[!0&!1] 2
State: 1 {1}
[0] 0
[!0&1] 1
[!0&!1] 2
State: 2 {2}
[0] 0
[!0&1] 1
[!0&!1] 2
--END--|}

(* LTL over events: at each position exactly one event holds *)
type ltl =
  | A of string
  | Neg of ltl
  | Conj of ltl * ltl
  | Disj of ltl * ltl
  | X of ltl
  | Fin of ltl
  | Glob of ltl
  | Until of ltl * ltl

let rec str = function
  | A a -> a
  | Neg f -> sprintf "!(%s)" (str f)
  | Conj (f, g) -> sprintf "(%s) & (%s)" (str f) (str g)
  | Disj (f, g) -> sprintf "(%s) | (%s)" (str f) (str g)
  | X f -> sprintf "X(%s)" (str f)
  | Fin f -> sprintf "F(%s)" (str f)
  | Glob f -> sprintf "G(%s)" (str f)
  | Until (f, g) -> sprintf "(%s) U (%s)" (str f) (str g)

(* the value at position [i] of the lasso [word] whose loop starts at [l];
   every path from a position revisits a position within [n] steps *)
let rec holds word l i f =
  let n = Array.length word in
  let succ j = if j + 1 < n then j + 1 else l in
  let path i =
    List.init (n + 1) ~f:Fn.id
    |> List.folding_map ~init:i ~f:(fun j _ -> (succ j, j))
  in
  match f with
  | A a -> String.equal word.(i) a
  | Neg f -> not (holds word l i f)
  | Conj (f, g) -> holds word l i f && holds word l i g
  | Disj (f, g) -> holds word l i f || holds word l i g
  | X f -> holds word l (succ i) f
  | Fin f -> List.exists (path i) ~f:(fun j -> holds word l j f)
  | Glob f -> List.for_all (path i) ~f:(fun j -> holds word l j f)
  | Until (f, g) ->
      let rec go = function
        | [] -> false
        | j :: rest -> holds word l j g || (holds word l j f && go rest)
      in
      go (path i)

(* the automaton's verdict on the lasso: run to a repeated (state, position in
   the loop) and read the least priority on the cycle *)
let accepts dpa word l =
  let n = Array.length word in
  let seen = Hashtbl.Poly.create () in
  let rec run q i k trace =
    match Hashtbl.find seen (q, i) with
    | Some k0 ->
        let cycle = List.filteri (List.rev trace) ~f:(fun j _ -> j >= k0) in
        let m = List.fold cycle ~init:Int.max_value ~f:Int.min in
        m % 2 = 0
    | None ->
        Hashtbl.set seen ~key:(q, i) ~data:k;
        let q' = Dpa.step dpa q word.(i) in
        let i' = if i + 1 < n then i + 1 else l in
        run q' i' (k + 1) (dpa.priority.(q) :: trace)
  in
  run dpa.initial 0 0 []

let events = [ "a"; "b"; "c" ]

let formulas =
  [
    Glob (Fin (A "a"));
    Fin (Glob (A "b"));
    Disj (Neg (Glob (Fin (A "a"))), Glob (Fin (A "b")));
    Until (Neg (A "b"), A "c");
    Glob (Disj (Neg (A "a"), X (A "b")));
    Conj (Glob (Fin (A "a")), Fin (Glob (Neg (A "c"))));
    Disj (Fin (Glob (A "a")), Glob (Fin (A "c")));
    X (X (A "a"));
  ]

let () =
  (match Dpa.of_hoa fixed with
  | dpa ->
      check "fixed: states" (dpa.states = 3 && dpa.initial = 0);
      check "fixed: priorities"
        (Array.equal Int.equal dpa.priority [| 2; 3; 4 |]);
      check "fixed: b goes to 0" (Dpa.step dpa 2 "b" = 0);
      check "fixed: a goes to 1" (Dpa.step dpa 0 "a" = 1);
      check "fixed: other event goes to 2" (Dpa.step dpa 1 "c" = 2)
  | exception Dpa.Refused r -> check ("fixed refused: " ^ r) false);
  (* a cycle of uncoloured states only: with one colour under min even, a run
     that never sees colour 0 is rejected, so the state's priority must be odd *)
  (match
     Dpa.of_hoa
       "HOA: v1\n\
        States: 1\n\
        Start: 0\n\
        AP: 1 \"a\"\n\
        acc-name: parity min even 1\n\
        Acceptance: 1 Inf(0)\n\
        --BODY--\n\
        State: 0\n\
        [t] 0\n\
        --END--"
   with
  | dpa ->
      check "uncoloured cycle rejects" (dpa.priority.(0) % 2 = 1);
      check "uncoloured cycle rejects (run)" (not (accepts dpa [| "a" |] 0))
  | exception Dpa.Refused r -> check ("uncoloured refused: " ^ r) false);
  let refused name text =
    check ("refused: " ^ name)
      (match Dpa.of_hoa text with
      | _ -> false
      | exception Dpa.Refused _ -> true)
  in
  refused "max parity"
    (String.substr_replace_all fixed ~pattern:"parity min even"
       ~with_:"parity max even");
  refused "transition colour"
    (String.substr_replace_all fixed ~pattern:"[0] 0\n[!0&1] 1\nState: 2"
       ~with_:"[0] 0 {1}\n[!0&1] 1\nState: 2"
    |> String.substr_replace_first ~pattern:"[!0&!1] 2\n--END--"
         ~with_:"[!0&!1] 2 {0}\n--END--");
  Random.init 20261107;
  List.iter formulas ~f:(fun f ->
      match Dpa.of_ltl (str f) with
      | exception Dpa.Refused r -> check (sprintf "%s: %s" (str f) r) false
      | dpa ->
          (match Dpa.check_events dpa events with
          | () -> check (str f ^ ": deterministic and complete") true
          | exception Dpa.Refused r -> check (str f ^ ": " ^ r) false);
          for _ = 1 to 300 do
            let n = 1 + Random.int 6 in
            let word =
              Array.init n ~f:(fun _ -> List.nth_exn events (Random.int 3))
            in
            let l = Random.int n in
            let expected = holds word l 0 f in
            let got = accepts dpa word l in
            check
              (sprintf "%s on %s loop %d: formula %b, automaton %b" (str f)
                 (String.concat ~sep:"" (Array.to_list word))
                 l expected got)
              (Bool.equal expected got)
          done);
  printf "%d checks, %d failures\n" !checks !failures;
  if !failures > 0 then exit 1
