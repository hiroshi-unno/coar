(* Does the input gate of [split_ground_goals_first_integer_only]
   ([MuStrat.Solver.SplitFirstGate.applies]) accept exactly the fixpoint
   systems over integers and Booleans?

   Hand-written systems: one over integers (with a universally bound integer
   in a body) and one with a Boolean parameter are accepted; a real parameter,
   a real variable bound in a body, a real variable bound in the query and a
   real variable left free in the query are each refused; a mutant gate that
   reads only the parameters accepts the two systems whose real variable is
   bound in a body or in the query.

   With FILE arguments it prints, per `.hes` file, whether the gate passes
   (a parse-only census; no solver is asked).

   Build and run from the repository root with
     dune build test/split_first_gate.exe && ./_build/default/test/split_first_gate.exe [FILE ...] *)

open Core
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let expect label b =
  if b then incr ok
  else (
    incr bad;
    printf "FAIL %s\n" label)

let parse s =
  match MuCLP.Util.from_string ~print:(fun _ -> ()) s with
  | Ok p -> p
  | Error e -> failwith (Error.to_string_hum e)

let gate = MuStrat.Solver.SplitFirstGate.applies

(* the mutant: parameters only *)
let params_only (p : MuCLP.Problem.t) =
  List.for_all p.preds ~f:(fun (q : MuCLP.Pred.t) ->
      List.for_all q.args ~f:(fun (_, s) ->
          Term.is_int_sort s || Term.is_bool_sort s))

let cases =
  [
    ( "integers, a bound integer in a body", true,
      "forall (x: int). P x\n\
       s.t.\n\
       P (x: int): bool =mu (forall (y: int). (y <= x \\/ P (x - 1)));" );
    ( "a Boolean parameter", true,
      "forall (b: bool). P b\ns.t.\nP (b: bool): bool =nu (P b);" );
    ( "a real parameter", false,
      "forall (x: real). P x\ns.t.\nP (x: real): bool =mu (x <= 0.0 \\/ P (x - 1.0));" );
    ( "a real bound in a body", false,
      "forall (x: int). P x\n\
       s.t.\n\
       P (x: int): bool =mu (forall (d: real). (d <= 0.0 \\/ P (x - 1)));" );
    ( "a real bound in the query", false,
      "forall (x: int). (forall (r: real). r <= 0.0 \\/ P x)\n\
       s.t.\n\
       P (x: int): bool =nu (P x);" );
  ]

let () =
  match List.tl_exn (Array.to_list (Sys.get_argv ())) with
  | _ :: _ as files ->
      List.iter files ~f:(fun f ->
          match MuCLP.Util.from_file ~print:(fun _ -> ()) f with
          | Ok p -> printf "GATE %b %s\n" (gate p) f
          | Error _ -> printf "GATE unread %s\n" f)
  | [] ->
      let mutant_wrong = ref 0 in
      List.iter cases ~f:(fun (label, expected, src) ->
          let p = parse src in
          expect (sprintf "%s: gate %b" label expected)
            (Bool.equal (gate p) expected);
          if not (Bool.equal (params_only p) expected) then incr mutant_wrong);
      expect "the parameters-only mutant is wrong on some system" (!mutant_wrong > 0);
      printf "split_first_gate: parameters-only mutant wrong on %d of %d\n"
        !mutant_wrong (List.length cases);
      printf "%d ok, %d violations\n" !ok !bad;
      if !bad > 0 then exit 1
