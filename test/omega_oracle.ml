(* Does the syntactic translation agree with a probabilistic model checker?

   Random variable-free programs (skip, events, constant-probability choice,
   sequencing, [while true]) are translated with [QFL.OmegaTrans] against
   Spot's parity automaton of each of eight LTL formulas, and the system's
   value is computed by nested iteration over its priority blocks.  The same
   program is written as a PRISM DTMC (a program counter and the last event
   emitted) and Storm computes the probability of the formula relativised to
   the steps that emit an event:
     a          ->  "e_a"
     X f        ->  X (!"event" U ("event" & f'))
     F f        ->  F ("event" & f')
     G f        ->  G ("event" => f')
     f U g      ->  ("event" => f') U ("event" & g')
   evaluated at the first event, together with G F "event": the translation
   counts a run only when it emits infinitely many events.  The two values
   must agree to 1e-6.  This is the corpus's only oracle for the translation
   that does not come from the same reading of the draft.

   Needs Spot's ltl2tgba (./ltl2tgba) and Storm through stormpy: the
   environment variable STORM_PYTHON names a Python with stormpy (2.0.0 from
   PyPI), and STORM_ORACLE the script script/storm/ltl_prob.py; without them
   the test says so and fails.
   Run with:  dune build test/omega_oracle.exe && ./_build/default/test/omega_oracle.exe *)

open Core
open Ast
open Ast.LogicOld
module T = QFL.OmegaTrans
module U = QFL.UnitInterval

let checks = ref 0
let declined = ref 0
let size_a = ref 0
let size_b = ref 0
let failures = ref 0

let check name ok =
  incr checks;
  if not ok then (
    incr failures;
    printf "FAIL %s\n" name)

(** {2 The value of a nullary system by nested iteration} *)

let value (preds : QFL.Pred.t list) main =
  let pvars = Set.Poly.of_list (List.map preds ~f:(fun p -> p.name)) in
  let body =
    Map.Poly.of_alist_exn
      (List.map preds ~f:(fun p -> (p.name, U.of_term pvars p.body)))
  in
  let name_of = function
    | Term.FunApp (FVar (x, _, _), _, _) | Term.Var (x, _, _) -> x
    | t -> failwithf "not an application: %s" (Term.str_of t) ()
  in
  let rec ev env : U.u -> float = function
    | Const q -> Q.to_float q
    | App t -> Map.Poly.find_exn env (name_of t)
    | Comb (ws, q) ->
        List.fold ws ~init:(Q.to_float q) ~f:(fun acc (w, u) ->
            acc +. (Q.to_float w *. ev env u))
    | Ite (c, a, b) ->
        if Formula.is_true (Evaluator.simplify (Formula.of_bool_term c)) then
          ev env a
        else ev env b
    | Opt _ | Integ _ | Draw _ -> failwith "not used here"
  in
  let blocks =
    List.group preds ~break:(fun a b ->
        not (Stdlib.( = ) a.QFL.Pred.kind b.QFL.Pred.kind))
  in
  let rec solve env = function
    | [] -> env
    | (block : QFL.Pred.t list) :: inner ->
        let start =
          match (List.hd_exn block).kind with Predicate.Mu -> 0. | _ -> 1.
        in
        let env =
          ref
            (List.fold block ~init:env ~f:(fun env p ->
                 Map.Poly.set env ~key:p.name ~data:start))
        in
        let stop = ref false and it = ref 0 in
        while (not !stop) && !it < 3000 do
          incr it;
          let full = solve !env inner in
          let next =
            List.fold block ~init:!env ~f:(fun e p ->
                Map.Poly.set e ~key:p.name
                  ~data:(ev full (Map.Poly.find_exn body p.name)))
          in
          stop :=
            List.for_all block ~f:(fun p ->
                Float.( < )
                  (Float.abs
                     (Map.Poly.find_exn next p.name
                     -. Map.Poly.find_exn !env p.name))
                  1e-13);
          env := next
        done;
        solve !env inner
  in
  Map.Poly.find_exn (solve Map.Poly.empty blocks) main

(** {2 Programs} *)

let events = [| "a"; "b"; "c" |]
let tt = Formula.mk_true ()

let rec gen depth : T.stmt =
  let leaf () =
    match Random.int 4 with 0 -> T.Skip | _ -> T.Event events.(Random.int 3)
  in
  if depth = 0 then leaf ()
  else
    match Random.int 6 with
    | 0 | 1 -> T.Seq (gen (depth - 1), gen (depth - 1))
    | 2 ->
        let p = Q.of_ints (1 + Random.int 3) 4 in
        T.Choice (T_real.mk_real p, gen (depth - 1), gen (depth - 1))
    | 3 -> T.While (tt, gen (depth - 1))
    | _ -> leaf ()

(* the PRISM DTMC: node [n] is "done" (absorbing); [ev] is the index of the
   event the step into the state emitted, 0 for a silent step *)
let prism_of (c : T.stmt) =
  let lines = ref [] and next = ref 0 in
  let fresh () =
    let n = !next in
    incr next;
    n
  in
  let ev_idx a =
    match Array.findi events ~f:(fun _ e -> String.equal e a) with
    | Some (i, _) -> i + 1
    | None -> 0
  in
  let edge n alts =
    lines :=
      sprintf "  [] pc=%d -> %s;" n
        (String.concat ~sep:" + "
           (List.map alts ~f:(fun (p, dst, e) ->
                sprintf "%s:(pc'=%d)&(ev'=%d)" p dst e)))
      :: !lines
  in
  (* [build c k]: the entry node of [c], whose exit continues at node [k] *)
  let rec build c k =
    match c with
    | T.Skip ->
        let n = fresh () in
        edge n [ ("1", k, 0) ];
        n
    | Event a ->
        let n = fresh () in
        edge n [ ("1", k, ev_idx a) ];
        n
    | Seq (a, b) -> build a (build b k)
    | Choice (p, a, b) ->
        let n = fresh () in
        let pa = Option.value_exn (U.const_of p) in
        let ea = build a k and eb = build b k in
        edge n
          [ (Q.to_string pa, ea, 0); (Q.to_string (Q.sub Q.one pa), eb, 0) ];
        n
    | While (_, b) ->
        let n = fresh () in
        let eb = build b n in
        edge n [ ("1", eb, 0) ];
        n
    | Assign _ | Uniform _ | Sample _ | If _ -> failwith "not generated"
  in
  let done_ = fresh () in
  edge done_ [ ("1", done_, 0) ];
  let entry = build c done_ in
  sprintf
    "dtmc\n\
     module m\n\
    \  pc : [0..%d] init %d;\n\
    \  ev : [0..%d] init 0;\n\
     %s\n\
     endmodule\n\
     %s\n\
     label \"event\" = ev>0;\n"
    (!next - 1) entry (Array.length events)
    (String.concat ~sep:"\n" (List.rev !lines))
    (String.concat ~sep:"\n"
       (Array.to_list
          (Array.mapi events ~f:(fun i e ->
               sprintf "label \"e_%s\" = ev=%d;" e (i + 1)))))

(** {2 Formulas} *)

type ltl =
  | A of string
  | Neg of ltl
  | Conj of ltl * ltl
  | Disj of ltl * ltl
  | X of ltl
  | Fin of ltl
  | Glob of ltl
  | Until of ltl * ltl

let rec spot = function
  | A a -> a
  | Neg f -> sprintf "!(%s)" (spot f)
  | Conj (f, g) -> sprintf "(%s) & (%s)" (spot f) (spot g)
  | Disj (f, g) -> sprintf "(%s) | (%s)" (spot f) (spot g)
  | X f -> sprintf "X(%s)" (spot f)
  | Fin f -> sprintf "F(%s)" (spot f)
  | Glob f -> sprintf "G(%s)" (spot f)
  | Until (f, g) -> sprintf "(%s) U (%s)" (spot f) (spot g)

let ev = "\"event\""

let rec rel = function
  | A a -> sprintf "\"e_%s\"" a
  | Neg f -> sprintf "!(%s)" (rel f)
  | Conj (f, g) -> sprintf "(%s) & (%s)" (rel f) (rel g)
  | Disj (f, g) -> sprintf "(%s) | (%s)" (rel f) (rel g)
  | X f -> sprintf "X(!%s U (%s & (%s)))" ev ev (rel f)
  | Fin f -> sprintf "F(%s & (%s))" ev (rel f)
  | Glob f -> sprintf "G(!%s | (%s))" ev (rel f)
  | Until (f, g) -> sprintf "(!%s | (%s)) U (%s & (%s))" ev (rel f) ev (rel g)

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

let storm model prop =
  let python = Sys.getenv_exn "STORM_PYTHON" in
  let script = Sys.getenv_exn "STORM_ORACLE" in
  let file = Filename_unix.temp_file "omega_oracle" ".prism" in
  Out_channel.write_all file ~data:model;
  let cmd =
    sprintf "%s -I %s %s %s" python script (Filename.quote file)
      (Filename.quote prop)
  in
  let ic = Core_unix.open_process_in cmd in
  let out = In_channel.input_all ic in
  ignore (Core_unix.close_process_in ic);
  Core_unix.unlink file;
  String.strip out

let () =
  match (Sys.getenv "STORM_PYTHON", Sys.getenv "STORM_ORACLE") with
  | None, _ | _, None ->
      printf "STORM_PYTHON and STORM_ORACLE are not set: no oracle\n";
      exit 1
  | Some _, Some _ ->
      Random.init 20261107;
      let dpas =
        List.map formulas ~f:(fun f -> (f, OmegaAutomata.Dpa.of_ltl (spot f)))
      in
      for i = 1 to 25 do
        let prog = gen 4 in
        let model = prism_of prog in
        List.iter dpas ~f:(fun (f, dpa) ->
            let tr = T.translate ~vars:[] dpa prog in
            let v = value tr.preds tr.main in
            (* translation B, the product over the control graph *)
            let trb =
              QFL.ProductTrans.translate ~vars:[] dpa
                (QFL.ProductTrans.of_stmt prog)
            in
            let vb = value trb.preds trb.main in
            size_a := !size_a + List.length tr.preds;
            size_b := !size_b + List.length trb.preds;
            (let rec loops : T.stmt -> int = function
               | While (_, b) -> 1 + loops b
               | Seq (a, b) | Choice (_, a, b) | If (_, a, b) ->
                   loops a + loops b
               | _ -> 0
             in
             let body_size (ps : QFL.Pred.t list) =
               List.fold ps ~init:0 ~f:(fun acc p -> acc + Term.ast_size p.body)
             in
             printf "SIZE\t%d\t%s\t%d\t%d\t%d\t%d\t%d\t%d\t%d\n" i (spot f)
               (List.length tr.preds) (List.length trb.preds)
               (body_size tr.preds) (body_size trb.preds)
               (Array.length (QFL.ProductTrans.of_stmt prog).nodes)
               (loops prog) dpa.states);
            check
              (sprintf "program %d, %s: translation A %g, translation B %g" i
                 (spot f) v vb)
              (Float.( < ) (Float.abs (v -. vb)) 1e-6);
            let prop =
              sprintf "P=? [ (!%s U (%s & (%s))) & G F %s ]" ev ev (rel f) ev
            in
            match storm model prop with
            (* Storm 1.x/stormpy 2.0 refuses some of the automata it builds
               itself for a formula ("The acceptance given by the Acceptance
               and by the acc-name headers do not match syntactically"): no
               value to compare, counted apart rather than as a disagreement *)
            | s
              when String.is_substring s ~substring:"do not match syntactically"
              ->
                incr declined
            | s when String.is_prefix s ~prefix:"ERROR" ->
                check (sprintf "program %d, %s: storm %s" i (spot f) s) false
            | s ->
                let w = Float.of_string s in
                check
                  (sprintf "program %d, %s: translation %g, storm %g" i (spot f)
                     v w)
                  (Float.( < ) (Float.abs (v -. w)) 1e-6))
      done;
      printf "Storm declined %d (program, formula) pairs\n" !declined;
      printf "equations: translation A %d, translation B %d in total\n" !size_a
        !size_b;
      printf "%d checks, %d failures\n" !checks !failures;
      if !failures > 0 then exit 1
