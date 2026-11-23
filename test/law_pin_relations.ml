(* [SMT.Smtlib2.pin_indexed_relations] replaces a universal relation [r] over [(S Int)] by the
   universal function [f] its own [:law] pins it to -- the conjunct
   [forall x. r(x, f(x)) /\ forall i. r(x, i) => i = f(x)] -- and only then.  Held here, on
   hand-made s-expressions (parse-only, no solver):
   (1) on the pin shape it fires: [r]'s declaration leaves the run, [r] leaves the dependency list,
       every [(r a b)] becomes [(= b (f a))], and [r] occurs nowhere afterwards;
   (2) it does not fire when a dependency set lists [r] without [f], when [r] or [f] is bound by
       a binder, when the pin is only in another function's law, when the law states only the
       inclusion [i = f(x) => r(x, i)], when the sorts do not match, or under the synthesis
       reading with a plain Bool [declare-fun] after the run;
   each case printing FAIL with its name when it does not hold.  Run from anywhere. *)
open Core

let failures = ref 0
let checks = ref 0

let check name b =
  incr checks;
  if not b then (
    incr failures;
    printf "FAIL %s\n%!" name)

let equal_pin (r1, f1) (r2, f2) =
  String.equal r1 r2 && String.equal f1 f2

let sx = Sexp.of_string

let pin =
  "(forall ((x S)) (and (and (>= (F x) 0) (R x (F x))) (forall ((i Int)) (=> (R x i) (= i (F x))))))"

let decl_r = sx "(declare-forall-fun R (S Int) Bool)"
let decl_f = sx "(declare-forall-fun F (S) Int)"
let with_law d law =
  match d with
  | Sexp.List xs -> Sexp.List (xs @ [ Sexp.Atom ":law"; sx law ])
  | _ -> assert false

let clause =
  sx ("(assert (forall ((y S) (j Int)) (=> " ^ pin ^ " (=> (R y j) (p j)))))")

let dep_rf = sx "(declare-dep-exists-fun p (R F) (Int) Bool)"
let dep_r = sx "(declare-dep-exists-fun p (R) (Int) Bool)"

let run_with ?(r_law = pin) ?(f_law = pin) () =
  [ with_law decl_r r_law; with_law decl_f f_law ]

let mentions name sexps =
  let rec go = function
    | Sexp.Atom a -> String.(a = name)
    | Sexp.List xs -> List.exists xs ~f:go
  in
  List.exists sexps ~f:go

let rewrite ?(synthesize = false) ?(run = run_with ()) ?(plain = [ decl_r; decl_f ]) es =
  SMT.Smtlib2.pin_indexed_relations ~synthesize ~run ~plain es

let unchanged name ?synthesize ?run ?plain es =
  let plain0 = Option.value plain ~default:[ decl_r; decl_f ] in
  let plain', es' = rewrite ?synthesize ?run ~plain:plain0 es in
  check (name ^ ": declarations kept")
    (List.equal Sexp.equal plain' plain0);
  check (name ^ ": commands kept") (List.equal Sexp.equal es' es)

let () =
  SMT.Smtlib2.reset_pinned_relations ();
  (* (1) the pin shape *)
  let plain', es' = rewrite [ dep_rf; clause ] in
  check "fires: r's declaration removed" (not (mentions "R" plain'));
  check "fires: f's declaration kept" (mentions "F" plain');
  check "fires: r occurs nowhere" (not (mentions "R" es'));
  check "fires: dependency list is (F)"
    (match es' with
    | Sexp.List [ _; _; deps; _; _ ] :: _ -> Sexp.equal deps (sx "(F)")
    | _ -> false);
  check "fires: (R y j) became (= j (F y))"
    (let rec has = function
       | s when Sexp.equal s (sx "(= j (F y))") -> true
       | Sexp.List xs -> List.exists xs ~f:has
       | Sexp.Atom _ -> false
     in
     List.exists es' ~f:has);
  check "fires: pin recorded for this reading"
    (List.equal equal_pin (SMT.Smtlib2.pinned_relations_here ())
       [ ("R", "F") ]);
  let inherited =
    Domain.join (Domain.spawn SMT.Smtlib2.pinned_relations_here)
  in
  check "fires: child probe inherits this reading's pin"
    (List.equal equal_pin inherited [ ("R", "F") ]);
  SMT.Smtlib2.reset_pinned_relations ();
  check "next reading starts without stale pins"
    (List.is_empty (SMT.Smtlib2.pinned_relations_here ()));
  (* process-wide warning deduplication keeps every concurrent update *)
  Atomic.set SMT.Smtlib2.undeclared_sorts Set.Poly.empty;
  let names = List.init 64 ~f:(sprintf "ConcurrentSort%d") in
  List.map names ~f:(fun name ->
      Domain.spawn (fun () ->
          SMT.Smtlib2.warn_undeclared_sort ~print:(fun _ -> ()) name))
  |> List.iter ~f:Domain.join;
  check "undeclared-sort warnings retain concurrent distinct names"
    (List.for_all names ~f:(Set.mem (Atomic.get SMT.Smtlib2.undeclared_sorts)));
  let printed = Atomic.make 0 in
  List.init 64 ~f:(fun _ ->
      Domain.spawn (fun () ->
          SMT.Smtlib2.warn_undeclared_sort
            ~print:(fun _ -> ignore (Atomic.fetch_and_add printed 1 : int))
            "OneConcurrentSort"))
  |> List.iter ~f:Domain.join;
  check "undeclared-sort warning printed once under concurrency"
    (Atomic.get printed = 1);
  Atomic.set SMT.Smtlib2.several_checks_warned [];
  let files = List.init 64 ~f:(sprintf "concurrent-%d.smt2") in
  List.map files ~f:(fun file ->
      Domain.spawn (fun () ->
          ignore (SMT.Smtlib2.mark_several_checks_warned file : bool)))
  |> List.iter ~f:Domain.join;
  check "several-check warnings retain concurrent filenames"
    (List.for_all files ~f:(fun file ->
         List.mem (Atomic.get SMT.Smtlib2.several_checks_warned) file
           ~equal:String.equal));
  let winners = Atomic.make 0 in
  List.init 64 ~f:(fun _ ->
      Domain.spawn (fun () ->
          if SMT.Smtlib2.mark_several_checks_warned "one.smt2" then
            ignore (Atomic.fetch_and_add winners 1 : int)))
  |> List.iter ~f:Domain.join;
  check "several-check warning has one concurrent winner"
    (Atomic.get winners = 1);
  (* the pin under the rewrite: r(x, f(x)) became (= (F x) (F x)) *)
  check "fires: the pin's membership became an identity"
    (let rec has = function
       | s when Sexp.equal s (sx "(= (F x) (F x))") -> true
       | Sexp.List xs -> List.exists xs ~f:has
       | Sexp.Atom _ -> false
     in
     List.exists es' ~f:has);
  (* (2) the refusals *)
  unchanged "dependency set lists r without f" [ dep_r; clause ];
  unchanged "r bound by a binder"
    [ dep_rf; clause; sx "(assert (forall ((R Int)) (> R 0)))" ];
  unchanged "f bound by a let"
    [ dep_rf; clause; sx "(assert (let ((F 1)) (> F 0)))" ];
  unchanged "pin only in f's law" ~run:(run_with ~r_law:"(forall ((z S)) true)" ())
    [ dep_rf; clause ];
  unchanged "only the inclusion i = f(x) => r(x, i)"
    ~run:
      (run_with
         ~r_law:
           "(forall ((x S)) (and (R x (F x)) (forall ((i Int)) (=> (= i (F x)) (R x i)))))"
         ())
    [ dep_rf; clause ];
  unchanged "f over another sort"
    ~plain:[ decl_r; sx "(declare-forall-fun F (T) Int)" ]
    [ dep_rf; clause ];
  unchanged "synthesis reading with a plain Bool declare-fun" ~synthesize:true
    [ dep_rf; clause; sx "(declare-fun q (Int) Bool)" ];
  printf "law_pin_relations: %d checks, %d failures: %s\n" !checks !failures
    (if !failures = 0 then "ok" else "FAILED");
  if !failures > 0 then exit 1
