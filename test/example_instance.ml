(* Where a parametric example is grounded, and what the choice of point costs.

   An example over parameters means [forall p. cond(p) => +-P(t(p))], so
   grounding it at ANY point yields a consequence of it: the choice is sound
   whichever way it goes and cannot be tested for soundness.  What it decides is
   whether the instance says anything.  The default point does not read [cond]
   at all -- an integer parameter becomes 0 -- so where the condition constrains
   that parameter the point lands outside the region the example is about and
   the instance is [false => +-P(t)], which constrains nothing.

   That matters because of who consumes it: four numeric qualifier domains and
   both sample-based generators build their half-spaces out of exactly these
   instantiated argument tuples, so every example whose condition the default
   point misses hands them the SAME tuple, and a half-space family fitted to a
   set of identical points separates none of them.

   No input can state any of this.  A benchmark records a problem, and these are
   properties of the point chosen while turning one example into data for a
   learner -- a step with no verdict of its own, three modules below anything a
   file mentions.  So the atoms are built here.

   What is checked is the contract the chooser owes its caller, which is the
   only part that can be got wrong silently:

     * the point it returns satisfies the condition -- a chooser that returns
       any point at all is sound, and one that returns a point the condition
       rejects is indistinguishable from no chooser;
     * its substitution covers EVERY parameter, including one the condition does
       not mention.  A model need not bind a don't-care, and a substitution that
       misses one leaves the instance non-ground, which is the one thing
       instantiation exists to produce;
     * an unsatisfiable condition yields no point rather than an arbitrary one,
       since there is nothing to be right about there;
     * and, end to end, a parametric atom whose condition the default point
       rejects comes back GROUND with the chooser and PARAMETRIC without it.
       That last is the yield claim itself, and it is why the first three are
       worth holding.

   Build and run with
     dune build test/example_instance.exe && ./_build/default/test/example_instance.exe *)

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

let id = Some 0
let fenv = Map.Poly.empty

(* one parameter the condition constrains and one it says nothing about, so a
   substitution that covers only what a model happens to bind is visibly short *)
let p = Ident.Tvar "p"
let q = Ident.Tvar "q"
let tp = Term.mk_var p T_int.SInt
let tq = Term.mk_var q T_int.SInt
let params = Map.Poly.of_alist_exn [ (p, T_int.SInt); (q, T_int.SInt) ]

(* [p > 5], which the default point (0) does not satisfy *)
let cond = Formula.gt tp (T_int.mk_int (Z.of_int 5))
let unsat_cond = Formula.and_of [ cond; Formula.leq tp (T_int.mk_int Z.zero) ]

let holds_at sub phi =
  try Evaluator.eval (Evaluator.simplify (Formula.subst sub phi))
  with _ -> false

let () =
  print_endline "=== the chooser's contract";
  (match PCSatCommon.ExampleInstance.chooser ~id fenv params cond with
  | None -> check "a satisfiable condition yields a point" false
  | Some sub ->
      check "a satisfiable condition yields a point" true;
      check "the point satisfies the condition" (holds_at sub cond);
      check "the substitution covers every parameter"
        (Map.Poly.for_alli params ~f:(fun ~key ~data:_ -> Map.Poly.mem sub key));
      check "including the one the condition does not mention"
        (Map.Poly.mem sub q));

  check "an unsatisfiable condition yields no point"
    (Option.is_none
    @@ PCSatCommon.ExampleInstance.chooser ~id fenv params unsat_cond);

  check "a condition over no parameters yields no point"
    (Option.is_none
    @@ PCSatCommon.ExampleInstance.chooser ~id fenv Map.Poly.empty
         (Formula.mk_true ()));

  print_endline "\n=== end to end: does the atom come back ground";
  let target = (Ident.Pvar "P", [ T_int.SInt; T_int.SInt ]) in
  let atom = ExAtom.PPApp (((params, cond), (target, [ tp; tq ]))) in
  let is_ground = function ExAtom.PApp _ -> true | _ -> false in
  check "without a chooser the default point leaves it parametric"
    (not @@ is_ground (ExAtom.instantiate atom));
  let sat_point = PCSatCommon.ExampleInstance.chooser ~id fenv in
  check "with one it comes back ground"
    (is_ground (ExAtom.instantiate_gen ~sat_point atom));

  (* the counter is what an ordinary run is read through, so it has to move *)
  print_endline "\n=== the exposure counter";
  ExAtom.clear_instantiation_counts ();
  ignore (ExAtom.instantiate atom : ExAtom.t);
  let grounded, vacuous = ExAtom.instantiation_counts () in
  check "one grounding is counted" (grounded = 1);
  check "and it is counted as one the condition rejects" (vacuous = 1);
  ExAtom.clear_instantiation_counts ();
  ignore (ExAtom.instantiate_gen ~sat_point atom : ExAtom.t);
  let _, vacuous = ExAtom.instantiation_counts () in
  check "a chosen point is not counted as rejected" (vacuous = 0);

  print_endline "\n=== concurrent grounding accounting";
  ExAtom.clear_instantiation_counts ();
  let grounding_domains =
    List.init 8 ~f:(fun _ ->
        Domain.spawn (fun () ->
            for _ = 1 to 10_000 do
              ignore (ExAtom.instantiate atom : ExAtom.t)
            done))
  in
  List.iter grounding_domains ~f:Domain.join;
  let grounded, vacuous = ExAtom.instantiation_counts () in
  check "parallel groundings retain one coherent exact census"
    (grounded = 80_000 && vacuous = 80_000);

  print_endline "\n=== concurrent chooser accounting";
  PCSatCommon.ExampleInstance.clear_counts ();
  let s = Ident.Tvar "s" in
  let refused_cond =
    Formula.mk_forall [ (s, T_seq.SSeq T_int.SInt) ] (Formula.mk_true ())
  in
  let workers = 8 in
  let per_worker = 10_000 in
  let domains =
    List.init workers ~f:(fun _ ->
        Domain.spawn (fun () ->
            for _ = 1 to per_worker do
              ignore
                (PCSatCommon.ExampleInstance.chooser ~id fenv params
                   refused_cond)
            done))
  in
  List.iter domains ~f:Domain.join;
  let asked, found, refused = PCSatCommon.ExampleInstance.counts () in
  check "parallel refused queries lose no counts"
    (asked = 0 && found = 0 && refused = workers * per_worker);

  printf "\n%d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
