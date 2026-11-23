(* Shared endpoint witnesses must exist on both sides of every paired interval.
   Compare the set implementation against finite bit-mask membership, then
   check candidate search and multi-interval rejection. *)
open Core
open Ast
open Ast.LogicOld

let checks = ref 0
let failures = ref 0

let check label condition =
  incr checks;
  if not condition then (
    incr failures;
    if !failures <= 12 then printf "FAILED: %s\n" label)

let term i = T_real.mk_real (Q.of_int i)

let endpoints mask =
  Set.Poly.of_list
    (List.filter_map [ 0; 1; 2 ] ~f:(fun i ->
         if mask land (1 lsl i) = 0 then None else Some (term i)))

let interval lower upper = (endpoints lower, endpoints upper)
let model i = Map.Poly.singleton (Ident.Tvar "edge_marker") (term i)

let () =
  for a = 1 to 7 do
    for b = 1 to 7 do
      for c = 1 to 7 do
        for d = 1 to 7 do
          let expected = a land c <> 0 && b land d <> 0 in
          let got =
            Generator.find_same [ interval a b ] [ (model 0, [ interval c d ]) ]
          in
          check "finite endpoint intersection admits exactly shared witnesses"
            (Bool.equal expected (Option.is_some got));
          match got with
          | None -> ()
          | Some (_, [ (lower, upper) ]) ->
              check "lower witnesses agree with independent bit membership"
                (List.for_all [ 0; 1; 2 ] ~f:(fun i ->
                     Bool.equal
                       (Set.mem lower (term i))
                       (a land c land (1 lsl i) <> 0)));
              check "upper witnesses agree with independent bit membership"
                (List.for_all [ 0; 1; 2 ] ~f:(fun i ->
                     Bool.equal
                       (Set.mem upper (term i))
                       (b land d land (1 lsl i) <> 0)))
          | Some _ -> check "single interval retains its shape" false
        done
      done
    done
  done;
  let wanted = [ interval 1 2 ] in
  let rejected = (model 0, [ interval 4 2 ]) in
  let accepted = (model 1, [ interval 1 2 ]) in
  check "skip an incompatible candidate and retain the later valid model"
    (match Generator.find_same wanted [ rejected; accepted ] with
    | Some (m, _) -> (
        match Map.Poly.find m (Ident.Tvar "edge_marker") with
        | Some value ->
            Q.equal (Value.real_of (Evaluator.eval_term value)) Q.one
        | None -> false)
    | None -> false);
  check "reject incompatible later interval without returning a partial match"
    (Option.is_none
       (Generator.find_same
          [ interval 1 2; interval 2 4 ]
          [ (model 0, [ interval 1 2; interval 1 4 ]) ]));
  check "reject incompatible earlier interval"
    (Option.is_none
       (Generator.find_same
          [ interval 1 2; interval 2 4 ]
          [ (model 0, [ interval 4 2; interval 2 4 ]) ]));
  check "interval counts must agree"
    (Option.is_none (Generator.find_same wanted [ (model 0, []) ]));
  check "valid multiple intervals retain witnesses on every endpoint"
    (match
       Generator.find_same
         [ interval 1 2; interval 2 4 ]
         [ (model 0, [ interval 1 2; interval 2 4 ]) ]
     with
    | Some (_, pairs) ->
        List.length pairs = 2
        && List.for_all pairs ~f:(fun (l, u) ->
            not (Set.is_empty l || Set.is_empty u))
    | None -> false);
  (* Actual bounds from y <= x under y ~ Uniform(0,3): clipping changes the
     upper active term between x=1 and x=4, while x=1 and x=2 share it. *)
  let draw = Ident.Tvar "generator_draw" in
  let limit = Ident.Tvar "generator_limit" in
  let y = Term.mk_var draw T_real.SReal in
  let x = Term.mk_var limit T_real.SReal in
  let phi =
    Formula.mk_atom
      (Normalizer.normalize_atom (Formula.to_atom (Formula.leq y x)))
  in
  let at n = Map.Poly.singleton limit (term n) in
  let bounds n = Generator.lb_and_ub (at n) draw phi (term 0) (term 3) in
  let low = bounds 1 and high = bounds 4 and middle = bounds 2 in
  check "source-generated low probability is one third"
    (Q.equal (Generator.compute_real low (term 0) (term 3)) (Q.of_string "1/3"));
  check "source-generated clipped probability is one"
    (Q.equal (Generator.compute_real high (term 0) (term 3)) Q.one);
  check "clipping changes the upper witness and forbids a shared candidate"
    (Option.is_none (Generator.find_same (snd low) [ high ]));
  check "unclipped source-generated bounds retain a valid shared candidate"
    (Q.equal
       (Generator.compute_real middle (term 0) (term 3))
       (Q.of_string "2/3")
    && Option.is_some (Generator.find_same (snd low) [ middle ]));
  printf "probabilistic_generator_edges: %d checks, %d failed\n%!" !checks
    !failures;
  if !failures <> 0 then exit 1
