(* Does the conversion's sort environment come out the same from its caches?

   [Logic.ExtTerm.sort_senv_of exi_senv uni_senv] is the environment the
   conversion to the first-order representation asks a subterm's sort in at
   each [ite] and each [Bool] equality: the unknowns' environment, the ordinary
   variables over it ([Map.force_merge], which fails on one name bound at two
   different sorts) and the defined functions' sorts that neither shadows.  It
   keeps the defined functions' converted sorts and the unknowns' environment
   with them per domain, keyed physically on the two maps, where
   [sort_senv_of_rebuilt] -- the definition -- converts and merges everything
   on every call.  The property held here is that the two give equal maps
   (binding for binding) and raise in the same cases, for random environments
   with shadowing in every direction, across a change of either cached map, on
   a second domain, and when a defined function's sort cannot be converted.

   Build and run with
     dune build test/sort_senv_cache.exe && ./_build/default/test/sort_senv_cache.exe *)

open Core
open Ast
module E = Logic.ExtTerm

let checks = ref 0
let failures = ref 0

let check name ok =
  incr checks;
  if not ok then (
    incr failures;
    printf "FAIL %s\n%!" name)

let outcome f =
  match f () with
  | m -> Ok (Map.Poly.to_alist m)
  | exception Failure msg -> Error msg

(* equal maps compared as sorted association lists; sorts by polymorphic
   equality, none of them holding a closure *)
let same a b =
  match (a, b) with
  | Ok a, Ok b -> Stdlib.(a = b)
  | Error a, Error b -> String.equal a b
  | _ -> false

let old_sorts =
  LogicOld.
    [|
      T_int.SInt;
      T_bool.SBool;
      T_real.SReal;
      T_array.SArray (T_int.SInt, T_int.SInt);
      T_seq.SSeq T_int.SInt;
    |]

let rand_sort () = old_sorts.(Random.int (Array.length old_sorts))
let name i = Ident.Tvar (sprintf "v%d" i)

let rand_fenv n =
  Map.Poly.of_alist_reduce ~f:(fun a _ -> a)
  @@ List.init n ~f:(fun _ ->
      let k = Random.int 40 in
      let params =
        List.init (Random.int 3) ~f:(fun j ->
            (Ident.Tvar (sprintf "p%d" j), rand_sort ()))
      in
      let sret = rand_sort () in
      ( name k,
        ( params,
          sret,
          LogicOld.T_int.zero (),
          Random.bool (),
          LogicOld.Formula.mk_true () ) ))

let rand_senv n =
  Map.Poly.of_alist_reduce ~f:(fun a _ -> a)
  @@ List.init n ~f:(fun _ ->
      (name (Random.int 40), E.of_old_sort (rand_sort ())))

(* asked twice: the second answer comes from the last-answer record when the
   first call returned, and must still be the definition's *)
let compare_once ~tag exi uni =
  let expected = outcome (fun () -> E.sort_senv_of_rebuilt exi uni) in
  check tag (same (outcome (fun () -> E.sort_senv_of exi uni)) expected);
  check (tag ^ " (again)")
    (same (outcome (fun () -> E.sort_senv_of exi uni)) expected)

let () =
  Random.init 20261002;
  let saved = LogicOld.get_fenv () in
  (* random environments, the cached maps changing now and then *)
  let fenv = ref (rand_fenv 20) in
  let exi = ref (rand_senv 15) in
  LogicOld.set_fenv !fenv;
  for i = 1 to 3000 do
    if i % 97 = 0 then (
      fenv := rand_fenv (Random.int 30);
      LogicOld.set_fenv !fenv);
    if i % 31 = 0 then exi := rand_senv (Random.int 20);
    (* an ordinary environment drawn independently conflicts with the
       unknowns' one now and then (a raise), and one restricted to the
       unknowns' bindings or to fresh names never does *)
    let uni =
      match i % 3 with
      | 0 -> rand_senv (Random.int 10)
      | 1 -> Map.Poly.filter !exi ~f:(fun _ -> Random.bool ())
      | _ ->
          Map.Poly.of_alist_reduce ~f:(fun a _ -> a)
          @@ List.init (Random.int 6) ~f:(fun _ ->
              (name (40 + Random.int 40), E.of_old_sort (rand_sort ())))
    in
    compare_once ~tag:(sprintf "random %d" i) !exi uni
  done;
  (* the same calls on a second domain, whose caches start empty *)
  let d =
    Stdlib.Domain.spawn (fun () ->
        let ok = ref true in
        for _ = 1 to 200 do
          let uni = rand_senv (Random.int 10) in
          if
            not
              (same
                 (outcome (fun () -> E.sort_senv_of !exi uni))
                 (outcome (fun () -> E.sort_senv_of_rebuilt !exi uni)))
          then ok := false
        done;
        !ok)
  in
  check "second domain" (Stdlib.Domain.join d);
  (* a defined function shadowed by an ordinary variable and by an unknown *)
  let f = name 1 and g = name 2 in
  LogicOld.set_fenv
    (Map.Poly.of_alist_exn
       [
         (f, ([], LogicOld.T_int.SInt, LogicOld.T_int.zero (), false,
              LogicOld.Formula.mk_true ()));
         (g, ([], LogicOld.T_int.SInt, LogicOld.T_int.zero (), false,
              LogicOld.Formula.mk_true ()));
       ]);
  let exi1 = Map.Poly.singleton f Logic.BoolTerm.SBool in
  let uni1 = Map.Poly.singleton g Logic.BoolTerm.SBool in
  compare_once ~tag:"shadowing" exi1 uni1;
  check "shadowing keeps the unknown's sort"
    (Stdlib.( = )
       (Map.Poly.find (E.sort_senv_of exi1 uni1) f)
       (Some Logic.BoolTerm.SBool));
  check "shadowing keeps the variable's sort"
    (Stdlib.( = )
       (Map.Poly.find (E.sort_senv_of exi1 uni1) g)
       (Some Logic.BoolTerm.SBool));
  (* a conflict between the two caller environments raises in both *)
  let uni_conflict = Map.Poly.singleton f Logic.IntTerm.SInt in
  check "conflict raises"
    (Result.is_error (outcome (fun () -> E.sort_senv_of exi1 uni_conflict)));
  compare_once ~tag:"conflict" exi1 uni_conflict;
  (* a defined function's sort that does not convert: the definition raises
     only where the function is not shadowed, and so must the cache *)
  let bad = name 3 in
  (match
     (* an extensible-variant sort the bridge has no case for *)
     let module M = struct
       type LogicOld.Sort.t += Probe
     end in
     M.Probe
   with
  | probe ->
      LogicOld.set_fenv
        (Map.Poly.of_alist_exn
           [
             (bad, ([], probe, LogicOld.T_int.zero (), false,
                    LogicOld.Formula.mk_true ()));
           ]);
      let raises_rebuilt =
        match E.sort_senv_of_rebuilt Map.Poly.empty Map.Poly.empty with
        | _ -> false
        | exception exn_ when not (Common.Timer.is_async exn_) -> true
      in
      let raises_cached =
        match E.sort_senv_of Map.Poly.empty Map.Poly.empty with
        | _ -> false
        | exception exn_ when not (Common.Timer.is_async exn_) -> true
      in
      check "unconvertible sort: both raise or neither"
        (Bool.equal raises_rebuilt raises_cached);
      let shadow = Map.Poly.singleton bad Logic.IntTerm.SInt in
      check "unconvertible but shadowed: same map"
        (same
           (outcome (fun () -> E.sort_senv_of shadow Map.Poly.empty))
           (outcome (fun () -> E.sort_senv_of_rebuilt shadow Map.Poly.empty))));
  LogicOld.set_fenv saved;
  printf "sort_senv_cache: %d of %d ok\n" (!checks - !failures) !checks;
  if !failures > 0 then exit 1
