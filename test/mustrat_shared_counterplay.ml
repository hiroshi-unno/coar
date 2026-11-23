(* Do the readings of a counter-play that decide MuStrat's bounded re-ask
   ([MuStrat.CounterPlay.Make]'s [play_exceeds], [play_outliers],
   [isolated_outlier]), and the one the refutation validator reads
   ([derivation_roots], with [VerdictValidation.walk_distinct]), read a derivation whose steps are shared as a DAG in
   time linear in its distinct steps, and give the answers the per-path
   reading gives?

   A derivation is an [mp]/[hyper-res] proof term, and a step used by several
   later steps is one physical term.  The ground split derives counter-plays
   whose unfolding as a tree is astronomically larger than the DAG (one had
   about 2 * 10^12 tree nodes over 1,305 distinct steps), so a reader that
   walks path by path never returns, and a run that only had to decide
   whether to ask one more question spent its whole time limit there.

   Checked:
   - a chain of N steps, each with the previous step as both premises (2^N
     paths), every step an atom of an opponent key: [play_exceeds] and
     [play_outliers] return, and within a second, at N = 200;
   - their answers equal those of a per-path reference on a small chain
     (N = 8), for bounds below, between and above the values played, as sets
     (multiplicity is the per-path reading's only difference, and
     [isolated_outlier] asks for existence);
   - [isolated_outlier] fires on a choice above every value of its state and
     not on one below, or on a choice made at no state;
   - a mutant reader that walks path by path (the reading before the repair)
     is run on N = 22 under a step counter and is caught by exceeding the
     count the linear reading needs by a factor of more than 1000;
   - the refutation validator's reading ([derivation_roots]): N = 200 is
     read within a second into 200 distinct nodes, a step's two uses are one
     physical node, and on N = 1 and N = 8, with and without the top atom an
     unknown, the roots equal the per-path build's as trees (order and
     multiplicity included); a step whose conclusion is not an atom raises
     the per-path build's [Reject]; the per-path build is caught on N = 22
     as above;
   - [VerdictValidation.walk_distinct] visits each distinct node once, in the
     per-path post-order with repeats dropped, and stops at the first
     [Error].

   Build and run with
     dune build test/mustrat_shared_counterplay.exe && ./_build/default/test/mustrat_shared_counterplay.exe *)
open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let expect what b =
  if b then (
    incr ok;
    print_endline ("ok    " ^ what))
  else (
    incr bad;
    print_endline ("VIOLATION  " ^ what))

let config =
  match Yojson.Safe.from_file "./config/solver/mustrat.json" with
  | `List [ `String _; obj ] -> (
      match MuStrat.Config.of_yojson obj with
      | Ok cfg -> cfg
      | Error msg -> failwith ("mustrat.json does not load: " ^ msg))
  | _ -> failwith "mustrat.json is not a pair"

module CP = MuStrat.CounterPlay.Make (struct
  let config = config
  let print ?id:_ _ = ()
end)

let sb = T_bool.SBool

let fapp name ts =
  Term.mk_fvar_app (Ident.Tvar name) (List.map ts ~f:(fun _ -> sb)) sb ts

let fterm phi = T_bool.of_formula phi
let int n = T_int.mk_int (Z.of_int n)

(* the conclusion [K(state, choice)] of an opponent key, or [P(state)] *)
let atom pname args =
  Formula.mk_atom
    (Atom.mk_pvar_app (Ident.Pvar pname)
       (List.map args ~f:(fun _ -> T_int.SInt))
       args)

let asserted phi = fapp "asserted" [ fterm phi ]

(* step [k] of the chain concludes [K(state k, choice k)] from the previous
   step used twice; step 0 has no premise *)
let chain ~n ~state ~choice =
  let rec go k =
    let con = atom "K" [ int (state k); int (choice k) ] in
    let premises =
      if k = 0 then []
      else
        let p = go (k - 1) in
        [ p; p ]
    in
    fapp "hyper-res"
      ((asserted (Formula.mk_true ()) :: premises) @ [ fterm con ])
  in
  let top = go (n - 1) in
  Formula.eq
    (fapp "mp" [ top; asserted (Formula.mk_true ()); fterm (atom "Q" []) ])
    (int 0)

let is_opponent n = String.equal n "K"

(* the per-path reading the repair replaced, with a step counter *)
let steps = ref 0

let path_outliers ~bound cex =
  let lits_of args =
    List.filter_map args ~f:(fun t ->
        if T_int.is_int t then Some (Z.abs (T_int.let_int t)) else None)
  in
  let max_of = List.max_elt ~compare:Z.compare in
  let rec go hres =
    incr steps;
    let _, hress, con = CP.let_hyper_res hres in
    (match con with
      | Formula.Atom (Atom.App (Predicate.Var (Ident.Pvar name, _), args, _), _)
        when is_opponent name -> (
          match List.rev args with
          | t :: rest when T_int.is_int t ->
              let r = Z.abs (T_int.let_int t) in
              if Z.gt r bound then [ (r, max_of (lits_of rest)) ] else []
          | _ -> [])
      | _ -> [])
    @ List.concat_map hress ~f:go
  in
  let hres, _, _ = CP.let_mp cex in
  go hres

(* the per-path build of [derivation_roots] the repair replaced, with the
   same step counter *)
let path_roots ~unknowns cex =
  let atom_of con =
    match con with
    | Formula.Atom (Atom.App (Predicate.Var (pvar, _), args, _), _) ->
        Some (pvar, args)
    | _ -> None
  in
  let rec vnode hres =
    incr steps;
    let _, hress, con = CP.let_hyper_res hres in
    match atom_of con with
    | Some (pvar, args) ->
        { MuStrat.VerdictValidation.pvar; args;
          children = List.map hress ~f:vnode }
    | None ->
        raise
          (MuStrat.VerdictValidation.Reject
             "a derivation step whose conclusion is not a predicate \
              application")
  in
  let hres, _, _ = CP.let_mp cex in
  let _, hress, con = CP.let_hyper_res hres in
  match atom_of con with
  | Some (pvar, _) when Set.mem unknowns pvar -> [ vnode hres ]
  | _ -> List.map hress ~f:vnode

let as_set l = List.dedup_and_sort l ~compare:[%compare: Z.t * Z.t option]

let () =
  let state k = k and choice k = if k = 5 then 1000 else k + 1 in
  (* linear time on 2^200 paths *)
  let big = chain ~n:200 ~state ~choice in
  let t0 = Stdlib.Sys.time () in
  let ex = CP.play_exceeds ~is_opponent ~bound:(Z.of_int 999) big in
  let os = CP.play_outliers ~is_opponent ~bound:(Z.of_int 300) big in
  let secs = Stdlib.Sys.time () -. t0 in
  expect
    (sprintf "N=200 (2^200 paths) read in %.3f s < 1 s" secs)
    Float.(secs < 1.);
  expect "N=200: play_exceeds sees the choice 1000 above 999" ex;
  expect "N=200: play_outliers finds exactly the one choice 1000 at state 5"
    (List.equal [%equal: Z.t * Z.t option] (as_set os)
       [ (Z.of_int 1000, Some (Z.of_int 5)) ]);
  expect "N=200: isolated_outlier fires" (CP.isolated_outlier os);
  expect "N=200: play_exceeds false above every choice"
    (not (CP.play_exceeds ~is_opponent ~bound:(Z.of_int 1000) big));
  (* agreement with the per-path reading *)
  let small = chain ~n:8 ~state ~choice in
  List.iter [ 0; 3; 6; 7; 8; 999; 1000 ] ~f:(fun b ->
      let bound = Z.of_int b in
      let lin = as_set (CP.play_outliers ~is_opponent ~bound small) in
      let ref_ = as_set (path_outliers ~bound small) in
      expect
        (sprintf "N=8 bound %d: outliers equal the per-path reading" b)
        (List.equal [%equal: Z.t * Z.t option] lin ref_);
      expect
        (sprintf "N=8 bound %d: play_exceeds iff an outlier exists" b)
        (Bool.equal
           (CP.play_exceeds ~is_opponent ~bound small)
           (not (List.is_empty ref_)));
      expect
        (sprintf "N=8 bound %d: isolated_outlier agrees" b)
        (Bool.equal (CP.isolated_outlier lin) (CP.isolated_outlier ref_)));
  (* isolated_outlier's condition *)
  let z = Z.of_int in
  expect "a choice above its state's values is isolated"
    (CP.isolated_outlier [ (z 9, Some (z 2)) ]);
  expect "a choice not above its state's values is not"
    (not (CP.isolated_outlier [ (z 2, Some (z 9)) ]));
  expect "a choice made at no state is not"
    (not (CP.isolated_outlier [ (z 9, None) ]));
  (* the mutant: the per-path reading on N = 22 *)
  let mid = chain ~n:22 ~state ~choice in
  steps := 0;
  ignore (path_outliers ~bound:(Z.of_int 300) mid : (Z.t * Z.t option) list);
  expect
    (sprintf "mutant (per-path) caught: %d steps for 22 distinct" !steps)
    (!steps > 22 * 1000);
  (* derivation_roots: the refutation validator's reading *)
  let module V = MuStrat.VerdictValidation in
  let k_only = Set.Poly.singleton (Ident.Pvar "K") in
  let none = Set.Poly.empty in
  let t0 = Stdlib.Sys.time () in
  let roots_big = CP.derivation_roots ~unknowns:k_only big in
  let secs = Stdlib.Sys.time () -. t0 in
  expect
    (sprintf "derivation_roots: N=200 (2^200 paths) read in %.3f s < 1 s" secs)
    Float.(secs < 1.);
  let distinct roots =
    let seen = V.NodeTbl.create 16 in
    let rec go n =
      if not (V.NodeTbl.mem seen n) then (
        V.NodeTbl.replace seen n ();
        List.iter n.V.children ~f:go)
    in
    List.iter roots ~f:go;
    V.NodeTbl.length seen
  in
  expect "derivation_roots: N=200 gives one root and 200 distinct nodes"
    (List.length roots_big = 1 && distinct roots_big = 200);
  expect "derivation_roots: a step's two uses are one physical node"
    (match roots_big with
    | [ { V.children = [ a; b ]; _ } ] -> phys_equal a b
    | _ -> false);
  let roots_q = CP.derivation_roots ~unknowns:none big in
  expect
    "derivation_roots: a top atom not an unknown gives its premises, the \
     shared one twice"
    (match roots_q with [ a; b ] -> phys_equal a b | _ -> false);
  (* agreement with the per-path build, as trees, order and multiplicity
     included *)
  let rec render n =
    sprintf "%s(%s)[%s]" (Ident.name_of_pvar n.V.pvar)
      (String.concat ~sep:"," (List.map n.V.args ~f:Term.str_of))
      (String.concat ~sep:";" (List.map n.V.children ~f:render))
  in
  let render_roots rs = String.concat ~sep:" | " (List.map rs ~f:render) in
  List.iter [ (1, "K unknown", k_only); (1, "no unknown", none);
              (8, "K unknown", k_only); (8, "no unknown", none) ]
    ~f:(fun (n, what, unknowns) ->
      let d = chain ~n ~state ~choice in
      let lin = render_roots (CP.derivation_roots ~unknowns d) in
      let ref_ = render_roots (path_roots ~unknowns d) in
      expect
        (sprintf "derivation_roots N=%d %s: equals the per-path build (%d chars)"
           n what (String.length lin))
        (String.equal lin ref_));
  (* the raise on a step whose conclusion is not an atom, shared or not *)
  let bad_cex =
    let leaf =
      fapp "hyper-res"
        [ asserted (Formula.mk_true ()); fterm (Formula.mk_true ()) ]
    in
    let top =
      fapp "hyper-res"
        [ asserted (Formula.mk_true ()); leaf; leaf;
          fterm (atom "K" [ int 0; int 0 ]) ]
    in
    Formula.eq
      (fapp "mp" [ top; asserted (Formula.mk_true ()); fterm (atom "Q" []) ])
      (int 0)
  in
  let outcome f =
    match f () with
    | (_ : V.node list) -> "ok"
    | exception V.Reject r -> "Reject " ^ r
  in
  let lin_o = outcome (fun () -> CP.derivation_roots ~unknowns:k_only bad_cex) in
  let ref_o = outcome (fun () -> path_roots ~unknowns:k_only bad_cex) in
  expect
    (sprintf "derivation_roots: the same Reject as the per-path build (%s)" lin_o)
    (String.equal lin_o ref_o && String.is_prefix lin_o ~prefix:"Reject");
  (* the mutant: the per-path build on N = 22 *)
  steps := 0;
  ignore (path_roots ~unknowns:k_only mid : V.node list);
  expect
    (sprintf "derivation_roots mutant (per-path) caught: %d steps for 22 distinct"
       !steps)
    (!steps > 22 * 1000);
  (* walk_distinct: each distinct node visited once, in first-occurrence
     post-order, against the per-path post-order *)
  (* a node's own atom: [render] reads the subtree path by path *)
  let atom_str n =
    sprintf "%s(%s)" (Ident.name_of_pvar n.V.pvar)
      (String.concat ~sep:"," (List.map n.V.args ~f:Term.str_of))
  in
  let visits = ref [] in
  let visit n =
    visits := atom_str n :: !visits;
    Ok ()
  in
  let small_roots = CP.derivation_roots ~unknowns:none small in
  visits := [];
  let r = V.walk_distinct ~visit small_roots in
  let lin_v = List.rev !visits in
  let rec per_path n =
    List.concat_map n.V.children ~f:per_path @ [ atom_str n ]
  in
  let ref_v =
    List.fold (List.concat_map small_roots ~f:per_path) ~init:([], [])
      ~f:(fun (seen, acc) x ->
        if List.mem seen x ~equal:String.equal then (seen, acc)
        else (x :: seen, x :: acc))
    |> snd |> List.rev
  in
  expect
    (sprintf "walk_distinct N=8: %d visits, the per-path post-order deduplicated"
       (List.length lin_v))
    (Result.is_ok r && List.equal String.equal lin_v ref_v
     && List.length lin_v = 7);
  visits := [];
  let r = V.walk_distinct ~visit roots_q in
  expect
    (sprintf "walk_distinct N=200: %d visits" (List.length !visits))
    (Result.is_ok r && List.length !visits = 199);
  (* stopping at the first Error, as the per-path walk does *)
  let count = ref 0 in
  let r =
    V.walk_distinct small_roots ~visit:(fun _ ->
        incr count;
        if !count = 3 then Error "third" else Ok ())
  in
  expect "walk_distinct stops at the first Error"
    (match r with Error "third" -> !count = 3 | _ -> false);
  printf "%d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
