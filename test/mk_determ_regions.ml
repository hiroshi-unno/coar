(* Are the symbolic labels of MuStrat's guard alternative
   [refine_labels = Labels_regions] what they claim to be?

   A copy's label region is the model-based projection, onto the key's
   parameter around the copy's point, of the symbolic play: the weakened
   refinement formula with every copy's result equated to the term it plays
   at its own arguments.  A key's decision list puts each term under the
   disjunction of its copies' regions and is used only when it gives every
   copy its value at its own point.

   What is checked:
   - on random small games (one opponent move [u], copies at [u + c_j],
     random linear formulas, each copy playing a term [x + d] or a constant),
     against enumeration: every region holds at its copy's point, mentions
     only the parameter, and every integer position it admits in a window is
     the copy's position in a play the symbolic play makes true (the
     position determines [u], so the check is exact);
   - mutant: the region projected from the play with the copy's own result
     left free (its term not equated) admits a position the symbolic play
     makes false on some case, and the check above catches it;
   - [MkDetermRegions.choose] against enumeration of the orders: it answers
     exactly when some order's decision list meets the point condition, and
     its list then gives every copy its value;
   - through the selection ([SkolemTerms.solve] with [~label_regions:true]):
     two copies at free positions that need different terms get one valid
     definition guarded by regions (not by points), and two copies at
     constant points that need different values get a valid guarded one. *)

open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let fail what =
  incr bad;
  print_endline ("VIOLATION  " ^ what)

let pass what =
  incr ok;
  print_endline ("ok    " ^ what)

let tv s = Ident.Tvar s
let pv s = Ident.Pvar s
let isort = Logic.IntTerm.SInt
let v s = Term.mk_var (tv s) T_int.SInt
let i n = T_int.mk_int (Z.of_int n)

let rand_atom rng vars =
  let coeff () = Random.State.int rng 5 - 2 in
  let lhs =
    T_int.mk_sum (T_int.zero ())
      (List.map vars ~f:(fun x -> T_int.mk_mul (i (coeff ())) (v x)))
  in
  let c = i (Random.State.int rng 9 - 4) in
  match Random.State.int rng 3 with
  | 0 -> Formula.leq lhs c
  | 1 -> Formula.geq lhs c
  | _ -> Formula.neq lhs c

let rec rand_formula rng vars depth =
  if depth = 0 || Random.State.int rng 3 = 0 then rand_atom rng vars
  else
    let l =
      List.init (2 + Random.State.int rng 2) ~f:(fun _ ->
          rand_formula rng vars (depth - 1))
    in
    if Random.State.bool rng then Formula.and_of l else Formula.or_of l

let eval_env env phi =
  try Evaluator.eval ~env phi
  with exn when not (Common.Timer.is_async exn) -> false

let ienv l =
  Map.Poly.of_alist_exn (List.map l ~f:(fun (x, n) -> (tv x, Value.Int (Z.of_int n))))

(* one random game: copies [j] at [u + c_j] playing [x + d_j] or [e_j];
   [pure] over [u] and the results *)
let random_cases () =
  let rng = Random.State.make [| 20261031; 51 |] in
  let regions = ref 0 and cases = ref 0 and mutant_caught = ref false in
  let violations = ref 0 in
  for case = 1 to 200 do
    let n = 1 + Random.State.int rng 3 in
    let ys = List.init n ~f:(fun j -> sprintf "y_%d" j) in
    let offs = List.init n ~f:(fun _ -> Random.State.int rng 5 - 2) in
    let plays =
      List.init n ~f:(fun _ ->
          if Random.State.bool rng then `Shift (Random.State.int rng 5 - 2)
          else `Const (Random.State.int rng 7 - 3))
    in
    let pure = rand_formula rng ("u" :: ys) 2 in
    let arg j = T_int.mk_add (v "u") (i (List.nth_exn offs j)) in
    let body j x =
      match List.nth_exn plays j with
      | `Shift d -> T_int.mk_add x (i d)
      | `Const e -> i e
    in
    let eqs except =
      List.filter_mapi ys ~f:(fun j y ->
          if Option.equal Int.equal (Some j) except then None else Some (Formula.eq (v y) (body j (arg j))))
    in
    let psi = Formula.and_of (pure :: eqs None) in
    (* the play at [u]: the results the copies' terms give *)
    let play_env u =
      ienv
        (("u", u)
        :: List.mapi ys ~f:(fun j y ->
               let off = List.nth_exn offs j in
               ( y,
                 match List.nth_exn plays j with
                 | `Shift d -> u + off + d
                 | `Const e -> e )))
    in
    match List.find (List.init 13 ~f:(fun k -> k - 6)) ~f:(fun u -> eval_env (play_env u) psi) with
    | None -> ()
    | Some u0 ->
        incr cases;
        let env = play_env u0 in
        List.iteri ys ~f:(fun j _ ->
            let xs = [ (tv "x", T_int.SInt) ] in
            let check ~label ~psi_used ~is_mutant =
              match MuStrat.MkDetermRegions.label_region ~env ~psi:psi_used ~xs ~args:[ arg j ] with
              | None -> ()
              | Some r ->
                  if not is_mutant then incr regions;
                  let holds x = eval_env (ienv [ ("x", x) ]) r in
                  let p = u0 + List.nth_exn offs j in
                  let bad_point = (not is_mutant) && not (holds p) in
                  let bad_vars =
                    (not is_mutant)
                    && not (Set.is_subset (Formula.fvs_of r) ~of_:(Set.Poly.singleton (tv "x")))
                  in
                  let bad_pos =
                    List.find (List.init 25 ~f:(fun k -> k - 12)) ~f:(fun x ->
                        holds x && not (eval_env (play_env (x - List.nth_exn offs j)) psi))
                  in
                  if is_mutant then (if Option.is_some bad_pos then mutant_caught := true)
                  else if bad_point || bad_vars || Option.is_some bad_pos then (
                    incr violations;
                    fail
                      (sprintf "case %d copy %d (%s): region %s%s%s%s" case j label
                         (Formula.str_of r)
                         (if bad_point then "; not at the point" else "")
                         (if bad_vars then "; other variables" else "")
                         (match bad_pos with
                         | Some x -> sprintf "; admits x = %d where the play is false" x
                         | None -> "")))
            in
            check ~label:"region" ~psi_used:psi ~is_mutant:false;
            check ~label:"mutant"
              ~psi_used:(Formula.and_of (pure :: eqs (Some j)))
              ~is_mutant:true)
  done;
  if !violations = 0 then
    pass
      (sprintf "%d label regions on %d random games: at the point, over the parameter, every admitted position a winning play"
         !regions !cases);
  if !mutant_caught then pass "mutant (the copy's own result left free) caught"
  else fail "mutant (the copy's own result left free) not caught"

(* [choose] against every order *)
let choose_cases () =
  let rng = Random.State.make [| 7; 20261031 |] in
  let xs = [ (tv "x", T_int.SInt) ] in
  let checked = ref 0 and violations = ref 0 in
  for case = 1 to 300 do
    let m = 2 + Random.State.int rng 3 in
    let branches =
      List.init m ~f:(fun _ ->
          let g = rand_formula rng [ "x" ] 1 in
          let t =
            if Random.State.bool rng then T_int.mk_add (v "x") (i (Random.State.int rng 5 - 2))
            else i (Random.State.int rng 7 - 3)
          in
          (g, t))
    in
    let copies =
      List.init (1 + Random.State.int rng 4) ~f:(fun _ ->
          let p = Random.State.int rng 9 - 4 in
          let _, t = List.nth_exn branches (Random.State.int rng m) in
          ( [ Value.Int (Z.of_int p) ],
            Evaluator.eval_term ~env:(ienv [ ("x", p) ]) t ))
    in
    let meets d =
      List.for_all copies ~f:(fun (pt, value) ->
          let p = match pt with [ Value.Int z ] -> Z.to_int z | _ -> assert false in
          try
            Q.equal (Value.cast_real_of (Evaluator.eval_term ~env:(ienv [ ("x", p) ]) d)) (Value.cast_real_of value)
          with exn when not (Common.Timer.is_async exn) -> false)
    in
    let some_order =
      List.exists (MuStrat.MkDetermRegions.permutations branches) ~f:(fun o ->
          match MuStrat.MkDetermRegions.decision_list o with
          | Some d -> meets d
          | None -> false)
    in
    incr checked;
    match MuStrat.MkDetermRegions.choose ~xs ~copies branches with
    | Some (d, _) when meets d && some_order -> ()
    | None when not some_order -> ()
    | Some _ ->
        incr violations;
        fail (sprintf "choose case %d: an answer that misses a copy's value" case)
    | None ->
        incr violations;
        fail (sprintf "choose case %d: no answer though some order meets the point condition" case)
  done;
  if !violations = 0 then
    pass (sprintf "%d random decision lists: an answer iff some order meets the point condition" !checked)

(* -- through the selection -- *)

let problem ~vars ~phi ~copies =
  let consts = List.map vars ~f:(fun s -> ("C_" ^ s, s)) in
  let skolem_lits =
    List.map consts ~f:(fun (c, s) ->
        Formula.mk_neg @@ Formula.mk_atom
        @@ Atom.mk_pvar_app (pv c) [ T_int.SInt ] [ Term.mk_var (tv s) T_int.SInt ])
  in
  let names = List.mapi copies ~f:(fun j _ -> sprintf "K$%d" (j + 1)) in
  let key_atoms =
    List.map2_exn names copies ~f:(fun name (a, r) ->
        Formula.mk_atom @@ Atom.mk_pvar_app (pv name) [ T_int.SInt; T_int.SInt ] [ a; r ])
  in
  let body = Formula.or_of (skolem_lits @ [ Formula.and_of (phi :: key_atoms) ]) in
  let uni_senv = Map.Poly.of_alist_exn (List.map vars ~f:(fun s -> (tv s, isort))) in
  let fsort n = Logic.Sort.mk_fun (List.init n ~f:(fun _ -> isort) @ [ Logic.BoolTerm.SBool ]) in
  let senv =
    Map.Poly.of_alist_exn
      (List.map names ~f:(fun n -> (tv n, fsort 2))
      @ List.map consts ~f:(fun (c, _) -> (tv c, fsort 1)))
  in
  let params = PCSP.Params.make ~kind_map:(Map.Poly.map senv ~f:(fun _ -> Kind.FN)) senv in
  ( List.map names ~f:tv,
    PCSP.Problem.normalize
    @@ PCSP.Problem.of_formulas ~params
         (Set.Poly.singleton (uni_senv, Logic.ExtTerm.of_old_formula body)) )

let origin_of x =
  if String.is_prefix (Ident.name_of_tvar x) ~prefix:"K$" then Some (tv "K") else None

let valid pfwcsp sol =
  Set.for_all (PCSP.Problem.formulas_of pfwcsp) ~f:(fun (uni_senv, phi) ->
      let phi = Logic.ExtTerm.to_old_fml Map.Poly.empty uni_senv @@ Logic.ExtTerm.subst sol phi in
      match Z3Smt.Z3interface.check_valid ~timeout:(Some 5000) ~id:None (LogicOld.get_fenv ()) phi with
      | `Valid -> true
      | _ -> false)

let forward p =
  match PCSP.ForwardPropagate.solve p with
  | Ok (PCSP.Problem.Sat s) -> Some s
  | _ -> None

let notes_str notes =
  String.concat ~sep:" | " @@ List.map notes ~f:(fun (k, w) -> Ident.name_of_tvar k ^ ": " ^ w)

let region_combined notes =
  List.exists notes ~f:(fun (_, w) -> String.is_substring w ~substring:"under region guards")

let case ~name ~vars ~phi ~copies ~want_regions =
  let keys, p = problem ~vars ~phi ~copies in
  match MuStrat.SkolemTerms.solve ~origin_of ~labels:forward ~label_regions:true p with
  | exception MuStrat.SkolemTerms.Shape_mismatch r -> fail (sprintf "%s: no solution (%s)" name r)
  | sol, _, notes ->
      let fns = List.map keys ~f:(Map.Poly.find_exn sol) in
      let f0 = List.hd_exn fns in
      let one = List.for_all fns ~f:(fun f -> Stdlib.(f = f0)) in
      if valid p sol && one && ((not want_regions) || region_combined notes) then
        pass (sprintf "%s: valid, one definition [%s]" name (notes_str notes))
      else
        fail
          (sprintf "%s: valid %b, one definition %b, region-combined %b [%s]" name (valid p sol) one
             (region_combined notes) (notes_str notes))

let () =
  random_cases ();
  choose_cases ();
  (* x1 >= 3 needs the identity, x2 <= 0 needs 5: regions x >= 3 and x <= 0 *)
  case ~name:"two free positions needing different terms" ~vars:[ "x1"; "x2"; "r1"; "r2" ]
    ~phi:
      (Formula.and_of
         [ Formula.geq (v "x1") (i 3); Formula.eq (v "r1") (v "x1"); Formula.leq (v "x2") (i 0);
           Formula.eq (v "r2") (i 5) ])
    ~copies:[ (v "x1", v "r1"); (v "x2", v "r2") ]
    ~want_regions:true;
  case ~name:"two constant points needing different values" ~vars:[ "r1"; "r2" ]
    ~phi:(Formula.and_of [ Formula.eq (v "r1") (i 0); Formula.eq (v "r2") (i 5) ])
    ~copies:[ (i 0, v "r1"); (i 1, v "r2") ]
    ~want_regions:true;
  case ~name:"two copies one term serves" ~vars:[ "r1"; "r2" ]
    ~phi:(Formula.and_of [ Formula.geq (v "r1") (i 0); Formula.geq (v "r2") (i 0) ])
    ~copies:[ (i 0, v "r1"); (i 1, v "r2") ]
    ~want_regions:false;
  printf "%d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
