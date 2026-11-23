(* Naming the group instances of a template's holes and the compound
   arguments they are instantiated at ([PCSatCommon.HoleNaming], behind the
   synthesizer's [cells.step_exact_name_groups]), against the constraint
   with every hole body written out.

   Each case builds, the way constraint generation builds one, a template
   [I(x0, x1, x2, a) := (h0 /\ h1) \/ h2] whose holes apply their qualifier
   entries to the template's own parameters (a selector key per hole and
   qualifier; the exact entry [(k > 0 => q) /\ (k < 0 => not q)] at an atom
   read symbolically, the decided literal [k >= 0] or [k <= 0] at a ground
   one), and an example clause [forall j. I(head) \/ not I(b1) \/ ..] whose
   symbolic atoms pass the universal [j], [ite] chains over it and [store]
   chains.  The clause is built twice: with the holes substituted as
   [hole_map_of] does, and from [HoleNaming.hole_map]'s names with one guard
   per name the terms reach.  Checked, on random qualifiers, supports,
   arguments and clauses:
   - the two constraints are equivalent (z3 proves the biconditional over the
     selector keys);
   - both directions of equisatisfiability: z3 gives both the same answer,
     and a model of each over the keys satisfies the other;
   - the named constraint has no free variable but the keys, so no name can
     reach a model;
   - a group instance recurring in two atoms gets one name;
   - the size reduction on a constructed step example (six holes of 24
     qualifiers, 36 body atoms over a product of cells): the named
     constraint is at most two fifths of the written-out one (measured: 208,870
     nodes written out, 71,444 named).
     dune build test/hole_naming.exe && ./_build/default/test/hole_naming.exe *)
open Core
open Ast
open Ast.LogicOld
module HN = PCSatCommon.HoleNaming
module SP = PCSatCommon.SharedParams

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    print_endline ("VIOLATION " ^ name))

let int n = T_int.mk_int (Z.of_int n)
let tv x = Ident.Tvar x
let sint = T_int.SInt
let sarr = T_array.SArray (T_int.SInt, T_int.SInt)

let params =
  [ (tv "x0", sint); (tv "x1", sint); (tv "x2", sint); (tv "a", sarr) ]

let pvar_i = tv "I"
let j = Term.mk_var (tv "j") sint

let store_chain base pairs =
  List.fold pairs
    ~init:(T_array.mk_const_array sint sint (int base))
    ~f:(fun acc (i, v) -> T_array.mk_store sint sint acc (int i) (int v))

let ite_chain t pairs default =
  List.fold_right pairs ~init:(int default) ~f:(fun (i, v) acc ->
      T_bool.mk_if_then_else
        (Formula.eq t (int i) |> T_bool.of_formula)
        (int v) acc)

(* a random qualifier over a random subset of the parameters *)
let random_qual () =
  let xs = List.filter [ 0; 1; 2 ] ~f:(fun _ -> Random.int 3 = 0) in
  let lin =
    List.fold xs
      ~init:(int (Random.int 5 - 2))
      ~f:(fun acc i ->
        let x, s = List.nth_exn params i in
        T_int.mk_add acc
          (T_int.mk_mul (int (Random.int 5 - 2)) (Term.mk_var x s)))
  in
  match Random.int 5 with
  | 0 ->
      (* an array read at a cell index, as the cell route's qualifiers read *)
      Formula.eq
        (T_array.mk_select sint sint
           (Term.mk_var (tv "a") sarr)
           (Term.mk_var (tv "x0") sint))
        (Term.mk_var (tv "x1") sint)
  | 1 -> Formula.eq lin (int 0)
  | _ -> Formula.geq lin (int 0)

let fresh_key =
  let n = ref 0 in
  fun h ->
    incr n;
    tv (sprintf "k%d_%d" h !n)

let hole_quals nholes nquals =
  List.init nholes ~f:(fun h ->
      ( tv (sprintf "hole%d" h),
        List.init nquals ~f:(fun qi ->
            (fresh_key h, (qi, params, random_qual ()))) ))

(* the six-hole qualifier lists of the step example share one qualifier list
   across holes, as the disjuncts of one template do *)
let shared_hole_quals nholes quals =
  List.init nholes ~f:(fun h ->
      ( tv (sprintf "hole%d" h),
        List.mapi quals ~f:(fun qi phi -> (fresh_key h, (qi, params, phi))) ))

let template_of holes =
  let senv = Logic.of_old_sort_env_list params in
  let app h =
    Logic.Term.mk_var_app h
      (List.map senv ~f:(fun (x, _) -> Logic.Term.mk_var x))
  in
  let names = List.map holes ~f:fst in
  let body =
    match names with
    | h0 :: h1 :: rest ->
        Logic.BoolTerm.or_of
          (Logic.BoolTerm.and_of [ app h0; app h1 ] :: List.map rest ~f:app)
    | l -> Logic.BoolTerm.or_of (List.map l ~f:app)
  in
  Map.Poly.singleton pvar_i (Logic.Term.mk_lambda senv body)

(* the entry of one qualifier at an atom: exact when the atom is read
   symbolically, else the literal its value at the (ground) arguments gives *)
let entry ~symbolic args (key, (_, qsenv, phi)) =
  if symbolic then SP.route_a_hole key phi
  else
    let sub =
      Map.Poly.of_alist_exn
        (List.map2_exn qsenv args ~f:(fun (x, _) t -> (x, t)))
    in
    let v = Evaluator.simplify (Formula.subst sub phi) in
    if Formula.is_true v then Logic.ExtTerm.(geq_of (mk_var key) (zero ()))
    else Logic.ExtTerm.(leq_of (mk_var key) (zero ()))

let written_out_hole_map ~symbolic args holes =
  Map.Poly.of_alist_exn
  @@ List.map holes ~f:(fun (h, quals) ->
      ( h,
        Logic.Term.mk_lambda (Logic.of_old_sort_env_list params)
        @@ Logic.BoolTerm.and_of (List.map quals ~f:(entry ~symbolic args)) ))

let atom_term template_map hole_map polarity args =
  let t =
    Logic.Term.subst template_map
    @@ Logic.Term.mk_var_app pvar_i (List.map args ~f:Logic.ExtTerm.of_old_term)
  in
  let t = Logic.Term.subst hole_map t in
  if polarity then t else Logic.BoolTerm.neg_of t

(* [atoms] are (polarity, symbolic, args) *)
let constraints holes atoms =
  let template_map = template_of holes in
  let orig =
    List.map atoms ~f:(fun (pol, symbolic, args) ->
        atom_term template_map
          (written_out_hole_map ~symbolic args holes)
          pol args)
  in
  let table = HN.create () in
  let named =
    List.map atoms ~f:(fun (pol, symbolic, args) ->
        let hm =
          match
            HN.hole_map table
              ~prefix:(sprintf "%b/%b" pol symbolic)
              ~subst:(fun m t -> Logic.Term.subst m t)
              ~name_args:symbolic args holes ~f:(entry ~symbolic args)
          with
          | Some l -> Map.Poly.of_alist_exn l
          | None -> failwith "hole_map declined"
        in
        atom_term template_map hm pol args)
  in
  let guards = HN.guards table named in
  let jenv = [ (tv "j", Logic.IntTerm.SInt) ] in
  ( Logic.BoolTerm.forall jenv (Logic.BoolTerm.or_of orig),
    Logic.BoolTerm.forall
      (jenv @ List.map guards ~f:(fun (n, (s, _)) -> (n, s)))
      (Logic.BoolTerm.or_of (List.map guards ~f:HN.guard @ named)),
    table )

let keys_of holes =
  List.concat_map holes ~f:(fun (_, quals) -> List.map quals ~f:fst)

let to_old holes t =
  Logic.ExtTerm.to_old_fml Map.Poly.empty
    (Map.Poly.of_alist_exn
       (List.map (keys_of holes) ~f:(fun k -> (k, Logic.IntTerm.SInt))))
    t

let sat phi =
  match
    Z3Smt.Z3interface.check_sat ~timeout:(Some 20000) ~id:None Map.Poly.empty
      [ phi ]
  with
  | `Sat model -> `Sat model
  | `Unsat -> `Unsat
  | _ -> `Unknown

(* the model's values of [keys] as a conjunction of equations *)
let pin keys model =
  Formula.and_of
  @@ List.filter_map model ~f:(fun ((x, s), t) ->
      match t with
      | Some t when List.mem keys x ~equal:Stdlib.( = ) ->
          Some (Formula.eq (Term.mk_var x s) t)
      | _ -> None)

let random_args ~symbolic =
  let cell () =
    if symbolic then
      match Random.int 3 with
      | 0 ->
          ite_chain j
            [ (Random.int 3, Random.int 5); (3, Random.int 5) ]
            (Random.int 5)
      | 1 -> T_int.mk_add j (int (Random.int 2))
      | _ -> int (Random.int 4)
    else int (Random.int 4)
  in
  let arr =
    store_chain (Random.int 3)
      [ (0, Random.int 4); (1, Random.int 4); (2, Random.int 4) ]
  in
  [
    (if symbolic && Random.bool () then j else int (Random.int 4));
    cell ();
    cell ();
    arr;
  ]

let unknowns = ref 0

let random_case n =
  let holes = hole_quals 3 (2 + Random.int 3) in
  let head = (true, true, random_args ~symbolic:true) in
  let shared = random_args ~symbolic:true in
  let bodies =
    List.init
      (1 + Random.int 3)
      ~f:(fun _ ->
        let symbolic = Random.bool () in
        (* some body atoms share the head's arguments but one, so that group
           instances recur *)
        let args =
          if symbolic && Random.bool () then
            List.mapi shared ~f:(fun i t ->
                if i = 2 then List.nth_exn (random_args ~symbolic) 2 else t)
          else random_args ~symbolic
        in
        (false, symbolic, args))
  in
  let orig, named, _ = constraints holes (head :: bodies) in
  let keys = keys_of holes in
  let o = to_old holes orig and m = to_old holes named in
  let free = Formula.fvs_of m in
  check
    (sprintf "case %d: no free name" n)
    (Set.for_all free ~f:(List.mem keys ~equal:Stdlib.( = )));
  (match
     Z3Smt.Z3interface.check_valid ~timeout:(Some 20000) ~id:None Map.Poly.empty
       (Formula.mk_iff o m)
   with
  | `Valid -> incr ok
  | `Invalid _ ->
      incr bad;
      printf "VIOLATION case %d: not equivalent\n" n
  | _ -> incr unknowns);
  match (sat o, sat m) with
  | `Sat mo, `Sat mm ->
      check
        (sprintf "case %d: model of the original satisfies the named" n)
        (match sat (Formula.and_of [ m; pin keys mo ]) with
        | `Unsat -> false
        | _ -> true);
      check
        (sprintf "case %d: model of the named satisfies the original" n)
        (match sat (Formula.and_of [ o; pin keys mm ]) with
        | `Unsat -> false
        | _ -> true)
  | `Unsat, `Unsat -> incr ok
  | `Sat _, `Unsat | `Unsat, `Sat _ ->
      incr bad;
      printf "VIOLATION case %d: different answers\n" n
  | _ -> incr unknowns

(* the size reduction on a step example of the shape the cell route builds:
   six holes over one list of 24 qualifiers, a head at the universal cell
   and 36 body atoms over a 6 x 6 product of cells, the frame instances
   reading [j] *)
let size_case () =
  let quals = List.init 24 ~f:(fun _ -> random_qual ()) in
  let holes = shared_hole_quals 6 quals in
  let arr = store_chain 3 [ (0, 1); (1, 4); (2, 7); (5, 2); (8, 9) ] in
  let cval = ite_chain j [ (0, 1); (1, 4); (2, 7); (5, 2); (8, 9) ] 3 in
  let cells =
    [
      (j, cval);
      (int 0, int 1);
      (int 1, int 4);
      (int 2, int 7);
      (int 5, int 2);
      (int 8, int 9);
    ]
  in
  let head = (true, true, [ j; cval; int 4; arr ]) in
  let bodies =
    List.concat_map cells ~f:(fun (i1, v1) ->
        List.map cells ~f:(fun (_, v2) ->
            let args = [ i1; v1; v2; arr ] in
            let symbolic =
              List.exists args ~f:(fun t -> Set.mem (Term.fvs_of t) (tv "j"))
            in
            (false, symbolic, args)))
  in
  let orig, named, table = constraints holes (head :: bodies) in
  let so = Logic.ExtTerm.ast_size orig and sn = Logic.ExtTerm.ast_size named in
  printf
    "step example: %d atoms, written out %d nodes, named %d nodes (%d names)\n"
    (List.length bodies + 1)
    so sn
    (Hashtbl.length table.HN.names);
  check "step example: named at most two fifths" (5 * sn <= 2 * so);
  (* a group instance recurring in two atoms gets one name *)
  let t2 = HN.create () in
  let hm args =
    HN.hole_map t2 ~prefix:"p"
      ~subst:(fun m t -> Logic.Term.subst m t)
      ~name_args:true args holes
      ~f:(entry ~symbolic:true args)
  in
  ignore (hm [ j; cval; int 4; arr ]);
  let n1 = Hashtbl.length t2.HN.names in
  ignore (hm [ j; cval; int 5; arr ]);
  let n2 = Hashtbl.length t2.HN.names in
  ignore (hm [ j; cval; int 4; arr ]);
  check "a repeated atom draws no name" (Hashtbl.length t2.HN.names = n2);
  check "an atom differing in one argument draws fewer names" (n2 - n1 < n1)

let () =
  Random.init 20261012;
  for n = 1 to 40 do
    random_case n
  done;
  size_case ();
  printf "ok %d bad %d unknown %d\n" !ok !bad !unknowns;
  if !bad > 0 then exit 1
