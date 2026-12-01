(* Does the guard-disjunct switch of the array template add exactly the
   disjuncts it promises, and nothing else?

   With [cell_guard_disjuncts] on, a predicate with cells gets, for every
   integer cell index column [j], two extra disjuncts, each a qualifier hole
   whose qualifiers compare [j] with zero and with the predicate's own integer
   parameters -- the slots that state [j < low] and [j > high] of a bounded
   quantified invariant [forall j. low <= j /\ j <= high => phi].  Held here,
   for the plain and the unsat-core template alike:
     (a) a predicate with no cell path gets the same template with the switch
         on and off: the same binders, the same number of holes and the same
         qualifiers in each hole;
     (b) a predicate with k integer cell index columns gets exactly 2k holes
         more with the switch on, and the holes it had are unchanged;
     (c) every qualifier of an extra hole either mentions one index column
         and otherwise only the predicate's integer parameters, or mentions
         no cell column at all (a fact about the scalar arguments, which a
         quantified invariant conjoins into every disjunct, and every such
         fact in the space is offered); the two extra holes of one column
         mention the same column, and different pairs mention different
         columns;
     (d) an extra hole is built over the same parameter list as every other
         hole, which is the list the truth table reads qualifiers against;
     (e) with [cell_guard_max_index_columns] set to [b > 0], a predicate with
         at most [b] integer cell index columns gets the same template as
         with no bound, and one with more gets the template it gets with the
         switch off: the same binders, holes and qualifiers;
     (f) with [cell_guard_reachable_bounds] set to [r], the guards also
         compare their column with the first [r] integer terms the
         parameters reach through single-constructor selectors, depth one
         before depth two, and with no other such term; with [r = 0] a guard
         mentions no selector term, and [r] changes nothing without guards;
     (h) with [cell_guard_after_failures] set to [k > 0], one instance of the
         module gives, at its first template and at each of its next [k - 1]
         regenerations, the plain and the unsat-core template it gives with
         the guards off, and from the [k]-th regeneration on the ones it gives
         with them on (a regeneration being a further call without an unsat
         core); an unsat-core call does not count.
     (i) with [cell_cross_index_value_quals], a predicate over an array of
         booleans and an array of integers is offered [j_1 = v_2] and
         [j_1 = v_2 + n] with [j_1] the boolean array's index column and
         [v_2] the integer array's value column, and never an integer index
         against its own array's value; with the switch off there is no
         such qualifier, and without an integer-valued array there is none
         either;
     (j) with [cell_pair_index_equalities] and two cells per array, the two
         index columns of one array are offered [j_1 = j_2], never two
         columns of different arrays; with one cell per array, or the switch
         off, no index equality between two cells is offered.
     (k) with [cell_store_index_quals], the index of an array write in a
         clause applying the predicate, renamed to the predicate's
         parameters, is compared with the cell index column both ways; an
         index over a variable that is no argument is not offered; the
         switch off offers nothing of the kind, and a predicate with no cell
         gets the same template either way.
     (l) with [cell_store_index_anchor_quals] beside [cell_store_index_quals],
         a write index over a counter is also offered at the counter's
         starting value, read from a fact clause's ground argument or from a
         premise [y = n]; without a fact clause nothing more is offered; with
         the anchor switch off, or on without [cell_store_index_quals],
         nothing more is offered either; and a predicate with no cell gets
         the same template either way.
     (m) with [cell_guard_store_index_bounds] beside [cell_store_index_quals]
         and the guards, a guard hole (one the guard-off template lacks)
         compares its column with the write index both ways, and with
         [cell_store_index_anchor_quals] with the anchor too; with the field
         off no guard hole mentions the write index, and the field on
         without [cell_store_index_quals], or without guards, gives the
         template it gives off; a predicate with no cell gets the same
         template either way.
     (n) with [celled_drop_array_equality_quals] (and the array terms kept
         beside the cells, [cells_replace_array_terms] off), a template with cell
         columns offers no qualifier equating or distinguishing two whole
         arrays (an array with an array, or with a store chain over one) in
         any hole, guard holes included, and every other qualifier in the
         same holes as with the field off; with the field off the equalities
         are offered; a template with no cell column (no array parameter, or
         no cell per array) is the same either way.
   No solver is run; the templates are generated directly, since an input
   records a problem and not the shape a run builds for it.
     dune build test/cell_guard.exe && ./_build/default/test/cell_guard.exe *)
open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    print_endline ("VIOLATION " ^ name))

let config ?(cut = true) ?(cap = 0) ?(reach = 0) ?(aff = 0) ?(after = 0)
    ?(xiv = false) ?(peq = false) ?(csi = false) ?(anc = false)
    ?(gsi = false) ?(noeq = false) ?(repl = true) ~cells ~guard () =
  match
    Template.PredicateArrays.Config.of_yojson
    @@ Yojson.Safe.from_string
    @@ sprintf
         {|{ "verbose": false, "number_of_disj": 1, "number_of_qpa": 1,
             "bounds": { "atom": { "coeff": { "initial": 1,
             "per_coefficient": null, "unbounded_above": null },
             "const": { "initial": 0, "unbounded_above": 3, "seeds": null } } },
             "add_mod2_quals": false,
             "cells": { "number_of_cells_per_array": %d,
             "replace_array_terms": %b, "boundary_quals": true,
             "pair_quals": false, "quals_only": %b,
             "cross_array_quals": false, "guard_max_index_columns": %d,
             "guard_reachable_bounds": %d, "affine_value_terms": %d,
             "guard_after_failures": %d, "cross_index_value_quals": %b,
             "pair_index_equalities": %b, "store_index_quals": %b,
             "store_index_anchor_quals": %b,
             "guard_store_index_bounds": %b,
             "drop_array_equality_quals": %b },
             "cell_guard_disjuncts": %b }|}
         cells repl cut cap reach aff after xiv peq csi anc gsi noeq guard
  with
  | Ok c -> c
  | Error e -> failwith ("config: " ^ e)

let int = T_int.SInt
let arr = T_array.mk_array_sort int int

let templates ?cut ?cap ?reach ?aff ?xiv ?peq ?csi ?anc ?gsi ?noeq ?repl
    ?(phis = []) ~cells ~guard params quals =
  let module FT =
    Template.PredicateArrays.Make
      (struct
        let config =
          config ?cut ?cap ?reach ?aff ?xiv ?peq ?csi ?anc ?gsi ?noeq ?repl
            ~cells ~guard ()
      end)
      (struct
        let name = Ident.Tvar "P"
        let sorts = List.map ~f:snd params
        let fenv = FunEnv.mk_empty ()
        let sol_space = Map.Poly.empty
        let id = None
        let problem_int_consts = lazy []
        let problem_formulas = lazy phis
        let declared_atoms = lazy []
        let problem_clauses = lazy []
        let problem_has_wf = lazy false
        let sequence_cells = true
        let sequence_sentinel_cell = true
        let hidden_positions () = []
      end)
  in
  let hspace : HypSpace.hspace =
    {
      depth = 0;
      params;
      consts = Set.Poly.empty;
      terms = Set.Poly.empty;
      quals = Set.Poly.of_list quals;
      qdeps = Map.Poly.empty;
    }
  in
  [
    ("plain", FT.gen_template ~ucore:None hspace);
    ("ucore", FT.gen_template ~ucore:(Some ([ 1 ], false, false, true)) hspace);
  ]

let names env = List.map env ~f:(fun (x, _) -> Ident.name_of_tvar x)

let binder_env ((_, t), _, _, _) =
  Logic.to_old_sort_env_list @@ fst @@ Logic.Term.let_lam t

let binders t = names (binder_env t)

(* the binders' sorts, positionally: two templates of one predicate built
   by two instantiations of the module draw different cell column names,
   so this is what "the same binders" can mean between them *)
let binder_sorts t = List.map (binder_env t) ~f:(fun (_, s) -> Term.str_of_sort s)

let holes (_, _, _, hs) = hs

(* a hole's qualifiers as strings, with every binder of its template renamed
   to its position, which is how two templates drawn with different cell
   column names are compared *)
let hole_quals t (_, qs) =
  let ren =
    Map.Poly.of_alist_exn
    @@ List.mapi (binder_env t) ~f:(fun i (x, _) ->
           (x, Ident.Tvar (sprintf "#%d" i)))
  in
  List.map qs ~f:(fun (_, (_, q)) -> Formula.str_of (Formula.rename ren q))

let hole_env (_, qs) =
  match qs with (_, (env, _)) :: _ -> Some (names env) | [] -> None

let n = Ident.Tvar "n"
let m = Ident.Tvar "m"

(* (a): no cell path, so the switch must not change anything *)
let () =
  let params = [ (n, int); (m, int) ] in
  let vn = Term.mk_var n int and vm = Term.mk_var m int in
  let quals = [ Formula.geq vn vm; Formula.geq vn (T_int.zero ()) ] in
  List.iter2_exn
    (templates ~cells:1 ~guard:false params quals)
    (templates ~cells:1 ~guard:true params quals)
    ~f:(fun (which, off) (_, on) ->
      check
        (sprintf "(a) %s: same binders without cells" which)
        (List.equal String.equal (binders off) (binders on)
        && List.equal String.equal (binder_sorts off) (binder_sorts on));
      check
        (sprintf "(a) %s: same number of holes without cells" which)
        (List.length (holes off) = List.length (holes on));
      check
        (sprintf "(a) %s: same qualifiers per hole without cells" which)
        (List.equal (List.equal String.equal)
           (List.map (holes off) ~f:(hole_quals off))
           (List.map (holes on) ~f:(hole_quals on))))

(* (b)-(d) for one predicate: [k] is the number of integer cell index
   columns the configuration gives it *)
let with_cells ?(cut = true) ?(scalar = []) label ~cells params k =
  let int_params =
    Set.Poly.of_list
    @@ List.filter_map params ~f:(fun (x, s) ->
           if Term.is_int_sort s then Some (Ident.name_of_tvar x) else None)
  in
  List.iter2_exn
    (templates ~cut ~cells ~guard:false params scalar)
    (templates ~cut ~cells ~guard:true params scalar)
    ~f:(fun (which, off) (_, on) ->
      let tag = sprintf "%s %s" label which in
      let hoff = holes off and hon = holes on in
      check
        (sprintf "(b) %s: %d holes more (got %d -> %d)" tag (2 * k)
           (List.length hoff) (List.length hon))
        (List.length hon = List.length hoff + (2 * k));
      check
        (sprintf "(b) %s: same binders" tag)
        (List.equal String.equal (binder_sorts off) (binder_sorts on));
      let kept, extra = List.split_n hon (List.length hoff) in
      check
        (sprintf "(b) %s: the original holes are unchanged" tag)
        (List.equal (List.equal String.equal)
           (List.map hoff ~f:(hole_quals off))
           (List.map kept ~f:(hole_quals on)));
      let columns =
        Set.Poly.of_list
        @@ List.filter (binders on) ~f:(String.is_prefix ~prefix:"cell_idx")
      in
      let column_of hole =
        let _, qs = hole in
        let mentioned =
          Set.Poly.of_list
          @@ List.concat_map qs ~f:(fun (_, (_, q)) ->
                 List.map ~f:Ident.name_of_tvar @@ Set.to_list
                 @@ Formula.tvs_of q)
        in
        let cols = Set.inter mentioned columns in
        let all_cells =
          Set.Poly.of_list
          @@ List.filter (binders on) ~f:(fun x ->
                 String.is_prefix ~prefix:"cell_" x)
        in
        check
          (sprintf "(c) %s: an extra hole has qualifiers" tag)
          (not (List.is_empty qs));
        check
          (sprintf "(c) %s: an extra hole mentions exactly one index column"
             tag)
          (Set.length cols = 1);
        (* a qualifier of a guard is either an index bound -- its column
           against zero or an integer parameter -- or a scalar fact that
           mentions no cell column at all *)
        List.iter qs ~f:(fun (_, (_, q)) ->
            let vs =
              Set.Poly.map ~f:Ident.name_of_tvar @@ Formula.tvs_of q
            in
            check
              (sprintf "(c) %s: %s is an index bound or a scalar fact" tag
                 (Formula.str_of q))
              ((Set.is_subset (Set.diff vs cols) ~of_:int_params
               && Set.length (Set.inter vs cols) = 1)
              || Set.is_empty (Set.inter vs all_cells)));
        let scalar_strs = List.map scalar ~f:Formula.str_of in
        let hole_strs =
          List.map qs ~f:(fun (_, (_, q)) -> Formula.str_of q)
        in
        List.iter scalar_strs ~f:(fun q ->
            check
              (sprintf "(c) %s: the scalar fact %s is offered to a guard" tag q)
              (List.mem hole_strs q ~equal:String.equal));
        Set.choose cols
      in
      let rec pairs = function
        | h1 :: h2 :: rest -> (h1, h2) :: pairs rest
        | _ -> []
      in
      let cols =
        List.map (pairs extra) ~f:(fun (h1, h2) ->
            let c1 = column_of h1 and c2 = column_of h2 in
            check
              (sprintf "(c) %s: the two holes of a pair share their column" tag)
              (Option.equal String.equal c1 c2);
            c1)
      in
      check
        (sprintf "(c) %s: different pairs guard different columns" tag)
        (List.length
           (List.dedup_and_sort ~compare:(Option.compare String.compare) cols)
        = k);
      let table = hole_env (List.hd_exn hon) in
      List.iter extra ~f:(fun h ->
          check
            (sprintf "(d) %s: an extra hole is built over the table's list" tag)
            (Option.equal (List.equal String.equal) (hole_env h) table)))

let a = Ident.Tvar "a"
let b = Ident.Tvar "b"

let () =
  with_cells "one array, one cell" ~cells:1 [ (a, arr); (n, int) ] 1;
  with_cells "one array, two cells" ~cells:2 [ (a, arr); (n, int); (m, int) ] 2;
  with_cells "two arrays, one cell" ~cells:1 [ (a, arr); (b, arr); (n, int) ] 2;
  with_cells "curried array, one cell" ~cells:1
    [ (a, T_array.mk_array_sort int arr); (n, int) ]
    2;
  (* without the cut to cell qualifiers, a fact about the scalar arguments
     survives into the space and must reach the guards too *)
  let vn = Term.mk_var n int and vm = Term.mk_var m int in
  with_cells "one array, a scalar fact" ~cut:false
    ~scalar:[ Formula.geq vn vm ]
    ~cells:1 [ (a, arr); (n, int); (m, int) ] 1

(* (e): [cap] bounds the columns a predicate may have and still get guards *)
let same_template tag t1 t2 =
  List.iter2_exn t1 t2 ~f:(fun (which, x) (_, y) ->
      let tag = sprintf "%s %s" tag which in
      check
        (sprintf "(e) %s: same binders" tag)
        (List.equal String.equal (binder_sorts x) (binder_sorts y));
      check
        (sprintf "(e) %s: same number of holes (%d, %d)" tag
           (List.length (holes x)) (List.length (holes y)))
        (List.length (holes x) = List.length (holes y));
      check
        (sprintf "(e) %s: same qualifiers per hole" tag)
        (List.equal (List.equal String.equal)
           (List.map (holes x) ~f:(hole_quals x))
           (List.map (holes y) ~f:(hole_quals y))))

let () =
  let three = [ (a, arr); (b, arr); (Ident.Tvar "c", arr); (n, int) ] in
  let two = [ (a, arr); (b, arr); (n, int) ] in
  (* three columns, bound 2: the guards are dropped *)
  same_template "three columns, bound 2, as guards off"
    (templates ~cap:2 ~cells:1 ~guard:true three [])
    (templates ~cells:1 ~guard:false three []);
  (* three columns, bound 3: the guards are kept, as with no bound *)
  same_template "three columns, bound 3, as no bound"
    (templates ~cap:3 ~cells:1 ~guard:true three [])
    (templates ~cells:1 ~guard:true three []);
  (* two columns, bound 2: kept *)
  same_template "two columns, bound 2, as no bound"
    (templates ~cap:2 ~cells:1 ~guard:true two [])
    (templates ~cells:1 ~guard:true two []);
  (* and the bound changes nothing with the guards off *)
  same_template "three columns, bound 2, guards off"
    (templates ~cap:2 ~cells:1 ~guard:false three [])
    (templates ~cells:1 ~guard:false three []);
  (* the dropped case really is a drop: no bound gives 6 holes more *)
  List.iter2_exn
    (templates ~cells:1 ~guard:false three [])
    (templates ~cells:1 ~guard:true three [])
    ~f:(fun (which, off) (_, on) ->
      check
        (sprintf "(e) three columns %s: 6 holes more without a bound" which)
        (List.length (holes on) = List.length (holes off) + 6))

(* (f): the integer terms a guard may be bounded by *)
let datatype name fields =
  let dt = Datatype.mk_dt name [] in
  Datatype.update_conses
    (Datatype.make name [ dt ] Datatype.FDt)
    [
      Datatype.mk_cons
        ~sels:(List.map fields ~f:(fun (f, s) -> Datatype.mk_sel f s))
        ("mk_" ^ name);
    ]

let () =
  let tup = datatype "Tup" [ ("arr", arr); ("cnt", int) ] in
  let inner = datatype "Inner" [ ("start", int) ] in
  let mut =
    datatype "MutI" [ ("cur", T_dt.SDT inner); ("fin", T_dt.SDT inner) ]
  in
  let t = Ident.Tvar "t" and r = Ident.Tvar "r" in
  let vt = Term.mk_var t (T_dt.SDT tup) and vr = Term.mk_var r (T_dt.SDT mut) in
  let cnt = T_dt.mk_sel tup "cnt" vt in
  let start_of f = T_dt.mk_sel inner "start" (T_dt.mk_sel mut f vr) in
  let params = [ (r, T_dt.SDT mut); (t, T_dt.SDT tup) ] in
  let direct =
    List.map ~f:Term.str_of
    @@ Template.PredicateArrays.reachable_int_bounds ~limit:10 params
  in
  check
    (sprintf "(f) reachable terms, depth one first: %s"
       (String.concat ~sep:", " direct))
    (List.equal String.equal direct
       (List.map ~f:Term.str_of [ cnt; start_of "cur"; start_of "fin" ]));
  check "(f) a limit of 1 takes the shallowest term"
    (List.equal String.equal
       (List.map ~f:Term.str_of
       @@ Template.PredicateArrays.reachable_int_bounds ~limit:1 params)
       [ Term.str_of cnt ]);
  check "(f) a limit of 0 takes none"
    (List.is_empty
    @@ Template.PredicateArrays.reachable_int_bounds ~limit:0 params);
  let all_quals ts =
    List.concat_map ts ~f:(fun (_, tp) ->
        List.concat_map (holes tp) ~f:(fun (_, qs) ->
            List.map qs ~f:(fun (_, (_, q)) -> Formula.str_of q)))
  in
  let mentions q term = String.is_substring q ~substring:(Term.str_of term) in
  List.iter [ 0; 1; 2; 3 ] ~f:(fun k ->
      let expected = List.take [ cnt; start_of "cur"; start_of "fin" ] k in
      let others = List.drop [ cnt; start_of "cur"; start_of "fin" ] k in
      let qs = all_quals (templates ~reach:k ~cells:1 ~guard:true params []) in
      List.iter expected ~f:(fun term ->
          check
            (sprintf "(f) bound %d: a guard compares with %s" k
               (Term.str_of term))
            (List.exists qs ~f:(fun q ->
                 mentions q term && String.is_substring q ~substring:"cell_idx")));
      List.iter others ~f:(fun term ->
          check
            (sprintf "(f) bound %d: no qualifier compares with %s" k
               (Term.str_of term))
            (not (List.exists qs ~f:(fun q -> mentions q term)))));
  same_template "(f) bound 3 without guards, as bound 0"
    (templates ~reach:3 ~cells:1 ~guard:false params [])
    (templates ~cells:1 ~guard:false params [])

(* (g): a cell's value against its index shifted by a reached term *)
let () =
  let tup = datatype "TupG" [ ("arr", arr); ("cnt", int) ] in
  let barr = T_array.mk_array_sort int T_bool.SBool in
  let btup = datatype "TupB" [ ("arr", barr); ("cnt", int) ] in
  let t = Ident.Tvar "t" in
  let cnt_of dt = T_dt.mk_sel dt "cnt" (Term.mk_var t (T_dt.SDT dt)) in
  let all_quals ts =
    List.concat_map ts ~f:(fun (_, tp) ->
        List.concat_map (holes tp) ~f:(fun (_, qs) ->
            List.map qs ~f:(fun (_, (_, q)) -> q)))
  in
  (* [v = j + t] or [v = t] with [v] a value column and [t] mentioning [term] *)
  let relates_value q term =
    match q with
    | Formula.Atom (Atom.App (Predicate.Psym T_bool.Eq, [ l; r ], _), _) ->
        String.is_prefix (Term.str_of l) ~prefix:"cell_val"
        && String.is_substring (Term.str_of r) ~substring:(Term.str_of term)
    | _ -> false
  in
  let shifted q =
    match q with
    | Formula.Atom (Atom.App (Predicate.Psym T_bool.Eq, [ l; r ], _), _) ->
        String.is_prefix (Term.str_of l) ~prefix:"cell_val"
        && String.is_substring (Term.str_of r) ~substring:"cell_idx"
    | _ -> false
  in
  let params = [ (t, T_dt.SDT tup); (n, int) ] in
  List.iter [ false; true ] ~f:(fun guard ->
      let qs = all_quals (templates ~aff:1 ~cells:1 ~guard params []) in
      let cnt = cnt_of tup in
      let has_shift_by term =
        List.exists qs ~f:(fun q -> shifted q && relates_value q term)
      in
      check (sprintf "(g) guard %b: v = j + t.cnt offered" guard)
        (has_shift_by cnt);
      check (sprintf "(g) guard %b: v = j + n offered" guard)
        (has_shift_by (Term.mk_var n int));
      check (sprintf "(g) guard %b: v = t.cnt offered" guard)
        (List.exists qs ~f:(fun q -> relates_value q cnt && not (shifted q)));
      let qs0 = all_quals (templates ~cells:1 ~guard params []) in
      check (sprintf "(g) guard %b: bound 0 relates no value to t.cnt" guard)
        (not (List.exists qs0 ~f:(fun q -> relates_value q cnt)));
      check (sprintf "(g) guard %b: bound 0 shifts no index" guard)
        (not (List.exists qs0 ~f:shifted)));
  let bqs =
    all_quals
      (templates ~aff:3 ~cells:1 ~guard:true [ (t, T_dt.SDT btup); (n, int) ] [])
  in
  check "(g) a boolean-valued cell gets no shifted value qualifier"
    (not (List.exists bqs ~f:shifted));
  let flat = [ (n, int); (m, int) ] in
  same_template "(g) no cell path: bound 3 as bound 0"
    (templates ~aff:3 ~cells:1 ~guard:true flat [])
    (templates ~cells:1 ~guard:true flat [])

(* (h): the guards withheld until the template has been regenerated [k] times *)
let () =
  let params = [ (a, arr); (b, arr); (n, int) ] in
  let vn = Term.mk_var n int in
  let quals = [ Formula.geq vn (T_int.zero ()) ] in
  let module FT =
    Template.PredicateArrays.Make
      (struct
        let config = config ~after:2 ~cells:1 ~guard:true ()
      end)
      (struct
        let name = Ident.Tvar "P"
        let sorts = List.map ~f:snd params
        let fenv = FunEnv.mk_empty ()
        let sol_space = Map.Poly.empty
        let id = None
        let problem_int_consts = lazy []
        let problem_formulas = lazy []
        let declared_atoms = lazy []
        let problem_clauses = lazy []
        let problem_has_wf = lazy false
        let sequence_cells = true
        let sequence_sentinel_cell = true
        let hidden_positions () = []
      end)
  in
  let hspace : HypSpace.hspace =
    {
      depth = 0;
      params;
      consts = Set.Poly.empty;
      terms = Set.Poly.empty;
      quals = Set.Poly.of_list quals;
      qdeps = Map.Poly.empty;
    }
  in
  let regen () =
    let plain = FT.gen_template ~ucore:None hspace in
    (* two unsat-core calls, which must not count as regenerations *)
    ignore (FT.gen_template ~ucore:(Some ([ 1 ], false, false, true)) hspace);
    [
      ("plain", plain);
      ("ucore", FT.gen_template ~ucore:(Some ([ 1 ], false, false, true)) hspace);
    ]
  in
  let off = templates ~cells:1 ~guard:false params quals in
  let on = templates ~cells:1 ~guard:true params quals in
  check "(h) the guards change the template here (else the checks are vacuous)"
    (List.length (holes (snd (List.hd_exn on)))
    > List.length (holes (snd (List.hd_exn off))));
  same_template "(h) first template, as with the guards off" (regen ()) off;
  same_template "(h) first regeneration, as with the guards off" (regen ()) off;
  same_template "(h) second regeneration, as with the guards on" (regen ()) on;
  same_template "(h) third regeneration, still as with the guards on" (regen ())
    on;
  same_template "(h) a bound of 0, as with no bound"
    (templates ~cells:1 ~guard:true params quals)
    on

(* (i) and (j): the equalities between an index column and another column *)
let () =
  let barr = T_array.mk_array_sort int T_bool.SBool in
  let all_quals ts =
    List.concat_map ts ~f:(fun (_, tp) ->
        List.concat_map (holes tp) ~f:(fun (_, qs) ->
            List.map qs ~f:(fun (_, (_, q)) -> q)))
  in
  (* the two sides of an equality atom, printed, with an addition split *)
  let eq_sides q =
    match q with
    | Formula.Atom (Atom.App (Predicate.Psym T_bool.Eq, [ l; r ], _), _) ->
        Some (Term.str_of l, Term.str_of r)
    | _ -> None
  in
  let is_col prefix s = String.is_prefix s ~prefix in
  (* the cell columns of each array, from the binder order: a boolean array
     [a] and an integer array [b], one cell each, bind [a]'s index and value
     then [b]'s *)
  let cols t =
    List.filter (binders t) ~f:(fun x ->
        is_col "cell_idx" x || is_col "cell_val" x)
  in
  let params = [ (a, barr); (b, arr); (n, int) ] in
  List.iter [ false; true ] ~f:(fun guard ->
      let ts = templates ~xiv:true ~cells:1 ~guard params [] in
      let qs = all_quals ts in
      let c = cols (snd (List.hd_exn ts)) in
      match c with
      | [ ia; va; ib; vb ] ->
          ignore va;
          let has l r =
            List.exists qs ~f:(fun q ->
                match eq_sides q with
                | Some (l', r') -> String.equal l l' && String.equal r r'
                | None -> false)
          in
          check (sprintf "(i) guard %b: j_a = v_b offered" guard) (has ia vb);
          check
            (sprintf "(i) guard %b: j_a = v_b + n offered" guard)
            (has ia (vb ^ " + n"));
          check
            (sprintf "(i) guard %b: no own index against own value" guard)
            (not (has ib vb || has ib (vb ^ " + n")));
          let qs0 = all_quals (templates ~cells:1 ~guard params []) in
          check
            (sprintf "(i) guard %b: switch off, no index-value equality" guard)
            (not
               (List.exists qs0 ~f:(fun q ->
                    match eq_sides q with
                    | Some (l, r) ->
                        is_col "cell_idx" l
                        && String.is_substring r ~substring:"cell_val"
                    | None -> false)))
      | _ ->
          check
            (sprintf "(i) guard %b: four cell columns (got %d)" guard
               (List.length c))
            false);
  let bools = [ (a, barr); (m, barr); (n, int) ] in
  let qsb = all_quals (templates ~xiv:true ~cells:1 ~guard:false bools []) in
  check "(i) no integer-valued array: no index-value equality"
    (not
       (List.exists qsb ~f:(fun q ->
            match eq_sides q with
            | Some (l, r) ->
                is_col "cell_idx" l && String.is_substring r ~substring:"cell_val"
            | None -> false)));
  (* (j) *)
  let idx_eqs ts =
    List.filter_map (all_quals ts) ~f:(fun q ->
        match eq_sides q with
        | Some (l, r) when is_col "cell_idx" l && is_col "cell_idx" r ->
            Some (l, r)
        | _ -> None)
  in
  let params = [ (a, arr); (b, arr); (n, int) ] in
  let ts = templates ~peq:true ~cells:2 ~guard:false params [] in
  (match
     List.filter (binders (snd (List.hd_exn ts))) ~f:(is_col "cell_idx")
   with
  | [ a1; a2; b1; b2 ] ->
      let eqs = idx_eqs ts in
      let mem l r =
        List.exists eqs ~f:(fun (l', r') ->
            (String.equal l l' && String.equal r r')
            || (String.equal l r' && String.equal r l'))
      in
      check "(j) j_a1 = j_a2 offered" (mem a1 a2);
      check "(j) j_b1 = j_b2 offered" (mem b1 b2);
      check "(j) no index equality across arrays"
        (not (mem a1 b1 || mem a1 b2 || mem a2 b1 || mem a2 b2))
  | l -> check (sprintf "(j) four index columns (got %d)" (List.length l)) false);
  check "(j) switch off: no index equality between two cells"
    (List.is_empty (idx_eqs (templates ~cells:2 ~guard:false params [])));
  check "(j) one cell per array: no index equality"
    (List.is_empty (idx_eqs (templates ~peq:true ~cells:1 ~guard:false params [])))


(* (k) with [cell_store_index_quals], the index term of a write
   [store a (3i - 3) v] in a clause applying [P] to [(a, i, s)] is offered to
   [P]'s cell index column as [j <= 3n - 3] and [j >= 3n - 3], with the
   clause's [i] renamed to [P]'s parameter [n]; a write at an index mentioning
   a variable that is no argument of [P] is not; the switch off offers
   neither; and a predicate with no cell gets the template it gets with the
   switch off *)
let () =
  let s = Ident.Tvar "s" in
  let params = [ (a, arr); (n, int); (s, int) ] in
  let ca = Term.mk_var (Ident.Tvar "ca") arr in
  let ci = Term.mk_var (Ident.Tvar "ci") int in
  let cs = Term.mk_var (Ident.Tvar "cs") int in
  let cv = Term.mk_var (Ident.Tvar "cv") int in
  let ck = Term.mk_var (Ident.Tvar "ck") int in
  let p = Ident.Pvar "P" in
  let sorts = List.map ~f:snd params in
  let app args = Formula.mk_atom (Atom.mk_pvar_app p sorts args) in
  let w =
    T_int.mk_sub (T_int.mk_mul (T_int.from_int 3) ci) (T_int.from_int 3)
  in
  let st idx = T_array.mk_store int int ca idx cv in
  let phis =
    [
      Formula.mk_imply
        (app [ ca; ci; cs ])
        (app [ st w; T_int.mk_add ci (T_int.from_int 1); cs ]);
      Formula.mk_imply (app [ ca; ci; cs ]) (app [ st ck; ci; cs ]);
    ]
  in
  let all_quals ts =
    List.concat_map ts ~f:(fun (_, tp) ->
        List.concat_map (holes tp) ~f:(fun (_, qs) ->
            List.map qs ~f:(fun (_, (_, q)) -> Formula.str_of q)))
  in
  let mentions sub q = String.is_substring q ~substring:sub in
  let wn =
    Formula.str_of
    @@ Formula.leq (Term.mk_var (Ident.Tvar "J") int)
    @@ Evaluator.simplify_term
    @@ T_int.mk_sub
         (T_int.mk_mul (T_int.from_int 3) (Term.mk_var n int))
         (T_int.from_int 3)
  in
  (* the right-hand side as printed, independent of the column's name *)
  let rhs = String.drop_prefix wn (String.length "J <= ") in
  let on = all_quals (templates ~csi:true ~phis ~cells:1 ~guard:false params []) in
  let off = all_quals (templates ~phis ~cells:1 ~guard:false params []) in
  let write_quals qs =
    List.filter qs ~f:(fun q -> mentions "cell_idx" q && mentions rhs q)
  in
  check
    (sprintf "(k) the write index %s is offered both ways (got %d)" rhs
       (List.length (write_quals on)))
    (List.length (List.dedup_and_sort ~compare:String.compare (write_quals on))
    >= 2);
  check "(k) the out-of-scope write index is not offered"
    (not (List.exists on ~f:(mentions "ck")));
  check "(k) switch off: the write index is not offered"
    (List.is_empty (write_quals off));
  let flat = [ (n, int); (s, int) ] in
  same_template "(k) no cell path: switch on as off"
    (templates ~csi:true ~phis ~cells:1 ~guard:true flat [])
    (templates ~phis ~cells:1 ~guard:true flat [])


(* (l) with [cell_store_index_anchor_quals], the write [store a (3s - n - 1) v]
   of a step clause is also offered at the counter's starting value: [3s - 1]
   from a fact clause [P(a, 0, s)], and [3s - 3] from a fact clause
   [n = 2 => P(a, n, s)]; a problem with the step clause alone offers no
   anchor; the anchor switch off, or on without the write-index switch, adds
   no qualifier; and a predicate with no cell gets the same template *)
let () =
  let s = Ident.Tvar "s" in
  let params = [ (a, arr); (n, int); (s, int) ] in
  let ca = Term.mk_var (Ident.Tvar "ca") arr in
  let ci = Term.mk_var (Ident.Tvar "ci") int in
  let cs = Term.mk_var (Ident.Tvar "cs") int in
  let cv = Term.mk_var (Ident.Tvar "cv") int in
  let p = Ident.Pvar "P" in
  let sorts = List.map ~f:snd params in
  let app args = Formula.mk_atom (Atom.mk_pvar_app p sorts args) in
  let three x = T_int.mk_mul (T_int.from_int 3) x in
  let w = T_int.mk_sub (T_int.mk_sub (three cs) ci) (T_int.from_int 1) in
  let step =
    Formula.mk_imply
      (app [ ca; ci; cs ])
      (app
         [ T_array.mk_store int int ca w cv; T_int.mk_add ci (T_int.from_int 1); cs ])
  in
  let fact_lit = app [ ca; T_int.zero (); cs ] in
  let fact_eq =
    Formula.mk_imply (Formula.eq ci (T_int.from_int 2)) (app [ ca; ci; cs ])
  in
  let all_quals ts =
    List.concat_map ts ~f:(fun (_, tp) ->
        List.concat_map (holes tp) ~f:(fun (_, qs) ->
            List.map qs ~f:(fun (_, (_, q)) -> Formula.str_of q)))
  in
  let mentions sub q = String.is_substring q ~substring:sub in
  (* an anchor is printed with its constants folded, as the polynomial
     normal form writes it *)
  let rhs_of t =
    let q =
      Formula.str_of
      @@ Formula.leq (Term.mk_var (Ident.Tvar "J") int)
      @@ Evaluator.simplify_term @@ Normalizer.normalize_term
      @@ Evaluator.simplify_term t
    in
    String.drop_prefix q (String.length "J <= ")
  in
  let sv = Term.mk_var s int in
  let a0 = rhs_of (T_int.mk_sub (three sv) (T_int.from_int 1)) in
  let a2 = rhs_of (T_int.mk_sub (three sv) (T_int.from_int 3)) in
  let offered r qs =
    List.length
      (List.dedup_and_sort ~compare:String.compare
         (List.filter qs ~f:(fun q -> mentions "cell_idx" q && mentions r q)))
  in
  let gen ?csi ?anc phis =
    all_quals (templates ?csi ?anc ~phis ~cells:1 ~guard:false params [])
  in
  let lit_on = gen ~csi:true ~anc:true [ step; fact_lit ] in
  check
    (sprintf "(l) anchor %s from a literal argument, both ways (got %d)" a0
       (offered a0 lit_on))
    (offered a0 lit_on >= 2);
  let eq_on = gen ~csi:true ~anc:true [ step; fact_eq ] in
  check
    (sprintf "(l) anchor %s from a premise n = 2, both ways (got %d)" a2
       (offered a2 eq_on))
    (offered a2 eq_on >= 2);
  check "(l) the literal fact gives no n = 2 anchor" (offered a2 lit_on = 0);
  let base = List.length (gen ~csi:true [ step ]) in
  check "(l) no fact clause: no anchor offered"
    (List.length (gen ~csi:true ~anc:true [ step ]) = base);
  check "(l) anchors add qualifiers with a fact clause"
    (List.length lit_on > base);
  check "(l) anchor switch off: nothing more"
    (List.length (gen ~csi:true [ step; fact_lit ]) = base
    && offered a0 (gen ~csi:true [ step; fact_lit ]) = 0);
  check "(l) anchor switch without write indices: no anchor"
    (offered a0 (gen ~anc:true [ step; fact_lit ]) = 0);
  let flat = [ (n, int); (s, int) ] in
  same_template "(l) no cell path: anchor switch on as off"
    (templates ~csi:true ~anc:true ~phis:[ step; fact_lit ] ~cells:1
       ~guard:true flat [])
    (templates ~phis:[ step; fact_lit ] ~cells:1 ~guard:true flat [])

(* (m) with [cell_guard_store_index_bounds], the guards of [P]'s cell index
   column also compare it with the write index [3n - 3] of a step clause
   (and with [cell_store_index_anchor_quals], with the anchor [-3] the fact
   clause [P(a, 0, s)] gives it) *)
let () =
  let s = Ident.Tvar "s" in
  let params = [ (a, arr); (n, int); (s, int) ] in
  let ca = Term.mk_var (Ident.Tvar "ca") arr in
  let ci = Term.mk_var (Ident.Tvar "ci") int in
  let cs = Term.mk_var (Ident.Tvar "cs") int in
  let cv = Term.mk_var (Ident.Tvar "cv") int in
  let p = Ident.Pvar "P" in
  let sorts = List.map ~f:snd params in
  let app args = Formula.mk_atom (Atom.mk_pvar_app p sorts args) in
  let three x = T_int.mk_mul (T_int.from_int 3) x in
  let w = T_int.mk_sub (three ci) (T_int.from_int 3) in
  let step =
    Formula.mk_imply
      (app [ ca; ci; cs ])
      (app
         [ T_array.mk_store int int ca w cv; T_int.mk_add ci (T_int.from_int 1); cs ])
  in
  let fact = app [ ca; T_int.zero (); cs ] in
  let phis = [ step; fact ] in
  let rhs_of t =
    let q =
      Formula.str_of
      @@ Formula.leq (Term.mk_var (Ident.Tvar "J") int)
      @@ Evaluator.simplify_term @@ Normalizer.normalize_term
      @@ Evaluator.simplify_term t
    in
    String.drop_prefix q (String.length "J <= ")
  in
  (* a write index is offered as the clause gives it, simplified but not
     normalised; an anchor with its constants folded *)
  let wn =
    String.drop_prefix
      (Formula.str_of
      @@ Formula.leq (Term.mk_var (Ident.Tvar "J") int)
      @@ Evaluator.simplify_term
      @@ T_int.mk_sub (three (Term.mk_var n int)) (T_int.from_int 3))
      (String.length "J <= ")
  in
  let anchor = rhs_of (T_int.mk_sub (T_int.zero ()) (T_int.from_int 3)) in
  let mentions sub q = String.is_substring q ~substring:sub in
  (* the qualifiers of the holes the guard-off template of the same
     configuration lacks *)
  let guard_quals ?(renamed = false) ?csi ?anc ?gsi () =
    let off = templates ?csi ?anc ?gsi ~phis ~cells:1 ~guard:false params [] in
    let on = templates ?csi ?anc ?gsi ~phis ~cells:1 ~guard:true params [] in
    List.concat
    @@ List.map2_exn off on ~f:(fun (_, toff) (_, ton) ->
           let _, extra = List.split_n (holes ton) (List.length (holes toff)) in
           List.concat_map extra ~f:(fun ((_, qs) as h) ->
               if renamed then hole_quals ton h
               else List.map qs ~f:(fun (_, (_, q)) -> Formula.str_of q)))
  in
  let offered r qs =
    List.length
      (List.dedup_and_sort ~compare:String.compare
         (List.filter qs ~f:(fun q ->
              mentions "cell_idx" q && String.is_suffix q ~suffix:r)))
  in
  let on = guard_quals ~csi:true ~gsi:true () in
  check
    (sprintf "(m) guards compare with the write index %s both ways (got %d)" wn
       (offered (" " ^ wn) on))
    (offered (" " ^ wn) on >= 2);
  let off = guard_quals ~csi:true () in
  check "(m) field off: no guard compares with the write index"
    (offered (" " ^ wn) off = 0);
  check "(m) field on adds guard qualifiers"
    (List.length on > List.length off);
  let anc_on = guard_quals ~csi:true ~anc:true ~gsi:true () in
  check
    (sprintf "(m) with anchors, guards compare with the anchor %s (got %d)"
       anchor (offered (" " ^ anchor) anc_on))
    (offered (" " ^ anchor) anc_on >= 2);
  check "(m) without anchors, no anchor in the guards"
    (offered (" " ^ anchor) on = 0);
  check "(m) field on without write indices: guards as off"
    (List.equal String.equal
       (guard_quals ~renamed:true ~gsi:true ())
       (guard_quals ~renamed:true ()));
  same_template "(m) field on without guards: as off"
    (templates ~csi:true ~gsi:true ~phis ~cells:1 ~guard:false params [])
    (templates ~csi:true ~phis ~cells:1 ~guard:false params []);
  let flat = [ (n, int); (s, int) ] in
  same_template "(m) no cell path: field on as off"
    (templates ~csi:true ~gsi:true ~phis ~cells:1 ~guard:true flat [])
    (templates ~phis ~cells:1 ~guard:true flat [])

(* (n): whole-array equalities leave a celled template's holes, and only
   those, and only a celled template's *)
let () =
  let va = Term.mk_var a arr and vb = Term.mk_var b arr in
  let vn = Term.mk_var n int and vm = Term.mk_var m int in
  let store = T_array.mk_store int int vb vn (T_int.zero ()) in
  let whole =
    [
      Formula.eq va vb;
      Formula.eq va store;
      Formula.neq va vb;
      Formula.mk_neg (Formula.eq store va);
    ]
  in
  let others =
    [
      Formula.geq vn vm;
      Formula.geq vn (T_int.zero ());
      Formula.eq
        (T_array.mk_select int int va vn)
        (T_array.mk_select int int vb vn);
    ]
  in
  check "(n) the helper recognises every whole-array (dis)equality"
    (List.for_all whole ~f:PCSatCommon.CellQual.is_whole_array_equality);
  check "(n) the helper recognises nothing else"
    (not (List.exists others ~f:PCSatCommon.CellQual.is_whole_array_equality));
  let quals = whole @ others in
  let is_whole_str =
    (* the strings of the whole-array atoms as a hole prints them, under the
       same positional renaming *)
    fun t q_str ->
      List.exists whole ~f:(fun w ->
          let ren =
            Map.Poly.of_alist_exn
            @@ List.mapi (binder_env t) ~f:(fun i (x, _) ->
                   (x, Ident.Tvar (sprintf "#%d" i)))
          in
          String.equal q_str (Formula.str_of (Formula.rename ren w)))
  in
  let compare_celled label ~guard params =
    List.iter2_exn
      (templates ~cut:false ~repl:false ~cells:1 ~guard params quals)
      (templates ~cut:false ~repl:false ~noeq:true ~cells:1 ~guard params quals)
      ~f:(fun (which, off) (_, on) ->
        let tag = sprintf "%s %s" label which in
        check
          (sprintf "(n) %s: same binders" tag)
          (List.equal String.equal (binder_sorts off) (binder_sorts on));
        check
          (sprintf "(n) %s: same number of holes" tag)
          (List.length (holes off) = List.length (holes on));
        let qoff = List.map (holes off) ~f:(hole_quals off)
        and qon = List.map (holes on) ~f:(hole_quals on) in
        check
          (sprintf "(n) %s: no whole-array equality with the field on" tag)
          (not
             (List.exists (List.concat qon) ~f:(is_whole_str on)));
        check
          (sprintf "(n) %s: every other qualifier kept, hole by hole" tag)
          (List.equal (List.equal String.equal)
             (List.map qoff
                ~f:(List.filter ~f:(Fn.non (is_whole_str off))))
             qon);
        if String.equal which "plain" then
          check
            (sprintf "(n) %s: the field off offers the equalities" tag)
            (List.exists (List.concat qoff) ~f:(is_whole_str off)))
  in
  let params = [ (a, arr); (b, arr); (n, int); (m, int) ] in
  compare_celled "celled" ~guard:false params;
  compare_celled "celled, guards" ~guard:true params;
  (* no cell column: the template is the same with the field on *)
  same_template "(n) no cell per array: field on as off"
    (templates ~cut:false ~repl:false ~cells:0 ~guard:false params quals)
    (templates ~cut:false ~repl:false ~noeq:true ~cells:0 ~guard:false params quals);
  let flat = [ (n, int); (m, int) ] in
  same_template "(n) no array: field on as off"
    (templates ~cut:false ~repl:false ~cells:1 ~guard:true flat others)
    (templates ~cut:false ~repl:false ~noeq:true ~cells:1 ~guard:true flat others)

let () =
  printf "cell guard: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
