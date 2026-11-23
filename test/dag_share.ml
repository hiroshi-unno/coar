(* Does [Common.DagShare.share] return a value structurally equal to its
   input, with every two structurally equal subvalues one block, keeping the
   blocks it must keep by identity?

   (a) A generic value built from a variant with integers, strings, nested
       nodes, big integers (custom blocks), closures, lazy values and an
       extensible variant's constructors, with each subtree built twice
       independently: the result must be equal to the input (an equality that
       compares closures and lazies by identity and the rest structurally),
       fully shared (DagCensus: as many physical blocks as distinct ones,
       counting the identity-kept blocks as the input had them), the closures
       and lazies the same blocks, and [share] idempotent up to physical
       identity of the root.
   (b) A LogicOld formula made a tree by sequential substitution
       ([x_i := x_{i+1} + x_{i+1}] applied one after the other, as the LTS
       conversion's weakest preconditions do): its print and [Stdlib.compare]
       must be unchanged, and its block count must fall from exponential in
       the chain to linear.

   Build and run with
     dune build test/dag_share.exe && ./_build/default/test/dag_share.exe *)
open Core
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let check name b =
  if b then incr ok
  else (
    incr bad;
    printf "VIOLATION: %s\n" name)

type ext = ..
type ext += E0 | E1 of int

type v =
  | Leaf of int
  | Str of string
  | Node of v * v
  | Big of Z.t
  | Fn of (int -> int)
  | Lz of int Lazy.t
  | Ex of ext
  | Rec of { a : v; b : string; c : int }

let rec equal x y =
  match (x, y) with
  | Leaf a, Leaf b -> a = b
  | Str a, Str b -> String.equal a b
  | Node (a1, b1), Node (a2, b2) -> equal a1 a2 && equal b1 b2
  | Big a, Big b -> Z.equal a b
  | Fn f, Fn g -> phys_equal f g
  | Lz a, Lz b -> phys_equal a b
  | Ex E0, Ex E0 -> true
  | Ex (E1 a), Ex (E1 b) -> a = b
  | Rec r1, Rec r2 -> equal r1.a r2.a && String.equal r1.b r2.b && r1.c = r2.c
  | _ -> false

(* the closures and lazies of a value, in order *)
let rec opaque acc = function
  | Fn f -> Obj.repr f :: acc
  | Lz l -> Obj.repr l :: acc
  | Node (a, b) -> opaque (opaque acc a) b
  | Rec r -> opaque acc r.a
  | Leaf _ | Str _ | Big _ | Ex _ -> acc

(* Every block reachable from [v], once each (by identity). *)
let blocks (v : 'a) : Obj.t list =
  let seen = Hashtbl.Poly.create () in
  let acc = ref [] in
  let rec go o =
    if not (Obj.is_int o) then
      let k = Common.DagCensus.address o in
      if not (Hashtbl.mem seen k) then (
        Hashtbl.set seen ~key:k ~data:();
        acc := o :: !acc;
        let tag = Obj.tag o in
        if tag < Obj.cont_tag then
          for i = 0 to Obj.size o - 1 do
            go (Obj.field o i)
          done)
  in
  Gc.full_major ();
  go (Obj.repr v);
  !acc

(* structural equality of two blocks, the blocks [share] keeps by identity
   compared by identity and strings by content *)
let rec obj_equal (a : Obj.t) (b : Obj.t) =
  if phys_equal a b then true
  else if Obj.is_int a || Obj.is_int b then false
  else
    let ta = Obj.tag a in
    if ta <> Obj.tag b then false
    else if ta = Obj.string_tag then String.equal (Obj.obj a) (Obj.obj b)
    else if ta >= Obj.cont_tag then false
    else
      Obj.size a = Obj.size b
      && List.for_all
           (List.range 0 (Obj.size a))
           ~f:(fun i -> obj_equal (Obj.field a i) (Obj.field b i))

(* the number of pairs of distinct blocks of [v] that are structurally equal:
   0 for a maximally shared value *)
let unshared_pairs (v : 'a) : int =
  let bs = Array.of_list (blocks v) in
  let n = ref 0 in
  for i = 0 to Array.length bs - 1 do
    for j = i + 1 to Array.length bs - 1 do
      if obj_equal bs.(i) bs.(j) then incr n
    done
  done;
  !n

let succ_fn x = x + 1
let shared_lazy = lazy 3

(* a pseudo-random value of depth [d], built from scratch on each call, so two
   calls with the same seed give equal values with no block in common (but
   the closure and the lazy, which are the same two blocks everywhere) *)
let rec build seed d =
  if d = 0 then
    match seed mod 7 with
    | 0 -> Leaf seed
    | 1 -> Str (sprintf "s%d" (seed mod 5))
    | 2 -> Big (Z.of_string (sprintf "%d00000000000000000000" (seed mod 3)))
    | 3 -> Fn succ_fn
    | 4 -> Lz shared_lazy
    | 5 -> Ex (if seed mod 2 = 0 then E0 else E1 (seed mod 4))
    | _ -> Leaf (seed mod 3)
  else
    let l = build ((seed * 31) + 7) (d - 1) in
    let r = build ((seed * 17) + 3) (d - 1) in
    if seed mod 3 = 0 then
      Rec { a = Node (l, r); b = sprintf "r%d" (seed mod 2); c = seed mod 5 }
    else Node (l, r)

let generic () =
  for seed = 1 to 40 do
    let d = 3 + (seed mod 5) in
    (* the same subtree twice, independently built, so the input is a tree
       with duplicates *)
    let v = Node (build seed d, Node (build seed d, build (seed + 1) d)) in
    let s = Common.DagShare.share v in
    check (sprintf "generic %d: equal" seed) (equal v s);
    check
      (sprintf "generic %d: identity-kept blocks kept" seed)
      (List.equal phys_equal (opaque [] v) (opaque [] s));
    let _, distinct_v = Common.DagCensus.count v in
    let phys_s, distinct_s = Common.DagCensus.count s in
    check
      (sprintf "generic %d: same distinct count" seed)
      (distinct_v = distinct_s);
    (* fully shared: no two distinct blocks structurally equal (big
       integers are custom blocks, kept by identity, and compared so) *)
    check (sprintf "generic %d: fully shared" seed) (unshared_pairs s = 0);
    ignore (phys_s : int);
    let s2 = Common.DagShare.share s in
    check (sprintf "generic %d: idempotent" seed) (equal s s2);
    let phys_s2, _ = Common.DagCensus.count s2 in
    check (sprintf "generic %d: idempotent count" seed) (phys_s2 = phys_s)
  done

let integer_boundaries () =
  List.iter
    [
      (0, Int.min_value);
      (Int.min_value, 0);
      (-1, Int.max_value);
      (Int.max_value, -1);
    ]
    ~f:(fun (a, b) ->
      let name = sprintf "integer boundaries %d/%d" a b in
      let v = [ Leaf a; Leaf b; Leaf a; Leaf b ] in
      let s = Common.DagShare.share v in
      check (name ^ ": equal") (List.equal equal v s);
      match s with
      | [ a1; b1; a2; b2 ] ->
          check (name ^ ": distinct values kept") (not (phys_equal a1 b1));
          check
            (name ^ ": equal values shared")
            (phys_equal a1 a2 && phys_equal b1 b2)
      | _ -> check (name ^ ": shape") false)

let formula () =
  let n = 18 in
  let x i = Ast.Ident.Tvar (sprintf "x%d" i) in
  let var i = Term.mk_var (x i) T_int.SInt in
  (* phi = x0 >= 0, then x_i := x_{i+1} + x_{i+1} for i = 0..n-1 one by one *)
  let phi =
    List.fold (List.range 0 n)
      ~init:(Formula.mk_atom (T_int.mk_geq (var 0) (T_int.mk_int Z.zero)))
      ~f:(fun phi i ->
        Formula.subst
          (Map.Poly.singleton (x i) (T_int.mk_add (var (i + 1)) (var (i + 1))))
          phi)
  in
  (* make it a tree: a substitution that rebuilds every occurrence *)
  let phi =
    Formula.subst
      (Map.Poly.singleton (x n)
         (T_int.mk_add (var (n + 1)) (T_int.mk_int Z.one)))
      phi
  in
  let phys_in, distinct_in = Common.DagCensus.count phi in
  let s = Common.DagShare.share phi in
  let phys_out, distinct_out = Common.DagCensus.count s in
  printf "formula: in phys=%d distinct=%d; out phys=%d distinct=%d\n" phys_in
    distinct_in phys_out distinct_out;
  check "formula: same print"
    (String.equal (Formula.str_of phi) (Formula.str_of s));
  check "formula: compare equal" (Stdlib.compare phi s = 0);
  check "formula: distinct unchanged" (distinct_in = distinct_out);
  check "formula: fully shared" (unshared_pairs s = 0);
  (* the census is exact: a fully shared value has as many structurally
     distinct blocks as physical ones *)
  check "formula: census exact on the shared form" (distinct_out = phys_out);
  check "formula: was a tree" (phys_in > 1000 * phys_out / 100)

let () =
  generic ();
  integer_boundaries ();
  formula ();
  printf "dag_share: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
