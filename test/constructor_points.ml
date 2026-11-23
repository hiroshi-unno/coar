(* Does [PCSP.Problem.elim_constructor_points] -- the one-point rule through
 * constructor applications, which the reader applies before skolemising when
 * PCSat's [onepoint_constructor_binders] is on -- keep a formula equivalent,
 * remove exactly the binders it should, and leave alone what it must?
 *
 * Equivalence is asked of Z3 as one validity question per case and per
 * interpretation of the unknown [P] (true, false, two linear ones): the
 * unknown is replaced by its interpretation in the input and in the output,
 * and [input <=> output] must be valid with the free variables universal.
 * The cases it must leave alone: an existential with no unknown under it (a
 * quantified constraint, never skolemised), a bound variable occurring in two
 * fields of the constructor, and an equation whose other side mentions the
 * variable.
 *
 * Build and run with
 *   dune build test/constructor_points.exe && ./_build/default/test/constructor_points.exe
 *
 * Given [.smt2] files as arguments it is instead a census, with no solver
 * asked: each file is read as PCSat reads it ([PCSP.Parser.from_smt2_file],
 * functional witnesses) with the rewrite off and on, and a line gives the
 * number of functional-predicate unknowns of each reading and the file, or
 * the exception the reader raised. *)

open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0
let undecided = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

let valid phi =
  match
    Z3Smt.Z3interface.check_valid ~timeout:(Some 20000) ~fresh_solver:true
      ~id:None (get_fenv ()) phi
  with
  | `Valid -> `Valid
  | `Invalid _ -> `Invalid
  | _ -> `Undecided

let iv name = Ident.Tvar name
let int n = T_int.from_int n
let var name sort = Term.mk_var (iv name) sort

let mk_single name cons sels =
  let dt = Datatype.make name [ Datatype.mk_dt name [] ] Datatype.FDt in
  Datatype.add_cons dt
    (Datatype.mk_cons cons
       ~sels:(List.map sels ~f:(fun (s, srt) -> Datatype.mk_sel s srt)))

let pair_dt = mk_single "P2" "p2" [ ("p2.0", T_int.SInt); ("p2.1", T_int.SInt) ]
let pair_sort = T_dt.SDT pair_dt
let nest_dt = mk_single "N2" "n2" [ ("n2.0", pair_sort); ("n2.1", T_int.SInt) ]
let nest_sort = T_dt.SDT nest_dt

let result_dt =
  let dt = Datatype.make "Res" [ Datatype.mk_dt "Res" [] ] Datatype.FDt in
  let okc = Datatype.mk_cons "Ok" ~sels:[ Datatype.mk_sel "Ok.0" T_int.SInt ] in
  let errc =
    Datatype.mk_cons "Err" ~sels:[ Datatype.mk_sel "Err.0" T_int.SInt ]
  in
  Datatype.add_cons (Datatype.add_cons dt okc) errc

let result_sort = T_dt.SDT result_dt
let pv = Ident.Pvar "P"
let papp t = Formula.mk_atom (Atom.mk_pvar_app pv [ T_int.SInt ] [ t ])

let interps =
  let z = iv "#z" in
  let zv = Term.mk_var z T_int.SInt in
  List.map
    [
      ("true", Formula.mk_true ());
      ("false", Formula.mk_false ());
      ("z >= 0", Formula.geq zv (int 0));
      ("z = 1", Formula.eq zv (int 1));
    ]
    ~f:(fun (name, body) ->
      (name, Map.Poly.singleton pv ([ (z, T_int.SInt) ], body)))

let rec binders = function
  | Formula.Bind (_, xs, body, _) -> List.map xs ~f:fst @ binders body
  | Formula.UnaryOp (_, p, _) -> binders p
  | Formula.BinaryOp (_, p1, p2, _) -> binders p1 @ binders p2
  | _ -> []

let equivalent name phi =
  let out = PCSP.Problem.elim_constructor_points phi in
  List.iter interps ~f:(fun (iname, psub) ->
      let inst f = Formula.subst_preds psub f in
      match valid (Formula.mk_iff (inst phi) (inst out)) with
      | `Valid ->
          incr ok;
          printf "ok   %s: equivalent at P := %s\n" name iname
      | `Invalid ->
          incr bad;
          printf "FAIL %s: NOT equivalent at P := %s\n  in:  %s\n  out: %s\n"
            name iname (Formula.str_of phi) (Formula.str_of out)
      | `Undecided ->
          incr undecided;
          printf "UNDECIDED %s at P := %s\n  out: %s\n" name iname
            (Formula.str_of out));
  check
    (name ^ ": free variables kept")
    (Set.equal (Formula.tvs_of out) (Formula.tvs_of phi));
  out

let untouched name phi =
  let out = PCSP.Problem.elim_constructor_points phi in
  check (name ^ ": binders kept")
    (List.equal Ident.tvar_equal (binders out) (binders phi));
  ignore (equivalent name phi)

let fn_count file =
  let pcsp =
    PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true
      ~skolem_pred:true file
  in
  let senv = PCSP.Problem.senv_of pcsp in
  Map.Poly.counti (PCSP.Problem.kind_map_of pcsp) ~f:(fun ~key ~data ->
      Kind.is_fn data && Map.Poly.mem senv key)

let census files =
  List.iter files ~f:(fun file ->
      let read on =
        PCSP.Problem.onepoint_constructor_binders := on;
        match fn_count file with
        | n -> Int.to_string n
        | exception exn -> "exn:" ^ String.prefix (Exn.to_string exn) 60
      in
      let off = read false in
      let on = read true in
      printf "%s\t%s\t%s\t%s\n" (if String.equal off on then "same" else "changed")
        off on file);
  printf "census: %d files\n" (List.length files)

let () =
  match List.tl (Array.to_list (Sys.get_argv ())) with
  | Some (_ :: _ as files) ->
      census files;
      exit 0
  | _ -> ()

let () =
  let v = var "v" result_sort in
  let q = var "q" T_int.SInt in
  let r = var "r" T_int.SInt in
  (* 1: the shape the reader meets, an enum matched in a clause body *)
  let phi =
    Formula.mk_exists
      [ (iv "q", T_int.SInt) ]
      (Formula.and_of
         [ Formula.eq v (T_dt.mk_cons result_dt "Ok" [ q ]); papp q ])
  in
  let out = equivalent "enum field" phi in
  check "enum field: binder removed" (List.is_empty (binders out));
  (* the same written the other way round *)
  let out =
    equivalent "enum field, sides swapped"
      (Formula.mk_exists
         [ (iv "q", T_int.SInt) ]
         (Formula.and_of
            [ Formula.eq (T_dt.mk_cons result_dt "Ok" [ q ]) v; papp q ]))
  in
  check "enum field, sides swapped: binder removed" (List.is_empty (binders out));
  (* 2: two constructors deep, with the other fields fixed by literals *)
  let w = var "w" nest_sort in
  let out =
    equivalent "nested fields"
      (Formula.mk_exists
         [ (iv "q", T_int.SInt) ]
         (Formula.and_of
            [
              Formula.eq w
                (T_dt.mk_cons nest_dt "n2"
                   [ T_dt.mk_cons pair_dt "p2" [ q; int 3 ]; int 5 ]);
              papp q;
            ]))
  in
  check "nested fields: binder removed" (List.is_empty (binders out));
  (* 3: a block of two, the second fixed by a plain equation over the first *)
  let out =
    equivalent "block of two"
      (Formula.mk_exists
         [ (iv "q", T_int.SInt); (iv "r", T_int.SInt) ]
         (Formula.and_of
            [
              Formula.eq v (T_dt.mk_cons result_dt "Err" [ q ]);
              Formula.eq r (T_int.mk_add q (int 1));
              papp r;
            ]))
  in
  check "block of two: both binders removed" (List.is_empty (binders out));
  (* 4: under a universal, as a body universal over a nested match is *)
  ignore
    (equivalent "under a universal"
       (Formula.mk_forall
          [ (iv "v", result_sort) ]
          (Formula.or_of
             [
               papp (int 7);
               Formula.mk_exists
                 [ (iv "q", T_int.SInt) ]
                 (Formula.and_of
                    [ Formula.eq v (T_dt.mk_cons result_dt "Ok" [ q ]); papp q ]);
             ])));
  (* what must be left alone *)
  untouched "no unknown under the existential"
    (Formula.mk_exists
       [ (iv "q", T_int.SInt) ]
       (Formula.and_of
          [ Formula.eq v (T_dt.mk_cons result_dt "Ok" [ q ]); Formula.gt q (int 0) ]));
  let pr = var "pr" pair_sort in
  untouched "variable in two fields"
    (Formula.mk_exists
       [ (iv "q", T_int.SInt) ]
       (Formula.and_of
          [ Formula.eq pr (T_dt.mk_cons pair_dt "p2" [ q; q ]); papp q ]));
  untouched "variable on both sides"
    (Formula.mk_exists
       [ (iv "q", T_int.SInt) ]
       (Formula.and_of
          [
            Formula.eq
              (T_dt.mk_cons result_dt "Ok" [ T_int.mk_add q (int 1) ])
              (T_dt.mk_cons result_dt "Ok" [ q ]);
            papp q;
          ]));
  ignore r;
  printf "constructor_points: %d ok, %d failed, %d undecided\n" !ok !bad
    !undecided;
  if !bad > 0 then exit 1
