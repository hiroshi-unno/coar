(* With [linear_own_args_only] (FNPredicate's [fn_linear_part_own_args_only]),
   does the template of a function into an integer sort put the coefficients
   of its affine part on the function's own numeric arguments only, leaving
   the hypothesis-space terms to the selector, and is the template unchanged
   with the switch off?

   Checked, with no solver run, for one expression ([shp = [1]]) and for two
   guarded ones ([shp = [1; 1]]), over arguments [x, y : Int], [b : Bool] and
   hypothesis-space terms [x + y], [x - y], [y * 2] of the result sort:
     (a) off: the template built with the switch [false] and without the
         argument print the same up to the fresh names of parameters, holes
         and qualifiers;
     (b) on: the coefficients bounded by the expression coefficient bound are
         exactly two per expression (one per integer argument), against five
         with the switch off, and each occurs in the function;
     (c) on: the selector's bounds, the condition coefficient count and the
         candidate terms the selector offers are those of the switch off, and
         no free variable of the function is anything but an argument, the
         result or a template parameter.
     dune build test/fn_linear_args.exe && ./_build/default/test/fn_linear_args.exe *)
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

(* rename every [#name123] and [hole123] token by first occurrence, so that
   two builds that draw different fresh names compare equal when they have the
   same shape *)
let normalise s =
  let tbl = Hashtbl.create (module String) in
  let buf = Buffer.create (String.length s) in
  let n = String.length s in
  let rec go i =
    if i >= n then ()
    else if
      Char.equal s.[i] '#'
      || i + 4 < n
         && String.equal (String.sub s ~pos:i ~len:4) "hole"
         && Char.is_digit s.[i + 4]
    then (
      let j = ref (i + 1) in
      while !j < n && Char.is_alphanum s.[!j] do
        incr j
      done;
      let tok = String.sub s ~pos:i ~len:(!j - i) in
      let id =
        Hashtbl.find_or_add tbl tok ~default:(fun () -> Hashtbl.length tbl)
      in
      Buffer.add_string buf (sprintf "#%d" id);
      go !j)
    else (
      Buffer.add_char buf s.[i];
      go (i + 1))
  in
  go 0;
  Buffer.contents buf

let int = T_int.SInt
let x = Ident.Tvar "x"
let y = Ident.Tvar "y"
let b = Ident.Tvar "b"
let r = Ident.Tvar "r"
let vx = Term.mk_var x int
let vy = Term.mk_var y int

let hs_terms =
  [ T_int.mk_add vx vy; T_int.mk_sub vx vy; T_int.mk_mul vy (T_int.from_int 2) ]

let tf_params shp : Templ.fun_tfp =
  {
    consts = [];
    terms = hs_terms;
    quals = [ Formula.geq vx vy ];
    shp;
    depth = 1;
    ext = 0;
    ubec = Some (Z.of_int 1);
    ubed = Some Z.zero;
    es = Set.Poly.singleton Z.zero;
    ubcc = Some (Z.of_int 1);
    ubcd = Some Z.zero;
    cs = Set.Poly.singleton Z.zero;
  }

let tf_sub_params : Templ.fun_tfsp =
  { lbec = None; lbcc = None; beec = None; becc = None; bxec = false; bxcc = false;
    spec = false; spcc = false; spmec = Templ.l1_box_min; spmcc = Templ.l1_box_min }

let print _ = ()
let params = [ (x, int); (y, int); (b, T_bool.SBool); (r, int) ]

let build ?linear_own_args_only shp =
  Templ.gen_fn_predicate ?linear_own_args_only ~print ~ignore_bool:true
    (tf_params shp) tf_sub_params params

let show (t : Templ.templ_func_pred) =
  normalise
  @@ String.concat ~sep:"\n"
       [
         Formula.str_of t.pred;
         Formula.str_of t.expr_selectors_bounds;
         Formula.str_of t.expr_coeffs_bounds;
         Formula.str_of t.expr_const_bounds;
         Formula.str_of t.cond_coeffs_bounds;
         Formula.str_of t.cond_const_bounds;
         string_of_int (Map.length t.templ_params);
       ]

let params_of phi = Set.filter (Formula.tvs_of phi) ~f:Ident.is_parameter

let () =
  List.iter
    [ ("shp=[1]", [ 1 ], 1); ("shp=[1;1]", [ 1; 1 ], 2) ]
    ~f:(fun (name, shp, nd) ->
      let absent = build shp in
      let off = build ~linear_own_args_only:false shp in
      let on = build ~linear_own_args_only:true shp in
      check (name ^ " (a) off = absent") (String.equal (show absent) (show off));
      let ce t = Set.length (params_of t.Templ.expr_coeffs_bounds) in
      check
        (sprintf "%s (b) on: %d expression coefficients, expected %d" name
           (ce on) (2 * nd))
        (ce on = 2 * nd);
      check
        (sprintf "%s (b) off: %d expression coefficients, expected %d" name
           (ce off) (5 * nd))
        (ce off = 5 * nd);
      check
        (name ^ " (b) on: every expression coefficient is in the function")
        (Set.is_subset (params_of on.expr_coeffs_bounds)
           ~of_:(Formula.tvs_of on.pred));
      check
        (name ^ " (c) selector bounds unchanged")
        (String.equal
           (normalise (Formula.str_of on.expr_selectors_bounds))
           (normalise (Formula.str_of off.expr_selectors_bounds)));
      check
        (name ^ " (c) condition coefficient count unchanged")
        (Set.length (params_of on.cond_coeffs_bounds)
        = Set.length (params_of off.cond_coeffs_bounds));
      let pred_str = Formula.str_of on.pred in
      List.iter hs_terms ~f:(fun t ->
          check
            (sprintf "%s (c) the selector offers %s" name (Term.str_of t))
            (String.is_substring pred_str ~substring:(Term.str_of t)));
      let allowed v =
        Ident.is_parameter v
        || Map.mem on.templ_params v
        || List.mem [ x; y; b; r ] v ~equal:Stdlib.( = )
      in
      check
        (name ^ " (c) free variables are arguments, the result or parameters")
        (Set.for_all (Formula.tvs_of on.pred) ~f:allowed))

let () =
  printf "fn_linear_args: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
