(* Does the template of a function into a universally quantified sort offer,
   as candidate results, exactly the values the arguments make available --
   the arguments of that sort and the values stored inside datatype-sorted
   arguments -- and refuse, by its own exception, when there are none?

   A functional predicate whose result sort is a universally quantified sort
   arises from a skolemised existential: [exists r. v = Break r /\ ...] under
   universals [v : ControlFlow<a>, ...] is witnessed by the [Break] payload of
   [v], and no argument has the sort [a] itself.  Offering only the arguments
   of the sort made the template generator raise an uncaught failure there.

   Checked, with no solver run:
     (a) the selector chains [svar_sel_terms] reaches, for a depth bound, a
         non-recursive datatype, a recursive one (entered once per chain) and
         a nested one (reached only when the bound allows two selectors);
     (b) a template is built where only a datatype argument holds the sort,
         and every free variable of the predicate it builds is an argument,
         the result or a template parameter, so nothing of the sort is
         invented;
     (d) the stored values are a fallback: with an argument of the sort
         present the candidates are exactly the arguments of the sort, even
         beside a datatype argument holding one and a hypothesis-space term
         of the sort, and with none they are the stored values;
     (c) with no argument reaching the sort the generator raises
         [No_function_template], which the template modules turn into the
         unsupported-input refusal answered [unknown].
     (e) an array result whose element sort has no template (an unreached
         universally quantified sort, a sequence) raises the same exception,
         while an array of integers still gets its constant-array template.
     dune build test/svar_witness.exe && ./_build/default/test/svar_witness.exe *)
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

let sv = Ident.Svar "a8"
let sa = Sort.SVar sv
let int = T_int.SInt

(* ControlFlow<a8> = Continue (Int) | Break (a8) *)
let cf_dt =
  let conses =
    [
      Datatype.mk_cons "Continue" ~sels:[ Datatype.mk_sel "cont0" int ];
      Datatype.mk_cons "Break" ~sels:[ Datatype.mk_sel "brk0" sa ];
    ]
  in
  Datatype.make "CF" [ { (Datatype.mk_dt "CF" []) with conses } ] Datatype.FDt

(* List<a8> = nil | cons (a8, List<a8>), the recursive position by name *)
let lst_dt =
  let conses =
    [
      Datatype.mk_cons "nilA";
      Datatype.mk_cons "consA"
        ~sels:[ Datatype.mk_sel "hdA" sa; Datatype.mk_insel "tlA" "LA" [] ];
    ]
  in
  Datatype.make "LA" [ { (Datatype.mk_dt "LA" []) with conses } ] Datatype.FDt

(* Wrap = wrap (CF): the sort two selectors deep *)
let wrap_dt =
  let conses =
    [ Datatype.mk_cons "wrap" ~sels:[ Datatype.mk_sel "unwrap" (T_dt.SDT cf_dt) ] ]
  in
  Datatype.make "Wrap" [ { (Datatype.mk_dt "Wrap" []) with conses } ] Datatype.FDt

let () =
  List.iter [ cf_dt; lst_dt; wrap_dt ] ~f:(fun dt ->
      update_dtenv @@ DTEnv.update_dt (get_dtenv ()) dt)

let v = Ident.Tvar "v"
let l = Ident.Tvar "l"
let w = Ident.Tvar "w"
let x = Ident.Tvar "x"
let r = Ident.Tvar "r"
let s_cf = T_dt.SDT cf_dt
let s_lst = T_dt.SDT lst_dt
let s_wrap = T_dt.SDT wrap_dt
let strs ts = List.map ts ~f:Term.str_of

let same name got expected =
  let ok = List.equal String.equal (strs got) (strs expected) in
  if not ok then
    printf "  %s: got [%s], expected [%s]\n" name
      (String.concat ~sep:"; " (strs got))
      (String.concat ~sep:"; " (strs expected));
  check name ok

let () =
  let brk t = T_dt.mk_sel cf_dt "brk0" t in
  same "(a) a non-recursive datatype"
    (Templ.svar_sel_terms ~depth:1 sv [ (x, int); (v, s_cf) ])
    [ brk (Term.mk_var v s_cf) ];
  same "(a) a recursive datatype is entered once per chain"
    (Templ.svar_sel_terms ~depth:3 sv [ (l, s_lst) ])
    [ T_dt.mk_sel lst_dt "hdA" (Term.mk_var l s_lst) ];
  same "(a) a nested datatype is out of reach of one selector"
    (Templ.svar_sel_terms ~depth:1 sv [ (w, s_wrap) ])
    [];
  same "(a) and within reach of two"
    (Templ.svar_sel_terms ~depth:2 sv [ (w, s_wrap) ])
    [ brk (T_dt.mk_sel wrap_dt "unwrap" (Term.mk_var w s_wrap)) ];
  same "(a) an argument of the sort itself is not a chain"
    (Templ.svar_sel_terms ~depth:2 sv [ (r, sa) ])
    []

let tf_params : Templ.fun_tfp =
  {
    consts = [];
    terms = [];
    quals = [];
    shp = [ 1; 1 ];
    depth = 1;
    ext = 0;
    ubec = None;
    ubed = None;
    es = Set.Poly.empty;
    ubcc = None;
    ubcd = None;
    cs = Set.Poly.empty;
  }

let tf_sub_params : Templ.fun_tfsp =
  { lbec = None; lbcc = None; beec = None; becc = None; bxec = false; bxcc = false;
    spec = false; spcc = false; spmec = Templ.l1_box_min; spmcc = Templ.l1_box_min }

let print _ = ()

let () =
  let params = [ (x, int); (v, s_cf); (Ident.Tvar "res", sa) ] in
  match
    Templ.gen_fn_predicate ~print ~ignore_bool:true tf_params tf_sub_params
      params
  with
  | t ->
      let allowed =
        Set.union
          (Set.Poly.of_list (List.map params ~f:fst))
          (Map.Poly.key_set t.templ_params)
      in
      let free = Formula.tvs_of t.pred in
      check "(b) the template mentions only arguments, the result and parameters"
        (Set.is_subset free ~of_:allowed);
      check "(b) the stored value is a candidate"
        (String.is_substring (Formula.str_of t.pred) ~substring:"brk0")
  | exception exn_ ->
      print_endline ("  raised " ^ Exn.to_string exn_);
      check "(b) a template is built from a datatype argument" false

let () =
  let params = [ (x, int); (Ident.Tvar "b", T_bool.SBool); (r, sa) ] in
  match
    Templ.gen_fn_predicate ~print ~ignore_bool:true tf_params tf_sub_params
      params
  with
  | _ -> check "(c) no argument reaches the sort: refused" false
  | exception Templ.No_function_template _ -> check "(c) refused by its exception" true
  | exception exn_ ->
      print_endline ("  raised " ^ Exn.to_string exn_);
      check "(c) refused by its own exception" false

(* (e) an array whose element sort has no template is refused like the
   element itself, by the same exception, rather than given one fixed dummy
   array: an array of a universally quantified sort no argument reaches, and an
   array of sequences.  An array of integers, the control, is still built. *)
let () =
  let arr se = T_array.SArray (int, se) in
  let refused name se =
    match
      Templ.gen_fn_predicate ~print ~ignore_bool:true tf_params tf_sub_params
        [ (x, int); (r, arr se) ]
    with
    | _ -> check ("(e) " ^ name ^ ": refused") false
    | exception Templ.No_function_template _ ->
        check ("(e) " ^ name ^ ": refused by its exception") true
    | exception exn_ ->
        print_endline ("  raised " ^ Exn.to_string exn_);
        check ("(e) " ^ name ^ ": refused by its own exception") false
  in
  refused "an array of an unreached universally quantified sort" sa;
  refused "an array of sequences" (T_seq.SSeq int);
  match
    Templ.gen_fn_predicate ~print ~ignore_bool:true tf_params tf_sub_params
      [ (x, int); (r, arr int) ]
  with
  | t ->
      (* the dummy array has no parameters; a template has some *)
      check "(e) an array of integers: a template with parameters"
        (not (Map.Poly.is_empty t.templ_params))
  | exception exn_ ->
      print_endline ("  raised " ^ Exn.to_string exn_);
      check "(e) an array of integers: a template is built" false

let () =
  let vt = Term.mk_var v s_cf in
  let brk = T_dt.mk_sel cf_dt "brk0" vt in
  let tf = { tf_params with terms = [ brk ] } in
  let r2 = Ident.Tvar "r2" in
  same "(d) an argument of the sort: exactly the arguments"
    (Templ.svar_candidates ~print tf sv
       [ (r, sa); (x, int); (v, s_cf); (r2, sa) ])
    [ Term.mk_var r sa; Term.mk_var r2 sa ];
  same "(d) none: the stored values, each once"
    (Templ.svar_candidates ~print tf sv [ (x, int); (v, s_cf) ])
    [ brk ];
  same "(d) none and nothing stored: empty"
    (Templ.svar_candidates ~print tf_params sv [ (x, int) ])
    []

let () =
  printf "svar_witness: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
