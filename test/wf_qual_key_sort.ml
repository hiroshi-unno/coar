(* Are the qualifier keys of the NWF and parity templates integer-sorted when
   every parameter of the template is a bit-vector?

   A qualifier enters a template as [(k > 0 => q) /\ (k < 0 => not q)]
   ([Templ.gen_from_qualifiers]), so its key [k] is compared with the integer
   0 and must be an integer parameter.  The NWF and parity templates draw
   their tags' keys themselves; they once drew them with the template's
   numeric sort, whose first parameter is the bit-vector sort when every
   parameter is a word (that position is meant for an affine constant), and
   the instantiated template then compared a word with an integer, which Z3
   refused with a sort mismatch on a bit-vector termination problem.  This
   test builds both templates over two 32-bit words and one 64-bit word per
   side with two qualifiers per side, and checks per template that
   (1) every qualifier key of [hole_quals_map] is bound in [templ_params];
   (2) every such key is integer-sorted;
   and, as a control, that the same templates over integer parameters pass
   (1) and (2) as well.  The result is the exit status. *)
open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let check name b =
  if b then incr ok
  else (
    incr bad;
    printf "VIOLATION: %s\n" name)

let tv s = Ident.Tvar s

let tfp : Templ.wf_pred_tfp =
  {
    consts = [];
    terms = [];
    quals = [];
    shp = [ 1 ];
    nl = 1;
    ubrc = None;
    ubrd = None;
    ubdc = None;
    ubdd = None;
    ds = Set.Poly.of_list [ Z.zero; Z.one ];
  }

let tsfp : Templ.wf_pred_tsfp =
  {
    extra_terms =
      (match Templ.ranking_extra_terms_of_yojson (`Assoc []) with
      | Ok e -> e
      | Error e -> failwith e);
    norm_type = Templ.L1;
    lbrc = None;
    lbdc = None;
    berc = None;
    bedc = None;
  }

(* [sorts] per side; the qualifiers compare the first two parameters of a
   side with zero and with each other *)
let side ~pre sorts =
  let params = List.mapi sorts ~f:(fun i s -> (tv (sprintf "%s%d" pre i), s)) in
  let var i = Term.mk_var (fst (List.nth_exn params i)) (snd (List.nth_exn params i)) in
  let zero s =
    match s with
    | T_bv.SBV size -> T_bv.mk_bvnum ~size Z.zero
    | _ -> T_int.zero ()
  in
  let geq s a b =
    match s with
    | T_bv.SBV size -> Formula.mk_atom (T_bv.mk_bvgeq ~size ~signed:(Some true) a b)
    | _ -> Formula.geq a b
  in
  let s0 = snd (List.hd_exn params) in
  let quals = [ geq s0 (var 0) (zero s0); geq s0 (var 0) (var 1) ] in
  (params, quals)

let keys_ok ~name (t : Templ.templ_wf_pred) =
  List.iter t.hole_quals_map ~f:(fun (_hole, quals) ->
      List.iter quals ~f:(fun (key, _) ->
          match Map.Poly.find t.templ_params key with
          | None -> check (name ^ ": key " ^ Ident.name_of_tvar key ^ " unbound") false
          | Some s -> (
              check (name ^ ": key bound") true;
              match Logic.ExtTerm.to_old_sort s with
              | T_int.SInt -> check (name ^ ": key integer-sorted") true
              | s' ->
                  check
                    (sprintf "%s: key %s has sort %s" name (Ident.name_of_tvar key)
                       (Term.str_of_sort s'))
                    false)));
  check (name ^ ": has a qualifier hole")
    (List.exists t.hole_quals_map ~f:(fun (_, q) -> not (List.is_empty q)))

let run ~name sorts =
  let px, qx = side ~pre:"x" sorts and py, qy = side ~pre:"y" sorts in
  let print _ = () in
  let tables () = (Hashtbl.Poly.create (), Hashtbl.Poly.create (), Hashtbl.Poly.create ()) in
  let tag_x = tv "tag_x" and tag_y = tv "tag_y" in
  let nwf =
    Templ.gen_simplified_nwf_predicate ~print (tables ()) tfp tsfp
      ([], tag_x, px, tag_y, py) (qx, []) (qy, [])
  in
  keys_ok ~name:(name ^ " nwf") nwf;
  let sigma = Map.Poly.of_alist_exn [ (tag_x, 1); (tag_y, 1) ] in
  List.iter [ false; true ] ~f:(fun nested_levels ->
      let parity =
        Templ.gen_simplified_parity_predicate ~nested_levels ~print (tables ())
          (1, sigma, Fn.id, Set.Poly.empty) tfp tsfp (tag_x, px, tag_y, py)
          (qx, []) (qy, [])
      in
      keys_ok ~name:(sprintf "%s parity nested=%b" name nested_levels) parity)

let () =
  run ~name:"bit-vector" [ T_bv.SBV (Some 32); T_bv.SBV (Some 32); T_bv.SBV (Some 64) ];
  run ~name:"integer control" [ T_int.SInt; T_int.SInt; T_int.SInt ];
  printf "wf_qual_key_sort: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
