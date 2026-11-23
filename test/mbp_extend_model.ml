(* Does model-based projection cope with a model that leaves free a variable
   whose value the formula does not need at that model?

   [MbpProject.get_mbp_with] completes its model to the preprocessed formula
   before reading the sign of every atom at it.  A variable that occurs only in
   a disjunct the model already falsifies (or whose disjunction the model
   already makes true) disappears when the model is substituted and the result
   simplified, so nothing asks for a value of it; the projection then evaluates
   an atom mentioning it and fails with "<var> is not bound".  MuStrat met this
   as a chain region that could not be built: its caller ([MbpRegion.project])
   treats a raise as no region.

   Cases, each run through both entry points ([MbpProject.get_mbp_with] and
   [MbpRegion.project]):
   - (ground) [(x = 0 /\ y > 0) \/ z = 1] at {x |-> 1, z |-> 1}, keeping x:
     the formula is ground and true at the model, y is never assigned;
   - (non-ground) the same conjoined with [w > 0] and w left free: the
     simplified formula is [w > 0], one satisfiability call assigns w and
     nothing assigns y;
   - (needed) [(x = 0 /\ y > 0) \/ z = 1] at {x |-> 0, z |-> 0}: y must be
     positive, a control that the completion does not override what the
     formula forces.
   For each, the projection must return without raising, and the result must
   (1) mention only kept variables, (2) hold at the model restricted to them,
   and (3) imply the existential closure of the input over the others (asked
   of Z3), and the projection's own checks under [check_validity] must pass.
   Mutant that must be caught: the projection as it stood before the
   completion (the model returned unchanged when the formula is ground at it,
   and only the satisfiability call's own variables bound otherwise) raises
   "y is not bound" on the first two cases.

   Build and run with
     dune build test/mbp_extend_model.exe && ./_build/default/test/mbp_extend_model.exe
   Expected output ends with "fails 0". *)

open Core
open Ast
open Ast.LogicOld

let fails = ref 0
let oks = ref 0

let check name b =
  if b then incr oks
  else (
    incr fails;
    printf "FAIL %s\n%!" name)

let i n = T_int.mk_int (Z.of_int n)
let v name = Term.mk_var (Ident.Tvar name) T_int.SInt
let eq a b = Formula.eq a b
let gt a b = Formula.gt a b
let x = v "x"
let y = v "y"
let z = v "z"
let w = v "w"
let model l = Map.Poly.of_alist_exn (List.map l ~f:(fun (n, k) -> (Ident.Tvar n, i k)))
let base = Formula.or_of [ Formula.and_of [ eq x (i 0); gt y (i 0) ]; eq z (i 1) ]

let implies_exists ~kept phi res =
  let elim =
    Set.to_list
    @@ Set.filter (Formula.term_sort_env_of phi) ~f:(fun (x, _) ->
           not (List.mem kept x ~equal:Ident.tvar_equal))
  in
  let vc = Formula.mk_imply res (Formula.mk_exists_if_bounded elim phi) in
  match
    Z3Smt.Z3interface.check_valid ~id:None (FunEnv.mk_empty ()) vc
  with
  | `Valid -> true
  | _ -> false

let run name phi m kept_names =
  let kept = List.map kept_names ~f:(fun n -> (Ident.Tvar n, T_int.SInt)) in
  let kept_ids = List.map kept ~f:fst in
  let kept_set = Set.Poly.of_list kept_ids in
  let restricted = Map.Poly.filter_keys m ~f:(Set.mem kept_set) in
  (* the projection itself *)
  let eliminated =
    Set.filter (Formula.term_sort_env_of phi) ~f:(fun (x, _) ->
        not (Set.mem kept_set x))
  in
  (match
     Interpolation.MbpProject.get_mbp_with
       ~conditionals:(Interpolation.MbpProject.All_paths_up_to 1_000)
       ~check_validity:false ~print:(fun _ -> ()) m eliminated phi
   with
  | res ->
      printf "%s: get_mbp_with -> %s\n%!" name (Formula.str_of res);
      check (name ^ " (1) kept only")
        (Set.is_subset (Formula.fvs_of res) ~of_:kept_set);
      check (name ^ " (2) holds at model")
        (Evaluator.eval @@ Evaluator.simplify @@ Formula.subst restricted res);
      check (name ^ " (3) implies exists") (implies_exists ~kept:kept_ids phi res)
  | exception exn_ ->
      check
        (sprintf "%s: get_mbp_with raised %s" name (Exn.to_string exn_))
        false);
  (* the projection's own four checks (quantifier-free input, the result holding at the
     model, free of the removed variables, implying the existential), which raise *)
  (match
     Interpolation.MbpProject.get_mbp_with
       ~conditionals:(Interpolation.MbpProject.All_paths_up_to 1_000)
       ~check_validity:true ~print:(fun _ -> ()) m eliminated phi
   with
  | _ -> check (name ^ " check_validity") true
  | exception exn_ ->
      check
        (sprintf "%s: get_mbp_with ~check_validity raised %s" name
           (Exn.to_string exn_))
        false);
  (* through MuStrat's region builder, which turns a raise into no region *)
  match Interpolation.MbpRegion.project ~model:m ~kept phi with
  | Some region ->
      printf "%s: region -> %s\n%!" name (Formula.str_of region);
      check (name ^ " region (3) implies exists")
        (implies_exists ~kept:kept_ids phi region)
  | None -> check (name ^ ": region None") false
  | exception exn_ ->
      check (sprintf "%s: region raised %s" name (Exn.to_string exn_)) false

let () =
  run "ground" base (model [ ("x", 1); ("z", 1) ]) [ "x" ];
  run "non-ground"
    (Formula.and_of [ base; gt w (i 0) ])
    (model [ ("x", 1); ("z", 1) ])
    [ "x" ];
  run "needed" base (model [ ("x", 0); ("z", 0) ]) [ "x" ];
  printf "oks %d fails %d\n" !oks !fails;
  if !fails > 0 then exit 1
