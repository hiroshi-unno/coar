(* Does substituting into a chain of nested datatype sorts stay linear in the
   chain, and does it still substitute?

   A datatype value carries its declaration group, and each selector's sort
   carries the datatype it returns, so a sort such as a tuple wrapped k times is
   a chain of k datatype values.  Sort substitution rebuilds a datatype by
   walking that chain, and it used to walk it several times per level -- once
   through the parameter update, whose maps are empty for a datatype without
   parameters, once over the members of the group, and three times over for the
   three kinds of variable a sort substitution covers -- so a front end emitting
   a monomorphised generic wrapper nested sixteen deep spent minutes inside type
   inference on a file of a hundred clauses.  An empty map is the identity, and
   the substitution now returns the sort it was given.

   Checked here, on hand-built chains (the corpus has the depth only in two
   large files, and a timing is not something to assert):
   - with all three maps empty, a chain of depth 40 comes back physically the
     same value -- nothing was rebuilt, which is what makes it cheap; before the
     cut-off this depth did not finish;
   - with a non-empty map that does not mention the chain, a chain of depth 40
     is rebuilt with the same printed form;
   - with a non-empty map naming a sort variable the innermost datatype's
     selector returns, the variable is replaced at the bottom of a chain of
     depth 40, and only there;
   - on a FAN-OUT chain -- each level a datatype with two fields of the level
     below, one shared value, so the chain of depth 40 unfolds to a tree of
     2^40 leaves -- a non-empty map naming no variable the chain reaches
     returns the chain physically unchanged (the sort variables a datatype
     reaches are found by walking the shared graph once), while a variable at
     the bottom of a fan-out chain of depth 10 is still replaced along both
     fields;
   - converting a fan-out chain of depth 40 to the other term representation
     and back finishes, keeps the two fields' sorts one shared value on the
     way, and gives back the same bottom sort (each shared datatype value is
     converted once per call);
   - inside one shared-conversion scope, two conversions of the same datatype
     value give physically the same image;
   - [Datatype.fresh_of] and [Datatype.update_params] return a parameterless
     datatype itself (the rebuild they skip is structurally equal to it),
     while a parameterised one is still renamed and instantiated.

   Build and run with
   - a conversion to the old representation inside a shared datatype scope
     (the scope constraint generation runs in) returns what it returns
     outside one, for a sort and for a formula over it, and two conversions
     in one scope share their datatype value.

     dune build test/nested_dt_subst.exe && ./_build/default/test/nested_dt_subst.exe *)

open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

let svar_a = Ident.Svar "a"

(* A parameterless datatype named [name] with one constructor whose one field
   has sort [field] -- the shape a monomorphising front end emits for each level
   of a nested generic wrapper. *)
let wrap name field =
  let dt = Datatype.make name [ Datatype.mk_dt name [] ] Datatype.FDt in
  let cons = Datatype.mk_cons ("mk_" ^ name) ~sels:[ Datatype.mk_sel ("f_" ^ name) field ] in
  T_dt.SDT (Datatype.add_cons dt cons)

let chain depth bottom =
  List.fold (List.init depth ~f:Fn.id) ~init:bottom ~f:(fun inner i ->
      wrap (sprintf "W%d" i) inner)

(* the sort reached by following the only field down [depth] levels *)
let rec bottom_of depth = function
  | T_dt.SDT dt when depth > 0 -> (
      match Datatype.conses_of dt with
      | [ cons ] -> (
          match Datatype.sels_of_cons cons with
          | [ Datatype.Sel (_, s) ] -> bottom_of (depth - 1) s
          | _ -> failwith "unexpected selector")
      | _ -> failwith "unexpected constructors")
  | s -> s

(* A parameterless datatype [name] whose one constructor has two fields, both
   of sort [field]: the same value, so a chain of these is a graph of linear
   size whose unfolding is exponential. *)
let fan name field =
  let dt = Datatype.make name [ Datatype.mk_dt name [] ] Datatype.FDt in
  let cons =
    Datatype.mk_cons ("mk_" ^ name)
      ~sels:
        [ Datatype.mk_sel ("l_" ^ name) field; Datatype.mk_sel ("r_" ^ name) field ]
  in
  T_dt.SDT (Datatype.add_cons dt cons)

let fan_chain depth bottom =
  List.fold (List.init depth ~f:Fn.id) ~init:bottom ~f:(fun inner i ->
      fan (sprintf "F%d" i) inner)

(* the sorts of the two fields of a fan datatype *)
let fields = function
  | T_dt.SDT dt -> (
      match Datatype.conses_of dt with
      | [ cons ] -> (
          match Datatype.sels_of_cons cons with
          | [ Datatype.Sel (_, l); Datatype.Sel (_, r) ] -> (l, r)
          | _ -> failwith "unexpected selectors")
      | _ -> failwith "unexpected constructors")
  | _ -> failwith "not a datatype"

(* every leaf of the unfolded fan chain, read along both fields *)
let rec leaves depth s =
  if depth = 0 then [ s ]
  else
    let l, r = fields s in
    leaves (depth - 1) l @ leaves (depth - 1) r

let new_fields = function
  | Logic.DatatypeTerm.SDT dt -> (
      match Logic.Datatype.conses_of dt with
      | [ cons ] -> (
          match Logic.Datatype.sels_of_cons cons with
          | [ Logic.Datatype.Sel (_, l); Logic.Datatype.Sel (_, r) ] -> (l, r)
          | _ -> failwith "unexpected selectors")
      | _ -> failwith "unexpected constructors")
  | _ -> failwith "not a datatype"

let empty = (Map.Poly.empty, Map.Poly.empty, Map.Poly.empty)
let depth = 40

let () =
  let ground = chain depth T_int.SInt in
  check "empty maps return the chain itself, not a rebuilt copy"
    (phys_equal (Term.subst_sort empty ground) ground);
  check "an empty sort map alone returns the chain itself"
    (phys_equal (Term.subst_sorts_sort Map.Poly.empty ground) ground);
  let unrelated = Map.Poly.singleton (Ident.Svar "b") T_bool.SBool in
  let rebuilt = Term.subst_sort (Map.Poly.empty, unrelated, Map.Poly.empty) ground in
  check "a map not mentioning the chain leaves its printed form unchanged"
    (String.equal (Term.str_of_sort rebuilt) (Term.str_of_sort ground));
  check "and leaves its bottom an integer"
    (Stdlib.( = ) (bottom_of depth rebuilt) T_int.SInt);
  let open_chain = chain depth (Sort.SVar svar_a) in
  let smap = Map.Poly.singleton svar_a T_bool.SBool in
  let closed = Term.subst_sort (Map.Poly.empty, smap, Map.Poly.empty) open_chain in
  check "a sort variable at the bottom of the chain is replaced"
    (Stdlib.( = ) (bottom_of depth closed) T_bool.SBool);
  check "the unsubstituted chain still has the variable at its bottom"
    (Stdlib.( = ) (bottom_of depth open_chain) (Sort.SVar svar_a));
  check "empty maps leave the open chain's variable in place"
    (Stdlib.( = ) (bottom_of depth (Term.subst_sort empty open_chain)) (Sort.SVar svar_a));
  let fan_ground = fan_chain depth T_int.SInt in
  check "a non-empty map naming nothing a fan-out chain reaches returns it itself"
    (phys_equal (Term.subst_sorts_sort unrelated fan_ground) fan_ground);
  check "and so does the three-map substitution"
    (phys_equal
       (Term.subst_sort (Map.Poly.empty, unrelated, Map.Poly.empty) fan_ground)
       fan_ground);
  let small = 10 in
  let fan_open = fan_chain small (Sort.SVar svar_a) in
  let fan_closed = Term.subst_sorts_sort smap fan_open in
  check "a variable at the bottom of a fan-out chain is replaced along every path"
    (List.for_all (leaves small fan_closed) ~f:(Stdlib.( = ) T_bool.SBool)
    && List.length (leaves small fan_closed) = 1 lsl small);
  check "and a map naming another variable leaves the open fan-out chain itself"
    (phys_equal (Term.subst_sorts_sort unrelated fan_open) fan_open);
  let converted = Logic.ExtTerm.of_old_sort fan_ground in
  let l, r = new_fields converted in
  check "converting a fan-out chain keeps its two fields one shared value"
    (match (l, r) with
    | Logic.DatatypeTerm.SDT d1, Logic.DatatypeTerm.SDT d2 -> phys_equal d1 d2
    | _ -> false);
  let back = Logic.ExtTerm.to_old_sort converted in
  check "and converting it back gives the same bottom sort"
    (let rec left d s = if d = 0 then s else left (d - 1) (fst (fields s)) in
     Stdlib.( = ) (left depth back) T_int.SInt);
  let l', r' = fields back in
  check "and keeps the two fields shared on the way back"
    (match (l', r') with
    | T_dt.SDT d1, T_dt.SDT d2 -> phys_equal d1 d2
    | _ -> false);
  let a1, a2 =
    Logic.ExtTerm.with_shared_datatype_conversion (fun () ->
        (Logic.ExtTerm.of_old_sort fan_ground, Logic.ExtTerm.of_old_sort fan_ground))
  in
  check "one scope converts one datatype value to one image"
    (match (a1, a2) with
    | Logic.DatatypeTerm.SDT d1, Logic.DatatypeTerm.SDT d2 -> phys_equal d1 d2
    | _ -> false);
  (* constraint generation runs every conversion of one call inside one
     scope; that is sound only if a conversion inside a scope returns what it
     returns outside one.  A term over a chain of nested datatypes (a
     variable, a constructor application, a selector read) and a formula
     over it are converted to the old representation unscoped and inside a
     scope, twice there: the results are structurally equal to the unscoped
     one, and the two scoped sort images share their datatype value *)
  let lchain = chain 8 T_int.SInt in
  let nsort = Logic.ExtTerm.of_old_sort lchain in
  let x = Ident.Tvar "x" in
  let senv = Map.Poly.singleton x nsort in
  let xt = Term.mk_var x lchain in
  let read = match lchain with
    | T_dt.SDT dt -> T_dt.mk_sel dt ("f_W7") xt
    | _ -> assert false in
  let fml = Formula.eq read read in
  let nfml = Logic.ExtTerm.of_old_formula fml in
  let unscoped_sort = Logic.ExtTerm.to_old_sort nsort in
  let unscoped_fml = Logic.ExtTerm.to_old_fml Map.Poly.empty senv nfml in
  let (s1, s2), (f1, f2) =
    Logic.ExtTerm.with_shared_datatype_conversion (fun () ->
        ( (Logic.ExtTerm.to_old_sort nsort, Logic.ExtTerm.to_old_sort nsort),
          ( Logic.ExtTerm.to_old_fml Map.Poly.empty senv nfml,
            Logic.ExtTerm.to_old_fml Map.Poly.empty senv nfml ) ))
  in
  check "a scoped sort conversion equals the unscoped one"
    (Stdlib.( = ) s1 unscoped_sort && Stdlib.( = ) s2 unscoped_sort);
  check "two scoped sort conversions share one datatype value"
    (match (s1, s2) with T_dt.SDT d1, T_dt.SDT d2 -> phys_equal d1 d2 | _ -> false);
  check "a scoped formula conversion equals the unscoped one"
    (Stdlib.( = ) f1 unscoped_fml && Stdlib.( = ) f2 unscoped_fml);
  (* a reader takes [fresh_of] at every occurrence of a datatype's name and
     [update_params] at every instantiation; on a group with no parameter both
     are the identity on the structure and now return the value itself, so the
     occurrences share one value; on a parameterised group they still rename
     and substitute *)
  let mono = match fan_chain 3 T_int.SInt with T_dt.SDT dt -> dt | _ -> assert false in
  check "fresh_of returns a parameterless datatype itself"
    (phys_equal (Datatype.fresh_of mono) mono);
  check "and the rebuild it skips gives a structurally equal value"
    (Stdlib.( = ) (Datatype.fresh_of_poly mono) mono);
  check "update_params with no parameters returns the datatype itself"
    (phys_equal (Datatype.update_params mono []) mono);
  let list_dt = Datatype.mk_list_dt () in
  let fresh_list = Datatype.fresh_of list_dt in
  check "fresh_of still renames a parameterised datatype's parameter"
    (not (Stdlib.( = ) (Datatype.params_of fresh_list) (Datatype.params_of list_dt)));
  check "update_params still instantiates a parameterised datatype"
    (Stdlib.( = )
       (Datatype.params_of (Datatype.update_params list_dt [ T_int.SInt ]))
       [ T_int.SInt ]);
  printf "%d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
