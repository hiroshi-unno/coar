(* Sort inference for [LogicOld] terms, atoms and formulas, by constraint
   generation and unification.

   [cgen_*] walk a term and return the sort environment met so far, the
   term's sort and constraints: [CEq] equates two sorts, [CNum v] says the
   sort variable [v] must be numeric (an operator such as [+] the reader
   could not resolve to [Int], [Real] or a bit-vector).  [solve] unifies the
   equations and returns the substitution, fully resolved, with the numeric
   variables still open; [elim_nums] sends those to [default] (or leaves
   them variables when there is none).  The [typeinf_*] entry points do all
   three and substitute the result back.  A sort variable in [rigid] stands
   for a universally quantified sort ([declare-forall-sort]): it is a value
   inference may assign, never a unification target, and its use in
   arithmetic is refused as ill-sorted.  An unsatisfiable constraint set
   raises.  [sort_of_name] maps the sort names of the annotation languages
   to sorts, datatypes looked up in the given environment. *)
open Core
open Common
open Common.Ext
open Common.Combinator
open Ident
open LogicOld

type constr = CEq of Sort.t * Sort.t | CNum of Ident.svar

let is_ceq = function CEq _ -> true | _ -> false
let is_cnum = function CNum _ -> true | _ -> false

let svs_of_constr = function
  | CEq (sort1, sort2) ->
      Set.union (Term.svs_of_sort sort1) (Term.svs_of_sort sort2)
  | CNum svar -> Set.Poly.singleton svar

let svs_of_constrs = Set.concat_map ~f:svs_of_constr

let str_of_constr = function
  | CEq (sort1, sort2) ->
      sprintf "  [CEq:%s = %s]" (Term.str_of_sort sort1)
        (Term.str_of_sort sort2)
  | CNum svar -> sprintf "  [CNum: %s]" (Ident.name_of_svar svar)

let str_of_constrs = String.concat_map_set ~sep:"\n" ~f:str_of_constr

(* Enter and leave a lexical term-variable scope without discarding sorts
   learned for other free variables while checking the body. *)
let enter_senv_scope senv bounds =
  let saved =
    List.map bounds ~f:(fun (x, _) -> (x, Map.Poly.find senv x))
  in
  let senv =
    List.fold bounds ~init:senv ~f:(fun env (x, sort) ->
        Map.Poly.set env ~key:x ~data:sort)
  in
  (saved, senv)

let leave_senv_scope saved senv =
  List.fold saved ~init:senv ~f:(fun env (x, old) ->
      match old with
      | Some sort -> Map.Poly.set env ~key:x ~data:sort
      | None -> Map.Poly.remove env x)

(* Predicate and term variables have distinct syntactic namespaces, while the
   constraint generator stores both in one map.  Rename only formals whose
   spelling collides with a recursive predicate before entering that map. *)
let separate_predicate_formals predicates args body =
  let predicate_tvars =
    Set.Poly.of_list (List.map predicates ~f:Ident.pvar_to_tvar)
  in
  if not (List.exists args ~f:(fun (x, _) -> Set.mem predicate_tvars x)) then
    (args, body)
  else
    (* [Formula.rename] requires binders to be alpha-converted. The formal
       being separated is free in [body], so this changes only inner scopes. *)
    let body = Formula.aconv_tvar body in
    let taken =
      ref
        (Set.Poly.union_list
           [
             predicate_tvars;
             Set.Poly.of_list (List.map args ~f:fst);
             Formula.names_spelled_in body;
           ])
    in
    let args, renaming =
      List.fold args ~init:([], Map.Poly.empty)
        ~f:(fun (args, renaming) ((x, sort) as arg) ->
          if Set.mem predicate_tvars x then
            let fresh =
              Ident.mk_fresh_tvar_avoiding ~prefix:"typeinf_arg"
                ~taken:(Set.mem !taken) ()
            in
            taken := Set.add !taken fresh;
            ((fresh, sort) :: args, Map.Poly.set renaming ~key:x ~data:fresh)
          else (arg :: args, renaming))
    in
    (* [Formula.rename] deliberately gives predicate and term variables one
       name map. Protect the recursive predicates while renaming the term
       formals. A rename, unlike substitution, preserves each occurrence's
       annotated sort so that an inconsistent annotation is still rejected. *)
    let predicate_renaming =
      List.filter_map predicates ~f:(fun predicate ->
          let as_tvar = Ident.pvar_to_tvar predicate in
          if Map.Poly.mem renaming as_tvar then
            let fresh =
              Ident.mk_fresh_tvar_avoiding ~prefix:"typeinf_pred"
                ~taken:(Set.mem !taken) ()
            in
            taken := Set.add !taken fresh;
            Some (predicate, Ident.tvar_to_pvar fresh)
          else None)
      |> Map.Poly.of_alist_exn
    in
    let restore_predicates =
      Map.Poly.to_alist predicate_renaming
      |> List.map ~f:(fun (old_name, fresh_name) -> (fresh_name, old_name))
      |> Map.Poly.of_alist_exn
    in
    let body = Formula.rename_pvars predicate_renaming body in
    let body = Formula.rename renaming body in
    (List.rev args, Formula.rename_pvars restore_predicates body)

let rec cgen_term ~print senv term =
  let open Term in
  print @@ lazy (sprintf "cgen_term: %s" @@ str_of term);
  let senv, ty, constrs =
    match term with
    | Var (var, sort, _) -> (
        match Map.Poly.find senv var with
        | None ->
            ( Map.Poly.set senv ~key:var ~data:sort (*ToDo*),
              sort,
              Set.Poly.empty )
        | Some sort1 -> (senv, sort1, Set.Poly.singleton (CEq (sort, sort1))))
    | FunApp (FVar (_, sargs, sret), ts, _) ->
        let constrs, senv =
          List.fold2_exn sargs ts ~init:(Set.Poly.empty, senv)
            ~f:(fun (constrs, senv) ty t ->
              let senv, ty1, constrs1 = cgen_term ~print senv t in
              ( Set.Poly.union_list
                  [ constrs; constrs1; Set.Poly.singleton (CEq (ty1, ty)) ],
                senv ))
        in
        (senv, sret, constrs)
    | FunApp (T_bool.Formula phi, [], _) ->
        let senv, constrs = cgen_formula ~print senv phi in
        (senv, T_bool.SBool, constrs)
    | FunApp (T_bool.IfThenElse, [ t1; t2; t3 ], _) ->
        let senv, ty1, constrs1 = cgen_term ~print senv t1 in
        let senv, ty2, constrs2 = cgen_term ~print senv t2 in
        let senv, ty3, constrs3 = cgen_term ~print senv t3 in
        ( senv,
          ty2,
          Set.Poly.union_list
            [
              constrs1;
              constrs2;
              constrs3;
              Set.Poly.of_list [ CEq (ty1, T_bool.SBool); CEq (ty2, ty3) ];
            ] )
    | FunApp (T_int.Int _, [], _) -> (senv, T_int.SInt, Set.Poly.empty)
    | FunApp (T_int.(Neg | Nop | Abs), [ t1 ], _) ->
        let senv, ty, constrs = cgen_term ~print senv t1 in
        ( senv,
          T_int.SInt,
          Set.union constrs (Set.Poly.singleton (CEq (ty, T_int.SInt))) )
    | FunApp (T_int.(Add | Sub | Mul | Div _ | Rem _ | Power), [ t1; t2 ], _) ->
        let senv, ty1, constrs1 = cgen_term ~print senv t1 in
        let senv, ty2, constrs2 = cgen_term ~print senv t2 in
        ( senv,
          T_int.SInt,
          Set.Poly.union_list
            [
              constrs1;
              constrs2;
              Set.Poly.of_list [ CEq (ty1, T_int.SInt); CEq (ty1, ty2) ];
            ] )
    | FunApp (T_int.Case _n, t1 :: branches, _) ->
        let senv, ty1, constrs1 = cgen_term ~print senv t1 in
        let senv, tys, constrss =
          List.fold ~init:(senv, [], []) branches
            ~f:(fun (senv, tys, constrss) t ->
              let senv, ty, constrs = cgen_term ~print senv t in
              (senv, ty :: tys, constrs :: constrss))
        in
        let ty2, tys = List.hd_tl tys in
        ( senv,
          ty2,
          Set.Poly.union_list
            ([
               constrs1;
               Set.Poly.of_list
                 (CEq (ty1, T_int.SInt)
                 :: List.map tys ~f:(fun ty3 -> CEq (ty2, ty3)));
             ]
            @ constrss) )
    | FunApp (T_real.Real _, [], _) -> (senv, T_real.SReal, Set.Poly.empty)
    | FunApp (T_real.Alge _, [], _) -> (senv, T_real.SReal, Set.Poly.empty)
    | FunApp (T_real.(RNeg | RAbs), [ t1 ], _) ->
        let senv, ty, constrs = cgen_term ~print senv t1 in
        ( senv,
          T_real.SReal,
          Set.union constrs (Set.Poly.singleton (CEq (ty, T_real.SReal))) )
    | FunApp (T_real.(RAdd | RSub | RMul | RDiv | RPower), [ t1; t2 ], _) ->
        let senv, ty1, constrs1 = cgen_term ~print senv t1 in
        let senv, ty2, constrs2 = cgen_term ~print senv t2 in
        ( senv,
          T_real.SReal,
          Set.Poly.union_list
            [
              constrs1;
              constrs2;
              Set.Poly.of_list [ CEq (ty1, T_real.SReal); CEq (ty1, ty2) ];
            ] )
    (* a floating-point symbol fixes the sorts of its arguments and of its
       result (its format and widths are part of the symbol) *)
    | FunApp ((T_fp.(FPNum _ | FPOp _ | FPConv _) as fsym), ts, _) -> (
        match T_fp.sorts_of_fsym fsym with
        | Some (sargs, sret) when List.length sargs = List.length ts ->
            let senv, constrs =
              List.fold2_exn ts sargs ~init:(senv, Set.Poly.empty)
                ~f:(fun (senv, constrs) t s ->
                  let senv, ty, constrs' = cgen_term ~print senv t in
                  (senv, Set.Poly.union_list [ constrs; constrs'; Set.Poly.singleton (CEq (ty, s)) ]))
            in
            (senv, sret, constrs)
        | _ ->
            failwith
              ("[cgen_term] arity mismatch: " ^ Term.str_of_funsym fsym))
    | FunApp (T_bv.BVNum (size, _), [], _) ->
        let ty = Sort.mk_fresh_svar () in
        (senv, ty, Set.Poly.singleton (CEq (ty, T_bv.SBV size)))
    | FunApp ((T_bv.BVNot size | T_bv.BVNeg size), [ t1 ], _) ->
        let senv, ty1, constrs1 = cgen_term ~print senv t1 in
        let ty = Sort.mk_fresh_svar () in
        ( senv,
          ty,
          Set.Poly.union_list
            [
              constrs1;
              Set.Poly.of_list [ CEq (ty, T_bv.SBV size); CEq (ty, ty1) ];
            ] )
    | FunApp (T_bv.BVEXTRACT (size, h, l), [ t1 ], _) ->
        let senv, ty1, constrs1 = cgen_term ~print senv t1 in
        ( senv,
          T_bv.SBV (Some (h - l + 1)),
          Set.Poly.union_list
            [ constrs1; Set.Poly.of_list [ CEq (T_bv.SBV size, ty1) ] ] )
    | FunApp (T_bv.(BVSEXT (size, ext) | BVZEXT (size, ext)), [ t1 ], _) ->
        let senv, ty1, constrs1 = cgen_term ~print senv t1 in
        let ty = Sort.mk_fresh_svar () in
        ( senv,
          ty,
          Set.Poly.union_list
            [
              constrs1;
              Set.Poly.of_list
                [
                  CEq (ty, T_bv.SBV (T_bv.ext_size size ext));
                  CEq (T_bv.SBV size, ty1);
                ];
            ] )
    | FunApp
        ( T_bv.(
            ( BVAnd size
            | BVOr size
            | BVXor size
            | BVNand size
            | BVNor size
            | BVXnor size
            | BVAdd size
            | BVSub size
            | BVMul size
            | BVDiv (size, _)
            | BVRem (size, _)
            | BVSMod size
            | BVSHL size
            | BVLSHR size
            | BVASHR size )),
          [ t1; t2 ],
          _ ) ->
        let senv, ty1, constrs1 = cgen_term ~print senv t1 in
        let senv, ty2, constrs2 = cgen_term ~print senv t2 in
        let ty = Sort.mk_fresh_svar () in
        ( senv,
          ty,
          Set.Poly.union_list
            [
              constrs1;
              constrs2;
              Set.Poly.of_list
                [ CEq (ty, T_bv.SBV size); CEq (ty, ty1); CEq (ty, ty2) ];
            ] )
    | FunApp (T_bv.(BVCONCAT (size1, size2)), [ t1; t2 ], _) ->
        let senv, ty1, constrs1 = cgen_term ~print senv t1 in
        let senv, ty2, constrs2 = cgen_term ~print senv t2 in
        ( senv,
          T_bv.SBV (T_bv.add_size size1 size2),
          Set.Poly.union_list
            [
              constrs1;
              constrs2;
              Set.Poly.of_list
                [ CEq (ty1, T_bv.SBV size1); CEq (ty2, T_bv.SBV size2) ];
            ] )
    | FunApp (T_num.Value (_, svar), [], _) ->
        (senv, Sort.SVar svar, Set.Poly.singleton (CNum svar))
    | FunApp (T_num.NNeg svar, [ t1 ], _) ->
        let senv, ty1, constrs1 = cgen_term ~print senv t1 in
        ( senv,
          ty1,
          Set.Poly.union_list
            [
              constrs1;
              Set.Poly.of_list [ CNum svar; CEq (ty1, Sort.SVar svar) ];
            ] )
    | FunApp
        ( T_num.(
            ( NAdd svar
            | NSub svar
            | NMul svar
            | NDiv (svar, _)
            | NRem (svar, _)
            | NPower svar )),
          [ t1; t2 ],
          _ ) ->
        let senv, ty1, constrs1 = cgen_term ~print senv t1 in
        let senv, ty2, constrs2 = cgen_term ~print senv t2 in
        ( senv,
          ty1,
          Set.Poly.union_list
            [
              constrs1;
              constrs2;
              Set.Poly.of_list
                [ CNum svar; CEq (ty1, Sort.SVar svar); CEq (ty1, ty2) ];
            ] )
    | FunApp (T_irb.RealToInt, [ t ], _) ->
        let senv, ty, constrs = cgen_term ~print senv t in
        ( senv,
          T_int.SInt,
          Set.union constrs (Set.Poly.singleton (CEq (ty, T_real.SReal))) )
    | FunApp (T_irb.IntToReal, [ t ], _) ->
        let senv, ty, constrs = cgen_term ~print senv t in
        ( senv,
          T_real.SReal,
          Set.union constrs (Set.Poly.singleton (CEq (ty, T_int.SInt))) )
    | FunApp (T_irb.IntToBV size, [ t ], _) ->
        let senv, ty, constrs = cgen_term ~print senv t in
        let ty' = Sort.mk_fresh_svar () in
        ( senv,
          ty',
          Set.union constrs
            (Set.Poly.of_list
               [ CEq (ty, T_int.SInt); CEq (ty', T_bv.SBV size) ]) )
    | FunApp (T_irb.BVToInt (size, _signed), [ t ], _) ->
        let senv, ty, constrs = cgen_term ~print senv t in
        ( senv,
          T_int.SInt,
          Set.union constrs (Set.Poly.singleton (CEq (ty, T_bv.SBV size))) )
    | FunApp (T_string.StrConst _, [], _) ->
        (senv, T_string.SString, Set.Poly.empty)
    | FunApp (T_trace.(TrEpsilon | TrSymbol _), [], _) ->
        (senv, T_trace.STrace true, Set.Poly.empty)
    | FunApp
        ( T_trace.(TrConcat fin | TrLeftQuotient fin | TrRightQuotient fin),
          [ t1; t2 ],
          _ ) ->
        let senv, ty1, constrs1 = cgen_term ~print senv t1 in
        let senv, ty2, constrs2 = cgen_term ~print senv t2 in
        ( senv,
          ty2,
          Set.Poly.union_list
            [
              constrs1;
              constrs2;
              Set.Poly.of_list
                [
                  CEq (ty1, T_trace.STrace true); CEq (ty2, T_trace.STrace fin);
                ];
            ] )
    | FunApp (T_regex.(RegEmpty | RegFull | RegAllChar | RegEpsilon), [], _) ->
        (senv, T_regex.SRegEx, Set.Poly.empty)
    | FunApp (T_regex.RegStr, [ t1 ], _) ->
        let senv, ty1, constrs1 = cgen_term ~print senv t1 in
        ( senv,
          T_regex.SRegEx,
          Set.Poly.union_list
            [ constrs1; Set.Poly.singleton @@ CEq (ty1, T_string.SString) ] )
    | FunApp (T_regex.(RegComplement | RegStar | RegPlus | RegOpt), [ t1 ], _)
      ->
        let senv, ty1, constrs1 = cgen_term ~print senv t1 in
        ( senv,
          T_regex.SRegEx,
          Set.Poly.union_list
            [ constrs1; Set.Poly.singleton @@ CEq (ty1, T_regex.SRegEx) ] )
    | FunApp (T_regex.(RegConcat | RegUnion | RegInter), [ t1; t2 ], _) ->
        let senv, ty1, constrs1 = cgen_term ~print senv t1 in
        let senv, ty2, constrs2 = cgen_term ~print senv t2 in
        ( senv,
          T_regex.SRegEx,
          Set.Poly.union_list
            [
              constrs1;
              constrs2;
              Set.Poly.of_list
                [ CEq (ty1, T_regex.SRegEx); CEq (ty2, T_regex.SRegEx) ];
            ] )
    | FunApp (T_array.AConst (s1, s2), [ t1 ], _) ->
        let senv, ty, constrs = cgen_term ~print senv t1 in
        ( senv,
          T_array.SArray (s1, s2),
          Set.union constrs (Set.Poly.singleton (CEq (s2, ty))) )
    | FunApp (T_array.ALambda ((x, s1), s2), [ t1 ], _) ->
        let saved, senv = enter_senv_scope senv [ (x, s1) ] in
        let senv, ty, constrs = cgen_term ~print senv t1 in
        let senv = leave_senv_scope saved senv in
        ( senv,
          T_array.SArray (s1, s2),
          Set.union constrs (Set.Poly.singleton (CEq (s2, ty))) )
    | FunApp (T_array.AStore (s1, s2), [ t1; t2; t3 ], _) ->
        let senv, ty1, constrs1 = cgen_term ~print senv t1 in
        let senv, ty2, constrs2 = cgen_term ~print senv t2 in
        let senv, ty3, constrs3 = cgen_term ~print senv t3 in
        ( senv,
          ty1,
          Set.Poly.union_list
            [
              constrs1;
              constrs2;
              constrs3;
              Set.Poly.of_list
                [
                  CEq (ty1, T_array.SArray (ty2, ty3));
                  CEq (s1, ty2);
                  CEq (ty3, s2);
                ];
            ] )
    | FunApp (T_array.ASelect (s1, s2), [ t1; t2 ], _) ->
        let senv, ty1, constrs1 = cgen_term ~print senv t1 in
        let senv, ty2, constrs2 = cgen_term ~print senv t2 in
        ( senv,
          s2,
          Set.Poly.union_list
            [
              constrs1;
              constrs2;
              Set.Poly.of_list
                [ CEq (ty1, T_array.SArray (ty2, s2)); CEq (s1, ty2) ];
            ] )
    | FunApp (T_tuple.TupleCons sorts, ts, _) ->
        let senv, tys, constrss = cgen_terms ~print senv ts in
        ( senv,
          T_tuple.STuple tys,
          Set.Poly.union_list
          @@ (Set.Poly.of_list
             @@ List.map2_exn sorts tys ~f:(fun ty1 ty2 -> CEq (ty1, ty2)))
             :: constrss )
    | FunApp (T_tuple.TupleSel (sorts, i), [ t ], _) ->
        let senv, ty, constrs = cgen_term ~print senv t in
        ( senv,
          List.nth_exn sorts i,
          Set.union constrs
            (Set.Poly.singleton (CEq (T_tuple.STuple sorts, ty))) )
    | FunApp (T_dt.DTCons (_, tys, dt), ts, _) ->
        let senv, tys', constrss = cgen_terms ~print senv ts in
        ( senv,
          Datatype.sort_of dt,
          Set.Poly.union_list
          @@ (Set.Poly.of_list
             @@ List.map2_exn tys tys' ~f:(fun ty1 ty2 -> CEq (ty1, ty2)))
             :: constrss )
    | FunApp (T_dt.DTSel (_, dt, sort), [ t ], _) ->
        let senv, ty, constrs = cgen_term ~print senv t in
        ( senv,
          sort,
          Set.union constrs (Set.Poly.singleton (CEq (T_dt.SDT dt, ty))) )
    | FunApp (T_ref.Ref sort, [ t ], _) ->
        let senv, ty, constrs = cgen_term ~print senv t in
        ( senv,
          T_ref.SRef sort,
          Set.union constrs (Set.Poly.singleton (CEq (sort, ty))) )
    | FunApp (T_ref.Deref sort, [ t ], _) ->
        let senv, ty, constrs = cgen_term ~print senv t in
        ( senv,
          sort,
          Set.union constrs (Set.Poly.singleton (CEq (T_ref.SRef sort, ty))) )
    | FunApp (T_ref.Update sort, [ t1; t2 ], _) ->
        let senv, ty1, constrs1 = cgen_term ~print senv t1 in
        let senv, ty2, constrs2 = cgen_term ~print senv t2 in
        ( senv,
          Datatype.sort_of @@ Datatype.mk_unit_dt (),
          Set.Poly.union_list
            [
              constrs1;
              constrs2;
              Set.Poly.singleton (CEq (T_ref.SRef sort, ty1));
              Set.Poly.singleton (CEq (sort, ty2));
            ] )
    | FunApp (T_seq.SqEmpty se, [], _) -> (senv, T_seq.SSeq se, Set.Poly.empty)
    | FunApp (T_seq.SqUnit se, [ t1 ], _) ->
        let senv, ty1, constrs1 = cgen_term ~print senv t1 in
        (senv, T_seq.SSeq se, Set.add constrs1 (CEq (se, ty1)))
    | FunApp (T_seq.SqConcat se, [ t1; t2 ], _) ->
        let senv, ty1, constrs1 = cgen_term ~print senv t1 in
        let senv, ty2, constrs2 = cgen_term ~print senv t2 in
        ( senv,
          T_seq.SSeq se,
          Set.Poly.union_list
            [
              constrs1;
              constrs2;
              Set.Poly.of_list
                [ CEq (T_seq.SSeq se, ty1); CEq (T_seq.SSeq se, ty2) ];
            ] )
    | FunApp (T_seq.SqLen se, [ t1 ], _) ->
        let senv, ty1, constrs1 = cgen_term ~print senv t1 in
        (senv, T_int.SInt, Set.add constrs1 (CEq (T_seq.SSeq se, ty1)))
    | FunApp (T_seq.SqNth se, [ t1; t2 ], _) ->
        let senv, ty1, constrs1 = cgen_term ~print senv t1 in
        let senv, ty2, constrs2 = cgen_term ~print senv t2 in
        ( senv,
          se,
          Set.Poly.union_list
            [
              constrs1;
              constrs2;
              Set.Poly.of_list
                [ CEq (T_seq.SSeq se, ty1); CEq (T_int.SInt, ty2) ];
            ] )
    | FunApp (T_seq.SqStore se, [ t1; t2; t3 ], _) ->
        let senv, ty1, constrs1 = cgen_term ~print senv t1 in
        let senv, ty2, constrs2 = cgen_term ~print senv t2 in
        let senv, ty3, constrs3 = cgen_term ~print senv t3 in
        ( senv,
          T_seq.SSeq se,
          Set.Poly.union_list
            [
              constrs1;
              constrs2;
              constrs3;
              Set.Poly.of_list
                [
                  CEq (T_seq.SSeq se, ty1); CEq (T_int.SInt, ty2); CEq (se, ty3);
                ];
            ] )
    | FunApp (T_seq.SqExtract se, [ t1; t2; t3 ], _) ->
        let senv, ty1, constrs1 = cgen_term ~print senv t1 in
        let senv, ty2, constrs2 = cgen_term ~print senv t2 in
        let senv, ty3, constrs3 = cgen_term ~print senv t3 in
        ( senv,
          T_seq.SSeq se,
          Set.Poly.union_list
            [
              constrs1;
              constrs2;
              constrs3;
              Set.Poly.of_list
                [
                  CEq (T_seq.SSeq se, ty1);
                  CEq (T_int.SInt, ty2);
                  CEq (T_int.SInt, ty3);
                ];
            ] )
    | LetTerm (x, sort, def, body, _) ->
        let senv, ty1, constrs1 = cgen_term ~print senv def in
        let saved, senv = enter_senv_scope senv [ (x, sort) ] in
        let senv, ty2, constrs2 = cgen_term ~print senv body in
        let senv = leave_senv_scope saved senv in
        ( senv,
          ty2,
          Set.Poly.union_list
            [ constrs1; constrs2; Set.Poly.singleton (CEq (ty1, sort)) ] )
    | _ -> failwith @@ sprintf "unknown term:%s" (Term.str_of term)
  in
  print @@ lazy (sprintf "term constrs:%s" @@ str_of_constrs constrs);
  (senv, ty, constrs)

and cgen_terms ~print senv terms =
  let senv, ret =
    List.fold terms ~init:(senv, []) ~f:(fun (senv, acc) term ->
        let senv', ty, constrs = cgen_term ~print senv term in
        (senv', (ty, constrs) :: acc))
  in
  let tys, constrss = List.unzip @@ List.rev ret in
  (senv, tys, constrss)

and cgen_atom ~print senv atom =
  let open Atom in
  print @@ lazy (sprintf "cgen_atom: %s" @@ str_of atom);
  let senv, constrs =
    match atom with
    | App (Predicate.Var (Pvar var, par_tys), ts, _) ->
        let senv, par_tys, constrs0 =
          match Map.Poly.find senv (Tvar var) with
          | Some t ->
              print
              @@ lazy
                   (sprintf "assigned type of %s: %s" var (Term.str_of_sort t));
              ( senv,
                Sort.args_of t,
                Set.Poly.of_list
                @@ List.map2_exn par_tys (Sort.args_of t) ~f:(fun ty1 ty2 ->
                    CEq (ty1, ty2)) )
          | None ->
              ( Map.Poly.add_exn senv ~key:(Tvar var)
                  ~data:(Sort.mk_fun @@ par_tys @ [ T_bool.SBool ]),
                par_tys,
                Set.Poly.empty )
        in
        let senv, tys, constrss = cgen_terms ~print senv ts in
        let constrs1 =
          Set.Poly.of_list
          @@ List.map2_exn par_tys tys ~f:(fun ty1 ty2 -> CEq (ty1, ty2))
        in
        (senv, Set.Poly.union_list (constrs0 :: constrs1 :: constrss))
    | App (Predicate.Fixpoint def, ts, _) ->
        print @@ lazy (sprintf "function formula:%s" @@ Formula.str_of def.body);
        let args, body =
          separate_predicate_formals [ def.name ] def.args def.body
        in
        let formal_sorts = List.map args ~f:snd in
        let self =
          ( Ident.pvar_to_tvar def.name,
            Sort.mk_fun (formal_sorts @ [ T_bool.SBool ]) )
        in
        let saved, body_senv = enter_senv_scope senv (args @ [ self ]) in
        let body_senv, constrs = cgen_formula ~print body_senv body in
        let senv = leave_senv_scope saved body_senv in
        let senv, tys, constrss = cgen_terms ~print senv ts in
        let actual_constrs =
          Set.Poly.of_list
          @@ List.map2_exn formal_sorts tys ~f:(fun formal actual ->
                 CEq (formal, actual))
        in
        (senv, Set.Poly.union_list (constrs :: actual_constrs :: constrss))
    | App (Predicate.Psym T_bool.(Eq | Neq), [ t1; t2 ], _) ->
        let senv, ty1, constrs1 = cgen_term ~print senv t1 in
        let senv, ty2, constrs2 = cgen_term ~print senv t2 in
        print
        @@ lazy
             (sprintf "info eq: %s:%s = %s:%s" (Term.str_of t1)
                (Term.str_of_sort ty1) (Term.str_of t2) (Term.str_of_sort ty2));
        ( senv,
          Set.Poly.union_list
            [ constrs1; constrs2; Set.Poly.singleton (CEq (ty1, ty2)) ] )
    | App (Predicate.Psym T_int.(Gt | Lt | Geq | Leq), [ t1; t2 ], _) ->
        let senv, ty1, constrs1 = cgen_term ~print senv t1 in
        let senv, ty2, constrs2 = cgen_term ~print senv t2 in
        ( senv,
          Set.Poly.union_list
            [
              constrs1;
              constrs2;
              Set.Poly.of_list [ CEq (ty1, ty2); CEq (ty1, T_int.SInt) ];
            ] )
    | App (Predicate.Psym T_int.(PDiv | NotPDiv), [ t1; t2 ], _) ->
        let senv, ty1, constrs1 = cgen_term ~print senv t1 in
        let senv, ty2, constrs2 = cgen_term ~print senv t2 in
        ( senv,
          Set.Poly.union_list
            [
              constrs1;
              constrs2;
              Set.Poly.of_list
                [ CEq (ty1, T_int.SInt); CEq (ty2, T_int.SInt) ];
            ] )
    | App (Predicate.Psym T_real.(RGt | RLt | RGeq | RLeq), [ t1; t2 ], _) ->
        let senv, ty1, constrs1 = cgen_term ~print senv t1 in
        let senv, ty2, constrs2 = cgen_term ~print senv t2 in
        ( senv,
          Set.Poly.union_list
            [
              constrs1;
              constrs2;
              Set.Poly.of_list [ CEq (ty1, ty2); CEq (ty1, T_real.SReal) ];
            ] )
    | App (Predicate.Psym (T_fp.(FPCmp _ | FPClass _) as psym), ts, _) -> (
        match T_fp.sorts_of_psym psym with
        | Some sargs when List.length sargs = List.length ts ->
            List.fold2_exn ts sargs ~init:(senv, Set.Poly.empty)
              ~f:(fun (senv, constrs) t s ->
                let senv, ty, constrs' = cgen_term ~print senv t in
                (senv, Set.Poly.union_list [ constrs; constrs'; Set.Poly.singleton (CEq (ty, s)) ]))
        | _ -> failwith ("[cgen_atom] arity mismatch: " ^ Predicate.str_of_psym psym))
    | App
        ( Predicate.Psym
            T_bv.(
              ( BVGt (size, _signed)
              | BVLt (size, _signed)
              | BVGeq (size, _signed)
              | BVLeq (size, _signed) )),
          [ t1; t2 ],
          _ ) ->
        let senv, ty1, constrs1 = cgen_term ~print senv t1 in
        let senv, ty2, constrs2 = cgen_term ~print senv t2 in
        ( senv,
          Set.Poly.union_list
            [
              constrs1;
              constrs2;
              Set.Poly.of_list [ CEq (ty1, ty2); CEq (ty1, T_bv.SBV size) ];
            ] )
    | App
        ( Predicate.Psym T_num.(NGt svar | NLt svar | NGeq svar | NLeq svar),
          [ t1; t2 ],
          _ ) ->
        let senv, ty1, constrs1 = cgen_term ~print senv t1 in
        let senv, ty2, constrs2 = cgen_term ~print senv t2 in
        ( senv,
          Set.Poly.union_list
            [
              constrs1;
              constrs2;
              Set.Poly.of_list
                [ CNum svar; CEq (ty1, ty2); CEq (ty1, Sort.SVar svar) ];
            ] )
    | App
        (Predicate.Psym T_trace.(IsPrefix fin | NotIsPrefix fin), [ t1; t2 ], _)
      ->
        let senv, ty1, constrs1 = cgen_term ~print senv t1 in
        let senv, ty2, constrs2 = cgen_term ~print senv t2 in
        let sort = T_trace.STrace fin in
        ( senv,
          Set.Poly.union_list
            [
              constrs1;
              constrs2;
              Set.Poly.of_list [ CEq (ty1, ty2); CEq (ty1, sort) ];
            ] )
    | App
        ( Predicate.Psym
            T_trace.(TrInRegExp (fin, _regexp) | NotTrInRegExp (fin, _regexp)),
          [ t1 ],
          _ ) ->
        let senv, ty1, constrs1 = cgen_term ~print senv t1 in
        let sort = T_trace.STrace fin in
        (senv, Set.union constrs1 (Set.Poly.singleton (CEq (ty1, sort))))
    | App (Predicate.Psym T_regex.(StrInRegExp | NotStrInRegExp), [ t1; t2 ], _)
      ->
        let senv, ty1, constrs1 = cgen_term ~print senv t1 in
        let senv, ty2, constrs2 = cgen_term ~print senv t2 in
        ( senv,
          Set.Poly.union_list
            [
              constrs1;
              constrs2;
              Set.Poly.of_list
                [ CEq (ty1, T_string.SString); CEq (ty2, T_regex.SRegEx) ];
            ] )
    | App (Predicate.Psym T_tuple.(IsTuple sorts | NotIsTuple sorts), [ t1 ], _)
      ->
        let senv, ty1, constrs1 = cgen_term ~print senv t1 in
        ( senv,
          Set.union constrs1
            (Set.Poly.singleton (CEq (T_tuple.STuple sorts, ty1))) )
    | App (Predicate.Psym T_dt.(IsCons (_, dt) | NotIsCons (_, dt)), [ t1 ], _)
      ->
        let senv, ty1, constrs1 = cgen_term ~print senv t1 in
        (senv, Set.union constrs1 (Set.Poly.singleton (CEq (T_dt.SDT dt, ty1))))
    | App (Predicate.Psym T_irb.IsInt, [ t1 ], _) ->
        (* [is_int] asks of a REAL whether it denotes an integer, so its
           argument has to be visited and constrained like every other one.  The
           fallback below neither visits nor constrains, so a literal argument
           kept the fresh sort variable it is parsed with and reached the solver
           boundary unresolved: [(is_int 1.5)] was refused with "not supported:
           value(3/2:#svar...)".  Giving the argument a name and a sort first
           hid it, which is why a typed-variable example is not a test of this
           operator. *)
        let senv, ty1, constrs1 = cgen_term ~print senv t1 in
        (senv, Set.union constrs1 (Set.Poly.singleton (CEq (ty1, T_real.SReal))))
    | _ -> (senv, Set.Poly.empty)
  in
  print @@ lazy (sprintf "atom constrs:\n%s" @@ str_of_constrs constrs);
  (senv, constrs)

and cgen_rand ~print senv rand =
  let open Rand in
  print @@ lazy (sprintf "cgen_rand: %s" @@ str_of rand);
  let senv, ty, constrs =
    match rand with
    | Uniform (t1, t2) | Gauss (t1, t2) ->
        let senv, ty1, constrs1 = cgen_term ~print senv t1 in
        let senv, ty2, constrs2 = cgen_term ~print senv t2 in
        ( senv,
          T_real.SReal,
          Set.Poly.union_list
            [
              constrs1;
              constrs2;
              Set.Poly.of_list
                [ CEq (ty1, T_real.SReal); CEq (ty2, T_real.SReal) ];
            ] )
    | IntUniform (t1, t2) ->
        let senv, ty1, constrs1 = cgen_term ~print senv t1 in
        let senv, ty2, constrs2 = cgen_term ~print senv t2 in
        ( senv,
          T_int.SInt,
          Set.Poly.union_list
            [
              constrs1;
              constrs2;
              Set.Poly.of_list [ CEq (ty1, T_int.SInt); CEq (ty2, T_int.SInt) ];
            ] )
  in
  print @@ lazy (sprintf "rand constrs: %s" @@ str_of_constrs constrs);
  (senv, ty, constrs)

and cgen_formula ~print senv phi =
  let open Formula in
  print @@ lazy (sprintf "cgen_formula: %s" @@ str_of phi);
  let senv, constrs =
    match phi with
    | Atom (atom, _) -> cgen_atom ~print senv atom
    | UnaryOp (_, phi1, _) -> cgen_formula ~print senv phi1
    | BinaryOp (_, phi1, phi2, _) ->
        let senv, constrs1 = cgen_formula ~print senv phi1 in
        let senv, constrs2 = cgen_formula ~print senv phi2 in
        (senv, Set.union constrs1 constrs2)
    | Bind (Random rand, bounds, body, _) ->
        let senv, ty, constrs1 = cgen_rand ~print senv rand in
        let _, sort = List.hd_exn bounds in
        let saved, senv = enter_senv_scope senv bounds in
        let senv, constrs2 = cgen_formula ~print senv body in
        let senv = leave_senv_scope saved senv in
        ( senv,
          Set.Poly.union_list
            [ constrs1; constrs2; Set.Poly.singleton (CEq (ty, sort)) ] )
    | Bind (_, bounds, body, _) ->
        let saved, senv = enter_senv_scope senv bounds in
        let senv, constrs = cgen_formula ~print senv body in
        let senv = leave_senv_scope saved senv in
        (senv, constrs)
    | LetRec (defs, body, _) ->
        let predicate_names = List.map defs ~f:(fun def -> def.name) in
        let defs =
          List.map defs ~f:(fun def ->
              let args, body =
                separate_predicate_formals predicate_names def.args def.body
              in
              { def with args; body })
        in
        let predicates =
          List.map defs ~f:(fun def ->
              ( Ident.pvar_to_tvar def.name,
                Sort.mk_fun
                  (List.map def.args ~f:snd @ [ T_bool.SBool ]) ))
        in
        let saved_predicates, senv = enter_senv_scope senv predicates in
        let senv, def_constrs =
          List.fold defs ~init:(senv, Set.Poly.empty)
            ~f:(fun (senv, constrs) def ->
              let saved_args, senv = enter_senv_scope senv def.args in
              let senv, body_constrs = cgen_formula ~print senv def.body in
              let senv = leave_senv_scope saved_args senv in
              (senv, Set.union constrs body_constrs))
        in
        let senv, body_constrs = cgen_formula ~print senv body in
        let senv = leave_senv_scope saved_predicates senv in
        (senv, Set.union def_constrs body_constrs)
    | LetFormula (var, sort, def, body, info) ->
        let senv, ty, constrs =
          cgen_term ~print senv
          @@ Term.mk_let_term ~info var sort def (T_bool.of_formula body)
        in
        (senv, Set.add constrs (CEq (ty, T_bool.SBool)))
  in
  print @@ lazy (sprintf "formula constrs: %s" @@ str_of_constrs constrs);
  (senv, constrs)

(* The sort that the type name [prop] (lambda-HFL's truth values) denotes in a
   refinement type: the reals in RCaml's expectation modes and wherever no
   mode says otherwise, [bool] in its Boolean HFL mode.  RCaml installs it
   before one file's annotations are read; child domains inherit that file's
   choice while unrelated readers keep their own. *)
let prop_sort_key : Sort.t Domain.DLS.key =
  Domain.DLS.new_key ~split_from_parent:Fn.id (fun () -> T_real.SReal)

let set_prop_sort sort = Domain.DLS.set prop_sort_key sort
let get_prop_sort () = Domain.DLS.get prop_sort_key

(* val sort_of_name : ?args:Sort.t list -> DTEnv.t -> string -> Sort.t *)
let sort_of_name ?(rectyps = None) dtenv ?(args = []) = function
  | "bool" (* | "Bool"*) -> T_bool.SBool
  | "int" (* | "Int"*) -> T_int.SInt
  | "float" | "real" (* | "Real"*) -> T_real.SReal
  | "prop" -> get_prop_sort ()
  | "string" -> T_string.SString
  (* the finite and infinite trace sorts.  [finseq]/[infseq] are what input
     written before the theory was renamed says, and they keep working: these
     are names a user writes in a type annotation, so dropping one would refuse
     a file that used to be read. *)
  | "fintrace" | "finseq" -> T_trace.STrace true
  | "inftrace" | "infseq" -> T_trace.STrace false
  | "regex" -> T_regex.SRegEx
  | "int_array" -> T_array.mk_array_sort T_int.SInt T_int.SInt
  (*| "list" -> Datatype.sort_of list_dt*)
  | "Stdlib.ref" -> (
      match args with
      | [ sort ] -> T_ref.SRef sort
      | _ -> failwith "sort_of_name")
  | name -> (
      match DTEnv.look_up_dt dtenv name with
      | Some dt -> (
          match Datatype.flag_of dt with
          | Datatype.Alias body when not (List.is_empty args) ->
              (* an abbreviation applied to arguments is expanded: its
                 parameters are substituted by the arguments in the sort it
                 abbreviates, so no sort refers to the abbreviation *)
              let params = Datatype.params_of dt in
              let sub =
                match List.zip params args with
                | Ok pairs ->
                    List.filter_map pairs ~f:(function
                      | Sort.SVar sv, arg -> Some (sv, arg)
                      | _ -> None)
                | Unequal_lengths ->
                    Common.Refusal.refuse
                      "the type abbreviation %s takes %d argument(s), got %d"
                      name (List.length params) (List.length args)
              in
              Term.subst_sorts_sort (Map.Poly.of_alist_exn sub) body
          | _ ->
              if List.is_empty args then Datatype.sort_of dt
              else T_dt.SDT (Datatype.update_params dt args (*ToDo*)))
      | _ -> (
          (* an unknown name without arguments is read as an abstract sort;
             one applied to arguments (the type of a library module whose
             declaration is not read) has no reading here, and that is the
             input's limit, not this function's fault: it is refused by
             name *)
          let abstract () =
            if not (List.is_empty args) then
              Common.Refusal.refuse
                "the type %s applied to %d argument(s) is not supported: no \
                 datatype of that name is declared"
                name (List.length args);
            Sort.SVar (Svar name) (*ToDo*)
          in
          match rectyps with
          | None -> abstract ()
          | Some datatypes -> (
              match
                List.find datatypes ~f:(Datatype.name_of_dt >> String.( = ) name)
              with
              | None -> abstract ()
              | Some _ -> (*recursive types*) T_dt.SUS (name, args))))

(* The variance of each parameter of the datatype [name], as a pair
   [(positive, negative)]: whether the parameter occurs in a positive and in a
   negative position of the fields of the datatype's declaration in the
   global datatype environment.  A parameter of [type 'a sink = Sink of ('a ->
   int)] is [(false, true)]: a [t1 sink] is a subtype of a [t2 sink] when [t2]
   is a subtype of [t1], not the converse.

   Contract: the result has [arity] elements and over-approximates the
   occurrences (an occurrence is never missed, so a comparison built from it
   is never too weak).  A field's positions are read by [polar_svs_of_sort],
   which counts every parameter of a nested datatype or reference as occurring
   both ways; a field that refers back to a member of the declaration's group
   contributes nothing when it is the datatype itself applied to its own
   parameters (uniform recursion: the variance is the fixpoint of the other
   fields) and both ways otherwise.  When the declaration is not found, its
   parameters are not variables, the arity disagrees or a field's sort is one
   the polarity reader does not know, every parameter is reported positive
   only, which is the covariant comparison this module used before variance
   was read. *)
let param_variances name arity =
  let default = List.init arity ~f:(Fn.const (true, false)) in
  try
    match DTEnv.look_up_dt (get_dtenv ()) name with
    | None -> default
    | Some t -> (
        let dt = Datatype.dt_of t in
        let params = Datatype.params_of_dt dt in
        match
          Option.all
          @@ List.map params ~f:(function
            | Sort.SVar sv -> Some sv
            | _ -> None)
        with
        | Some svs when List.length svs = arity ->
            let pos, neg =
              List.fold (Datatype.conses_of_dt dt)
                ~init:(Set.Poly.empty, Set.Poly.empty)
                ~f:(fun acc cons ->
                  List.fold (Datatype.sels_of_cons cons) ~init:acc
                    ~f:(fun (pos, neg) -> function
                    | Datatype.Sel (_, s) ->
                        ( Set.union pos (Term.polar_svs_of_sort ~pos:true s),
                          Set.union neg (Term.polar_svs_of_sort ~pos:false s) )
                    | Datatype.InSel (_, target, args) ->
                        if
                          String.(target = name)
                          && List.equal Stdlib.( = ) args params
                        then (pos, neg)
                        else
                          let svs =
                            Set.Poly.union_list
                            @@ List.map args ~f:Term.svs_of_sort
                          in
                          (Set.union pos svs, Set.union neg svs)))
            in
            List.map svs ~f:(fun sv -> (Set.mem pos sv, Set.mem neg sv))
        | _ -> default)
  with exn_ when not (Common.Timer.is_async exn_) -> default

(* val subtype : (Ident.svar, Sort.t option) Map.Poly.t -> Sort.t -> Sort.t -> (Ident.svar, Sort.t option) Map.Poly.t * (Sort.e list * Sort.e) Set.Poly.t * (Sort.o * Sort.o) Set.Poly.t *)
let rec subtype map s1 s2 =
  (*ToDo: support higher-data-sorts and unresolved sort variables*)
  (*print_endline @@ Term.str_of_sort s1 ^ "\n<: " ^ Term.str_of_sort s2 ^ "\n";*)
  if Stdlib.(s1 = s2) then (map, Set.Poly.empty, Set.Poly.empty)
  else
    match (s1, s2) with
    | Sort.SArrow (s11, se12), Sort.SArrow (s21, se22) ->
        let map, econstrs1, oconstrs1 = subtype map s21 s11 in
        let map, econstrs2, oconstrs2 = subeff map se12 se22 in
        (map, Set.union econstrs1 econstrs2, Set.union oconstrs1 oconstrs2)
    | T_bv.SBV size1, T_bv.SBV size2 when T_bv.eq_size size1 size2 ->
        (map, Set.Poly.empty, Set.Poly.empty)
    | T_array.SArray (s11, s12), T_array.SArray (s21, s22) ->
        let map, econstrs1, oconstrs1 =
          subtype map s21 s11
          (*ToDo*)
        in
        let map, econstrs2, oconstrs2 =
          subtype map s11 s21
          (*ToDo*)
        in
        let map, econstrs3, oconstrs3 =
          subtype map s12 s22
          (*ToDo*)
        in
        let map, econstrs4, oconstrs4 =
          subtype map s22 s12
          (*ToDo*)
        in
        ( map,
          Set.Poly.union_list [ econstrs1; econstrs2; econstrs3; econstrs4 ],
          Set.Poly.union_list [ oconstrs1; oconstrs2; oconstrs3; oconstrs4 ] )
    | T_tuple.STuple sorts1, T_tuple.STuple sorts2 ->
        List.fold2_exn sorts1 sorts2 ~init:(map, Set.Poly.empty, Set.Poly.empty)
          ~f:(fun (map, econstrs, oconstrs) s1 s2 ->
            let map, econstrs', oconstrs' = subtype map s1 s2 in
            (map, Set.union econstrs econstrs', Set.union oconstrs oconstrs'))
    | T_dt.SDT dt1, T_dt.SDT dt2 when String.(dt1.name = dt2.name) ->
        subtype_params map dt1.name (Datatype.params_of dt1)
          (Datatype.params_of dt2)
    | T_dt.SDT dt1, T_dt.SUS (name2, sorts2) when String.(dt1.name = name2) ->
        (*ToDo: fix the ad hoc use of SUS*)
        subtype_params map dt1.name (Datatype.params_of dt1) sorts2
    | T_dt.SUS (name1, sorts1), T_dt.SDT dt2 when String.(name1 = dt2.name) ->
        (*ToDo: fix the ad hoc use of SUS*)
        subtype_params map name1 sorts1 (Datatype.params_of dt2)
    | T_dt.SUS (n1, sorts1), T_dt.SUS (n2, sorts2) when String.(n1 = n2) ->
        subtype_params map n1 sorts1 sorts2
    | T_ref.SRef s1, T_ref.SRef s2 ->
        let map, econstrs1, oconstrs1 = subtype map s1 s2 in
        let map, econstrs2, oconstrs2 = subtype map s2 s1 in
        (map, Set.union econstrs1 econstrs2, Set.union oconstrs1 oconstrs2)
    | Sort.SVar svar, s when Map.Poly.mem map svar -> (
        match Map.Poly.find map svar with
        | None -> failwith "[Typeinf.subtype @ 1]"
        | Some None ->
            if false then
              print_endline
              @@ sprintf "%s -> %s" (Ident.name_of_svar svar)
                   (Term.str_of_sort s);
            ( Map.Poly.set map ~key:svar ~data:(Some s) (*ToDo*),
              Set.Poly.empty,
              Set.Poly.empty )
        | Some (Some s') -> subtype map s' s)
    | s, Sort.SVar svar when Map.Poly.mem map svar -> (
        match Map.Poly.find map svar with
        | None -> failwith "[Typeinf.subtype @ 2]"
        | Some None ->
            if false then
              print_endline
              @@ sprintf "%s -> %s" (Ident.name_of_svar svar)
                   (Term.str_of_sort s);
            ( Map.Poly.set map ~key:svar ~data:(Some s) (*ToDo*),
              Set.Poly.empty,
              Set.Poly.empty )
        | Some (Some s') -> subtype map s s')
    (*| Sort.SVar svar1, Sort.SVar svar2 ->
          let svar1, svar2 =
            if Stdlib.(svar1 < svar2) then (svar1, svar2) else (svar2, svar1)
          in
          ( Map.Poly.set map ~key:svar1 ~data:(Some (Sort.SVar svar2)) (*ToDo*),
            Set.Poly.empty,
            Set.Poly.empty )
      | Sort.SVar svar, s | s, Sort.SVar svar ->
          ( Map.Poly.set map ~key:svar ~data:(Some s) (*ToDo*),
            Set.Poly.empty,
            Set.Poly.empty )*)
    | Sort.SPoly (svs, s1), s2 ->
        let sub =
          Map.of_set_exn
          @@ Set.Poly.map svs ~f:(fun svar -> (svar, Sort.mk_fresh_svar ()))
        in
        let s1 = Term.subst_sorts_sort sub s1 in
        let map =
          List.fold (Map.Poly.data sub) ~init:map ~f:(fun map -> function
            | Sort.SVar svar -> Map.Poly.add_exn map ~key:svar ~data:None
            | _ -> assert false)
        in
        subtype map s1 s2
    | _, _ ->
        failwith
        @@ sprintf "[Typeinf.subtype] %s and %s" (Term.str_of_sort s1)
             (Term.str_of_sort s2)

(* [subtype] on the parameters of two instances of the datatype [name]:
   each pair is compared in the direction its variance asks
   ([param_variances]), covariantly, contravariantly, or both ways for a
   parameter that occurs in both positions.  A covariant-only comparison
   gives a contravariant parameter that carries an effectful arrow the
   reversed effect constraint, so an effect inferred where the datatype is
   used never reaches the function stored where it was built: that function
   was typed pure and then called with an argument that performs an
   operation. *)
and subtype_params map name sorts1 sorts2 =
  List.fold2_exn
    (List.zip_exn sorts1 sorts2)
    (param_variances name (List.length sorts1))
    ~init:(map, Set.Poly.empty, Set.Poly.empty)
    ~f:(fun (map, econstrs, oconstrs) (s1, s2) (positive, negative) ->
      let map, econstrs, oconstrs =
        if positive || not negative then
          let map, econstrs', oconstrs' = subtype map s1 s2 in
          (map, Set.union econstrs econstrs', Set.union oconstrs oconstrs')
        else (map, econstrs, oconstrs)
      in
      if negative then
        let map, econstrs', oconstrs' = subtype map s2 s1 in
        (map, Set.union econstrs econstrs', Set.union oconstrs oconstrs')
      else (map, econstrs, oconstrs))

(* val subeff : (Ident.svar, Sort.t option) Map.Poly.t -> Sort.c -> Sort.c -> (Ident.svar, Sort.t option) Map.Poly.t * (Sort.e list * Sort.e) Set.Poly.t * (Sort.o * Sort.o) Set.Poly.t *)
and subeff map c1 c2 =
  (*print_endline @@ Term.str_of_sort s1 ^ " <: " ^ Term.str_of_sort s2;*)
  let map, econstrs, oconstrs = subtype map c1.val_type c2.val_type in
  (* assume that (o2, s2, e2) is monomorphic *)
  let sub = Map.Poly.filter_map map ~f:Fn.id in
  ( map,
    Set.add econstrs ([ Term.subst_sorts_cont sub c1.cont_eff ], c2.cont_eff)
    (*ToDo*),
    Set.add oconstrs (Term.subst_sorts_opsig sub c2.op_sig, c1.op_sig) )
(*ToDo*)

(* val generalize : sort_env_map -> Sort.t -> Sort.t *)
let generalize senv sort =
  let svs =
    Set.diff (Term.svs_of_sort sort)
      (Set.Poly.union_list @@ List.map (Map.Poly.data senv) ~f:Term.svs_of_sort)
  in
  let sort = Sort.mk_poly svs sort in
  (*print_endline @@ "generalized: " ^ Term.str_of_sort sort;*)
  sort

(* val instantiate : Sort.t -> Sort.t *)
let rec instantiate = function
  | Sort.SPoly (svs, s) ->
      let sub =
        Map.of_set_exn
        @@ Set.Poly.map svs ~f:(fun svar -> (svar, Sort.mk_fresh_svar ()))
      in
      Term.subst_sorts_sort sub @@ instantiate s
  | s -> s

let rec unify_eff e1 e2 =
  match (e1, e2) with
  | Sort.Pure, Sort.Pure -> []
  | Sort.Eff (c11, c12), Sort.Eff (c21, c22) ->
      unify_triple c11 c21 @ unify_triple c12 c22
  | _ -> failwith "unify_eff"

and unify_opsig o1 o2 =
  match (o1, o2) with
  | Sort.OpSig (map1, _), Sort.OpSig (map2, _) ->
      let lefts, boths, rights = Util.ALMap.split_lbr map1 map2 in
      if List.is_empty lefts && List.is_empty rights then
        snd @@ List.unzip boths
      else failwith "unify_opsig"
  | _ -> failwith "unify_opsig"

and unify_triple c1 c2 =
  ((c1.val_type, c2.val_type) :: unify_eff c1.cont_eff c2.cont_eff)
  @ unify_opsig c2.op_sig c1.op_sig

(* Unification used to keep its substitution *composed*: every new binding
   rewrote every entry already in the map, so V bindings cost V map rebuilds and
   the whole thing was quadratic. Reading a 64 KB quantified-SMT file spent 82%
   of its time here, and the exponent measured about 2.5 against file size.

   Keep the bindings uncomposed in a table instead and resolve on demand. A
   variable is looked up, its value resolved, and the resolved value written
   back, so the next lookup of that variable is one step -- the usual path
   compression -- and a chain of variable-to-variable bindings is walked once
   rather than once per binding. Nothing here can loop: the caller orients a
   variable-variable equation by [Ident.svar_compare] and refuses a binding
   whose right-hand side contains the variable, so the graph is acyclic.

   The map handed back to [solve]'s callers is still fully resolved, because
   they substitute with it in one pass and would otherwise stop halfway. *)
let rec resolve_sort tbl s =
  match s with
  | Sort.SVar svar -> (
      match Hashtbl.Poly.find tbl svar with
      | None -> s
      | Some s' ->
          let r = resolve_sort tbl s' in
          Hashtbl.Poly.set tbl ~key:svar ~data:r;
          r)
  | _ ->
      let svs = Term.svs_of_sort s in
      if Set.is_empty svs then s
      else
        Term.subst_sorts_sort
          (Map.of_key_set svs ~f:(fun svar -> resolve_sort tbl (Sort.SVar svar)))
          s

(* [rigid]: the sort variables that stand for a universally quantified SORT --
   `declare-forall-sort` -- and are therefore NOT inference variables.  They share
   the [Sort.SVar] constructor with the sorts inference is free to instantiate,
   and without this set nothing tells them apart, so two distinct forall-sorts
   meeting here would be silently identified (whichever sorted first became the
   other) and an ill-sorted problem answered as a different, well-sorted one.
   A rigid variable may be the VALUE an inference variable takes; it may not be a
   unification TARGET.  The argument is optional because forty-odd callers have
   no forall-sorts and an empty set is right for them; the one reader that
   creates forall-sorts (the SMT-LIB2 front end) must pass it, and a test pins
   that it does.  A rigid variable that cannot be kept apart is the input's
   error, not this module's: it is raised as [Common.Refusal.Refused], which the
   command-line entry prints as one "error:" line with status 1; a [Failure]
   here reached the user as an uncaught exception with a backtrace, which a
   harness reads as a crash.  The other unification failures stay [Failure]:
   without a rigid variable they can also be an internal caller's fault. *)
let rec unify_sort ~print ~rigid tbl = function
  | [] -> ()
  | (s1, s2) :: eqs -> (
      let s1, s2 = (resolve_sort tbl s1, resolve_sort tbl s2) in
      print
      @@ lazy
           (sprintf "unify : %s = %s" (Term.str_of_sort s1)
              (Term.str_of_sort s2));
      if Stdlib.(s1 = s2) then unify_sort ~print ~rigid tbl eqs
      else
        match (s1, s2) with
        | Sort.SArrow (s1, t1), Sort.SArrow (s2, t2) ->
            unify_sort ~print ~rigid tbl (((s1, s2) :: unify_triple t1 t2) @ eqs)
        | T_bv.SBV size1, T_bv.SBV size2 when T_bv.eq_size size1 size2 ->
            unify_sort ~print ~rigid tbl eqs
        | T_array.SArray (s11, s12), T_array.SArray (s21, s22) ->
            unify_sort ~print ~rigid tbl ((s11, s21) :: (s12, s22) :: eqs)
        | T_seq.SSeq se1, T_seq.SSeq se2 ->
            (* Decompose like the array above.  Without this the only sequences
               that unify are the ones already written with the same element
               sort, so a literal whose sort is still being inferred -- the [1]
               of [(seq.unit 1)] -- leaves [seq(int) = seq(#svarN)] unsolved and
               the file is refused at type inference rather than answered. *)
            unify_sort ~print ~rigid tbl ((se1, se2) :: eqs)
        | T_dt.SDT dt1, T_dt.SDT dt2 when String.(dt1.name = dt2.name) ->
            let sorts1 = Datatype.params_of dt1 in
            let sorts2 = Datatype.params_of dt2 in
            if List.eq_length sorts1 sorts2 then
              unify_sort ~print ~rigid tbl (List.zip_exn sorts1 sorts2 @ eqs)
            else
              failwith
                (sprintf "unification failure: %s = %s @ 1"
                   (Term.str_of_sort s1) (Term.str_of_sort s2))
        | T_dt.SUS (name1, sorts1), T_dt.SUS (name2, sorts2)
          when String.(name1 = name2) ->
            if List.eq_length sorts1 sorts2 then
              unify_sort ~print ~rigid tbl (List.zip_exn sorts1 sorts2 @ eqs)
            else
              failwith
                (sprintf "unification failure: %s = %s @ 2"
                   (Term.str_of_sort s1) (Term.str_of_sort s2))
        | T_dt.SUS (name1, sorts1), T_dt.SDT dt2 when String.(name1 = dt2.name)
          ->
            let sorts2 = Datatype.params_of dt2 in
            if List.eq_length sorts1 sorts2 then
              unify_sort ~print ~rigid tbl (List.zip_exn sorts1 sorts2 @ eqs)
            else
              failwith
                (sprintf "unification failure: %s = %s @ 3"
                   (Term.str_of_sort s1) (Term.str_of_sort s2))
        | T_dt.SDT dt1, T_dt.SUS (name2, sorts2) when String.(dt1.name = name2)
          ->
            let sorts1 = Datatype.params_of dt1 in
            if List.eq_length sorts1 sorts2 then
              unify_sort ~print ~rigid tbl (List.zip_exn sorts1 sorts2 @ eqs)
            else
              failwith
                (sprintf "unification failure: %s = %s @ 4"
                   (Term.str_of_sort s1) (Term.str_of_sort s2))
        | T_tuple.STuple sorts1, T_tuple.STuple sorts2 ->
            if List.eq_length sorts1 sorts2 then
              unify_sort ~print ~rigid tbl (List.zip_exn sorts1 sorts2 @ eqs)
            else
              failwith
                (sprintf "unification failure: %s = %s @ 5"
                   (Term.str_of_sort s1) (Term.str_of_sort s2))
        | Sort.SVar svar1, Sort.SVar svar2 ->
            let r1, r2 = (Set.mem rigid svar1, Set.mem rigid svar2) in
            if r1 && r2 then
              Common.Refusal.refuse
                "ill-sorted: the universally quantified sorts %s and %s are \
                 required to be one sort"
                (Ident.name_of_svar svar1) (Ident.name_of_svar svar2)
            else
              let svar, s =
                (* the rigid side survives; otherwise the old name order *)
                if r1 then (svar2, Sort.SVar svar1)
                else if r2 then (svar1, Sort.SVar svar2)
                else if Ident.svar_compare svar1 svar2 < 0 then
                  (svar1, Sort.SVar svar2)
                else (svar2, Sort.SVar svar1)
              in
              Hashtbl.Poly.add_exn tbl ~key:svar ~data:s;
              unify_sort ~print ~rigid tbl eqs
        | Sort.SVar svar, s | s, Sort.SVar svar ->
            if Set.mem rigid svar then
              Common.Refusal.refuse
                "ill-sorted: the universally quantified sort %s is required to \
                 be %s"
                (Ident.name_of_svar svar) (Term.str_of_sort s)
            else if Term.occurs svar s then
              failwith
              @@ sprintf "unification failure: %s occurs in %s @ 6"
                   (Ident.name_of_svar svar) (Term.str_of_sort s)
            else (
              Hashtbl.Poly.add_exn tbl ~key:svar ~data:s;
              unify_sort ~print ~rigid tbl eqs)
        | _ ->
            failwith
              (sprintf "unification failure: %s = %s @ 7" (Term.str_of_sort s1)
                 (Term.str_of_sort s2)))

let solve ~print ?(rigid = Set.Poly.empty) cs =
  let eqs =
    Set.to_list
    @@ Set.Poly.filter_map cs ~f:(function
      | CEq (s1, s2) -> Some (s1, s2)
      | CNum _ -> None)
  in
  let nums =
    Set.Poly.filter_map cs ~f:(function
      | CEq _ -> None
      | CNum svar -> Some svar)
  in
  (* A universally quantified sort that reaches here as a NUMERIC constraint
     was used in arithmetic, which is ill-sorted; without this it would fall to
     [elim_nums]'s default and be read as [Int] -- an ill-sorted file accepted
     as a different one, by the silent-default route rather than the
     unification one. *)
  Set.iter (Set.inter nums rigid) ~f:(fun svar ->
      Common.Refusal.refuse
        "ill-sorted: the universally quantified sort %s is used where a \
         numeric sort is required"
        (Ident.name_of_svar svar));
  let map =
    let tbl = Hashtbl.Poly.create () in
    unify_sort ~print ~rigid tbl eqs;
    (* one composition pass, so what leaves here is idempotent as before *)
    Map.Poly.of_alist_exn
    @@ List.map (Hashtbl.Poly.keys tbl) ~f:(fun svar ->
        (svar, resolve_sort tbl (Sort.SVar svar)))
  in
  ( Set.Poly.filter_map nums ~f:(fun svar ->
        match Map.Poly.find map svar with
        | None -> Some svar
        | Some (Sort.SVar svar') -> Some svar'
        | Some (T_int.SInt | T_real.SReal | T_bv.SBV _) -> None
        | Some sort ->
            failwith @@ sprintf "%s is not Num sort" @@ Term.str_of_sort sort),
    map )

let elim_nums ?(to_sus = false) ~default nums map =
  (*assert (Set.are_disjoint nums (Map.Poly.key_set map));*)
  let map_nums =
    Map.of_set_exn
    @@ Set.Poly.map nums ~f:(fun svar ->
        ( svar,
          match default with
          | Some sort -> sort
          | None ->
              if (*ToDo*) false && to_sus then
                T_dt.SUS (Ident.name_of_svar svar, [])
              else
                (* An unresolved sort variable is left as a sort VARIABLE.
                   Turning it into an uninterpreted sort instead is the branch
                   above, and it is off.

                   This carried "ToDo: z3 does not support polymophic
                   (in)equalities", which misdescribes it twice.  SMT-LIB is
                   monomorphic -- there is no polymorphic equality in the
                   language for any solver to support or fail to support -- so
                   this is a property of the format and not a defect of one
                   tool, and no upgrade retires it.  It is therefore not a
                   ToDo. *)
                Sort.SVar svar ))
  in
  Map.force_merge map_nums
    (Map.Poly.map map ~f:(Term.subst_sorts_sort map_nums))

let typeinf_term ~print ?(to_sus = false) ?(rigid = Set.Poly.empty) ~default
    ?(senv = Map.Poly.empty) ?(sort_opt = None) ?(constrs_opt = None) term =
  let _, s, constrs = cgen_term ~print senv term in
  let constrs =
    match sort_opt with
    | None -> constrs
    | Some s' -> Set.add constrs (CEq (s, s'))
  in
  let constrs =
    match constrs_opt with None -> constrs | Some cs -> Set.union constrs cs
  in
  let nums, map = solve ~print ~rigid constrs in
  let map = elim_nums ~to_sus ~default nums map in
  Term.subst_sorts map term

let typeinf_atom ~print ?(to_sus = false) ?(rigid = Set.Poly.empty) ~default atom =
  let _, constrs = cgen_atom ~print Map.Poly.empty atom in
  let nums, map = solve ~print ~rigid constrs in
  let map = elim_nums ~to_sus ~default nums map in
  Atom.subst_sorts map atom

let typeinf_formula ~print ?(senv = Map.Poly.empty) ?(to_sus = false)
    ?(rigid = Set.Poly.empty) ~default phi =
  let _, constrs = cgen_formula ~print senv phi in
  let nums, map = solve ~print ~rigid constrs in
  let map = elim_nums ~to_sus ~default nums map in
  Formula.subst_sorts map phi

let typeinf ~print ?(to_sus = false) ?(rigid = Set.Poly.empty) ~default phis =
  print @@ lazy "============== inference start ===================";
  let phis' =
    if true (* *) then
      let _, constrs =
        Common.PhaseTime.with_phase "cgen" @@ fun () ->
        cgen_formula ~print Map.Poly.empty (Formula.and_of phis)
      in
      let nums, map =
        Common.PhaseTime.with_phase "solve" @@ fun () ->
        solve ~print ~rigid constrs
      in
      let map = elim_nums ~to_sus ~default nums map in
      Common.PhaseTime.with_phase "subst" @@ fun () ->
      List.map phis ~f:(Formula.subst_sorts map)
    else
      List.map phis ~f:(fun phi ->
          let _, constrs = cgen_formula ~print Map.Poly.empty phi in
          let nums, map =
            try solve ~print constrs
            with Failure s -> failwith @@ s ^ " @ " ^ Formula.str_of phi
          in
          let map = elim_nums ~to_sus ~default nums map in
          Formula.subst_sorts map phi)
  in
  print @@ lazy "============== inference end =====================";
  print
  @@ lazy (sprintf "type inferred: %s" @@ Formula.str_of @@ Formula.and_of phis');
  print
  @@ lazy
       (sprintf "datatype env after type inference: %s"
       @@ DTEnv.str_of @@ DTEnv.of_formula @@ Formula.and_of phis');
  phis'
