(* EffCaml's front end: translate an OCaml program with algebraic effects and
   handlers into a higher-order model-checking problem.

   [from_ml_file] parses and type-checks the source with the OCaml compiler's
   own front end and walks the typed structure item by item ([of_struct_item],
   [top_level_aux]).  Each expression is traversed by [MBcgen.fold_expr]
   (shared with RCaml, here in its CPS-translation mode) with callbacks that
   emit the rules of a continuation-passing translation: effect operations
   become calls of handler arguments, handlers and [shift]/[reset] become
   explicit continuations, and the simple types, operation signatures and
   control effects inferred by [MBcsol] give the CPS types ([cps_val_type_of]
   and its siblings).  Boolean values are encoded by the terminals [tt]/[ff]
   and the nonterminals [Not], [And], [Or], [Imply], [Iff] added at the top
   level.

   Item attributes say what is checked: [[@@@automaton]] declares tree-automaton
   transitions, [[@@@check_toplevel]] gives a tree automaton the whole program's
   behaviour tree is checked against, which yields one recursion scheme
   ([Problem.RSFD]) for the model checker.  [[@@@check]]/[[@@@assert]], a
   per-function type check, is parsed but its problem generation is not
   implemented and fails.

   Implements the higher-order model checking of effect-handling programs of
   Sekiyama and Unno (OOPSLA 2024) and its answer-type-polymorphic extension by
   Sekiyama, Dal Lago and Unno (OOPSLA 2025).

   [top_level] resets the process-global datatype and function environments of
   [Ast.LogicOld] before translating, so a translation is not reentrant. *)

open Core
open Typedtree
open Common
open Common.Ext
open Common.Util
open Common.Combinator
open Ast
open Ast.Ident
open Ast.LogicOld
open HOMC
open Automata

(* Attach the current source position only to an ordinary parser failure.
   Process-control and resource exceptions are not evidence about the input and
   must reach the caller without a syntax diagnostic. *)
let parse_with_diagnostic lexbuf parse =
  try parse () with
  | e when not (Common.Timer.is_async e) ->
      LexingHelper.print_error_information lexbuf;
      raise e

let nt_of_tvar x = Ident.Tvar ("TL_" ^ Ident.name_of_tvar x)

let rec nt_of_pat = function
  | Pattern.PAny sort -> Pattern.PAny sort
  | Pattern.PVar (x, sort) -> Pattern.PVar (nt_of_tvar x, sort)
  | Pattern.PTuple pats -> Pattern.PTuple (List.map ~f:nt_of_pat pats)
  | Pattern.PCons (dt, n, pats) ->
      Pattern.PCons (dt (*ToDo*), n, List.map ~f:nt_of_pat pats)

(* [replace_any_tvar x] is the rule-parameter name of the program variable
   [x]: a name beginning with [_] is not an identifier of HorSat2's input
   language, so it is prefixed.  The renaming is a function of the name, and
   it must be: it is applied at the binder and again at every use
   ([var_term]).  A fresh name per binder left every use of a variable such
   as [_b] in [fun _b -> _b] unbound in the rule, where the model checker
   read it as an undeclared terminal and refuted a safe program.  A program
   that also names a variable [underscore_b] and lets the two shadow each
   other is the residual collision; drawn names (a prefix and a counter)
   never take this form. *)
let replace_any_tvar x =
  let name = Ident.name_of_tvar x in
  if String.is_prefix name ~prefix:"_" then Ident.Tvar ("underscore" ^ name)
  else x

let rec replace_any_pat = function
  | Pattern.PAny sort -> Pattern.PAny sort
  | Pattern.PVar (x, sort) -> Pattern.PVar (replace_any_tvar x, sort)
  | Pattern.PTuple pats -> Pattern.PTuple (List.map ~f:replace_any_pat pats)
  | Pattern.PCons (dt, n, pats) ->
      Pattern.PCons (dt (*ToDo*), n, List.map ~f:replace_any_pat pats)

module Make (Config : Config.ConfigType) = struct
  let config = Config.config

  module MBcgen = RCaml.MBcgen.Make (
    struct
      let config =
        RCaml.MBcgen.Config.
          {
            verbose = config.verbose;
            for_cps_trans = true;
            (* EffCaml reads each [perform_atp] call as ATP itself *)
            atp_operations = Off;
          }
    end :
      RCaml.MBcgen.Config.ConfigType)

  module MBcsol = RCaml.MBcsol.Make (
    struct
      let config = { config.mbcsol with verbose = config.verbose }
    end :
      RCaml.MBcsol.Config.ConfigType)

  module Debug =
    Debug.Make ((val Debug.Config.(if config.verbose then enable else disable)))

  let _ = Debug.set_module_name "Cgen"

  type item =
    | Skip
    | Check of (Ident.tvar * Ident.tvar RefType.t * TTA.pre_trs) list
    | CheckTopLevel of TreeAutomaton.t

  let rec env_of_pat = function
    | Pattern.PAny _, _sort -> Map.Poly.empty
    | Pattern.PVar (x, sort1), sort2 ->
        if false then
          print_endline
            (Term.str_of_sort sort1 ^ " vs " ^ Term.str_of_sort sort2);
        Map.Poly.singleton x sort2
    | Pattern.PTuple pats, T_tuple.STuple sorts ->
        Map.force_merge_list @@ List.map2_exn pats sorts ~f:(Tuple2.curry env_of_pat)
    | Pattern.PCons _, _ ->
        failwith
          "[env_of_pat] not reachable here because [let T x = ... in ...] is \
           parsed as [match ... with T x -> ...]"
    | _ -> failwith "[env_of_pat] unsupported pattern"

  let rec cps_type_of_dt dt =
    {
      dt with
      Datatype.conses =
        List.map (Datatype.conses_of_dt dt) ~f:(fun cons ->
            {
              cons with
              sels =
                List.map (Datatype.sels_of_cons cons) ~f:(function
                  | InSel (name, ret_name, params) ->
                      Datatype.InSel
                        (name, ret_name, List.map params ~f:cps_val_type_of)
                  | Sel (name, ret_sort) -> Sel (name, cps_val_type_of ret_sort));
            });
      params = List.map (Datatype.params_of_dt dt) ~f:cps_val_type_of;
    }

  and cps_opsig_of s = function
    | Sort.OpSig (map, _ (*ToDo*)) ->
        List.fold_right map ~init:s ~f:(fun (_, s1) s2 ->
            Sort.mk_arrow (cps_val_type_of s1) s2)
    | _ -> failwith "cps_opsig_of"

  and cps_cont_of s = function
    | Sort.EVar _ ->
        s
        (*ToDo*)
        (*failwith "evar not supported"*)
    | Sort.Pure -> (*ToDo*) s
    | Sort.Eff (c1, c2) ->
        Sort.mk_arrow
          (Sort.mk_arrow s (cps_comp_type_of c1))
          (cps_comp_type_of c2)
    | _ -> failwith "unknown control effect"

  and cps_comp_type_of c =
    cps_opsig_of (cps_cont_of c.val_type c.cont_eff) c.op_sig

  and cps_val_type_of = function
    | Sort.SArrow (s, c) ->
        Sort.mk_arrow (cps_val_type_of s) (cps_comp_type_of c)
    | Sort.SPoly (svs, s) -> Sort.SPoly (svs, cps_val_type_of s)
    | ( Sort.SVar _ | T_bool.SBool | T_int.SInt | T_real.SReal
      | T_string.SString | T_trace.STrace _ | T_regex.SRegEx ) as s ->
        s
    | T_array.SArray (s1, s2) ->
        T_array.SArray (cps_val_type_of s1, cps_val_type_of s2)
    | T_tuple.STuple sorts -> T_tuple.STuple (List.map ~f:cps_val_type_of sorts)
    | T_dt.SDT t ->
        T_dt.SDT (Datatype.update_dt t (cps_type_of_dt (Datatype.dt_of t)))
    | T_dt.SUS (str, sorts) -> T_dt.SUS (str, List.map ~f:cps_val_type_of sorts)
    | T_int.SRefInt -> T_int.SRefInt
    | T_ref.SRef sort -> T_ref.SRef (cps_val_type_of sort)
    | _ -> failwith "[cps_val_type_of] unknown sort"

  let term_unit = EHMTT.Term (Ident.Tvar "unit")
  let term_tt = EHMTT.Term (Ident.Tvar "tt")
  let term_ff = EHMTT.Term (Ident.Tvar "ff")
  let term_if = EHMTT.Term (Ident.Tvar "if")
  let term_fail = EHMTT.Term (Ident.Tvar "fail")
  let rterm_unit = RSFD.Term (Ident.Tvar "unit")
  let rterm_not = RSFD.Term (Ident.Tvar "not")
  let rterm_and = RSFD.Term (Ident.Tvar "and")
  let rterm_or = RSFD.Term (Ident.Tvar "or")
  let rterm_imply = RSFD.Term (Ident.Tvar "imply")
  let rterm_iff = RSFD.Term (Ident.Tvar "iff")

  let mk_tuple ts =
    EHMTT.apps
      (EHMTT.Term (Ident.Tvar ("tuple" ^ string_of_int @@ List.length ts)))
      ts

  let rec enum_values s =
    if Datatype.is_unit_sort s then [ term_unit ]
    else
      match s with
      | T_bool.SBool -> [ term_tt; term_ff ]
      | T_tuple.STuple sorts ->
          Vector.product mk_tuple @@ List.map sorts ~f:enum_values
      | _ -> [ term_unit ]
  (*ToDo*)

  (* [tl_handlers_of ~op_results eff_map op_sig] builds the top-level handler
     of each operation: a rule [TopOp [x] k -> opOp [x] (k v1) ... (k vn)]
     that turns an operation reaching the top level into a tree node, with
     the operation's parameter [x] (if any) as its first child and one child
     per value [vi] the operation can return.

     Contract: the node's arity is a function of the operation's declaration
     alone, never of the program's typing, because the ranked alphabet of the
     specification gives one rank per operation.  So the values enumerated
     are those of the result type the [eff] declaration gives the operation
     (its GADT index, [op_results]); an operation whose declared result is a
     type variable ([Raise : 'a eff]) gets one child, applied to [unit].  The
     inferred signature [op_sig] supplies only the calling convention (with
     or without a parameter, answer-type-modifying or not).  The inferred
     result type of an operation polymorphic in its result is the instance at
     which this program performs it, which varies with the typing: when the
     operation re-performed by a handler clause reached the top level at the
     clause's state-passing answer type [unit * bool], enumerating that
     instance gave the node two children where the alphabet declares one, and
     HorSat2 rejected the rules as ill-sorted.  An operation an OCaml program
     performs at the top level is never resumed (it raises [Unhandled]), so
     the children stand for no behaviour of the program and the placeholder
     [unit] loses none. *)
  let tl_handlers_of ~op_results eff_map op_sig =
    let enum_result op s_arity =
      enum_values
        (match List.Assoc.find op_results ~equal:String.equal op with
        | Some s -> s
        | None -> s_arity)
    in
    let map =
      match op_sig with
      | Sort.OpSig (map, _) -> map
      | _ ->
          Common.Refusal.refuse
            "EffCaml cannot generate top-level handlers from the inferred \
             operation signature %s"
            (Term.str_of_opsig op_sig)
    in
    List.unzip
    @@ List.map ~f:(fun (op, sort) ->
        let sort = try ALMap.find_exn op map with exn_ when not (Common.Timer.is_async exn_) -> sort in
        let nt = Ident.Tvar ("Top" ^ String.capitalize op) in
        let t = EHMTT.Term (Ident.Tvar ("op" ^ String.capitalize op)) in
        let k = Ident.Tvar "k" in
        ( (op, EHMTT.Nonterm nt),
          match Sort.args_ret_of sort with
          | Sort.SArrow (s_arity, _) :: sargs, _ ->
              let ps =
                List.init (List.length sargs) ~f:(fun i ->
                    Ident.Tvar ("p" ^ string_of_int i))
              in
              ( nt,
                ( k :: ps,
                  EHMTT.apps t
                  @@ List.map ~f:(fun v ->
                      EHMTT.apps (EHMTT.mk_var k)
                        (v :: List.map ps ~f:EHMTT.mk_var))
                  @@ enum_result op s_arity ) )
          | _s_param :: Sort.SArrow (s_arity, _) :: sargs, _ ->
              let x = Ident.Tvar "x" in
              let ps =
                List.init (List.length sargs) ~f:(fun i ->
                    Ident.Tvar ("p" ^ string_of_int i))
              in
              ( nt,
                ( x :: k :: ps,
                  EHMTT.apps t
                  @@ EHMTT.mk_var x
                     :: (List.map ~f:(fun v ->
                             EHMTT.apps (EHMTT.mk_var k)
                               (v :: List.map ps ~f:EHMTT.mk_var))
                        @@ enum_result op s_arity) ) )
          (*ToDo*)
          | [], s_arity ->
              (* ATP handlers *)
              ( nt,
                ( [ k ],
                  EHMTT.apps t
                  @@ List.map ~f:(EHMTT.app (EHMTT.mk_var k))
                  @@ enum_result op s_arity ) )
          | _ ->
              Common.Refusal.refuse
                "EffCaml does not translate a top-level operation with the \
                 inferred signature %s"
                (Term.str_of_sort sort) ))
    @@ match eff_map with Some eff_map -> eff_map | None -> map

  type ctx = {
    maps : opsig_subst * sort_subst * eff_subst;
    args : tvar list;
    senv : (tvar, Sort.t) Core.Map.Poly.t;
    ntenv : (tvar, EHMTT.term) Core.Map.Poly.t;
    ty : Sort.c;
    conts_opt : ((string * EHMTT.term) list * EHMTT.term) option;
  }

  (* [fresh_in ?also ctx prefix] draws a prefixed name for a rule parameter,
     handler or continuation placed beside [ctx.args] and [ctx.senv].  A
     prefixed name is the prefix followed by a global counter and is not fresh
     against the program's own variables, which are among [ctx.args]: a
     program variable [k12] and a drawn continuation [k12] would give a rule a
     repeated parameter, binding the body's occurrence to the wrong one.  So
     the name is redrawn while it is a variable of [ctx], or one of [also] --
     the other parameters of the same rule that are not yet in [ctx].  With no
     collision it is exactly one [mk_fresh_tvar] draw. *)
  let fresh_in ?(also = []) ctx prefix =
    Ident.mk_fresh_tvar_avoiding ~prefix
      ~taken:(fun v ->
        Map.Poly.mem ctx.senv v
        || List.mem ~equal:Ident.tvar_equal ctx.args v
        || List.mem ~equal:Ident.tvar_equal also v)
      ()

  (* [var_term ctx x] is the rule term of an occurrence of the program
     variable [x]: the nonterminal [ctx.ntenv] gives a top-level binding or a
     builtin, otherwise the parameter of the rule being built that binds [x]
     (every binder the translation passes adds its variable to [ctx.args]).
     A name that is neither -- an [external] other than the effect primitives
     this translation interprets, or a library function such as
     [Random.bool] -- has no meaning in the scheme: written as it is, it is a
     free name, which the model checker either cannot read or reads as an
     undeclared terminal no automaton state accepts, refuting a safe program
     ([let b = choose () in assert (b || not b)]).  So it is refused. *)
  let var_term ctx x =
    match Map.Poly.find ctx.ntenv x with
    | Some nt -> nt
    | None ->
        let x' = replace_any_tvar x in
        if List.mem ~equal:Ident.tvar_equal ctx.args x' then EHMTT.mk_var x'
        else
          Common.Refusal.refuse
            "%s is neither a function of the program nor a variable in scope \
             (an external or library function EffCaml does not model)"
            (Ident.name_of_tvar x)

  (* [disambiguate_params rules] gives every parameter of a rule its own name.
     The translation lifts each binder into the parameters of the rules below
     it ([ctx.args], outermost first) under the program's own name, so a
     program variable that shadows another gives a rule two parameters of one
     name: [let f x = (fun x -> x) (not x)] gave
     [Lam10 x h1 h2 k3 arg4 x h7 h8 k9 -> k9 x], and which [x] the body
     denotes was the checker's reading (taking the first refutes this safe
     program).  By OCaml's scoping an occurrence denotes the innermost
     binder, the last parameter of that name, and no occurrence can denote a
     shadowed one; so each earlier parameter of a repeated name is renamed to
     a name no parameter has, which leaves the body's meaning the program's.
     A caller passes arguments by position, so the renaming changes nothing
     outside the rule. *)
  let disambiguate_params (rules : RSFD.t) : RSFD.t =
    List.map rules ~f:(fun (nt, (params, body)) ->
        let rec go = function
          | [] -> []
          | x :: rest ->
              let x =
                if List.mem rest x ~equal:Ident.tvar_equal then
                  Ident.mk_fresh_tvar_avoiding
                    ~prefix:("shadowed_" ^ Ident.name_of_tvar x)
                    ~taken:(List.mem params ~equal:Ident.tvar_equal)
                    ()
                else x
              in
              x :: go rest
        in
        (nt, (go params, body)))

  (* [check_generated_rules rules] refuses a scheme with a rule that mentions
     a variable it does not bind: the checker reads such a name as an
     undeclared terminal, which no automaton state accepts, so a safe program
     can be refuted.  [var_term] keeps the translation from writing one; this
     is the check that the scheme as a whole is closed. *)
  let check_generated_rules (rules : RSFD.t) =
    List.iter rules ~f:(fun (nt, (params, body)) ->
        match RSFD.fv params body with
        | [] -> ()
        | x :: _ ->
            Common.Refusal.refuse
              "the rule %s generated for this program mentions %s, which it \
               does not bind"
              (Ident.name_of_tvar nt) (Ident.name_of_tvar x))

  let cgen_let ~op_results eff_map tl_hs_nts (tl_nt, tl_args) _fenv _dtenv
    ntenv is_rec pats
      (is_pures, next1s, c1s) maps senv =
    let pats = List.map pats ~f:replace_any_pat in
    let pat_senvs, tl_pat_senvs, cs =
      List.unzip3
      @@ List.map3_exn is_pures pats c1s ~f:(fun is_pure pat c ->
          ( env_of_pat (pat, c.Sort.val_type),
            (if is_pure then Some (env_of_pat (nt_of_pat pat, c.val_type))
             else None),
            c ))
    in
    let ntenv_body =
      List.fold_left ~init:ntenv (List.zip_exn is_pures pats)
        ~f:(fun ntenv -> function
        | is_pure, PVar (x, _s) ->
            if is_pure then
              let data =
                EHMTT.apps (EHMTT.Nonterm (nt_of_tvar x))
                @@ List.map tl_args ~f:(fst >> EHMTT.mk_var)
              in
              Map.Poly.add_exn ntenv ~key:x ~data
            else ntenv
        (* only a variable pattern on the left of a [let]; a tuple or
           constructor pattern is not handled *)
        | _ -> failwith "[cgen_let] a let-bound pattern must be a variable")
    in
    let (tl_rules', tl_args', tl_nt'), rules, senv_aux =
      let senv_bound =
        if is_rec then
          Map.update_with senv
          @@ Map.force_merge_list
               (* assume distinct *)
               (pat_senvs
               @ List.map ~f:(Map.Poly.map ~f:cps_val_type_of)
               @@ List.filter_map ~f:Fn.id tl_pat_senvs)
        else senv
      in
      let ntenv_bound = if is_rec then ntenv_body else ntenv in
      List.fold_left
        ~init:(([], tl_args, tl_nt), [], Map.Poly.empty)
        (List.zip4_exn pats is_pures next1s cs)
        ~f:(fun
            ((tl_rules0, tl_args0, tl_nt0), rules0, senv0)
            (pat, is_pure, next, c)
          ->
          match pat with
          | PVar (x, s) ->
              if is_pure then
                let term, rules =
                  next
                    {
                      maps;
                      args = List.map ~f:fst tl_args;
                      senv = senv_bound;
                      ntenv = ntenv_bound;
                      ty = c;
                      conts_opt = None;
                    }
                in
                ( (tl_rules0, tl_args0, tl_nt0),
                  rules0
                  @ (nt_of_tvar x, (List.map ~f:fst tl_args, term))
                    :: List.map rules ~f:(fun ((nt, _sort), body) -> (nt, body)),
                  Map.force_merge senv0 @@ Map.Poly.of_alist_exn
                  @@ List.map rules ~f:fst )
              else
                let tl_nt = Ident.mk_fresh_tvar ~prefix:(Some "TL") () in
                Debug.print
                @@ lazy
                     ("generating a top level handler of "
                    ^ Ident.name_of_tvar x ^ " : " ^ Term.str_of_triple c);
                let hs, tl_hs_rules =
                  tl_handlers_of ~op_results eff_map c.op_sig
                in
                let term, rules =
                  next
                    {
                      maps;
                      args = List.map ~f:fst tl_args;
                      senv = senv_bound;
                      ntenv = ntenv_bound;
                      ty = c;
                      conts_opt =
                        Some
                          ( hs,
                            EHMTT.apps (EHMTT.Nonterm tl_nt)
                            @@ List.map tl_args0 ~f:(fst >> EHMTT.mk_var) );
                    }
                in
                let tl_nt0_sort =
                  Sort.mk_fun
                  @@ List.map tl_args0 ~f:(snd >> cps_val_type_of)
                  @ [ Datatype.mk_unit_sort () ]
                in
                ( ( tl_rules0
                    @ [ (tl_nt0, (List.map ~f:fst tl_args0, term)) ]
                    @ List.map rules ~f:(fun ((nt, _sort), body) -> (nt, body))
                    @
                    (*ToDo*)
                    List.filter tl_hs_rules
                      ~f:
                        (fst
                        >> List.mem ~equal:Ident.tvar_equal tl_hs_nts
                        >> not),
                    tl_args0 @ [ (x, s) ],
                    tl_nt ),
                  rules0,
                  Map.force_merge senv0
                    (Map.Poly.of_alist_exn
                       ((tl_nt0, tl_nt0_sort) :: List.map rules ~f:fst)) )
          (* as above: only a variable pattern on the left of a [let] *)
          | _ -> failwith "[cgen_let] a let-bound pattern must be a variable")
    in
    let senv_body =
      Map.update_with senv (*shadowing*)
      @@ Map.force_merge senv_aux @@ Map.force_merge_list
      @@
      (* assume the following are distinct *)
      (if
         (* generalizable? *)
         List.for_all is_pures ~f:Fn.id
         && List.for_all pats ~f:(Pattern.sort_of >> Sort.is_arrow)
       then List.map ~f:(Map.Poly.map ~f:(Typeinf.generalize senv))
       else Fn.id)
        (pat_senvs
        @ List.map ~f:(Map.Poly.map ~f:cps_val_type_of)
        @@ List.filter_map ~f:Fn.id tl_pat_senvs)
    in
    ((ntenv_body, tl_rules', tl_nt', tl_args'), rules, senv_body)

  let sort_of_either = function
    | First (_, _, c) -> c.Sort.val_type
    | Second (_, sort) -> sort

  let apply_cont_if_any ctx term =
    match ctx.conts_opt with
    | None -> term (*ToDo*)
    | Some (_hs, k) -> EHMTT.app k term

  (*let cgen_either maps args senv ntenv ty ctx = function
    | First (_pure, next, _) -> next maps args senv ty ctx
    | Second (x, sort) -> (
        match Map.Poly.find senv x with
        | Some _ -> apply_cont_if_any ctx (var_term ctx x)
        | None ->
            failwith
            @@ sprintf "[cgen_either] unbound variable: %s : %s\nsenv = %s"
                 (name_of_tvar x) (Term.str_of_sort sort) (*Env.str_of senv*) ""
        )*)

  let update_conts conts_opt k args =
    match conts_opt with
    | None -> failwith "continuations are not passed"
    | Some (hs, _) ->
        Some (hs, EHMTT.apps (EHMTT.Nonterm k) (List.map args ~f:EHMTT.mk_var))

  let cgen_expr eff_map _fenv0 dtenv0 senv0 (expr : expression) =
    let get_map op_sig =
      match eff_map with
      | Some eff_map -> (*ToDo*) eff_map
      | None -> (
          match op_sig with Sort.OpSig (map, _) -> map | _ -> assert false)
    in
    let get_ops = get_map >> List.map ~f:fst in
    let from_opsig hs op_sig =
      List.map (get_ops op_sig) ~f:(fun op ->
          try (op, ALMap.find_exn op hs)
          with Stdlib.Not_found ->
            Common.Refusal.refuse
              "EffCaml cannot translate operation %s because its handler is \
               not available in this translation context"
              op)
    in
    let gen_hts ?also ctx op_sig =
      List.unzip3
      @@ List.map (get_map op_sig) ~f:(fun (name, sort) ->
          let h = fresh_in ?also ctx "h" in
          ((name, EHMTT.mk_var h), h, sort))
    in
    MBcgen.fold_expr dtenv0 false senv0 expr
      ~f:
        (object
           method f_annot (attrs, next) ctx =
             ignore (attrs, next, ctx);
             failwith "[effcaml:annot] annotation not supported"

           (* a call's [[@copy lbl]] label names a refinement copy, which
              EffCaml does not make: the call is translated as unlabelled *)
           method f_copy_label (_lbl : string) next = next

           (* effect schemes of top-level bindings are RCaml's: EffCaml
              types every occurrence with the binding's stored sort *)
           method has_scheme (_ : Path.t) = false

           method f_scheme_instance (p : Path.t) =
             failwith
             @@ sprintf "[effcaml:scheme] no effect scheme for %s"
                  (Path.name p)

           method f_unif (next, sort) ctx =
             ignore (next, sort, ctx);
             failwith "[effcaml:unif] uniform distribution not supported"

           method f_var (is_handled, rec_vars) (x, sort) ctx =
             let xt = var_term ctx x in
             let sort = Term.subst_sort ctx.maps sort in
             (* *)
             let is_rec = Set.mem rec_vars x in
             Debug.print
             @@ lazy
                  (sprintf "[effcaml:var] %s : %s <: %s %s %s\n"
                     (name_of_tvar x) (Term.str_of_sort sort)
                     (Term.str_of_triple ctx.ty)
                     (if is_handled then "[handled]" else "")
                     (if is_rec then "[recursive]" else ""));
             if false then
               Debug.print
               @@ lazy
                    (sprintf "[effcaml:var:cont] %s : %s <: %s\n"
                       (Ident.name_of_tvar x)
                       (Term.str_of_cont
                          (Sort.ret_of_comp (Sort.mk_triple_from_sort sort))
                            .cont_eff)
                       (Term.str_of_cont (Sort.ret_of_comp ctx.ty).cont_eff));
             let xt, cast_rules =
               if is_handled && is_rec then
                 let cast1 = Ident.mk_fresh_tvar ~prefix:(Some "Cast1") () in
                 let cast2 = Ident.mk_fresh_tvar ~prefix:(Some "Cast2") () in
                 let cast1_sort = (*ToDo*) Sort.mk_fresh_svar () in
                 let cast2_sort = (*ToDo*) Sort.mk_fresh_svar () in
                 let cast_rules =
                   let f = Ident.Tvar "f" in
                   let x = Ident.Tvar "x" in
                   let ops = get_ops ctx.ty.op_sig in
                   let hs1 =
                     List.init (List.length ops) ~f:(fun i ->
                         Ident.Tvar ("h1_" ^ string_of_int i))
                   in
                   let k1 = Ident.Tvar "k1" in
                   let hs2 =
                     List.init (List.length ops) ~f:(fun i ->
                         Ident.Tvar ("h2_" ^ string_of_int i))
                   in
                   let k2 = Ident.Tvar "k2" in
                   [
                     ( (cast1, cast1_sort),
                       ( (f :: x :: hs1) @ (k1 :: hs2) @ [ k2 ],
                         EHMTT.apps (EHMTT.mk_var f)
                           (List.map (x :: hs2) ~f:EHMTT.mk_var
                           @ [
                               EHMTT.apps (EHMTT.Nonterm cast2)
                                 (List.map
                                    ((k1 :: hs2) @ [ k2 ])
                                    ~f:EHMTT.mk_var);
                             ]) ) );
                     ( (cast2, cast2_sort),
                       ( (k1 :: hs2) @ [ k2; x ],
                         EHMTT.apps (EHMTT.mk_var k1)
                           (List.map ~f:EHMTT.mk_var ((x :: hs2) @ [ k2 ])) ) );
                   ]
                 in
                 (EHMTT.app (EHMTT.Nonterm cast1) xt, cast_rules)
               else (xt, [])
             in
             (apply_cont_if_any ctx @@ xt, cast_rules)

           method f_const term ctx =
             let term = Term.subst_all ctx.maps term in
             (* *)
             Debug.print
             @@ lazy
                  (sprintf "[effcaml:const] %s : %s\n" (Term.str_of term)
                     (Term.str_of_triple ctx.ty));
             let term =
               try
                 EHMTT.Nonterm
                   (Ident.Tvar
                      (match
                         Ident.name_of_tvar @@ Term.tvar_of term
                       with
                      | "Stdlib.=" -> "Iff"
                      | "Stdlib.<>" -> "Xor"
                      | "Stdlib.not" -> "Not"
                      | "Stdlib.&&" | "Stdlib.&" -> "And"
                      | "Stdlib.||" | "Stdlib.or" -> "Or"
                      | _ ->
                          failwith
                            (sprintf "[cgen_expr] %s not supported"
                               (Term.str_of term))))
               with exn_ when not (Common.Timer.is_async exn_) ->
                 if T_bool.is_true term then term_tt
                 else if T_bool.is_false term then term_ff
                 else
                   failwith
                     (sprintf "[cgen_expr] %s not supported" (Term.str_of term))
             in
             (apply_cont_if_any ctx term, [])

           method f_construct dt cons_name nexts_either ctx =
             let dt = Datatype.subst ctx.maps dt in
             let nexts_either =
               List.map nexts_either ~f:(MBcgen.subst_all_either ctx.maps)
             in
             (* *)
             Debug.print
             @@ lazy
                  (sprintf "[effcaml:constructor] (%s : %s) (...) <: %s\n"
                     (Datatype.str_of dt) cons_name
                     (Term.str_of_triple ctx.ty));
             if List.is_empty nexts_either then
               let term =
                 match cons_name with
                 | "()" -> term_unit
                 | s ->
                     Common.Refusal.refuse
                       "EffCaml does not translate the value constructor %s \
                        in an expression"
                       s
               in
               (apply_cont_if_any ctx term, [])
             else failwith "a constructor with arguments is not allowed"

           method f_apply (_pure1, next1, opsig1s, opsig1, cont1s, cont1)
               next2s_either ctx =
             let opsig1s = List.map opsig1s ~f:(Term.subst_opsig ctx.maps) in
             let opsig1 = Term.subst_opsig ctx.maps opsig1 in
             let cont1s = List.map cont1s ~f:(Term.subst_cont ctx.maps) in
             let cont1 = Term.subst_cont ctx.maps cont1 in
             let next2s_either =
               List.map next2s_either ~f:(MBcgen.subst_all_either ctx.maps)
             in
             (* *)
             Debug.print
             @@ lazy
                  (sprintf "[effcaml:apply] %s\n" (Term.str_of_triple ctx.ty));
             let xs2, ts2, ruless =
               List.unzip3
               @@ List.map next2s_either ~f:(function
                 | First (pure, next, ty) ->
                     if pure then
                       let t, rs = next { ctx with ty; conts_opt = None } in
                       (None, t, rs)
                     else
                       let x = fresh_in ctx "arg" in
                       (Some ((x, ty.val_type), ty.cont_eff), EHMTT.mk_var x, [])
                 | Second (x, _sort) -> (None, var_term ctx x, []))
             in
             let term, rules =
               match ctx.conts_opt with
               | None -> failwith "continuations are not passed"
               | Some (hs, k_nt) ->
                   let ys =
                     List.filter_map ~f:(Fn.id >> Option.map ~f:fst) xs2
                   in
                   let k_nt, rules =
                     List.mapi (List.zip_exn xs2 ts2) ~f:(fun i (x, t) ->
                         ( List.nth_exn opsig1s i,
                           x,
                           Ident.mk_fresh_tvar ~prefix:(Some "Karg") (),
                           t ))
                     |> List.fold_right
                          ~init:(k_nt, List.concat ruless)
                          ~f:(fun (opsig, opt, k, t2) (k_nt, rules) ->
                            let rules_papp =
                              let k_sort =
                                let f_sort =
                                  Sort.mk_fresh_svar ()
                                  (*ToDo*)
                                in
                                Sort.mk_fun
                                @@ List.map ctx.args
                                     ~f:(Map.Poly.find_exn ctx.senv)
                                @ List.map ys ~f:snd
                                @ [ f_sort; Datatype.mk_unit_sort () ]
                              in
                              let papp = fresh_in ctx "papp" in
                              let k_args =
                                ctx.args @ List.map ~f:fst ys @ [ papp ]
                              in
                              let is_non_pure =
                                match opt with
                                | Some (_, e) -> not @@ Sort.is_pure e
                                | _ -> false
                              in
                              if true || is_non_pure then
                                let k_body =
                                  EHMTT.apps (EHMTT.app (EHMTT.mk_var papp) t2)
                                  @@ (ALMap.data @@ from_opsig hs opsig)
                                  @ [ k_nt ]
                                in
                                [ ((k, k_sort), (k_args, k_body)) ]
                              else
                                let k_id =
                                  Ident.mk_fresh_tvar ~prefix:(Some "Id") ()
                                in
                                let arg_id =
                                  Ident.mk_fresh_tvar ~prefix:(Some "x") ()
                                in
                                let sort_id = Sort.mk_fresh_svar () in
                                let k_body =
                                  EHMTT.app k_nt
                                    (EHMTT.apps (EHMTT.mk_var papp)
                                    @@ t2
                                       :: (ALMap.data @@ from_opsig hs opsig)
                                    @ [ EHMTT.Nonterm k_id (*dummy*) ])
                                in
                                [
                                  ((k, k_sort), (k_args, k_body));
                                  ( (k_id, sort_id),
                                    ([ arg_id ], EHMTT.mk_var arg_id) );
                                ]
                            in
                            let t_papp =
                              EHMTT.apps (EHMTT.Nonterm k)
                              @@ List.map ~f:EHMTT.mk_var @@ ctx.args
                              @ List.map ~f:fst ys
                            in
                            (t_papp, rules_papp @ rules))
                   in
                   let ctx1 =
                     {
                       ctx with
                       args = ctx.args @ List.map ~f:fst ys;
                       senv =
                         Map.update_with ctx.senv (Map.Poly.of_alist_exn ys);
                       ty =
                         LogicOld.Sort.mk_eff_fun ~opsig:opsig1
                           ~opsigs:(Some opsig1s) ~cont:cont1
                           ~conts:(Some cont1s)
                           (List.map next2s_either ~f:sort_of_either) (*ToDo*)
                           ctx.ty;
                       conts_opt = Some (from_opsig hs opsig1, k_nt);
                     }
                   in
                   let t1, rules1 = next1 ctx1 in
                   (t1, rules1 @ rules)
             in
             snd
             @@ List.fold_right2_exn xs2 next2s_either
                  ~init:
                    ( List.filter_map ~f:(Fn.id >> Option.map ~f:fst) xs2,
                      (term, rules) )
                  ~f:(fun x next (xs, (k_body, rules)) ->
                    match (x, next) with
                    | None, (First (true, _, _) | Second (_, _)) ->
                        (xs, (k_body, rules))
                    | Some _, First (false, next, c) ->
                        let k = Ident.mk_fresh_tvar ~prefix:(Some "Kapp") () in
                        let k_rule =
                          let k_sort =
                            Sort.mk_fun
                            @@ List.map ctx.args ~f:(Map.Poly.find_exn ctx.senv)
                            @ List.map ~f:snd xs
                            @ [ Datatype.mk_unit_sort () ]
                          in
                          let k_args = ctx.args @ List.map ~f:fst xs in
                          ((k, k_sort), (k_args, k_body))
                        in
                        let xs_ini = List.drop_last_exn xs in
                        let ctx' =
                          {
                            ctx with
                            args = ctx.args @ List.map ~f:fst xs_ini;
                            senv =
                              Map.update_with ctx.senv
                                (Map.Poly.of_alist_exn xs_ini);
                            ty = c;
                            conts_opt =
                              (* ToDo: c.op_sig and ctx.conts_opt are consistent? *)
                              update_conts ctx.conts_opt k
                                (ctx.args @ List.map ~f:fst xs_ini);
                          }
                        in
                        let term', rules' = next ctx' in
                        (xs_ini, (term', rules' @ (k_rule :: rules)))
                    | _ -> assert false)

           method f_tuple nexts_either ctx =
             let nexts_either =
               List.map nexts_either ~f:(MBcgen.subst_all_either ctx.maps)
             in
             (* *)
             Debug.print
             @@ lazy
                  (sprintf "[effcaml:tuple] (...) : %s\n"
                     (Term.str_of_triple ctx.ty));
             let xs, ts, ruless =
               List.unzip3
               @@ List.map nexts_either ~f:(function
                 | First (pure, next, ty) ->
                     if pure then
                       let t, rs = next { ctx with ty; conts_opt = None } in
                       (None, t, rs)
                     else
                       let x = fresh_in ctx "elem" in
                       (Some (x, ty.Sort.val_type), EHMTT.mk_var x, [])
                 | Second (x, _sort) -> (None, var_term ctx x, []))
             in
             snd
             @@ List.fold_right2_exn xs nexts_either
                  ~init:
                    ( List.filter_map ~f:Fn.id xs,
                      (apply_cont_if_any ctx @@ mk_tuple ts, List.concat ruless)
                    )
                  ~f:(fun x next (xs, (k_body, rules)) ->
                    match (x, next) with
                    | None, (First (true, _, _) | Second (_, _)) ->
                        (xs, (k_body, rules))
                    | Some _, First (false, next, c) ->
                        let k = Ident.mk_fresh_tvar ~prefix:(Some "Ktup") () in
                        let k_rule =
                          let k_sort =
                            Sort.mk_fun
                            @@ List.map ctx.args ~f:(Map.Poly.find_exn ctx.senv)
                            @ List.map ~f:snd xs
                            @ [ Datatype.mk_unit_sort () ]
                          in
                          let k_args = ctx.args @ List.map ~f:fst xs in
                          ((k, k_sort), (k_args, k_body))
                        in
                        let xs_ini = List.drop_last_exn xs in
                        let ctx' =
                          {
                            ctx with
                            args = ctx.args @ List.map ~f:fst xs_ini;
                            senv =
                              Map.update_with ctx.senv
                              @@ Map.Poly.of_alist_exn xs_ini;
                            ty = c;
                            conts_opt =
                              (* ToDo: c.op_sig and ctx.conts_opt are consistent? *)
                              update_conts ctx.conts_opt k
                              @@ ctx.args @ List.map ~f:fst xs_ini;
                          }
                        in
                        let term', rules' = next ctx' in
                        (xs_ini, (term', rules' @ (k_rule :: rules)))
                    | _ -> assert false)

           method f_function pats _t_annot_rty_opt (nexts, conts) ctx =
             let pats = List.map pats ~f:(Pattern.subst_sort ctx.maps) in
             let conts = List.map conts ~f:(Term.subst_cont ctx.maps) in
             (* *)
             Debug.print
             @@ lazy
                  (sprintf "[effcaml:function] %s\n"
                  @@ Term.str_of_triple ctx.ty);
             match ctx.ty.val_type with
             | Sort.SArrow (t, c) -> (
                 match (pats, nexts, conts) with
                 | [ pat ], [ next ], [ cont ] ->
                     let x =
                       match pat with
                       | PAny _ -> fresh_in ctx "any"
                       | PVar (x, _sort) -> replace_any_tvar x
                       | PCons (_, "()", []) -> fresh_in ctx "unit"
                       | _ ->
                           failwith
                             (sprintf "[cgen_expr] %s not supported"
                                (Pattern.str_of pat))
                     in
                     let hts, hs, hsorts = gen_hts ~also:[ x ] ctx c.op_sig in
                     let ini_ans_type, fin_ans_type =
                       match cont with
                       | Sort.Eff (c1, c2) -> (c1, c2)
                       | _ ->
                           (* the rejection is written and switched off: a
                              continuation whose sort is not [Sort.Eff] is
                              *guessed* below instead of refused, so an input
                              outside what this frontend supports yields a
                              constraint system rather than an error *)
                           if false then failwith "not supported"
                           else
                             (*ToDo*)
                             let s =
                               Sort.mk_triple_from_sort (Sort.mk_fresh_svar ())
                             in
                             (s, s)
                     in
                     let k = fresh_in ~also:[ x ] ctx "k" in
                     let ksort = Sort.SArrow (c.val_type, ini_ans_type) in
                     let ctx_body =
                       {
                         ctx with
                         args = ctx.args @ (x :: hs) @ [ k ];
                         senv =
                           Map.update_with ctx.senv @@ Map.Poly.of_alist_exn
                           @@ ((x, t) :: List.zip_exn hs hsorts)
                           @ [ (k, ksort) ];
                         ty = { c with cont_eff = cont (*ToDo: c.cont_eff*) };
                         conts_opt = Some (hts, EHMTT.mk_var k);
                       }
                     in
                     let body, rules = next ctx_body in
                     let sort =
                       Sort.mk_eff_fun
                         (List.map ctx.args ~f:(fun x ->
                              match Map.Poly.find ctx.senv x with
                              | Some r -> r
                              | None ->
                                  failwith (Ident.name_of_tvar x ^ " not found"))
                         @ [ t ] @ hsorts @ [ ksort ])
                         fin_ans_type
                     in
                     let nt = Ident.mk_fresh_tvar ~prefix:(Some "Lam") () in
                     ( apply_cont_if_any ctx
                       @@ EHMTT.apps (EHMTT.Nonterm nt)
                       @@ List.map ctx.args ~f:EHMTT.mk_var,
                       ( (nt, (*ToDo*) sort.val_type),
                         (ctx.args @ (x :: hs) @ [ k ], body) )
                       :: rules )
                 | _ -> failwith "pattern matching not supported")
             | _ -> failwith "f_function"

           method f_ite (next1, cont1) (next2, cont2) next3_opt ctx =
             let cont1 = Term.subst_cont ctx.maps cont1 in
             let cont2 = Term.subst_cont ctx.maps cont2 in
             let next3_opt = MBcgen.subst_all_opt ctx.maps next3_opt in
             (* *)
             let num_conts =
               match ctx.ty.op_sig with
               | Sort.OpSig (map, _) -> if List.is_empty map then 0 else 1
               | _ -> 0 (* ToDo *)
             in
             Debug.print
             @@ lazy
                  (sprintf "[effcaml:ite] %s [%d]\n"
                     (Term.str_of_triple ctx.ty)
                     num_conts);
             let k = Ident.mk_fresh_tvar ~prefix:(Some "Kite") () in
             let x = fresh_in ctx "cond" in
             let ctx1 =
               {
                 ctx with
                 ty =
                   Sort.
                     {
                       op_sig = ctx.ty.op_sig;
                       val_type = T_bool.SBool;
                       cont_eff = cont1;
                     };
                 conts_opt = update_conts ctx.conts_opt k ctx.args;
               }
             in
             let term, rules1 = next1 ctx1 in
             let args_eta_exp =
               let map =
                 List.map (get_map ctx.ty.op_sig) ~f:(fun (_, s) ->
                     (fresh_in ctx "h", s))
               in
               List.concat
               @@ List.init num_conts ~f:(fun _ ->
                   map @ [ (fresh_in ctx "k", Sort.mk_fresh_svar ()) ])
             in
             let then_t, rules2 =
               let ctx2 =
                 { ctx with ty = Sort.{ ctx.ty with cont_eff = cont2 } }
               in
               let t, rules = next2 ctx2 in
               (*let t = apply_cont_if_any ctx2 t in*)
               ( EHMTT.apps t @@ List.map args_eta_exp ~f:(fst >> EHMTT.mk_var),
                 rules )
             in
             let else_t, rules3 =
               match next3_opt with
               | None -> (term_unit, [])
               | Some (next3, cont3) ->
                   let ctx3 =
                     { ctx with ty = Sort.{ ctx.ty with cont_eff = cont3 } }
                   in
                   let t, rules = next3 ctx3 in
                   (*let t = apply_cont_if_any ctx3 t in*)
                   ( EHMTT.apps t
                     @@ List.map args_eta_exp ~f:(fst >> EHMTT.mk_var),
                     rules )
             in
             let k_rule =
               let k_sort =
                 Sort.mk_fun
                 @@ List.map ctx.args ~f:(Map.Poly.find_exn ctx.senv)
                 @ (T_bool.SBool :: List.map ~f:snd args_eta_exp)
                 @ [ Datatype.mk_unit_sort () ]
               in
               let k_args = ctx.args @ (x :: List.map ~f:fst args_eta_exp) in
               let k_body =
                 EHMTT.apps term_if [ EHMTT.mk_var x; then_t; else_t ]
               in
               ((k, k_sort), (k_args, k_body))
             in
             (term, rules1 @ (k_rule :: rules2) @ rules3)

           method f_match next1_either pats (nexts, effs) ctx =
             let pats = List.map pats ~f:(Pattern.subst_sort ctx.maps) in
             let effs = List.map effs ~f:(Term.subst_cont ctx.maps) in
             let next1_either = MBcgen.subst_all_either ctx.maps next1_either in
             (* *)
             ignore (next1_either, pats, nexts, effs, ctx);
             failwith "[effcaml:match] match expressions not supported"

           method f_assert (next_opt, cont) ctx =
             let cont = Term.subst_cont ctx.maps cont in
             (* *)
             let num_conts =
               match ctx.ty.op_sig with
               | Sort.OpSig (map, _) -> if List.is_empty map then 0 else 1
               | _ -> 0 (* ToDo *)
             in
             let args_eta_exp =
               let map =
                 List.map (get_map ctx.ty.op_sig) ~f:(fun (_, s) ->
                     (fresh_in ctx "h", s))
               in
               List.concat
               @@ List.init num_conts ~f:(fun _ ->
                   map @ [ (fresh_in ctx "k", Sort.mk_fresh_svar ()) ])
             in
             match (next_opt, args_eta_exp) with
             | None, [] ->
                 Debug.print
                 @@ lazy
                      (sprintf "[effcaml:assert] assert false [%d] : %s\n"
                         num_conts
                         (Term.str_of_triple ctx.ty));
                 (term_fail, [])
             | None, _ ->
                 Debug.print
                 @@ lazy
                      (sprintf "[effcaml:assert] assert false [%d] : %s\n"
                         num_conts
                         (Term.str_of_triple ctx.ty));
                 let k = Ident.mk_fresh_tvar ~prefix:(Some "Kasr") () in
                 ( EHMTT.Nonterm k,
                   [
                     ( ( k,
                         Sort.mk_fun
                         @@ List.map ~f:snd args_eta_exp
                         @ [ Datatype.mk_unit_sort () ] ),
                       (List.map ~f:fst args_eta_exp, term_fail) );
                   ] )
             | Some next, _ ->
                 Debug.print
                 @@ lazy
                      (sprintf "[effcaml:assert] assert ... [%d] : %s\n"
                         num_conts
                         (Term.str_of_triple ctx.ty));
                 let k = Ident.mk_fresh_tvar ~prefix:(Some "Kasr") () in
                 let x = fresh_in ctx "cond" in
                 let ctx' =
                   {
                     ctx with
                     ty =
                       Sort.
                         {
                           op_sig = ctx.ty.op_sig;
                           val_type = T_bool.SBool;
                           cont_eff = cont;
                         };
                     conts_opt = update_conts ctx.conts_opt k ctx.args;
                   }
                 in
                 let term, rules = next ctx' in
                 ( term,
                   rules
                   @ [
                       ( ( k,
                           Sort.mk_fun
                           @@ List.map ctx.args ~f:(Map.Poly.find_exn ctx.senv)
                           @ (T_bool.SBool :: List.map ~f:snd args_eta_exp)
                           @ [ Datatype.mk_unit_sort () ] ),
                         ( ctx.args @ (x :: List.map ~f:fst args_eta_exp),
                           EHMTT.apps term_if
                             [
                               EHMTT.mk_var x;
                               EHMTT.apps (apply_cont_if_any ctx term_unit)
                               @@ List.map args_eta_exp ~f:(fst >> EHMTT.mk_var);
                               term_fail;
                             ] ) );
                     ] )

           method f_let_and is_rec pats defs (next2, cont2) ctx =
             let pats = List.map pats ~f:(Pattern.subst_sort ctx.maps) in
             let defs =
               let is_pure1s, is_fun1s, next1s, sort1s, cont1s = defs in
               ( is_pure1s,
                 is_fun1s,
                 next1s,
                 List.map2_exn sort1s cont1s ~f:(fun sort1 cont1 ->
                     Sort.
                       {
                         op_sig = ctx.ty.op_sig;
                         val_type = Term.subst_sort ctx.maps sort1;
                         cont_eff = Term.subst_cont ctx.maps cont1;
                       }) )
             in
             let cont2 = Term.subst_cont ctx.maps cont2 in
             (* *)
             match (is_rec, pats, defs) with
             | true, _, _ -> failwith "recursive inner functions not supported"
             | false, [ pat ], ([ _is_pure1 ], [ _is_fun1 ], [ next1 ], [ c1 ])
               ->
                 Debug.print
                 @@ lazy
                      (sprintf "[effcaml:let_and] %s\n"
                      @@ Term.str_of_triple ctx.ty);
                 let k = Ident.mk_fresh_tvar ~prefix:(Some "Klet") () in
                 let ctx1 =
                   {
                     ctx with
                     ty = c1;
                     conts_opt = update_conts ctx.conts_opt k ctx.args;
                   }
                 in
                 let term1, rules1 = next1 ctx1 in
                 let c2 = Sort.{ ctx.ty with cont_eff = cont2 } in
                 let (term2, rules2), x =
                   match pat with
                   | Pattern.PAny _ | Pattern.PCons (_, "()" (*ToDo*), []) ->
                       let ctx2 = { ctx with ty = c2 } in
                       (next2 ctx2, fresh_in ctx "any")
                   | Pattern.PVar (x, s) ->
                       let args, senv =
                         let name = Ident.name_of_tvar x in
                         if String.is_prefix name ~prefix:"_" then
                           (ctx.args, ctx.senv)
                         else
                           ( ctx.args @ [ x ],
                             Map.update_with ctx.senv (Map.Poly.singleton x s)
                           )
                       in
                       let ctx2 = { ctx with args; senv; ty = c2 } in
                       (next2 ctx2, replace_any_tvar x)
                   | _ ->
                       failwith
                         (sprintf "[cgen_expr] %s not supported"
                            (Pattern.str_of pat))
                 in
                 ( term1,
                   rules1 @ rules2
                   @ [
                       ( ( k,
                           Sort.mk_fun
                           @@ List.map ctx.args ~f:(Map.Poly.find_exn ctx.senv)
                           @ [ c1.val_type; Datatype.mk_unit_sort () ] ),
                         (ctx.args @ [ x ], term2) );
                     ] )
             | _, _, _ -> failwith "simultaneous definition not supported"

           method f_sequence (next1, sort1, cont1) (next2, cont2) ctx =
             let sort1 = Term.subst_sort ctx.maps sort1 in
             let cont1 = Term.subst_cont ctx.maps cont1 in
             let cont2 = Term.subst_cont ctx.maps cont2 in
             (* *)
             Debug.print
             @@ lazy
                  (sprintf "[effcaml:sequence] %s\n"
                  @@ Term.str_of_triple ctx.ty);
             let k = Ident.mk_fresh_tvar ~prefix:(Some "Kseq") () in
             let ctx1 =
               {
                 ctx with
                 ty =
                   Sort.
                     {
                       op_sig = ctx.ty.op_sig;
                       val_type = sort1;
                       cont_eff = cont1;
                     };
                 conts_opt = update_conts ctx.conts_opt k ctx.args;
               }
             in
             let term1, rules1 = next1 ctx1 in
             let ctx2 = { ctx with ty = { ctx.ty with cont_eff = cont2 } } in
             let term2, rules2 = next2 ctx2 in
             ( term1,
               rules1
               @ ( ( k,
                     Sort.mk_fun
                     @@ List.map ctx.args ~f:(Map.Poly.find_exn ctx.senv)
                     @ [ Datatype.mk_unit_sort (); Datatype.mk_unit_sort () ] ),
                   ( ctx.args @ [ fresh_in ctx "seq" ],
                     term2 ) )
                 :: rules2 )

           method f_shift0 (x_opt, sort) (next2, c2) ctx =
             let sort = Term.subst_sort ctx.maps sort in
             let c2 = Term.subst_triple ctx.maps c2 in
             (* *)
             ignore (x_opt, sort, next2, c2, ctx);
             failwith "[effcaml:shift0] shift0 not supported"

           method f_reset (next1, sort1) ctx =
             let sort1 = Term.subst_sort ctx.maps sort1 in
             (* *)
             ignore (sort1, next1, ctx);
             failwith "[effcaml:reset] reset not supported"

           method f_perform is_atp _attrs (op_name, op_sort, op_cont)
               nexts_either ctx =
             let op_sort = Term.subst_sort ctx.maps op_sort in
             let op_cont = Term.subst_cont ctx.maps op_cont in
             let nexts_either =
               List.map nexts_either ~f:(MBcgen.subst_all_either ctx.maps)
             in
             (* *)
             Debug.print
             @@ lazy
                  (sprintf "[effcaml:peform] (%s : %s / %s)(...) : %s\n" op_name
                     (Term.str_of_sort op_sort) (Term.str_of_cont op_cont)
                     (Term.str_of_triple ctx.ty));
             let xs, ts, ruless =
               List.unzip3
               @@ List.map nexts_either ~f:(function
                 | First (pure, next, ty) ->
                     if pure then
                       let ctx = { ctx with ty; conts_opt = None } in
                       let t, rs = next ctx in
                       (None, t, rs)
                     else
                       let x = fresh_in ctx "elem" in
                       (Some (x, ty.val_type), EHMTT.mk_var x, [])
                 | Second (x, _sort) -> (None, var_term ctx x, []))
             in
             let rules = List.concat ruless in
             let term, rules =
               match ctx.conts_opt with
               | None -> failwith "continuations are not passed"
               | Some (hs, k) -> (
                   try
                     if is_atp && false then
                       let k = Ident.mk_fresh_tvar ~prefix:(Some "Kpfm") () in
                       let k_rule =
                         let k_sort =
                           Sort.mk_fun
                           @@ List.init
                                (1 + List.length (*ToDo*) hs)
                                ~f:(fun _ -> Sort.mk_fresh_svar ())
                           @ [ Datatype.mk_unit_sort () ]
                         in
                         let k_arg =
                           Ident.mk_fresh_tvar ~prefix:(Some "arg") ()
                         in
                         let k_body =
                           EHMTT.app (EHMTT.Nonterm k) (EHMTT.mk_var k_arg)
                         in
                         ( (k, k_sort),
                           ( k_arg
                             :: List.map (*ToDo*) hs ~f:(fun _ ->
                                 Ident.mk_fresh_tvar ~prefix:(Some "h") ()),
                             k_body ) )
                       in
                       ( EHMTT.apps
                           (ALMap.find_exn op_name hs)
                           (ts @ [ EHMTT.Nonterm k ]),
                         k_rule :: rules )
                     else
                       ( EHMTT.apps (ALMap.find_exn op_name hs) (ts @ [ k ]),
                         rules )
                   with Stdlib.Not_found ->
                     Common.Refusal.refuse
                       "EffCaml cannot translate operation %s because its \
                        handler is not available in this translation context"
                       op_name)
             in
             snd
             @@ List.fold_right2_exn xs nexts_either
                  ~init:(List.filter_map ~f:Fn.id xs, (term, rules))
                  ~f:(fun x next (xs, (k_body, rules)) ->
                    match (x, next) with
                    | None, (First (true, _, _) | Second (_, _)) ->
                        (xs, (term, rules))
                    | Some _, First (false, next, c) ->
                        let k = Ident.mk_fresh_tvar ~prefix:(Some "Kpfm") () in
                        let k_rule =
                          let k_sort =
                            Sort.mk_fun
                            @@ List.map ctx.args ~f:(Map.Poly.find_exn ctx.senv)
                            @ List.map ~f:snd xs
                            @ [ Datatype.mk_unit_sort () ]
                          in
                          let k_args = ctx.args @ List.map ~f:fst xs in
                          ((k, k_sort), (k_args, k_body))
                        in
                        let xs_ini = List.drop_last_exn xs in
                        let ctx' =
                          {
                            ctx with
                            args = ctx.args @ List.map ~f:fst xs_ini;
                            senv =
                              Map.update_with ctx.senv
                              @@ Map.Poly.of_alist_exn xs_ini;
                            ty = c;
                            conts_opt =
                              (* ToDo: c.op_sig and ctx.conts_opt are consistent? *)
                              update_conts ctx.conts_opt k
                              @@ ctx.args @ List.map ~f:fst xs_ini;
                          }
                        in
                        let term', rules' = next ctx' in
                        (xs_ini, (term', rules' @ (k_rule :: rules)))
                    | _ -> assert false)

           method f_handling (next_b, c_b) (next_r, x_r, c_r) op_handlers ctx =
             let c_b = Term.subst_triple ctx.maps c_b in
             let c_r = Term.subst_triple ctx.maps c_r in
             let names, _kinds, nexts, clauses = List.unzip4 op_handlers in
             let clauses =
               List.map clauses ~f:(fun (x_args, sort_args, k_opt, sort_k, c) ->
                   ( x_args,
                     List.map ~f:(Term.subst_sort ctx.maps) sort_args,
                     k_opt,
                     Term.subst_sort ctx.maps sort_k,
                     Term.subst_triple ctx.maps c ))
             in
             (* *)
             let x_r = replace_any_tvar x_r in
             let clauses =
               List.map clauses ~f:(fun (x_args, sort_args, k_opt, sort_k, c) ->
                   ( List.map ~f:replace_any_tvar x_args,
                     sort_args,
                     Option.map ~f:replace_any_tvar k_opt,
                     sort_k,
                     c ))
             in
             (* *)
             Debug.print
             @@ lazy
                  (sprintf
                     "[effcaml:handling] handle %s with { ret : %s; ... } : %s\n"
                     (Term.str_of_triple c_b) (Term.str_of_triple c_r)
                     (Term.str_of_triple ctx.ty));
             let term_r, rules_r =
               let ksort =
                 Sort.mk_fresh_svar ()
                 (*ToDo*)
               in
               let k = fresh_in ~also:[ x_r ] ctx "k" in
               let hts, hs, hsorts = gen_hts ~also:[ x_r ] ctx c_r.op_sig in
               let ctx_r =
                 {
                   ctx with
                   args = ctx.args @ (x_r :: hs) @ [ k ];
                   senv =
                     Map.update_with ctx.senv @@ Map.Poly.of_alist_exn
                     @@ (x_r, c_b.val_type) :: (k, ksort)
                        :: List.zip_exn hs hsorts;
                   ty = c_r;
                   conts_opt = Some (hts, EHMTT.mk_var k);
                 }
               in
               let term_r, rules_r = next_r ctx_r in
               let kret = Ident.mk_fresh_tvar ~prefix:(Some "Kret") () in
               let kret_rule =
                 let phs =
                   if true then []
                   else
                     List.map (*ToDo*) hs ~f:(fun _ ->
                         Ident.mk_fresh_tvar ~prefix:(Some "h") ())
                 in
                 let kret_sort =
                   Sort.mk_fun
                   @@ List.map ctx.args ~f:(Map.Poly.find_exn ctx.senv)
                   @ (c_b.val_type
                      :: List.map phs ~f:(fun _ -> Sort.mk_fresh_svar ())
                     @ hsorts)
                   @ [ ksort; Datatype.mk_unit_sort () ]
                 in
                 let kret_args = ctx.args @ ((x_r :: phs) @ hs) @ [ k ] in
                 ((kret, kret_sort), (kret_args, term_r))
               in
               ( EHMTT.apps (EHMTT.Nonterm kret)
                 @@ List.map ctx.args ~f:EHMTT.mk_var,
                 kret_rule :: rules_r )
             in
             let terms_h, ruless_h =
               List.unzip
               @@ List.map (get_ops c_b.op_sig) ~f:(fun op ->
                   let i, _ =
                     try List.findi_exn names ~f:(fun _ -> String.( = ) op)
                     with exn_ when not (Common.Timer.is_async exn_) ->
                       Common.Refusal.refuse
                         "EffCaml cannot translate operation %s because the \
                          current handler has no clause for it"
                         op
                   in
                   let next = List.nth_exn nexts i in
                   let x_args, sort_args, k_opt, sort_k, c_h =
                     List.nth_exn clauses i
                   in
                   let senv'', k_arg =
                     let senv' =
                       List.fold2_exn x_args sort_args ~init:ctx.senv
                         ~f:(fun senv x s ->
                           try Map.Poly.add_exn senv ~key:x ~data:s
                           with exn_ when not (Common.Timer.is_async exn_) ->
                             failwith @@ Ident.name_of_tvar x
                             ^ " already defined")
                     in
                     match k_opt with
                     | Some k -> (Map.Poly.add_exn senv' ~key:k ~data:sort_k, k)
                     | None ->
                         (* a placeholder continuation parameter, beside the
                            clause's own arguments *)
                         ( senv',
                           Ident.mk_fresh_tvar_avoiding ~prefix:"k"
                             ~taken:(fun v ->
                               Map.Poly.mem senv' v
                               || List.mem ~equal:Ident.tvar_equal ctx.args v)
                             () (*dummy*) )
                   in
                   let ksort =
                     Sort.mk_fresh_svar ()
                     (*ToDo*)
                   in
                   let also = x_args @ [ k_arg ] in
                   let k = fresh_in ~also ctx "k" in
                   let hts, hs, hsorts = gen_hts ~also ctx c_h.op_sig in
                   let ctx_h =
                     {
                       ctx with
                       args = ctx.args @ x_args @ (k_arg :: hs) @ [ k ];
                       senv =
                         Map.update_with senv'' @@ Map.Poly.of_alist_exn
                         @@ ((k, ksort) :: List.zip_exn hs hsorts);
                       ty = c_h;
                       conts_opt = Some (hts, EHMTT.mk_var k);
                     }
                   in
                   let term_h, rules_h = next ctx_h in
                   let khnd = Ident.mk_fresh_tvar ~prefix:(Some "Khnd") () in
                   let khnd_rule =
                     let khnd_sort =
                       Sort.mk_fun
                       @@ List.map ctx.args ~f:(Map.Poly.find_exn ctx.senv)
                       @ sort_args @ (sort_k :: hsorts)
                       @ [ ksort; Datatype.mk_unit_sort () ]
                     in
                     let khnd_args =
                       ctx.args @ x_args @ (k_arg :: hs) @ [ k ]
                     in
                     ((khnd, khnd_sort), (khnd_args, term_h))
                   in
                   ( ( op,
                       EHMTT.apps (EHMTT.Nonterm khnd)
                       @@ List.map ctx.args ~f:EHMTT.mk_var ),
                     khnd_rule :: rules_h ))
             in
             let ctx_b =
               { ctx with ty = c_b; conts_opt = Some (terms_h, term_r) }
             in
             let term_b, rules_b = next_b ctx_b in
             match ctx.conts_opt with
             | None -> failwith "continuations are not passed"
             | Some (hs, k_nt) ->
                 ( EHMTT.apps term_b
                   @@ ALMap.data hs (*ToDo: consistent with type eff?*)
                   @ [ k_nt ],
                   rules_b @ rules_r @ List.concat ruless_h )
        end)

  (** EHMTT Generation *)

  let _ = Compmisc.init_path ()

  let print_load_info str =
    Debug.print
    @@ lazy
         (sprintf "==================== processing %s ====================" str)

  type envs = {
    tl_rules : EHMTT.rule list;
    tl_nt : Ident.tvar;
    tl_args : sort_env_list;
    rules : EHMTT.rule list;
    trs : TTA.pre_trs;
    fenv : FunEnv.t;
    dtenv : DTEnv.t;
    ntenv : (Ident.tvar, EHMTT.term) Map.Poly.t;
    senv : sort_env_map;
    op_results : (string * Sort.t) list;
        (** each operation of the [eff] declaration with the result type its
            GADT index declares ([Get : bool eff] gives [bool], [Raise : 'a
            eff] a sort variable) *)
  }

  let of_struct_item (envs : envs) item =
    match item.str_desc with
    | Tstr_eval (_expr, _) -> failwith "expression not supported"
    | Tstr_value (is_rec, vbs) ->
        let is_rec =
          let defs =
            String.concat_map_list ~sep:" and " vbs ~f:(fun vb ->
                Pattern.str_of @@ MBcgen.pattern_of envs.dtenv vb.vb_pat)
          in
          match is_rec with
          | Recursive ->
              print_load_info @@ "let rec " ^ defs;
              true
          | Nonrecursive ->
              print_load_info @@ "let " ^ defs;
              false
        in
        (* A reference to a function of this [let rec] inside a handled body
           is translated by a coercion that runs the callee with the handlers
           outside the enclosing handler ([f_var]); it is exact only when that
           handler forwards unchanged every operation the callee can let
           escape.  Otherwise the translation would check a different program
           (one that skips a clause), which can answer [sat] for a program
           violating its property, so the program is refused instead. *)
        (if is_rec then
           match RCaml.HandledRecGuard.check vbs with
           | Ok () -> ()
           | Error reason ->
               Common.Refusal.refuse
                 "EffCaml does not translate this recursive definition \
                  soundly: %s"
                 reason);
        let is_pures, pats, defs =
          List.unzip3
          @@ List.map vbs ~f:(fun vb ->
              let pat = MBcgen.pattern_of envs.dtenv vb.vb_pat in
              (*ToDo*)
              let sort =
                match
                  ( MBcgen.find_val_attrs ~dtenv:envs.dtenv
                      ~attr_name:"annot_MB" vb.vb_attributes,
                    MBcgen.find_val_attrs ~dtenv:envs.dtenv ~attr_name:"annot"
                      vb.vb_attributes )
                with
                | Some t, _ | None, Some t -> Rtype.sort_of_val t
                | None, None ->
                    MBcgen.sort_of_expr ~lift:true envs.dtenv vb.vb_expr
              in
              ( MBcgen.is_pure vb.vb_expr.exp_desc,
                pat,
                ( Pattern.senv_of pat sort,
                  vb.vb_expr,
                  Sort.
                    {
                      op_sig = Sort.mk_fresh_empty_open_opsig ();
                      val_type = sort;
                      cont_eff = Sort.mk_fresh_evar ();
                    } ) ))
        in
        let eff_map =
          match DTEnv.look_up_dt envs.dtenv "eff" with
          | None -> None
          | Some dt ->
              Option.some
              @@ List.map (Datatype.conses_of dt) ~f:(fun cons ->
                  match Datatype.params_of dt with
                  | [ ret ] ->
                      ( Datatype.name_of_cons cons,
                        Sort.mk_fun
                        @@ Datatype.sorts_of_cons dt cons
                        @
                        let ans = Sort.mk_fresh_svar () in
                        [ Sort.mk_arrow ret ans; ans ] )
                  | _ -> assert false)
        in
        let maps, next1s =
          let group_rec_vars =
            MBcgen.recursive_group_vars
              (if is_rec then Recursive else Nonrecursive)
              (List.map defs ~f:(fun (senv, _, _) -> Map.key_set senv))
          in
          let senv_bounds =
            if is_rec then
              let pat_senvs = List.map defs (* assume distinct *) ~f:fst3 in
              Map.update_with_list (*shadowing*) (envs.senv :: pat_senvs)
            else envs.senv
          in
          let eff_constrss, opsig_constrss, next1s =
            List.unzip3
            @@ List.map defs ~f:(fun (_senv, expr, c) ->
                MBcgen.with_rec_vars group_rec_vars
                  (fun () ->
                    cgen_expr eff_map envs.fenv envs.dtenv senv_bounds expr c))
          in
          let omap, smap, emap =
            let eff_constrs = Set.Poly.union_list eff_constrss in
            let opsig_constrs = Set.Poly.union_list opsig_constrss in
            Debug.print (lazy "==== MB comp type template:");
            List.iter2_exn pats defs ~f:(fun pat (_, _, c) ->
                Debug.print
                @@ lazy (Pattern.str_of pat ^ ": " ^ Term.str_of_triple c));
            Debug.print (lazy "==== MB value type template:");
            Map.Poly.iteri senv_bounds ~f:(fun ~key ~data ->
                Debug.print
                @@ lazy (Ident.name_of_tvar key ^ ": " ^ Term.str_of_sort data));
            Debug.print (lazy "==== constraints on control effects:");
            let eff_constrs =
              Set.Poly.map eff_constrs ~f:(fun (effs, eff) ->
                  ( List.map effs ~f:(Term.subst_sorts_cont !MBcgen.ref_id),
                    Term.subst_sorts_cont !MBcgen.ref_id eff ))
            in
            Set.iter eff_constrs ~f:(fun (effs, eff) ->
                Debug.print
                @@ lazy
                     (sprintf "%s <: %s"
                        (String.concat_map_list ~sep:" " effs
                           ~f:Term.str_of_cont)
                        (Term.str_of_cont eff)));
            Debug.print (lazy "==== constraints on operation signatures:");
            let opsig_constrs =
              Set.Poly.map opsig_constrs ~f:(fun (o1, o2) ->
                  ( Term.subst_sorts_opsig !MBcgen.ref_id o1,
                    Term.subst_sorts_opsig !MBcgen.ref_id o2 ))
            in
            Set.iter opsig_constrs ~f:(fun (o1, o2) ->
                Debug.print
                @@ lazy (Term.str_of_opsig o1 ^ " <: " ^ Term.str_of_opsig o2));
            (* [MBcsol.solve] either returns a substitution under which every
               effect and operation-signature constraint holds or raises
               [Solve_failure]; its search is heuristic, so a failure says
               that it found no typing, not that none exists.  No CPS
               translation and so no verdict follows for this binding, and
               the input is refused in words rather than crashing. *)
            let sol =
              try MBcsol.solve eff_constrs opsig_constrs
              with MBcsol.Solve_failure reason ->
                Common.Refusal.refuse
                  "the effects of %s are not supported: EffCaml's effect \
                   type inference found no typing (%s); it is incomplete, so \
                   this is not a proof that the program is ill-typed"
                  (String.concat_map_list ~sep:", " pats ~f:Pattern.str_of)
                  reason
            in
            let stheta =
              let stheta =
                Map.Poly.map sol.stheta
                  ~f:(Term.subst_sorts_sort !MBcgen.ref_id)
              in
              let ref_id =
                Map.Poly.map !MBcgen.ref_id ~f:(Term.subst_sorts_sort stheta)
              in
              try MBcsol.merge_sort_substs ref_id stheta
              with exn_ when not (Common.Timer.is_async exn_) ->
                failwith
                @@ sprintf "fail to force merge:\nref_id: %s\nstheta: %s"
                     (str_of_sort_subst Term.str_of_sort ref_id)
                     (str_of_sort_subst Term.str_of_sort stheta)
            in
            let maps = (sol.otheta, stheta, sol.etheta) in
            Debug.print (lazy "==== MB type inferred:");
            List.iter2_exn pats defs ~f:(fun pat (_, _, c) ->
                Debug.print
                @@ lazy
                     (Pattern.str_of pat ^ ": " ^ Term.str_of_triple
                    @@ Term.subst_triple maps c));
            maps
          in
          let emap' =
            Map.Poly.map ~f:(Term.subst_conts_cont emap)
            @@ Map.Poly.map ~f:(Term.subst_sorts_cont smap)
            @@ Map.Poly.map ~f:(Term.subst_opsigs_cont omap) emap
          in
          let omap' =
            Map.Poly.map ~f:(Term.subst_conts_opsig emap')
            @@ Map.Poly.map ~f:(Term.subst_sorts_opsig smap)
            @@ Map.Poly.map ~f:(Term.subst_opsigs_opsig omap) omap
          in
          let smap' =
            Map.Poly.map ~f:(Term.subst_conts_sort emap')
            @@ Map.Poly.map ~f:(Term.subst_sorts_sort smap)
            @@ Map.Poly.map ~f:(Term.subst_opsigs_sort omap') smap
          in
          ((omap', smap', emap'), next1s)
        in
        (* *)
        Debug.print @@ lazy "";
        let (ntenv, tl_rules, tl_nt, tl_args), rules, senv_body =
          cgen_let ~op_results:envs.op_results eff_map
            (List.map envs.tl_rules ~f:fst)
            (envs.tl_nt, envs.tl_args) envs.fenv envs.dtenv envs.ntenv is_rec
            pats
            (is_pures, next1s, List.map defs ~f:(trd3 >> Term.subst_triple maps))
            maps envs.senv
        in
        Debug.print
        @@ lazy
             (sprintf "updated senv:\n%s"
                (str_of_sort_env_map Term.str_of_sort senv_body));
        ( {
            envs with
            tl_rules = envs.tl_rules @ tl_rules;
            tl_nt;
            tl_args;
            rules =
              envs.rules
              @
              (*EHMTT.eta_expand senv_body*)
              rules;
            ntenv;
            senv = senv_body;
          },
          Skip )
    | Tstr_primitive vd ->
        print_load_info "external";
        let senv' =
          Map.update_with envs.senv
          @@ Map.Poly.singleton (Tvar vd.val_name.txt)
          @@
          let sort =
            MBcgen.sort_of_type_expr envs.dtenv vd.val_desc.ctyp_type
          in
          Sort.mk_poly (Term.svs_of_sort sort) sort
        in
        Debug.print
        @@ lazy
             (sprintf "updated senv:\n%s"
                (str_of_sort_env_map Term.str_of_sort senv'));
        ({ envs with senv = senv' }, Skip)
    | Tstr_type (_rec_flag (*ToDo*), types) ->
        print_load_info "type";
        let dttypes, ustypes =
          List.partition_tf types ~f:(fun ty ->
              Debug.print
              @@ lazy
                   (sprintf "[of_struct_item] processing a type declaration: %s"
                      ty.typ_name.txt);
              match ty.typ_kind with
              | Ttype_variant _ ->
                  Debug.print @@ lazy "\t is a variant type";
                  true
              | Ttype_abstract ->
                  Debug.print @@ lazy "\t is an abstract type";
                  false
              | Ttype_open ->
                  failwith "unsupported type_declaration kind: Ttype_open"
              | Ttype_record _ -> (
                  match ty.typ_name.txt with
                  | "effect_handler" | "handler" ->
                      Debug.print @@ lazy "\t is a handler type";
                      true
                  | _ ->
                      failwith "unsupported type_declaration kind: Ttype_record"
                  ))
        in
        let dtenv =
          List.fold_left ustypes ~init:envs.dtenv ~f:(fun dtenv ty ->
              DTEnv.update_dt dtenv
              @@
              match ty.typ_manifest with
              | Some core_type ->
                  Datatype.mk_alias ty.typ_name.txt
                  @@ MBcgen.sort_of_core_type dtenv core_type
              | None -> Datatype.mk_uninterpreted_datatype ty.typ_name.txt)
        in
        let dts =
          let datatypes =
            List.map dttypes ~f:(fun t ->
                Datatype.mk_dt t.typ_name.txt
                @@ List.map t.typ_params
                     ~f:(fst >> MBcgen.sort_of_core_type dtenv))
          in
          let datatypes =
            List.map2_exn datatypes dttypes ~f:(fun dt ty ->
                match ty.typ_kind with
                | Ttype_variant tds ->
                    {
                      dt with
                      conses =
                        List.map tds
                          ~f:(MBcgen.cons_of ~owner:dt dtenv datatypes);
                    }
                | Ttype_abstract ->
                    failwith "unsupported type_declaration kind: Ttype_abstract"
                | Ttype_open ->
                    failwith "unsupported type_declaration kind: Ttype_open"
                | Ttype_record _ -> dt
                (*ToDo: empty definition*)
                (*failwith "unsupported type_declaration kind: Ttype_record"*))
          in
          List.map datatypes ~f:(fun dt ->
              Datatype.make (Datatype.name_of_dt dt) datatypes Datatype.FDt)
        in
        let dtenv' = List.fold_left dts ~init:dtenv ~f:DTEnv.update_dt in
        Debug.print
        @@ lazy
             (sprintf "[of_struct_item] datatype env:\n%s"
             @@ DTEnv.str_of dtenv');
        update_dtenv dtenv';
        let op_results =
          List.fold dttypes ~init:envs.op_results ~f:(fun acc ty ->
              match (ty.typ_name.txt, ty.typ_kind) with
              | "eff", Ttype_variant tds ->
                  List.filter_map tds ~f:(fun cd ->
                      match cd.cd_res with
                      | Some { ctyp_desc = Ttyp_constr (_, _, [ index ]); _ } ->
                          Some
                            ( cd.cd_name.txt,
                              MBcgen.sort_of_core_type dtenv' index )
                      | _ -> None)
              | _ -> acc)
        in
        ({ envs with dtenv = dtenv'; op_results }, Skip)
    | Tstr_typext _ -> failwith "type extension not supported"
    | Tstr_exception _ -> failwith "exception not supported"
    | Tstr_module _ -> failwith "module not supported"
    | Tstr_recmodule _ -> failwith "recursive module not supported"
    | Tstr_modtype _ -> failwith "module type not supported"
    | Tstr_open _ -> failwith "open not supported"
    | Tstr_class _ -> failwith "class not supported"
    | Tstr_class_type _ -> failwith "class type not supported"
    | Tstr_include _ -> failwith "include not supported"
    | Tstr_attribute attr -> (
        print_load_info "attribute";
        let content =
          match attr.Parsetree.attr_payload with
          | Parsetree.PStr ps -> (
              (*Debug.print @@ lazy
                 (sprintf "parse structure:\n%s" (str_of_parse_structure ps));*)
              let ts, _, _, _, _ =
                Typemod.type_structure (Compmisc.initial_env ()) ps
              in
              (*Debug.print @@ lazy
                 (sprintf "attr typedtree:%s" (MBcgen.str_of_typedtree_structure ts));*)
              match (List.hd_exn @@ List.rev ts.str_items).str_desc with
              | Tstr_eval (expr, _) -> (
                  match expr.exp_desc with
                  | Texp_constant (Const_string (str, _, _)) -> str
                  | Texp_constant (Const_int _) -> failwith "Const_int"
                  | Texp_constant (Const_char _) -> failwith "Const_char"
                  | Texp_constant (Const_float _) -> failwith "Const_float"
                  | Texp_constant (Const_int32 _) -> failwith "Const_int32"
                  | Texp_constant (Const_int64 _) -> failwith "Const_int64"
                  | Texp_constant (Const_nativeint _) ->
                      failwith "Const_nativeint"
                  | _ -> failwith "Tstr_eval")
              | _ ->
                  failwith
                    "an attribute payload must be a single string constant"
              )
          | _ -> failwith "an attribute payload must be a structure"
        in
        match attr.Parsetree.attr_name.txt with
        | "automaton" ->
            Debug.print @@ lazy ("[automaton] " ^ content);
            let (trs : TTA.pre_trs) =
              let lb = Lexing.from_string content in
              lb.Lexing.lex_curr_p <-
                {
                  Lexing.pos_fname = "N/A";
                  Lexing.pos_lnum = 1;
                  Lexing.pos_cnum = 0;
                  Lexing.pos_bol = 0;
                };
              Parser.tta_transitions Lexer.token lb
            in
            ({ envs with trs = envs.trs @ trs (* assume distinct *) }, Skip)
        | "check" | "assert" ->
            Debug.print @@ lazy ("[check] " ^ content);
            let specs =
              let lb = Lexing.from_string content in
              lb.Lexing.lex_curr_p <-
                {
                  Lexing.pos_fname = "N/A";
                  Lexing.pos_lnum = 1;
                  Lexing.pos_cnum = 0;
                  Lexing.pos_bol = 0;
                };
              Parser.typedefs Lexer.token lb
            in
            ( envs,
              Check
                (List.map specs ~f:(fun (id_nt, main_typ) ->
                     (id_nt, main_typ, envs.trs))) )
        | "check_toplevel" ->
            Debug.print @@ lazy ("[check_toplevel] " ^ content);
            let (ta : TreeAutomaton.t) =
              let lb = Lexing.from_string content in
              lb.Lexing.lex_curr_p <-
                {
                  Lexing.pos_fname = "N/A";
                  Lexing.pos_lnum = 1;
                  Lexing.pos_cnum = 0;
                  Lexing.pos_bol = 0;
                };
              Parser.tree_automata Lexer.token lb
            in
            (envs, CheckTopLevel ta)
        | name ->
            Debug.print @@ lazy ("unknown annotation: " ^ name);
            (envs, Skip))

  let rec top_level_aux envs = function
    | [] ->
        Debug.print
        @@ lazy
             "======================== All HOMC Problems Generated \
              ========================";
        []
    | item :: tl -> (
        match of_struct_item envs item with
        | envs, Skip -> top_level_aux envs tl
        | _envs, Check _asserts ->
            failwith "not implemented"
            (*
            List.map asserts ~f:(function tvar, typ, trs ->
                Debug.print @@ lazy "\n*** EHMTT generated:\n";
                ( Format.asprintf "type_of(%s) <: %a" (name_of_tvar tvar)
                    RefType.pr typ,
                  Problem.EHMTT (envs.rules, trs, (nt_of_tvar tvar, typ)) ))
            @ top_level_aux envs tl
            *)
        | envs, CheckTopLevel ta ->
            Debug.print @@ lazy "\n*** HORS generated:\n";
            (*(Ident.Tvar "EffCamlMain", RefType.Base (Ident.Tvar "q0"));*)
            ( Format.asprintf "type_of(_) <: %s"
              @@ TreeAutomaton.init_state_of ta,
              let x = Ident.Tvar "x" in
              let xt = RSFD.Term x in
              let y = Ident.Tvar "y" in
              let yt = RSFD.Term y in
              let hs =
                match DTEnv.look_up_dt envs.dtenv "eff" with
                | None -> []
                | Some dt ->
                    List.mapi (Datatype.conses_of dt) ~f:(fun i _ ->
                        Ident.Tvar ("h" ^ string_of_int (i + 1)))
              in
              let k = Ident.Tvar "k" in
              let kt = RSFD.Term k in
              let nt_not = Ident.Tvar "Not" in
              let nt_and = Ident.Tvar "And" in
              let nt_andP = Ident.Tvar "AndP" in
              let nt_or = Ident.Tvar "Or" in
              let nt_orP = Ident.Tvar "OrP" in
              let nt_imply = Ident.Tvar "Imply" in
              let nt_implyP = Ident.Tvar "ImplyP" in
              let nt_iff = Ident.Tvar "Iff" in
              let nt_iffP = Ident.Tvar "IffP" in
              (* no input automaton, so no case is turned into a branch and
                 none of the names the EHMTT reduction adds is used *)
              let generated =
                disambiguate_params
                @@ EHMTT.rsfd_of ~names:(EHMTT.names_for []) [] envs.tl_rules
                @ (envs.tl_nt, (List.map ~f:fst envs.tl_args, rterm_unit))
                  :: EHMTT.rsfd_of ~names:(EHMTT.names_for []) [] envs.rules
              in
              check_generated_rules generated;
              Problem.RSFD
                ( [],
                  generated
                  @ [
                      ( nt_not,
                        ( [ x ] @ hs @ [ k ],
                          RSFD.app kt (RSFD.apps rterm_not [ xt ]) ) );
                      ( nt_and,
                        ( [ x ] @ hs @ [ k ],
                          RSFD.app kt (RSFD.app (RSFD.Nonterm nt_andP) xt) ) );
                      ( nt_andP,
                        ( [ x; y ] @ hs @ [ k ],
                          RSFD.app kt (RSFD.apps rterm_and [ xt; yt ]) ) );
                      ( nt_or,
                        ( [ x ] @ hs @ [ k ],
                          RSFD.app kt (RSFD.app (RSFD.Nonterm nt_orP) xt) ) );
                      ( nt_orP,
                        ( [ x; y ] @ hs @ [ k ],
                          RSFD.app kt (RSFD.apps rterm_or [ xt; yt ]) ) );
                      ( nt_imply,
                        ( [ x ] @ hs @ [ k ],
                          RSFD.app kt (RSFD.app (RSFD.Nonterm nt_implyP) xt) )
                      );
                      ( nt_implyP,
                        ( [ x; y ] @ hs @ [ k ],
                          RSFD.app kt (RSFD.apps rterm_imply [ xt; yt ]) ) );
                      ( nt_iff,
                        ( [ x ] @ hs @ [ k ],
                          RSFD.app kt (RSFD.app (RSFD.Nonterm nt_iffP) xt) ) );
                      ( nt_iffP,
                        ( [ x; y ] @ hs @ [ k ],
                          RSFD.app kt (RSFD.apps rterm_iff [ xt; yt ]) ) );
                    ],
                  ta ) )
            :: top_level_aux envs tl)

  let top_level ps =
    try
      let ts, _, _, _, _ =
        Typemod.type_structure (Compmisc.initial_env ()) ps
      in
      (*Debug.print @@ lazy (sprintf "typedtree structure:\n%s"
                             (MBcgen.str_of_typedtree_structure ts));*)
      init_dtenv ();
      init_fenv ();
      init_dummy_term_senv ();
      MBcgen.ref_id := Map.Poly.empty;
      let envs =
        {
          tl_rules = [];
          tl_args = [];
          tl_nt = Ident.mk_fresh_tvar ~prefix:(Some "TL") ();
          rules = [];
          trs = [];
          fenv = get_fenv ();
          dtenv = get_dtenv ();
          ntenv = Map.Poly.empty;
          senv = Map.Poly.empty;
          op_results = [];
        }
      in
      Result.return @@ top_level_aux envs ts.str_items
    with
    | Typemod.Error (loc, env, err) ->
        failwith @@ "Typemod.Error:\n"
        ^ MBcgen.str_of_stdbuf ~f:Location.print_report
        @@ Typemod.report_error ~loc env err
    | Env.Error _err ->
        failwith
        @@ "Env.Error:" (*^ MBcgen.str_of_stdbuf ~f:Env.report_error err*)
    | Typecore.Error (loc, env, err) ->
        failwith @@ "Typecore.Error:\n"
        ^ MBcgen.str_of_stdbuf ~f:Location.print_report
        @@ Typecore.report_error ~loc env err

  let from_ml_file filename =
    let res =
      In_channel.with_file filename ~f:(fun ic ->
          let lexbuf = Lexing.from_channel ic in
          Lexing.set_filename lexbuf filename;
          parse_with_diagnostic lexbuf (fun () -> Parse.implementation lexbuf))
    in
    top_level (RCaml.EffectSyntax.desugar ~print:Debug.print res)
end
