(* The flexible variant of the functional predicate template: the graph of a
   guarded piecewise function as in the fixed-shape template, with the number
   of condition conjuncts kept per piece ([shape]) so that growth can widen
   one piece's guard alone.  Every instance is single-valued and total. *)
open Core
open Common
open Common.Ext
open Common.Util
open Ast
open Ast.LogicOld
open Function

module Config = struct
  (* the coefficient bounds of the synthesized templates, by role *)
  type coeff_bound = {
    initial : int option; [@default Some 1]
        (** the starting bound on the sum of the absolute values of the coefficients
            ([None]: unbounded); a failure can raise it *)
    lower : int option; [@default None]
        (** a lower bound on the sum of the absolute values of the coefficients *)
    per_coefficient : int option; [@default None]
        (** a bound on the absolute value of each coefficient *)
    box_beside_sum : bool; [@default false]
        (** with no [per_coefficient] bound, also bound each coefficient by
            the current bound on the sum, which the sum implies (the same
            models), from 64 coefficients on: Z3 answered the sum alone
            slowly or not at all over a few hundred coefficients *)
    split_signs : bool; [@default false]
        (** with a bound on the sum and no [lower] one, state the sum over
            each coefficient's positive and negative parts (two parameters
            of their own per coefficient) instead of over if-then-else
            absolute values, which allows exactly the same coefficients, from
            [split_signs_min] coefficients on: Z3 answered synthesis
            questions holding the absolute values and examples over a few
            hundred coefficients erratically *)
    split_signs_min : int; [@default 64]
        (** the fewest coefficients a sum must have for [split_signs] to split
            it; smaller sums keep the absolute values.  Any value is exact
            (the split allows the same coefficients at every size), so it
            chooses only how the question is stated: 64 keeps small templates
            on the question they always asked, a smaller value also splits
            sums of a few dozen coefficients, whose questions with examples
            were slow in the absolute-value form too *)
    unbounded_above : int option; [@default None]
        (** once the coefficient bound has reached this value, raising it drops it
            altogether ([None]: it is raised by one each time) *)
  }
  [@@deriving yojson]

  type const_bound = {
    initial : int option; [@default Some 0]
        (** the starting bound on the sum of the absolute values of the constants
            ([None]: unbounded); a failure can raise it *)
    unbounded_above : int option; [@default None]
        (** once the constant bound has reached this value, raising it drops it
            altogether ([None]: it is raised by one each time) *)
    seeds : int list option; [@default None]
        (** the seed constants of the template ([None]: zero alone) *)
  }
  [@@deriving yojson]

  type role_bounds = {
    coeff : coeff_bound; [@default Common.Util.config_default coeff_bound_of_yojson "{}"]
    const : const_bound; [@default Common.Util.config_default const_bound_of_yojson "{}"]
  }
  [@@deriving yojson]

  type bounds = {
    expr : role_bounds; [@default Common.Util.config_default role_bounds_of_yojson "{}"]
        (** the bounds on the result expressions' coefficients and constants *)
    cond : role_bounds; [@default Common.Util.config_default role_bounds_of_yojson "{}"]
        (** the bounds on the branch conditions' coefficients and constants *)
  }
  [@@deriving yojson]

  type t = {
    verbose : bool; [@default false]
    shape : int list; [@default [ 1 ]]
    term_depth : int; [@default 0]
    extra_terms : int; [@default 0]
    bounds : bounds; [@default Common.Util.config_default bounds_of_yojson "{}"]
        (** the coefficient bounds of the synthesized templates *)
    max_number_of_cond_conj : int option; [@default None]
    branch_on_bool_args : bool; [@default false]
        (** offer the boolean parameters as branch conditions of the
            template ([Templ.gen_fun_bool_branch]) *)
    fix_shape : bool; [@default false]
    exact_affine_coefficient : bool; [@default false]
        (** when a qualifier is solved for the unknown's result to give a
            candidate result term, read the result's coefficient exactly
            ([AffineTerm.exact_coeff_of]).  Off, the coefficient is taken to
            be 1 whatever it is, so a qualifier [-1 + y - r = 0] offers
            [1 - y] (not a root) and one with coefficient 2 or more offers a
            term too; on, only roots are offered and a qualifier whose
            coefficient is not 1 or -1 offers none.  Changes the candidate
            terms, so the search, on every path that reads qualifiers. *)
  }
  [@@deriving yojson]

  module type ConfigType = sig
    val config : t
  end

  let instantiate_ext_files cfg = Ok cfg

  include MakeExtFile (struct
    type nonrec t = t

    let of_yojson = of_yojson
    let to_yojson = to_yojson
    let name = "FNPredicate"
    let instantiate = instantiate_ext_files
  end)
end

module type ArgType = sig
  val name : Ident.tvar
  val sorts : Sort.t list
  val fenv : LogicOld.FunEnv.t
  val id : int option
end

(*
   - template shape : int list
   - coeff_upper_bound : Z.t
   - const_upper_bound : Z.t
   - const seed of_template : Z.t Set.Poly.t
   - coeff_upper_bound_for_cond : Z.t
   - const_upper_bound_for_cond : Z.t
   - const seed of_cond : Z.t Set.Poly.t
   *)
type parameter = {
  shp : int list;
  depth : int;
  ext : int;
  ubec : Z.t option;
  ubed : Z.t option;
  es : Z.t Set.Poly.t;
  ubcc : Z.t option;
  ubcd : Z.t option;
  cs : Z.t Set.Poly.t;
}

type parameter_update_type +=
  | ExprCondConjDepthExt
  | ExprCoeff
  | ExprConst
  | CondCoeff
  | CondConst

type state =
  int list
  * int
  * int
  * int option
  * int option
  * int option
  * int option
  * bool
  * bool
  * bool
  * bool
  * bool
  * bool
[@@deriving to_yojson]

let state_of param labels : state =
  ( param.shp,
    param.depth,
    param.ext,
    (* [Z.to_int] is safe: the bounds are the template's configured
       coefficient and constant bounds, grown by one step at a time, never a
       model integer *)
    Option.map ~f:Z.to_int param.ubec,
    Option.map ~f:Z.to_int param.ubed,
    Option.map ~f:Z.to_int param.ubcc,
    Option.map ~f:Z.to_int param.ubcd,
    Set.mem labels ExprCondConjDepthExt (* ToDo: this is always true *),
    Set.mem labels ExprCoeff,
    Set.mem labels ExprConst,
    Set.mem labels CondCoeff,
    Set.mem labels CondConst,
    Set.mem labels TimeOut )

module Make (Cfg : Config.ConfigType) (Arg : ArgType) : Function.Type = struct
  let config = Cfg.config
  let id = Arg.id

  module Debug =
    Debug.Make ((val Debug.Config.(if config.verbose then enable else disable)))

  let _ = Debug.set_id id

  let param =
    ref
      {
        shp = config.shape;
        depth = config.term_depth;
        ext = config.extra_terms;
        ubec = Option.map config.bounds.expr.coeff.initial ~f:Z.of_int;
        ubed = Option.map config.bounds.expr.const.initial ~f:Z.of_int;
        es =
          (match config.bounds.expr.const.seeds with
          | None -> Vocabulary.default_seeds
          | Some ds -> Set.Poly.of_list @@ List.map ds ~f:Z.of_int);
        ubcc = Option.map config.bounds.cond.coeff.initial ~f:Z.of_int;
        ubcd = Option.map config.bounds.cond.const.initial ~f:Z.of_int;
        cs =
          (match config.bounds.cond.const.seeds with
          | None -> Vocabulary.default_seeds
          | Some ds -> Set.Poly.of_list @@ List.map ds ~f:Z.of_int);
      }

  let init =
    if config.fix_shape then
      {
        shp = config.shape;
        depth = 0;
        ext = 0;
        ubec = Some Z.one;
        ubed = Some Z.zero;
        es = Vocabulary.default_seeds;
        ubcc = Some Z.one;
        ubcd = Some Z.zero;
        cs = Vocabulary.default_seeds;
      }
    else
      {
        shp = [ 1 ];
        depth = 0;
        ext = 0;
        ubec = Some Z.one;
        ubed = Some Z.zero;
        es = Vocabulary.default_seeds;
        ubcc = Some Z.one;
        ubcd = Some Z.zero;
        cs = Vocabulary.default_seeds;
      }

  let name_of () = Arg.name
  let kind_of () = sprintf "flexible %s" (Kind.str_of Kind.FN)
  let kind = Kind.FN
  let flexible = true
  let sort_of () = Sort.mk_fun @@ Arg.sorts @ [ T_bool.SBool ]
  let params_of () = sort_env_list_of_sorts Arg.sorts

  let show_state ?(config = PCSatCommon.RLConfig.disabled) labels =
    ignore config;
    Debug.print_stdout
    @@ lazy
         (sprintf "state of %s: %s" (Ident.name_of_tvar (name_of ()))
         @@ Yojson.Safe.to_string @@ state_to_yojson @@ state_of !param labels);
    Out_channel.flush Out_channel.stdout

  let str_of () =
    sprintf
      ("shape : [%s]\n" ^^ "depth : %d\n" ^^ "ext : %d\n"
     ^^ "upper bound of the sum of the abs of expression coefficients : %s\n"
     ^^ "upper bound of the abs of expression constant : %s\n"
     ^^ "seeds of expressions : %s\n"
     ^^ "upper bound of the sum of the abs of condition coefficients : %s\n"
     ^^ "upper bound of the abs of condition constant : %s\n"
     ^^ "seeds of conditions : %s")
      (String.concat_map_list ~sep:";" !param.shp ~f:string_of_int)
      !param.depth !param.ext
      (match !param.ubec with None -> "N/A" | Some ubec -> Z.to_string ubec)
      (match !param.ubed with None -> "N/A" | Some ubed -> Z.to_string ubed)
      (String.concat_map_set ~sep:"," !param.es ~f:Z.to_string)
      (match !param.ubcc with None -> "N/A" | Some ubcc -> Z.to_string ubcc)
      (match !param.ubcd with None -> "N/A" | Some ubcd -> Z.to_string ubcd)
      (String.concat_map_set ~sep:"," !param.cs ~f:Z.to_string)

  let in_space () = true (* TODO *)

  let adjust_quals_terms qt =
    let params = params_of () in
    Vocabulary.Adjust.affine_extraction
      ~exact_affine_coeff:config.exact_affine_coefficient
      ~qelim:(Z3Smt.Z3interface.qelim ~id ~fenv:Arg.fenv)
      ~params ~term_params:(List.drop_last_exn params) qt

  let update_hspace hspace =
    Vocabulary.complete ~fenv:Arg.fenv !param.depth hspace

  let reads_generated_qualifiers () = true

  let reads_learned_qualifiers () = true

  let kind_cert_template () = None

  let gen_template ~ucore:_ (hspace : HypSpace.hspace) =
    let template =
      Function.refuse_without_template @@ fun () ->
      FNPredicate.gen_fn_predicate ~print:Debug.print ~ignore_bool:(not config.branch_on_bool_args)
        {
          consts = Set.to_list hspace.consts;
          terms = Set.to_list hspace.terms;
          quals = Set.to_list hspace.quals;
          shp = !param.shp;
          depth = !param.depth;
          ext = !param.ext;
          ubec = !param.ubec;
          ubed = !param.ubed;
          es = !param.es;
          ubcc = !param.ubcc;
          ubcd = !param.ubcd;
          cs = !param.cs;
        }
        {
          lbec = Option.map config.bounds.expr.coeff.lower ~f:Z.of_int;
          lbcc = Option.map config.bounds.cond.coeff.lower ~f:Z.of_int;
          beec = Option.map config.bounds.expr.coeff.per_coefficient ~f:Z.of_int;
          becc = Option.map config.bounds.cond.coeff.per_coefficient ~f:Z.of_int;
          bxec = config.bounds.expr.coeff.box_beside_sum;
          bxcc = config.bounds.cond.coeff.box_beside_sum;
          spec = config.bounds.expr.coeff.split_signs;
          spcc = config.bounds.cond.coeff.split_signs;
          spmec = config.bounds.expr.coeff.split_signs_min;
          spmcc = config.bounds.cond.coeff.split_signs_min;
        }
        hspace.params
    in
    (* let tmpl =
       Formula.elim_ite tmpl
       |> Evaluator.simplify
       |> Z3Smt.Z3interface.simplify ~id Arg.fenv
       in *)
    Debug.print
    @@ lazy
         (sprintf "[%s] predicate template:\n  %s"
            (Ident.name_of_tvar Arg.name)
            (Formula.str_of template.pred));
    Debug.print
    @@ lazy
         (sprintf "[%s] expr_selectors_bounds:\n  %s"
            (Ident.name_of_tvar Arg.name)
            (Formula.str_of template.expr_selectors_bounds));
    Debug.print
    @@ lazy
         (sprintf "[%s] expr_coeffs_bounds:\n  %s"
            (Ident.name_of_tvar Arg.name)
            (Formula.str_of template.expr_coeffs_bounds));
    Debug.print
    @@ lazy
         (sprintf "[%s] expr_const_bounds:\n  %s"
            (Ident.name_of_tvar Arg.name)
            (Formula.str_of template.expr_const_bounds));
    Debug.print
    @@ lazy
         (sprintf "[%s] cond_coeffs_bounds:\n  %s"
            (Ident.name_of_tvar Arg.name)
            (Formula.str_of template.cond_coeffs_bounds));
    Debug.print
    @@ lazy
         (sprintf "[%s] cond_const_bounds:\n  %s"
            (Ident.name_of_tvar Arg.name)
            (Formula.str_of template.cond_const_bounds));
    let tmpl =
      Logic.(Term.mk_lambda (of_old_sort_env_list hspace.params))
      @@ Logic.ExtTerm.of_old_formula template.pred
    in
    ( (ExprCondConjDepthExt, tmpl),
      [
        ( false,
          ExprCoeff,
          Logic.ExtTerm.of_old_formula template.expr_coeffs_bounds );
        ( false,
          ExprConst,
          Logic.ExtTerm.of_old_formula template.expr_const_bounds );
        ( false,
          CondCoeff,
          Logic.ExtTerm.of_old_formula template.cond_coeffs_bounds );
        ( false,
          CondConst,
          Logic.ExtTerm.of_old_formula template.cond_const_bounds );
        ( true,
          ExprCondConjDepthExt,
          Logic.ExtTerm.of_old_formula template.expr_selectors_bounds );
      ],
      template.templ_params,
      template.hole_quals_map )

  let restart (_param, actions) =
    Debug.print
    @@ lazy
         ("************* restarting "
         ^ Ident.name_of_tvar Arg.name
         ^ "***************");
    (init, actions @ [ "restart" ])

  let last_non_timeout_param = ref !param

  let revert (_param, actions) =
    Debug.print
    @@ lazy
         ("************* reverting "
         ^ Ident.name_of_tvar Arg.name
         ^ "***************");
    (!last_non_timeout_param, actions @ [ "revert" ])

  let increase_expr (param, actions) =
    Debug.print
    @@ lazy
         ("************* increasing number_of_expr of "
         ^ Ident.name_of_tvar Arg.name
         ^ "***************");
    ({ param with shp = 1 :: param.shp }, actions @ [ "increase_expr" ])

  let decrease_expr (param, actions) =
    Debug.print
    @@ lazy
         ("************* decreasing number_of_expr of "
         ^ Ident.name_of_tvar Arg.name
         ^ "***************");
    ( { param with shp = (match param.shp with [] -> [] | _ :: shp -> shp) },
      actions @ [ "decrease_expr" ] )

  let increase_cond_conj expr_idx (param, actions) =
    Debug.print
    @@ lazy
         ("************* increasing number_of_cond_conj of "
         ^ Ident.name_of_tvar Arg.name
         ^ "***************");
    ( {
        param with
        shp =
          List.mapi param.shp ~f:(fun i nc ->
              if i = expr_idx then nc + 1 else nc);
      },
      actions @ [ "increase_cond_conj" ] )

  let decrease_cond_conj expr_idx (param, actions) =
    Debug.print
    @@ lazy
         ("************* decreasing number_of_cond_conj of "
         ^ Ident.name_of_tvar Arg.name
         ^ "***************");
    ( {
        param with
        shp =
          List.mapi param.shp ~f:(fun i nc ->
              if i = expr_idx then max (nc - 1) 0 else nc);
      },
      actions @ [ "decrease_cond_conj" ] )

  let init_shape (param, actions) =
    Debug.print
    @@ lazy
         ("************* initializing shape of "
         ^ Ident.name_of_tvar Arg.name
         ^ "***************");
    ({ param with shp = init.shp }, actions @ [ "init_shape" ])

  let increase_depth (param, actions) =
    Debug.print
    @@ lazy
         ("************* increasing depth of "
         ^ Ident.name_of_tvar Arg.name
         ^ "***************");
    ({ param with depth = param.depth + 1 }, actions @ [ "increase_depth" ])

  let decrease_depth (param, actions) =
    Debug.print
    @@ lazy
         ("************* decreasing depth of "
         ^ Ident.name_of_tvar Arg.name
         ^ "***************");
    ( { param with depth = max (param.depth - 1) 0 },
      actions @ [ "decrease_depth" ] )

  let init_depth (param, actions) =
    Debug.print
    @@ lazy
         ("************* initializing depth of "
         ^ Ident.name_of_tvar Arg.name
         ^ "***************");
    ({ param with depth = init.depth }, actions @ [ "init_depth" ])

  let increase_ext (param, actions) =
    Debug.print
    @@ lazy
         ("************* increasing ext of "
         ^ Ident.name_of_tvar Arg.name
         ^ "***************");
    ({ param with ext = param.ext + 1 }, actions @ [ "increase_ext" ])

  let decrease_ext (param, actions) =
    Debug.print
    @@ lazy
         ("************* decreasing ext of "
         ^ Ident.name_of_tvar Arg.name
         ^ "***************");
    ({ param with ext = max (param.ext - 1) 0 }, actions @ [ "decrease_ext" ])

  let init_ext (param, actions) =
    Debug.print
    @@ lazy
         ("************* initializing ext of "
         ^ Ident.name_of_tvar Arg.name
         ^ "***************");
    ({ param with ext = init.ext }, actions @ [ "init_ext" ])

  let set_inf_expr_coeff (param, actions) =
    Debug.print
    @@ lazy
         ("************* setting upper_bound_expr_coeff of "
         ^ Ident.name_of_tvar Arg.name
         ^ " to infinity ***************");
    ({ param with ubec = None }, actions @ [ "set_inf_expr_coeff" ])

  let increase_expr_coeff threshold (param, actions) =
    match (param.ubec, threshold) with
    | Some ubec, Some thr when Z.Compare.(ubec >= Z.of_int thr) ->
        set_inf_expr_coeff (param, actions)
    | _, _ ->
        Debug.print
        @@ lazy
             ("************* increasing upper_bound_expr_coeff of "
             ^ Ident.name_of_tvar Arg.name
             ^ "***************");
        ( {
            param with
            ubec = Option.map param.ubec ~f:(fun ubec -> Z.(ubec + one));
          },
          actions @ [ "increase_expr_coeff" ] )

  let decrease_expr_coeff (param, actions) =
    Debug.print
    @@ lazy
         ("************* decreasing upper_bound_expr_coeff of "
         ^ Ident.name_of_tvar Arg.name
         ^ "***************");
    ( {
        param with
        ubec = Option.map param.ubec ~f:(fun ubec -> Z.(max (ubec - one) zero));
      },
      actions @ [ "decrease_expr_coeff" ] )

  let init_expr_coeff (param, actions) =
    Debug.print
    @@ lazy
         ("************* initializing upper_bound_expr_coeff of "
         ^ Ident.name_of_tvar Arg.name
         ^ "***************");
    ({ param with ubec = init.ubec }, actions @ [ "init_expr_coeff" ])

  let set_inf_expr_const (param, actions) =
    Debug.print
    @@ lazy
         ("************* setting upper_bound_expr_const of "
         ^ Ident.name_of_tvar Arg.name
         ^ " to infinity ***************");
    ({ param with ubed = None }, actions @ [ "set_inf_expr_const" ])

  let increase_expr_const threshold (param, actions) =
    match (param.ubed, threshold) with
    | Some ubed, Some thr when Z.Compare.(ubed >= Z.of_int thr) ->
        set_inf_expr_const (param, actions)
    | _, _ ->
        Debug.print
        @@ lazy
             ("************* increasing upper_bound_expr_const of "
             ^ Ident.name_of_tvar Arg.name
             ^ "***************");
        ( {
            param with
            ubed = Option.map param.ubed ~f:(fun ubed -> Z.(ubed + one));
          },
          actions @ [ "increase_expr_const" ] )

  let decrease_expr_const (param, actions) =
    Debug.print
    @@ lazy
         ("************* decreasing upper_bound_expr_const of "
         ^ Ident.name_of_tvar Arg.name
         ^ "***************");
    ( {
        param with
        ubed = Option.map param.ubed ~f:(fun ubed -> Z.(max (ubed - one) zero));
      },
      actions @ [ "decrease_expr_const" ] )

  let init_expr_const (param, actions) =
    Debug.print
    @@ lazy
         ("************* initializing upper_bound_expr_const of "
         ^ Ident.name_of_tvar Arg.name
         ^ "***************");
    ({ param with ubed = init.ubed }, actions @ [ "init_expr_const" ])

  let set_inf_cond_coeff (param, actions) =
    Debug.print
    @@ lazy
         ("************* setting upper_bound_cond_coeff of "
         ^ Ident.name_of_tvar Arg.name
         ^ " to infinity ***************");
    ({ param with ubcc = None }, actions @ [ "set_inf_cond_coeff" ])

  let increase_cond_coeff threshold (param, actions) =
    match (param.ubcc, threshold) with
    | Some ubcc, Some thr when Z.Compare.(ubcc >= Z.of_int thr) ->
        set_inf_cond_coeff (param, actions)
    | _, _ ->
        Debug.print
        @@ lazy
             ("************* increasing upper_bound_cond_coeff of "
             ^ Ident.name_of_tvar Arg.name
             ^ "***************");
        ( {
            param with
            ubcc = Option.map param.ubcc ~f:(fun ubcc -> Z.(ubcc + one));
          },
          actions @ [ "increase_cond_coeff" ] )

  let decrease_cond_coeff (param, actions) =
    Debug.print
    @@ lazy
         ("************* decreasing upper_bound_cond_coeff of "
         ^ Ident.name_of_tvar Arg.name
         ^ "***************");
    ( {
        param with
        ubcc = Option.map param.ubcc ~f:(fun ubcc -> Z.(max (ubcc - one) zero));
      },
      actions @ [ "decrease_cond_coeff" ] )

  let init_cond_coeff (param, actions) =
    Debug.print
    @@ lazy
         ("************* initializing upper_bound_cond_coeff of "
         ^ Ident.name_of_tvar Arg.name
         ^ "***************");
    ({ param with ubcc = init.ubcc }, actions @ [ "init_cond_coeff" ])

  let set_inf_cond_const (param, actions) =
    Debug.print
    @@ lazy
         ("************* setting upper_bound_cond_const of "
         ^ Ident.name_of_tvar Arg.name
         ^ " to infinity ***************");
    ({ param with ubcd = None }, actions @ [ "set_inf_cond_const" ])

  let increase_cond_const threshold (param, actions) =
    match (param.ubcd, threshold) with
    | Some ubcd, Some thr when Z.Compare.(ubcd >= Z.of_int thr) ->
        set_inf_cond_const (param, actions)
    | _, _ ->
        Debug.print
        @@ lazy
             ("************* increasing upper_bound_cond_const of "
             ^ Ident.name_of_tvar Arg.name
             ^ "***************");
        ( {
            param with
            ubcd = Option.map param.ubcd ~f:(fun ubcd -> Z.(ubcd + one));
          },
          actions @ [ "increase_cond_const" ] )

  let decrease_cond_const (param, actions) =
    Debug.print
    @@ lazy
         ("************* decreasing upper_bound_cond_const of "
         ^ Ident.name_of_tvar Arg.name
         ^ "***************");
    ( {
        param with
        ubcd = Option.map param.ubcd ~f:(fun ubcd -> Z.(max (ubcd - one) zero));
      },
      actions @ [ "decrease_cond_const" ] )

  let init_cond_const (param, actions) =
    Debug.print
    @@ lazy
         ("************* initializing upper_bound_cond_const of "
         ^ Ident.name_of_tvar Arg.name
         ^ "***************");
    ({ param with ubcd = init.ubcd }, actions @ [ "init_cond_const" ])

  let increase_depth_ext (param, actions) =
    if (param.depth + param.ext) mod 2 = 0 then increase_depth (param, actions)
    else increase_ext (param, actions)

  let increase_expr_cond_conj (param, actions) =
    if
      List.exists Arg.sorts ~f:(fun s ->
          Term.is_dt_sort s || Term.is_array_sort s)
      && List.fold param.shp ~init:1 ~f:( * ) > Int.pow (param.depth + 1) 3
    then increase_depth_ext (param, actions)
    else
      match
        match config.max_number_of_cond_conj with
        | None -> Some (Random.int (List.length param.shp))
        | Some max ->
            List.find_mapi param.shp ~f:(fun idx nc ->
                if nc >= max then None else Some idx)
      with
      | None -> increase_expr (param, actions)
      | Some idx ->
          if
            (*ToDo*)
            (List.length param.shp + List.sum (module Int) param.shp ~f:Fn.id)
            mod 2
            = 0
          then increase_expr (param, actions)
          else increase_cond_conj idx (*ToDo*) (param, actions)

  let rec inner param_actions = function
    | [] -> param_actions
    | (ExprCondConjDepthExt | Shape) :: labels ->
        inner
          (if config.fix_shape then increase_depth_ext param_actions
           else increase_expr_cond_conj param_actions)
          labels
    | ExprCoeff :: labels ->
        inner
          (increase_expr_coeff config.bounds.expr.coeff.unbounded_above param_actions)
          labels
    | ExprConst :: labels ->
        inner
          (increase_expr_const config.bounds.expr.const.unbounded_above param_actions)
          labels
    | CondCoeff :: labels ->
        inner
          (increase_cond_coeff config.bounds.cond.coeff.unbounded_above param_actions)
          labels
    | CondConst :: labels ->
        inner
          (increase_cond_const config.bounds.cond.const.unbounded_above param_actions)
          labels
    | QualDep :: labels -> inner param_actions labels
    | TimeOut :: _labels -> param_actions (* z3 may unexpectedly time out*)
    | _ ->
        (* another template module's label: excluded by the contract of
           [Function.Type.update_with_labels] *)
        assert false

  let coeff_labels = [ ExprCoeff; CondCoeff ]
  let const_labels = [ ExprConst; CondConst ]

  let actions_of labels =
    (snd @@ inner (!param, []) @@ Set.to_list labels) @ [ "end" ]

  let update_with_labels labels =
    param := fst @@ inner (!param, []) @@ Set.to_list labels

  (* called on failure, ignore config.fix_shape *)
  let rl_action labels =
    if not @@ Set.mem labels TimeOut then last_non_timeout_param := !param;
    let rec action param_actions =
      match In_channel.input_line_exn In_channel.stdin with
      | "increase_expr" -> action (increase_expr param_actions)
      | "decrease_expr" -> action (decrease_expr param_actions)
      | "init_shape" -> action (init_shape param_actions)
      | "increase_depth" -> action (increase_depth param_actions)
      | "decrease_depth" -> action (decrease_depth param_actions)
      | "init_depth" -> action (init_depth param_actions)
      | "increase_ext" -> action (increase_ext param_actions)
      | "decrease_ext" -> action (decrease_ext param_actions)
      | "init_ext" -> action (init_ext param_actions)
      | "set_inf_expr_coeff" -> action (set_inf_expr_coeff param_actions)
      | "increase_expr_coeff" -> action (increase_expr_coeff None param_actions)
      | "decrease_expr_coeff" -> action (decrease_expr_coeff param_actions)
      | "init_expr_coeff" -> action (init_expr_coeff param_actions)
      | "set_inf_expr_const" -> action (set_inf_expr_const param_actions)
      | "increase_expr_const" -> action (increase_expr_const None param_actions)
      | "decrease_expr_const" -> action (decrease_expr_const param_actions)
      | "init_expr_const" -> action (init_expr_const param_actions)
      | "set_inf_cond_coeff" -> action (set_inf_cond_coeff param_actions)
      | "increase_cond_coeff" -> action (increase_cond_coeff None param_actions)
      | "decrease_cond_coeff" -> action (decrease_cond_coeff param_actions)
      | "init_cond_coeff" -> action (init_cond_coeff param_actions)
      | "set_inf_cond_const" -> action (set_inf_cond_const param_actions)
      | "increase_cond_const" -> action (increase_cond_const None param_actions)
      | "decrease_cond_const" -> action (decrease_cond_const param_actions)
      | "init_cond_const" -> action (init_cond_const param_actions)
      | "restart" -> action (restart param_actions)
      | "revert" -> action (revert param_actions)
      | "end" -> fst param_actions
      | s -> (
          let prefix = "increase_cond_conj@" in
          match String.chop_prefix s ~prefix with
          | Some res ->
              action (increase_cond_conj (int_of_string res) param_actions)
          | None -> (
              let prefix = "decrease_cond_conj@" in
              match String.chop_prefix s ~prefix with
              | Some res ->
                  action (decrease_cond_conj (int_of_string res) param_actions)
              | None -> failwith ("Unknown action: " ^ s)))
    in
    param := action (!param, [])

  let restart () = param := fst @@ restart (!param, [])
  let update_with_solution _ = failwith "not implemented"
  let sync _thre = assert false
  (*let mx = max nd nc
           |> max @@ Z.to_int (match ubec with None -> Z.zero | Some n -> n)
           |> max @@ Z.to_int (match ubed with None -> Z.zero | Some n -> n)
           |> max @@ Z.to_int (match ubcc with None -> Z.zero | Some n -> n)
           |> max @@ Z.to_int (match ubcd with None -> Z.zero | Some n -> n) in
    let mn = mx - thre in
    let param' = (max nd mn), (max nc mn), (max depth mn), (max ext mn),
               Option.map ubec ~f:(Z.max (Z.of_int mn)),
               Option.map ubed ~f:(Z.max (Z.of_int mn)),
               es,
               Option.map ubcc ~f:(Z.max (Z.of_int mn)),
               Option.map ubcd ~f:(Z.max (Z.of_int mn)),
               cs in
    param := param'*)

  let _ =
    Debug.print
    @@ lazy
         (sprintf "************* initializing %s ***************"
            (Ident.name_of_tvar Arg.name));
    Debug.print @@ lazy (str_of ())
end
