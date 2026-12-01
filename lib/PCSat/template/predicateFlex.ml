(* The flexible variant of the ordinary predicate template: a disjunctive
   normal form whose number of conjuncts is kept per disjunct ([shape]).  On
   a shape label it adds a disjunct or a conjunct to a disjunct chosen at
   random, and over datatype or array arguments moves to a deeper qualifier
   set once the shape is large for its depth. *)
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
    per_coefficient : int option; [@default None]
        (** a bound on the absolute value of each coefficient *)
    unbounded_above : int option; [@default None]
        (** once the coefficient bound has reached this value, raising it drops it
            altogether ([None]: it is raised by one each time) *)
  }
  [@@deriving yojson]

  type const_bound = {
    initial : int option; [@default Some 0]
        (** the starting bound on the sum of the absolute values of the constants
            ([None]: unbounded); a failure can raise it *)
    unbounded_above : int option; [@default Some 3]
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
    atom : role_bounds; [@default Common.Util.config_default role_bounds_of_yojson "{}"]
        (** the bounds on the affine atoms' coefficients and constants *)
  }
  [@@deriving yojson]

  type t = {
    verbose : bool; [@default false]
    shape : int list; [@default [ 1 ]]
    term_depth : int; [@default 0]
    bounds : bounds; [@default Common.Util.config_default bounds_of_yojson "{}"]
        (** the coefficient bounds of the synthesized templates *)
    disj_first : bool; [@default true]
    fix_shape : bool; [@default false]
    eq_atom : bool; [@default false]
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
    let name = "PredicateFlex"
    let instantiate = instantiate_ext_files
  end)
end

module type ArgType = sig
  val name : Ident.tvar
  val sorts : Sort.t list
  val fenv : LogicOld.FunEnv.t
  val id : int option
end

type parameter = {
  shp : int list;
  depth : int;
  ubc : Z.t option;
  ubd : Z.t option;
  s : Z.t Set.Poly.t;
}

type parameter_update_type += DepthDisjConj | Coeff | Const | Qual

type state =
  int list * int * int option * int option * bool * bool * bool * bool * bool
[@@deriving to_yojson]

let state_of param labels : state =
  ( param.shp,
    param.depth,
    (* [Z.to_int] is safe: the bounds are the template's configured
       coefficient and constant bounds, grown by one step at a time, never a
       model integer *)
    Option.map ~f:Z.to_int param.ubc,
    Option.map ~f:Z.to_int param.ubd,
    Set.mem labels DepthDisjConj (* ToDo: this is always true *),
    Set.mem labels Coeff,
    Set.mem labels Const,
    Set.mem labels Qual (* ToDo: this is always true *),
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
        ubc = Option.map config.bounds.atom.coeff.initial ~f:Z.of_int;
        ubd = Option.map config.bounds.atom.const.initial ~f:Z.of_int;
        s =
          (match config.bounds.atom.const.seeds with
          | None -> Vocabulary.default_seeds
          | Some s -> Set.Poly.of_list @@ List.map s ~f:Z.of_int);
      }

  let init =
    {
      shp = [ 1 ];
      depth = 0;
      ubc = Some Z.one;
      ubd = Some Z.zero;
      s = Vocabulary.default_seeds;
    }

  let name_of () = Arg.name
  let kind_of () = sprintf "flexible %s" (Kind.str_of Kind.Ord)
  let kind = Kind.Ord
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
      ("shape : [%s]\n" ^^ "depth : %d\n"
     ^^ "upper bound of the sum of the abs of coefficients : %s\n"
     ^^ "upper bound of the sum of the abs of constant : %s\n" ^^ "seeds : %s")
      (String.concat_map_list ~sep:";" !param.shp ~f:string_of_int)
      !param.depth
      (match !param.ubc with None -> "N/A" | Some ubc -> Z.to_string ubc)
      (match !param.ubd with None -> "N/A" | Some ubd -> Z.to_string ubd)
      (String.concat_map_set ~sep:"," !param.s ~f:Z.to_string)

  let in_space () = true (* TODO *)
  let adjust_quals_terms = Vocabulary.Adjust.identity

  let update_hspace hspace =
    Vocabulary.complete ~fenv:Arg.fenv ~add_mod2_quals:Vocabulary.flex_mod2_quals !param.depth
      hspace

  let reads_generated_qualifiers () = true

  let reads_learned_qualifiers () = true

  let kind_cert_template () = None

  let gen_template ~ucore:_ (hspace : HypSpace.hspace) =
    let template =
      Templ.gen_dnf ~print:Debug.print ~eq_atom:config.eq_atom ~br_bools:false
        ~only_bools:false
        {
          consts = Set.to_list hspace.consts;
          terms = Set.to_list hspace.terms;
          quals = Set.to_list hspace.quals;
          shp = !param.shp;
          ubc = !param.ubc;
          ubd = !param.ubd;
          s = !param.s;
        }
        { bec = Option.map config.bounds.atom.coeff.per_coefficient ~f:Z.of_int }
        hspace.params
    in
    Debug.print
    @@ lazy
         (sprintf "[%s] predicate template:\n  %s"
            (Ident.name_of_tvar Arg.name)
            (Formula.str_of template.pred));
    Debug.print
    @@ lazy
         (sprintf "[%s] coeffs_bounds:\n  %s"
            (Ident.name_of_tvar Arg.name)
            (Formula.str_of template.coeffs_bounds));
    Debug.print
    @@ lazy
         (sprintf "[%s] consts_bounds:\n  %s"
            (Ident.name_of_tvar Arg.name)
            (Formula.str_of template.consts_bounds));
    Debug.print
    @@ lazy
         (sprintf "[%s] quals_bounds:\n  %s"
            (Ident.name_of_tvar Arg.name)
            (Formula.str_of template.quals_bounds));
    if false then
      Debug.print
      @@ lazy
           (sprintf "qdeps:\n%s"
           @@ String.concat_map_list ~sep:"\n" (Map.data hspace.qdeps)
                ~f:QualDep.str_of);
    let qual_qdeps_env = Templ.qual_env_of_hole_map template.hole_quals_map in
    let pred =
      Logic.(Term.mk_lambda (of_old_sort_env_list hspace.params))
      @@ Logic.ExtTerm.of_old_formula template.pred
    in
    ( (DepthDisjConj, pred),
      [
        (false, Coeff, Logic.ExtTerm.of_old_formula template.coeffs_bounds);
        (false, Const, Logic.ExtTerm.of_old_formula template.consts_bounds);
        (true (*ToDo*), Qual, Logic.ExtTerm.of_old_formula template.quals_bounds);
      ]
      @ qdep_constr_of_envs hspace.qdeps qual_qdeps_env,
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

  let increase_disj (param, actions) =
    Debug.print
    @@ lazy
         ("************* increasing number_of_disj of "
         ^ Ident.name_of_tvar Arg.name
         ^ "***************");
    ({ param with shp = 1 :: param.shp }, actions @ [ "increase_disj" ])

  let decrease_disj (param, actions) =
    Debug.print
    @@ lazy
         ("************* decreasing number_of_disj of "
         ^ Ident.name_of_tvar Arg.name
         ^ "***************");
    ( { param with shp = (match param.shp with [] -> [] | _ :: shp -> shp) },
      actions @ [ "decrease_disj" ] )

  let increase_conj disj_idx (param, actions) =
    Debug.print
    @@ lazy
         ("************* increasing number_of_conj of "
         ^ Ordinal.string_of (Ordinal.make disj_idx)
         ^ " disjunct of "
         ^ Ident.name_of_tvar Arg.name
         ^ "***************");
    ( {
        param with
        shp =
          List.mapi param.shp ~f:(fun i nc ->
              if i = disj_idx then nc + 1 else nc);
      },
      actions @ [ "increase_conj@" ^ string_of_int disj_idx ] )

  let decrease_conj disj_idx (param, actions) =
    Debug.print
    @@ lazy
         ("************* decreasing number_of_conj of "
         ^ Ordinal.string_of (Ordinal.make disj_idx)
         ^ " disjunct of "
         ^ Ident.name_of_tvar Arg.name
         ^ "***************");
    ( {
        param with
        shp =
          List.mapi param.shp ~f:(fun i nc ->
              if i = disj_idx then max (nc - 1) 0 else nc);
      },
      actions @ [ "decrease_conj@" ^ string_of_int disj_idx ] )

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

  let set_inf_coeff (param, actions) =
    Debug.print
    @@ lazy
         ("************* setting upper_bound_coeff of "
         ^ Ident.name_of_tvar Arg.name
         ^ " to infinity ***************");
    ({ param with ubc = None }, actions @ [ "set_inf_coeff" ])

  let increase_coeff threshold (param, actions) =
    match (param.ubc, threshold) with
    | Some ubc, Some thr when Z.Compare.(ubc >= Z.of_int thr) ->
        set_inf_coeff (param, actions)
    | _, _ ->
        Debug.print
        @@ lazy
             ("************* increasing upper_bound_coeff of "
             ^ Ident.name_of_tvar Arg.name
             ^ "***************");
        ( { param with ubc = Option.map param.ubc ~f:(fun ubc -> Z.(ubc + one)) },
          actions @ [ "increase_coeff" ] )

  let decrease_coeff (param, actions) =
    Debug.print
    @@ lazy
         ("************* decreasing upper_bound_coeff of "
         ^ Ident.name_of_tvar Arg.name
         ^ "***************");
    ( {
        param with
        ubc = Option.map param.ubc ~f:(fun ubc -> Z.(max (ubc - one) zero));
      },
      actions @ [ "decrease_coeff" ] )

  let init_coeff (param, actions) =
    Debug.print
    @@ lazy
         ("************* initializing upper_bound_coeff of "
         ^ Ident.name_of_tvar Arg.name
         ^ "***************");
    ({ param with ubc = init.ubc }, actions @ [ "init_coeff" ])

  let set_inf_const (param, actions) =
    Debug.print
    @@ lazy
         ("************* setting upper_bound_const of "
         ^ Ident.name_of_tvar Arg.name
         ^ " to infinity ***************");
    ({ param with ubd = None }, actions @ [ "set_inf_const" ])

  let increase_const threshold (param, actions) =
    match (param.ubd, threshold) with
    | Some ubd, Some thr when Z.Compare.(ubd >= Z.of_int thr) ->
        set_inf_const (param, actions)
    | _, _ ->
        Debug.print
        @@ lazy
             ("************* increasing upper_bound_const of "
             ^ Ident.name_of_tvar Arg.name
             ^ "***************");
        ( { param with ubd = Option.map param.ubd ~f:(fun ubd -> Z.(ubd + one)) },
          actions @ [ "increase_const" ] )

  let decrease_const (param, actions) =
    Debug.print
    @@ lazy
         ("************* decreasing upper_bound_const of "
         ^ Ident.name_of_tvar Arg.name
         ^ "***************");
    ( {
        param with
        ubd = Option.map param.ubd ~f:(fun ubd -> Z.(max (ubd - one) zero));
      },
      actions @ [ "decrease_const" ] )

  let init_const (param, actions) =
    Debug.print
    @@ lazy
         ("************* initializing upper_bound_const of "
         ^ Ident.name_of_tvar Arg.name
         ^ "***************");
    ({ param with ubd = init.ubd }, actions @ [ "init_const" ])

  let increase_depth_disj_conj (param, actions) =
    if
      List.exists Arg.sorts ~f:(fun s ->
          Term.is_dt_sort s || Term.is_array_sort s)
      && List.fold param.shp ~init:0 ~f:( + ) > Int.pow (param.depth + 1) 3
    then increase_depth @@ init_shape (param, actions)
    else if config.disj_first then
      if Random.bool () (*ToDo*) then increase_disj (param, actions)
      else
        increase_conj
          (Random.int (List.length param.shp) (*ToDo*))
          (param, actions)
    else if Random.bool () (*ToDo*) then
      increase_conj
        (Random.int (List.length param.shp) (*ToDo*))
        (param, actions)
    else increase_disj (param, actions)

  let rec inner param_actions = function
    | [] -> param_actions
    | (DepthDisjConj | Shape) :: labels ->
        inner
          (if config.fix_shape then param_actions
           else increase_depth_disj_conj param_actions)
          labels
    | Coeff :: labels ->
        inner (increase_coeff config.bounds.atom.coeff.unbounded_above param_actions) labels
    | Const :: labels ->
        inner (increase_const config.bounds.atom.const.unbounded_above param_actions) labels
    | Qual :: labels -> inner param_actions (*ToDo*) labels
    | QualDep :: labels -> inner param_actions labels
    | TimeOut :: _labels -> param_actions (* z3 may unexpectedly time out*)
    | _ ->
        (* another template module's label: excluded by the contract of
           [Function.Type.update_with_labels] *)
        assert false

  let coeff_labels = [ Coeff ]
  let const_labels = [ Const ]

  let actions_of labels =
    (snd @@ inner (!param, []) @@ Set.to_list labels) @ [ "end" ]

  let update_with_labels labels =
    param := fst @@ inner (!param, []) @@ Set.to_list labels

  (* called on failure, ignore config.fix_shape *)
  let rl_action labels =
    if not @@ Set.mem labels TimeOut then last_non_timeout_param := !param;
    let rec action param_actions =
      match In_channel.input_line_exn In_channel.stdin with
      | "increase_disj" -> action (increase_disj param_actions)
      | "decrease_disj" -> action (decrease_disj param_actions)
      | "init_shape" -> action (init_shape param_actions)
      | "increase_depth" -> action (increase_depth param_actions)
      | "decrease_depth" -> action (decrease_depth param_actions)
      | "init_depth" -> action (init_depth param_actions)
      | "set_inf_coeff" -> action (set_inf_coeff param_actions)
      | "increase_coeff" -> action (increase_coeff None param_actions)
      | "decrease_coeff" -> action (decrease_coeff param_actions)
      | "init_coeff" -> action (init_coeff param_actions)
      | "set_inf_const" -> action (set_inf_const param_actions)
      | "increase_const" -> action (increase_const None param_actions)
      | "decrease_const" -> action (decrease_const param_actions)
      | "init_const" -> action (init_const param_actions)
      | "restart" -> action (restart param_actions)
      | "revert" -> action (revert param_actions)
      | "end" -> fst param_actions
      | s -> (
          let prefix = "increase_conj@" in
          match String.chop_prefix s ~prefix with
          | Some res -> action (increase_conj (int_of_string res) param_actions)
          | None -> (
              let prefix = "decrease_conj@" in
              match String.chop_prefix s ~prefix with
              | Some res ->
                  action (decrease_conj (int_of_string res) param_actions)
              | None -> failwith ("Unknown action: " ^ s)))
    in
    param := action (!param, [])

  let restart () = param := fst @@ restart (!param, [])
  let update_with_solution _ = failwith "not implemented"
  let sync _thre = assert false
  (*let nd = List.length shp in
    let nc = match List.max_elt ~compare:compare shp with None -> 0 | Some m -> m in
    let mx = max nd nc
           |> max @@ Z.to_int (match ubc with None -> Z.zero | Some n -> n)
           |> max @@ Z.to_int (match ubd with None -> Z.zero | Some n -> n) in
    let mn = mx - thre in
    let param' = (max nd mn), (max nc mn), depth,
               Option.map ubc ~f:(Z.max (Z.of_int mn)),
               Option.map ubd ~f:(Z.max (Z.of_int mn)),
               s in
    param := param'*)

  let _ =
    Debug.print
    @@ lazy
         (sprintf "************* initializing %s ***************"
            (Ident.name_of_tvar Arg.name));
    Debug.print @@ lazy (str_of ())
end
