(* Template for a tagged family of well-founded relations ([Kind.NWF]): one
   unknown per pair of tags [(l, r)] relates a state of tag [l] to a state of
   tag [r] (with shared arguments in front), and all of the family's unknowns
   share one ranking function per tag and one set of shape parameters,
   registered per problem in [shared_info] so that growing one grows them
   all.  An instance says the ranking function of [r] at the destination is
   lexicographically below that of [l] at the source and bounded below, so
   every chain through the family is finite.  Uses the well-founded
   template's configuration. *)
open Core
open Common
open Common.Ext
open Common.Combinator
open Ast
open Ast.LogicOld
open Function

module type ArgType = sig
  val name : Ident.tvar
  val fenv : LogicOld.FunEnv.t
  val id : int option
  val nwf_tag : (Kind.nwf * (Ident.tvar * Ident.tvar)) option
end

open PCSatCommon.VersionSpace

type parameter_update_type +=
  | LexicoPieceConj
  | RFunCoeff
  | RFunConst
  | DiscCoeff
  | DiscConst

type state =
  int
  * int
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
  ( param.np,
    param.ndc,
    param.nl,
    param.depth,
    (* [Z.to_int] is safe: the bounds are the template's configured
       coefficient and constant bounds, grown by one step at a time, never a
       model integer *)
    Option.map ~f:Z.to_int param.ubrc,
    Option.map ~f:Z.to_int param.ubrd,
    Option.map ~f:Z.to_int param.ubdc,
    Option.map ~f:Z.to_int param.ubdd,
    Set.mem labels LexicoPieceConj (* ToDo: this is always true *),
    Set.mem labels RFunCoeff,
    Set.mem labels RFunConst,
    Set.mem labels DiscCoeff,
    Set.mem labels DiscConst,
    Set.mem labels TimeOut )

module Make (Cfg : WFPredicate.Config.ConfigType) (Arg : ArgType) :
  Function.Type = struct
  let config = Cfg.config
  let id = Arg.id

  module Debug =
    Debug.Make ((val Debug.Config.(if config.verbose then enable else disable)))

  let _ = Debug.set_id id

  let nwf, (tag_l, tag_r) =
    match Arg.nwf_tag with
    | Some (nwf, tag) -> (nwf, tag)
    | None -> assert false

  let sorts_shared : Sort.t list =
    List.map nwf.sorts_shared ~f:Logic.ExtTerm.to_old_sort

  let sorts_map : (Ident.tvar, Sort.t list) Hashtbl.Poly.t =
    Hashtbl.Poly.map nwf.sorts_map ~f:(List.map ~f:Logic.ExtTerm.to_old_sort)

  let (param, last_non_timeout_param), (templ, qual_term_map) =
    find_or_add_shared_info (id, nwf.name) ~create:(fun () ->
          let param =
            {
              np = config.number_of_rfun_pieces;
              ndc = config.number_of_disc_conj;
              nl = config.number_of_rfun_lexicos;
              depth = config.term_depth;
              ubrc = Option.map config.bounds.rfun.coeff.initial ~f:Z.of_int;
              ubrd = Option.map config.bounds.rfun.const.initial ~f:Z.of_int;
              ubdc = Option.map config.bounds.disc.coeff.initial ~f:Z.of_int;
              ubdd = Option.map config.bounds.disc.const.initial ~f:Z.of_int;
              ds =
                (match config.bounds.disc.const.seeds with
                | None -> Vocabulary.default_seeds
                | Some ds -> Set.Poly.of_list @@ List.map ds ~f:Z.of_int);
            }
          in
          ( (ref param, ref param),
            Hashtbl.Poly.
              ( NWF (create (), create (), create ()),
                Hashtbl.Poly.map sorts_map ~f:(fun _ ->
                    (Set.Poly.empty, Set.Poly.empty)) ) )
    )

  let rcs, dcs, qds =
    match templ with
    | NWF (rcs, dcs, qds) -> (rcs, dcs, qds)
    | _ -> assert false

  let init =
    {
      np = 1;
      ndc = 0;
      nl = 1;
      depth = 0;
      ubrc = Some Z.one;
      ubrd = Some Z.zero;
      ubdc = Some Z.one;
      ubdd = Some Z.zero;
      ds = Vocabulary.default_seeds;
    }

  let name_of () = Arg.name
  let kind_of () = Kind.str_of (Kind.NWF (nwf, (tag_l, tag_r)))
  let kind = Kind.NWF (nwf, (tag_l, tag_r))
  let flexible = false
  let sorts_of = Hashtbl.Poly.find_exn sorts_map
  let sorts_l = sorts_of tag_l
  let sorts_r = sorts_of tag_r

  let sort_of () =
    Sort.mk_fun @@ sorts_shared @ sorts_l @ sorts_r @ [ T_bool.SBool ]

  let params_shared = LogicOld.sort_env_list_of_sorts ~pre:"" sorts_shared

  let params_left =
    LogicOld.sort_env_list_of_sorts ~pre:"" ~start:(List.length sorts_shared)
      sorts_l

  let params_right =
    LogicOld.sort_env_list_of_sorts ~pre:""
      ~start:(List.length sorts_shared + List.length sorts_l)
      sorts_r

  let params_of () =
    LogicOld.sort_env_list_of_sorts ~pre:"" (sorts_shared @ sorts_l @ sorts_r)

  let show_state ?(config = PCSatCommon.RLConfig.disabled) labels =
    if config.show_num_args then
      Debug.print_stdout
      @@ lazy
           (sprintf "args: %s"
           @@ String.concat_map_list ~sep:"," ~f:(fun (tag, sorts) ->
               sprintf "%s:(%d)" (Ident.name_of_tvar tag) (List.length sorts))
           @@ Hashtbl.Poly.to_alist sorts_map);
    Debug.print_stdout
    @@ lazy
         (sprintf "state of %s: %s" (Ident.name_of_tvar (name_of ()))
         @@ Yojson.Safe.to_string @@ state_to_yojson @@ state_of !param labels);
    Out_channel.flush Out_channel.stdout

  let str_of () =
    sprintf
      ("number of piecewise : %d\n"
     ^^ "number of discriminator conjuncts : %d\n"
     ^^ "number of lexicographic : %d\n" ^^ "depth : %d\n"
     ^^ "upper bound of the sum of the abs of ranking function coefficients : %s\n"
     ^^ "upper bound of the abs of ranking function constant : %s\n"
     ^^ "upper bound of the sum of the abs of discriminator coefficients : %s\n"
     ^^ "upper bound of the abs of discriminator constant : %s\n"
     ^^ "seeds : %s")
      !param.np !param.ndc !param.nl !param.depth
      (match !param.ubrc with None -> "N/A" | Some ubrc -> Z.to_string ubrc)
      (match !param.ubrd with None -> "N/A" | Some ubrd -> Z.to_string ubrd)
      (match !param.ubdc with None -> "N/A" | Some ubdc -> Z.to_string ubdc)
      (match !param.ubdd with None -> "N/A" | Some ubdd -> Z.to_string ubdd)
      (String.concat_map_set ~sep:"," !param.ds ~f:Z.to_string)

  let in_space () = true (* TODO *)
  let adjust_quals_terms = Vocabulary.Adjust.identity

  let update_hspace hspace =
    Vocabulary.complete ~fenv:Arg.fenv !param.depth hspace

  let last_cert : Templ.kind_cert_templ option ref = ref None
  let reads_generated_qualifiers () = true

  let reads_learned_qualifiers () = true

  let kind_cert_template () = Option.map !last_cert ~f:List.return

  let gen_template ~ucore:_ (hspace : HypSpace.hspace) =
    let template =
      let quals_x, terms_x = Hashtbl.find_exn qual_term_map tag_l in
      let quals_x = Set.to_list quals_x in
      let terms_x = Set.to_list terms_x in
      let quals_y, terms_y =
        let quals_y, terms_y = Hashtbl.find_exn qual_term_map tag_r in
        let quals_y = Set.to_list quals_y in
        let terms_y = Set.to_list terms_y in
        let ren =
          ren_of_sort_env_list
            (LogicOld.sort_env_list_of_sorts ~pre:""
               ~start:(List.length sorts_shared) sorts_r)
            (LogicOld.sort_env_list_of_sorts ~pre:""
               ~start:(List.length sorts_shared + List.length sorts_l)
               sorts_r)
        in
        ( List.map quals_y ~f:(Formula.rename ren),
          List.map terms_y ~f:(Term.rename ren) )
      in
      Templ.gen_simplified_nwf_predicate ~print:Debug.print
        (*config.use_ifte*)
        (rcs, dcs, qds)
        {
          consts = Set.to_list hspace.consts;
          terms = [] (*Set.to_list hspace.terms*);
          quals = [] (*Set.to_list hspace.quals*);
          shp = List.init !param.np ~f:(fun _ -> !param.ndc);
          nl = !param.nl;
          ubrc = !param.ubrc;
          ubrd = !param.ubrd;
          ubdc = !param.ubdc;
          ubdd = !param.ubdd;
          ds = !param.ds;
        }
        {
          extra_terms = config.ranking_extra_terms;
          norm_type = config.norm_type;
          lbrc = Option.map config.bounds.rfun.coeff.lower ~f:Z.of_int;
          lbdc = Option.map config.bounds.disc.coeff.lower ~f:Z.of_int;
          berc = Option.map config.bounds.rfun.coeff.per_coefficient ~f:Z.of_int;
          bedc = Option.map config.bounds.disc.coeff.per_coefficient ~f:Z.of_int;
        }
        (params_shared, tag_l, params_left, tag_r, params_right)
        (quals_x, terms_x) (quals_y, terms_y)
    in
    last_cert := Some template.Templ.cert;
    Debug.print
    @@ lazy
         (sprintf "[%s] predicate template:\n  %s"
            (Ident.name_of_tvar Arg.name)
            (Formula.str_of template.pred));
    Debug.print
    @@ lazy
         (sprintf "[%s] rfun_selectors_bounds:\n  %s"
            (Ident.name_of_tvar Arg.name)
            (Formula.str_of template.rfun_selectors_bounds));
    Debug.print
    @@ lazy
         (sprintf "[%s] rfun_coeffs_bounds:\n  %s"
            (Ident.name_of_tvar Arg.name)
            (Formula.str_of template.rfun_coeffs_bounds));
    Debug.print
    @@ lazy
         (sprintf "[%s] rfun_const_bounds:\n  %s"
            (Ident.name_of_tvar Arg.name)
            (Formula.str_of template.rfun_const_bounds));
    Debug.print
    @@ lazy
         (sprintf "[%s] disc_coeffs_bounds:\n  %s"
            (Ident.name_of_tvar Arg.name)
            (Formula.str_of template.disc_coeffs_bounds));
    Debug.print
    @@ lazy
         (sprintf "[%s] disc_const_bounds:\n  %s"
            (Ident.name_of_tvar Arg.name)
            (Formula.str_of template.disc_const_bounds));
    let pred =
      Logic.(Term.mk_lambda (of_old_sort_env_list hspace.params))
      @@ Logic.ExtTerm.of_old_formula template.pred
    in
    ( (LexicoPieceConj, pred),
      [
        ( false,
          RFunCoeff,
          Logic.ExtTerm.of_old_formula template.rfun_coeffs_bounds );
        ( false,
          RFunConst,
          Logic.ExtTerm.of_old_formula template.rfun_const_bounds );
        ( false,
          DiscCoeff,
          Logic.ExtTerm.of_old_formula template.disc_coeffs_bounds );
        ( false,
          DiscConst,
          Logic.ExtTerm.of_old_formula template.disc_const_bounds );
        ( true,
          LexicoPieceConj,
          Logic.ExtTerm.of_old_formula template.rfun_selectors_bounds );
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

  let revert (_param, actions) =
    Debug.print
    @@ lazy
         ("************* reverting "
         ^ Ident.name_of_tvar Arg.name
         ^ "***************");
    (!last_non_timeout_param, actions @ [ "revert" ])

  let increase_rfun_pieces (param, actions) =
    Debug.print
    @@ lazy
         ("************* increasing number_of_rfun_pieces of "
         ^ Ident.name_of_tvar Arg.name
         ^ "***************");
    ({ param with np = param.np + 1 }, actions @ [ "increase_rfun_pieces" ])

  let decrease_rfun_pieces (param, actions) =
    Debug.print
    @@ lazy
         ("************* decreasing number_of_rfun_pieces of "
         ^ Ident.name_of_tvar Arg.name
         ^ "***************");
    ( { param with np = max (param.np - 1) 0 },
      actions @ [ "decrease_rfun_pieces" ] )

  let init_rfun_pieces (param, actions) =
    Debug.print
    @@ lazy
         ("************* initializing number_of_rfun_pieces of "
         ^ Ident.name_of_tvar Arg.name
         ^ "***************");
    ({ param with np = init.np }, actions @ [ "init_rfun_pieces" ])

  let increase_disc_conj (param, actions) =
    Debug.print
    @@ lazy
         ("************* increasing number_of_disc_conj of "
         ^ Ident.name_of_tvar Arg.name
         ^ "***************");
    ({ param with ndc = param.ndc + 1 }, actions @ [ "increase_disc_conj" ])

  let decrease_disc_conj (param, actions) =
    Debug.print
    @@ lazy
         ("************* decreasing number_of_disc_conj of "
         ^ Ident.name_of_tvar Arg.name
         ^ "***************");
    ( { param with ndc = max (param.ndc - 1) 0 },
      actions @ [ "decrease_disc_conj" ] )

  let init_disc_conj (param, actions) =
    Debug.print
    @@ lazy
         ("************* initializing number_of_disc_conj of "
         ^ Ident.name_of_tvar Arg.name
         ^ "***************");
    ({ param with ndc = init.ndc }, actions @ [ "init_disc_conj" ])

  let increase_rfun_lexicos (param, actions) =
    Debug.print
    @@ lazy
         ("************* increasing number_of_rfun_lexicos of "
         ^ Ident.name_of_tvar Arg.name
         ^ "***************");
    ({ param with nl = param.nl + 1 }, actions @ [ "increase_rfun_lexicos" ])

  let decrease_rfun_lexicos (param, actions) =
    Debug.print
    @@ lazy
         ("************* decreasing number_of_rfun_lexicos of "
         ^ Ident.name_of_tvar Arg.name
         ^ "***************");
    ( { param with nl = max (param.nl - 1) 0 },
      actions @ [ "decrease_rfun_lexicos" ] )

  let init_rfun_lexicos (param, actions) =
    Debug.print
    @@ lazy
         ("************* initializing number_of_rfun_lexicos of "
         ^ Ident.name_of_tvar Arg.name
         ^ "***************");
    ({ param with nl = init.nl }, actions @ [ "init_rfun_lexicos" ])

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

  let set_inf_rfun_coeff (param, actions) =
    Debug.print
    @@ lazy
         ("************* setting upper_bound_rfun_coeff of "
         ^ Ident.name_of_tvar Arg.name
         ^ " to infinity ***************");
    ({ param with ubrc = None }, actions @ [ "set_inf_rfun_coeff" ])

  let increase_rfun_coeff threshold (param, actions) =
    match (param.ubrc, threshold) with
    | Some ubrc, Some thr when Z.Compare.(ubrc >= Z.of_int thr) ->
        set_inf_rfun_coeff (param, actions)
    | _, _ ->
        Debug.print
        @@ lazy
             ("************* increasing upper_bound_rfun_coeff of "
             ^ Ident.name_of_tvar Arg.name
             ^ "***************");
        ( {
            param with
            ubrc = Option.map param.ubrc ~f:(fun ubrc -> Z.(ubrc + one));
          },
          actions @ [ "increase_rfun_coeff" ] )

  let decrease_rfun_coeff (param, actions) =
    Debug.print
    @@ lazy
         ("************* decreasing upper_bound_rfun_coeff of "
         ^ Ident.name_of_tvar Arg.name
         ^ "***************");
    ( {
        param with
        ubrc = Option.map param.ubrc ~f:(fun ubrc -> Z.(max (ubrc - one) zero));
      },
      actions @ [ "decrease_rfun_coeff" ] )

  let init_rfun_coeff (param, actions) =
    Debug.print
    @@ lazy
         ("************* initializing upper_bound_rfun_coeff of "
         ^ Ident.name_of_tvar Arg.name
         ^ "***************");
    ({ param with ubrc = init.ubrc }, actions @ [ "init_rfun_coeff" ])

  let set_inf_rfun_const (param, actions) =
    Debug.print
    @@ lazy
         ("************* setting upper_bound_rfun_const of "
         ^ Ident.name_of_tvar Arg.name
         ^ " to infinity ***************");
    ({ param with ubrd = None }, actions @ [ "set_inf_rfun_const" ])

  let increase_rfun_const threshold (param, actions) =
    match (param.ubrd, threshold) with
    | Some ubrd, Some thr when Z.Compare.(ubrd >= Z.of_int thr) ->
        set_inf_rfun_const (param, actions)
    | _, _ ->
        Debug.print
        @@ lazy
             ("************* increasing upper_bound_rfun_const of "
             ^ Ident.name_of_tvar Arg.name
             ^ "***************");
        ( {
            param with
            ubrd = Option.map param.ubrd ~f:(fun ubrd -> Z.(ubrd + one));
          },
          actions @ [ "increase_rfun_const" ] )

  let decrease_rfun_const (param, actions) =
    Debug.print
    @@ lazy
         ("************* decreasing upper_bound_rfun_const of "
         ^ Ident.name_of_tvar Arg.name
         ^ "***************");
    ( {
        param with
        ubrd = Option.map param.ubrd ~f:(fun ubrd -> Z.(max (ubrd - one) zero));
      },
      actions @ [ "decrease_rfun_const" ] )

  let init_rfun_const (param, actions) =
    Debug.print
    @@ lazy
         ("************* initializing upper_bound_rfun_const of "
         ^ Ident.name_of_tvar Arg.name
         ^ "***************");
    ({ param with ubrd = init.ubrd }, actions @ [ "init_rfun_const" ])

  let set_inf_disc_coeff (param, actions) =
    Debug.print
    @@ lazy
         ("************* setting upper_bound_disc_coeff of "
         ^ Ident.name_of_tvar Arg.name
         ^ " to infinity ***************");
    ({ param with ubdc = None }, actions @ [ "set_inf_disc_coeff" ])

  let increase_disc_coeff threshold (param, actions) =
    match (param.ubdc, threshold) with
    | Some ubdc, Some thr when Z.Compare.(ubdc >= Z.of_int thr) ->
        set_inf_disc_coeff (param, actions)
    | _, _ ->
        Debug.print
        @@ lazy
             ("************* increasing upper_bound_disc_coeff of "
             ^ Ident.name_of_tvar Arg.name
             ^ "***************");
        ( {
            param with
            ubdc = Option.map param.ubdc ~f:(fun ubdc -> Z.(ubdc + one));
          },
          actions @ [ "increase_disc_coeff" ] )

  let decrease_disc_coeff (param, actions) =
    Debug.print
    @@ lazy
         ("************* decreasing upper_bound_disc_coeff of "
         ^ Ident.name_of_tvar Arg.name
         ^ "***************");
    ( {
        param with
        ubdc = Option.map param.ubdc ~f:(fun ubdc -> Z.(max (ubdc - one) zero));
      },
      actions @ [ "decrease_disc_coeff" ] )

  let init_disc_coeff (param, actions) =
    Debug.print
    @@ lazy
         ("************* initializing upper_bound_disc_coeff of "
         ^ Ident.name_of_tvar Arg.name
         ^ "***************");
    ({ param with ubdc = init.ubdc }, actions @ [ "init_disc_coeff" ])

  let set_inf_disc_const (param, actions) =
    Debug.print
    @@ lazy
         ("************* setting upper_bound_disc_const of "
         ^ Ident.name_of_tvar Arg.name
         ^ " to infinity ***************");
    ({ param with ubdd = None }, actions @ [ "set_inf_disc_const" ])

  let increase_disc_const threshold (param, actions) =
    match (param.ubdd, threshold) with
    | Some ubdd, Some thr when Z.Compare.(ubdd >= Z.of_int thr) ->
        set_inf_disc_const (param, actions)
    | _, _ ->
        Debug.print
        @@ lazy
             ("************* increasing upper_bound_disc_const of "
             ^ Ident.name_of_tvar Arg.name
             ^ "***************");
        ( {
            param with
            ubdd = Option.map param.ubdd ~f:(fun ubdd -> Z.(ubdd + one));
          },
          actions @ [ "increase_disc_const" ] )

  let decrease_disc_const (param, actions) =
    Debug.print
    @@ lazy
         ("************* decreasing upper_bound_disc_const of "
         ^ Ident.name_of_tvar Arg.name
         ^ "***************");
    ( {
        param with
        ubdd = Option.map param.ubdd ~f:(fun ubdd -> Z.(max (ubdd - one) zero));
      },
      actions @ [ "decrease_disc_const" ] )

  let init_disc_const (param, actions) =
    Debug.print
    @@ lazy
         ("************* initializing upper_bound_disc_const of "
         ^ Ident.name_of_tvar Arg.name
         ^ "***************");
    ({ param with ubdd = init.ubdd }, actions @ [ "init_disc_const" ])

  let diagonal_step (param, actions) =
    if param.nl <= 1 && param.np <= 1 then
      increase_disc_conj @@ increase_rfun_pieces
      @@ increase_rfun_lexicos (param, actions)
    else
      (if param.nl >= 3 * (param.depth + 1) then increase_depth else Fn.id)
      @@ (if param.nl >= 2 * param.np then
            increase_rfun_pieces >> increase_disc_conj
          else Fn.id)
      @@ increase_rfun_lexicos (param, actions)

  (* moves to the shape [(nl, np, ndc, depth)] by single-step actions *)
  let move_shape (nl, np, ndc, depth) ((param, _) as pa) =
    let open WFPredicate.ShapeGrowth in
    pa
    |> move ~inc:increase_rfun_lexicos ~dec:decrease_rfun_lexicos param.nl nl
    |> move ~inc:increase_rfun_pieces ~dec:decrease_rfun_pieces param.np np
    |> move ~inc:increase_disc_conj ~dec:decrease_disc_conj param.ndc ndc
    |> move ~inc:increase_depth ~dec:decrease_depth param.depth depth

  let cost_step ~lexicos_first ((param, _) as pa) =
    let nl, np =
      WFPredicate.ShapeGrowth.next_by_cost ~lexicos_first
        ~nl0:config.number_of_rfun_lexicos ~np0:config.number_of_rfun_pieces
        (param.nl, param.np)
    in
    move_shape
      ( nl,
        np,
        WFPredicate.ShapeGrowth.disc_conj_for ~ndc0:config.number_of_disc_conj
          ~np0:config.number_of_rfun_pieces np,
        WFPredicate.ShapeGrowth.depth_for ~depth0:config.term_depth
          ~cur_depth:param.depth nl )
      pa

  (* one shape for the whole family: the most real-sorted coordinates any
     of its heads has *)
  let orthant_pieces =
    Hashtbl.Poly.fold sorts_map ~init:None ~f:(fun ~key:_ ~data acc ->
        match (WFPredicate.ShapeGrowth.orthant_pieces data, acc) with
        | Some n, Some m -> Some (Int.max n m)
        | Some n, None | None, Some n -> Some n
        | None, None -> None)

  (* act census: a family over real-sorted coordinates exists, so the
     orthant growth can act on it at its first shape failure *)
  let () =
    if Common.ActCensus.on () && Option.is_some orthant_pieces then
      Common.ActCensus.note "shape_growth(real_template)"

  let increase_lexico_piece_conj ((param, _) as pa) =
    (* act census: the first growth of a real-sorted family is decided *)
    (if Common.ActCensus.on () then
       match orthant_pieces with
       | Some n when param.nl <= 1 && param.np <= 1 && n > param.np ->
           Common.ActCensus.note "shape_growth(reached)"
       | _ -> ());
    match config.shape_growth with
    | Diagonal -> diagonal_step pa
    | Cost_ordered_lexicos_first -> cost_step ~lexicos_first:true pa
    | Cost_ordered_pieces_first -> cost_step ~lexicos_first:false pa
    | Orthant_pieces -> (
        match orthant_pieces with
        | Some n when param.nl <= 1 && param.np <= 1 && n > param.np ->
            (* act census: report that the orthant growth acted *)
            Common.ActCensus.note "shape_growth(orthant_pieces)";
            Debug.print
            @@ lazy
                 (sprintf "************* orthant pieces for %s: %d pieces"
                    (Ident.name_of_tvar Arg.name)
                    n);
            move_shape (param.nl, n, param.ndc, param.depth) pa
        | _ -> diagonal_step pa)

  let rec inner param_actions = function
    | [] -> param_actions
    | (LexicoPieceConj | Shape) :: labels ->
        inner
          (if config.fix_shape then param_actions
           else increase_lexico_piece_conj param_actions)
          labels
    | RFunCoeff :: labels ->
        inner
          (increase_rfun_coeff config.bounds.rfun.coeff.unbounded_above param_actions)
          labels
    | RFunConst :: labels ->
        inner
          (increase_rfun_const config.bounds.rfun.const.unbounded_above param_actions)
          labels
    | DiscCoeff :: labels ->
        inner
          (increase_disc_coeff config.bounds.disc.coeff.unbounded_above param_actions)
          labels
    | DiscConst :: labels ->
        inner
          (increase_disc_const config.bounds.disc.const.unbounded_above param_actions)
          labels
    | TimeOut :: _labels -> param_actions (* z3 may unexpectedly time out*)
    | QualDep :: labels -> inner param_actions labels
    | _ ->
        (* another template module's label: excluded by the contract of
           [Function.Type.update_with_labels] *)
        assert false

  let coeff_labels = [ RFunCoeff; DiscCoeff ]
  let const_labels = [ RFunConst; DiscConst ]

  let actions_of labels =
    (snd @@ inner (!param, []) @@ Set.to_list labels) @ [ "end" ]

  let update_with_labels labels =
    param := fst @@ inner (!param, []) @@ Set.to_list labels

  (* called on failure, ignore config.fix_shape *)
  let rl_action labels =
    if not @@ Set.mem labels TimeOut then last_non_timeout_param := !param;
    let rec action param_actions =
      match In_channel.input_line_exn In_channel.stdin with
      | "increase_rfun_lexicos" -> action (increase_rfun_lexicos param_actions)
      | "decrease_rfun_lexicos" -> action (decrease_rfun_lexicos param_actions)
      | "init_rfun_lexicos" -> action (init_rfun_lexicos param_actions)
      | "increase_rfun_pieces" -> action (increase_rfun_pieces param_actions)
      | "decrease_rfun_pieces" -> action (decrease_rfun_pieces param_actions)
      | "init_rfun_pieces" -> action (init_rfun_pieces param_actions)
      | "increase_disc_conj" -> action (increase_disc_conj param_actions)
      | "decrease_disc_conj" -> action (decrease_disc_conj param_actions)
      | "init_disc_conj" -> action (init_disc_conj param_actions)
      | "increase_depth" -> action (increase_depth param_actions)
      | "decrease_depth" -> action (decrease_depth param_actions)
      | "init_depth" -> action (init_depth param_actions)
      | "set_inf_rfun_coeff" -> action (set_inf_rfun_coeff param_actions)
      | "increase_rfun_coeff" -> action (increase_rfun_coeff None param_actions)
      | "decrease_rfun_coeff" -> action (decrease_rfun_coeff param_actions)
      | "init_rfun_coeff" -> action (init_rfun_coeff param_actions)
      | "set_inf_rfun_const" -> action (set_inf_rfun_const param_actions)
      | "increase_rfun_const" -> action (increase_rfun_const None param_actions)
      | "decrease_rfun_const" -> action (decrease_rfun_const param_actions)
      | "init_rfun_const" -> action (init_rfun_const param_actions)
      | "set_inf_disc_coeff" -> action (set_inf_disc_coeff param_actions)
      | "increase_disc_coeff" -> action (increase_disc_coeff None param_actions)
      | "decrease_disc_coeff" -> action (decrease_disc_coeff param_actions)
      | "init_disc_coeff" -> action (init_disc_coeff param_actions)
      | "set_inf_disc_const" -> action (set_inf_disc_const param_actions)
      | "increase_disc_const" -> action (increase_disc_const None param_actions)
      | "decrease_disc_const" -> action (decrease_disc_const param_actions)
      | "init_disc_const" -> action (init_disc_const param_actions)
      | "restart" -> action (restart param_actions)
      | "revert" -> action (revert param_actions)
      | "end" -> fst param_actions
      | s -> failwith ("Unknown action: " ^ s)
    in
    param := action (!param, [])

  let restart () = param := fst @@ restart (!param, [])
  let update_with_solution _ = assert false
  let sync _thre = assert false
  (*let np, ndc, nl, depth, ubrc, ubrd, ubdc, ubdd, ds = !param in
    let mx = max nl np
           |> max @@ Z.to_int (match ubrc with None -> Z.zero | Some n -> n)
           |> max @@ Z.to_int (match ubrd with None -> Z.zero | Some n -> n)
           |> max ndc
           |> max @@ Z.to_int (match ubdc with None -> Z.zero | Some n -> n)
           |> max @@ Z.to_int (match ubdd with None -> Z.zero | Some n -> n) in
    let mn = mx - thre in
    let param' = (max np mn), (max ndc mn), (max nl mn), (max depth mn),
               Option.map ubrc ~f:(Z.max (Z.of_int mn)),
               Option.map ubrd ~f:(Z.max (Z.of_int mn)),
               Option.map ubdc ~f:(Z.max (Z.of_int mn)),
               Option.map ubdd ~f:(Z.max (Z.of_int mn)),
               ds in
    param := param'*)

  let _ =
    Debug.print
    @@ lazy
         (sprintf "************* initializing %s ***************"
            (Ident.name_of_tvar Arg.name));
    Debug.print @@ lazy (str_of ())
end
