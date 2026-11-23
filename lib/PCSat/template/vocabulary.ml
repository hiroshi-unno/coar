open Core
open Common.Ext
open Ast
open Ast.LogicOld

(* The vocabulary of PCSat's templates: the one module through which a
   template obtains the qualifiers, terms and constants it builds over.

   A template's hypothesis space is assembled from named sources, each a
   function below with its own contract:

   - [Constants]: the literals a set of formulas offers, and the absolute
     values of the integer literals of a whole problem;
   - [Terms]: the compound terms the qualifier learning fits atoms over;
   - [Adjust]: the per-template adjustment of the extracted qualifiers and
     terms before the first hypothesis space (affine extraction of a result
     term, the well-founded split, the parity side filter, or nothing);
   - [complete]: the families every update of a hypothesis space adds over
     the parameters and the reached terms (moduli, affine comparisons,
     array/sequence/datatype reads and their equalities, Boolean,
     bit-vector and floating-point classification atoms);
   - [default_seeds]: the constant seeds a template's bounds use when its
     configuration names none.

   The qualifiers the generator extracts from the clauses
   ([QualifierGenerator]) and those learned from unsatisfiable cores are the
   other two sources; both are made elsewhere and enter through the same
   hypothesis-space record.  Every literal value a source treats specially is
   a named value here, so that what is enumerated is read in one place. *)

(** {1 Constants} *)

(** Integer, real and bit-vector literals that [Constants.of_formulas] never
    offers: a template's affine part already has them as a zero, a unit
    coefficient or a negation. *)
let trivial_int_constants = [ Z.zero; Z.one; Z.minus_one ]

let trivial_real_constants = [ Q.zero; Q.one; Q.minus_one ]

(** the bit-vector values of width [bits] that are not offered: 0, 1 and the
    two's-complement -1 *)
let trivial_bv_constants bits = [ Z.zero; Z.one; Common.Util.bvneg bits Z.one ]

(** The constant seeds of a template's bounds when its configuration states
    none: the constant part of an affine expression or condition is searched
    around these values. *)
let default_seeds = Set.Poly.singleton Z.zero

module Constants = struct
  (** [of_formulas phis]: the constants the formulas [phis] offer a
      hypothesis space.  Guarantees: each integer, real and bit-vector literal
      occurring in [phis] that is not trivial ([trivial_*_constants]) is in
      the result together with its negation (for a bit-vector, the
      two's-complement negation at its width), and each string literal is in
      it; nothing else is.  Depends on [phis] only. *)
  let of_formulas phis =
    Set.concat_map ~f:(function
      | T_int.Int n
        when not (List.mem trivial_int_constants n ~equal:Z.equal) ->
          Set.Poly.of_list [ T_int.mk_int n; T_int.mk_int Z.(-n) ]
      | T_real.Real r
        when not (List.mem trivial_real_constants r ~equal:Q.equal) ->
          Set.Poly.of_list [ T_real.mk_real r; T_real.mk_real Q.(-r) ]
      | T_bv.BVNum (size, i)
        when let bits = T_bv.bits_of size in
             not (List.mem (trivial_bv_constants bits) i ~equal:Z.equal) ->
          Set.Poly.of_list
            [
              T_bv.mk_bvnum ~size i;
              T_bv.mk_bvnum ~size (Common.Util.bvneg (T_bv.bits_of size) i);
            ]
      | T_string.StrConst _ as fsym ->
          Set.Poly.singleton (Term.mk_fsym_app fsym [])
      | _ -> Set.Poly.empty (*ToDo*))
    @@ Set.concat_map ~f:Formula.funsyms_of phis

  (** [strings_of phis]: every string literal occurring in [phis], as a
      term; offered to every unknown whatever its constants are read from. *)
  let strings_of phis =
    Set.concat_map phis ~f:(fun phi ->
        Set.Poly.filter_map (Formula.funsyms_of phi) ~f:(function
          | T_string.StrConst _ as fsym -> Some (Term.mk_fsym_app fsym [])
          | _ -> None))

  (** [abs_ints_of phis]: the absolute value of every integer literal
      occurring in [phis], including those inside the arguments of a
      predicate application, where no extracted qualifier sees them.  The
      absolute value because normalisation moves a bound to one side:
      [x >= 11] is stored as [0 <= -11 + x].  Duplicate-free. *)
  let abs_ints_of phis =
    Set.to_list
    @@ Set.concat_map phis ~f:(fun phi ->
           Set.Poly.filter_map (Formula.funsyms_of phi) ~f:(function
             | T_int.Int n -> Some (T_int.mk_int (Z.abs n))
             | _ -> None))
end

(** {1 Terms} *)

module Terms = struct
  (** [compound_of ~mention_param ~params phis]: the compound non-Boolean
      terms occurring at top level in the qualifiers [phis] -- [len(s)] and
      [i + 1] of [i + 1 <= len(s)] -- and, under [mention_param], only those
      mentioning a variable of [params].  A term mentioning no parameter takes
      one value at every example and separates none of them. *)
  let compound_of ~mention_param ~(params : sort_env_list) phis =
    let param_vs = Set.Poly.of_list @@ List.map params ~f:fst in
    Set.filter ~f:(fun t ->
        Fn.non Term.is_bool_sort (Term.sort_of t)
        && Term.is_compound (*ToDo*) t
        && ((not mention_param)
           || not (Set.are_disjoint (Term.tvs_of t) param_vs)))
    @@ Set.concat_map phis ~f:Formula.terms_of

  (** [bound max_terms ts]: [ts] when [max_terms] is [None] or not exceeded;
      otherwise the [n] smallest terms of [ts] by AST size, ties broken by
      their printed form, so the choice does not depend on a set's order. *)
  let bound max_terms ts =
    match max_terms with
    | Some n when Set.length ts > n ->
        Set.Poly.of_list
        @@ List.take
             (List.sort (Set.to_list ts) ~compare:(fun t1 t2 ->
                  let c = Int.compare (Term.ast_size t1) (Term.ast_size t2) in
                  if c <> 0 then c
                  else String.compare (Term.str_of t1) (Term.str_of t2)))
             n
    | _ -> ts
end

(** {1 Adjustments} *)

module Adjust = struct
  type t =
    Formula.t Set.Poly.t * Term.t Set.Poly.t ->
    Formula.t Set.Poly.t * Term.t Set.Poly.t

  (** keeps the extracted qualifiers and terms as they are *)
  let identity : t = Fn.id

  (** [affine_extraction ~skip_non_numeric ~exact_affine_coeff ~qelim
      ~params ~term_params]: for a template whose last parameter of [params]
      is a result, the qualifiers that remain once each qualifier solved for
      the result has given its solution as a term
      ([Qual.extract_terms_from_quals], which asks [qelim] where the atom is
      not affine in the result), with those solution terms added to the
      extracted terms over [term_params] only (a term over another variable
      is dropped). *)
  let affine_extraction ?(skip_non_numeric = false) ~exact_affine_coeff ~qelim
      ~params ~term_params : t =
   fun (quals, terms) ->
    let quals', terms' =
      Qual.extract_terms_from_quals ~skip_non_numeric ~exact_affine_coeff
        ~qelim params quals
    in
    (quals', Set.union terms' (Templ.terms_over_set terms term_params))

  (** [wf_extraction ~qelim ~params]: for a relation over [params] = [x; y]
      split in two halves, the qualifiers and terms over [x] alone or over
      [y] alone renamed to [x] ([Qual.extract_wf_terms_from_quals_terms]). *)
  let wf_extraction ~qelim ~params : t =
    let params_x, params_y = List.split_n params (List.length params / 2) in
    Qual.extract_wf_terms_from_quals_terms ~qelim params_x params_y

  (** [side_filter sides]: the non-ground qualifiers whose free variables all
      lie among the variables of one of [sides]; the terms unchanged. *)
  let side_filter (sides : sort_env_list list) : t =
   fun (quals, terms) ->
    ( Set.Poly.filter_map quals ~f:(fun phi ->
          if Formula.is_ground phi then None
          else
            let fvs = Formula.fvs_of phi in
            if
              List.exists sides ~f:(fun side ->
                  Set.is_subset fvs
                    ~of_:(Set.Poly.of_list @@ List.map ~f:fst side))
            then Some phi
            else None),
      terms )
end

(** {1 Completion} *)

(** [complete ~fenv depth hspace]: [hspace] with the families every update
    adds over its parameters, its terms and the reached terms up to term-map
    depth [depth] ([HypSpace.qualifiers_of], whose optional arguments switch
    the families that are not always on).  The qualifiers are returned in
    their normal form. *)
let complete = HypSpace.qualifiers_of

(** whether the flexible predicate template adds the parity qualifiers
    [x mod 2 = 0] of its integer parameters: always, as it has since it was
    written *)
let flex_mod2_quals = true

(** whether the array template adds the half- and quarter-width range
    qualifiers of its bit-vector parameters: always *)
let arrays_bv_quals = true

(** {1 The hypothesis-space dump} *)

(* The hypothesis-space dump: a diagnostic that writes, for every unknown and
   every hypothesis-space update, the qualifiers, terms and constants its
   template is given, so that two builds can be compared on what they
   enumerate rather than on the verdicts the enumeration leads to.

   Off unless the environment variable [COAR_HSPACE_DUMP] names a directory.
   Each process writes its own file there, named by a digest of its command
   line (the binary's own path left out, and every argument that names a
   readable file replaced by the digest of the file's contents, so that two
   binaries run on the same temporary configuration agree) and by its process
   id, since a forked copy of the solver keeps writing after the fork.  A
   block reads

     #hspace <pvar> <round>
     P <parameter list>
     Q <qualifier>      (one line each, sorted)
     T <term>
     C <constant>
     #end

   where <round> counts the updates of that unknown's space in this solve
   (from 1).  The lines are sorted, so a block is a function of the three sets
   and not of the order a [Set.Poly] keeps them in.  Writing a block changes
   nothing the solver reads. *)

let dump_dir () = Sys.getenv "COAR_HSPACE_DUMP"
let dump_mutex = Stdlib.Mutex.create ()

(* the open dump file, with the process id it was opened by *)
let dump_channel : (Pid.t * Out_channel.t) option ref =
  (* global-ok: one dump file per process, guarded by [dump_mutex] *)
  ref None

let command_key () =
  let arg_key a =
    match Core_unix.access a [ `Read ] with
    | Ok () when Sys_unix.is_file_exn ~follow_symlinks:true a -> (
        try "@" ^ Md5.to_hex (Md5.digest_file_blocking a)
        with exn_ when not (Common.Timer.is_async exn_) -> a)
    | _ -> a
  in
  let args =
    match Array.to_list (Sys.get_argv ()) with [] -> [] | _ :: args -> args
  in
  Md5.to_hex (Md5.digest_string (String.concat ~sep:"\000" (List.map args ~f:arg_key)))

let channel_of dir =
  let pid = Core_unix.getpid () in
  match !dump_channel with
  | Some (pid', oc) when Pid.equal pid pid' -> oc
  | _ ->
      let path =
        sprintf "%s/hspace.%s.%d" dir (command_key ()) (Pid.to_int pid)
      in
      let oc = Out_channel.create ~append:true path in
      dump_channel := Some (pid, oc);
      oc

let enabled () = Option.is_some (dump_dir ())

let dump_hspace ~name ~round (h : HypSpace.hspace) =
  match dump_dir () with
  | None -> ()
  | Some dir ->
      let lines tag xs =
        List.map ~f:(fun s -> tag ^ " " ^ String.substr_replace_all s ~pattern:"\n" ~with_:" ")
        @@ List.sort ~compare:String.compare xs
      in
      let block =
        String.concat ~sep:"\n"
        @@ [ sprintf "#hspace %s %d" name round;
             "P " ^ str_of_sort_env_list Term.str_of_sort h.params ]
        @ lines "Q" (List.map ~f:Formula.str_of (Set.to_list h.quals))
        @ lines "T" (List.map ~f:Term.str_of (Set.to_list h.terms))
        @ lines "C" (List.map ~f:Term.str_of (Set.to_list h.consts))
        @ [ "#end\n" ]
      in
      Stdlib.Mutex.protect dump_mutex (fun () ->
          let oc = channel_of dir in
          Out_channel.output_string oc block;
          Out_channel.flush oc)
