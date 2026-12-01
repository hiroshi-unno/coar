open Core
open Common
open Common.Ext
open Common.Combinator
open Ast
open Ast.LogicOld

(* [Term.occur_times x t], [Atom.occur_times] and [Formula.occur_times] for
   every variable [x] at once, in one traversal: the table maps each variable
   that occurs to the count those functions give it.  A use of a let-bound
   variable [v] counts once for [v] and contributes the counts of [v]'s
   definition for every other variable, as there.  Asking the one-variable
   functions once per variable of a clause costs the variables times the
   clause's size, which on a resolvent of tens of thousands of nodes and
   thousands of variables was most of the time of argument reduction.
   Like them it assumes let-bound names are distinct, and refuses [LetRec].

   Counts saturate at [max_int] where those functions wrap.  A count through
   a nest of [let]s is a count of the expansion: each use of [v] adds all of
   [v]'s definition's counts, so the counts grow as the product of the uses
   along the nest, and a transition relation written as a chain of a few
   hundred [let]s (a word-level hardware model) passes [max_int].  A wrapped
   count is any value, negative or 1 included, and the filters below read
   [count <= 1] as "the argument is a fresh variable": an argument the
   relation reads was erased, the reduced predicate let its value change
   freely between steps, and a safe system acquired a counterexample.  Below
   [max_int] the counts are exact, and every reader asks only [> 1] or
   [<> 0], which a saturated count answers as the exact one would. *)
module OccurCounts = struct
  let bump tbl x c =
    Hashtbl.Poly.update tbl x ~f:(function
      | None -> c
      | Some c' -> Evaluator.sat_add c' c)

  let rec term lets tbl = function
    | Term.Var (tvar, _, _) -> (
        bump tbl tvar 1;
        match Map.Poly.find lets tvar with
        | Some m ->
            Map.Poly.iteri m ~f:(fun ~key ~data ->
                if not (Ident.tvar_equal key tvar) then bump tbl key data)
        | None -> ())
    | Term.FunApp (T_bool.Formula phi, _, _) -> formula lets tbl phi
    | Term.FunApp (_, ts, _) -> List.iter ts ~f:(term lets tbl)
    | Term.LetTerm (var, _, def, body, _) ->
        term (Map.Poly.add_exn lets ~key:var ~data:(of_term lets def)) tbl body

  and of_term lets t =
    let tbl = Hashtbl.Poly.create () in
    term lets tbl t;
    Map.Poly.of_alist_exn (Hashtbl.Poly.to_alist tbl)

  and atom lets tbl = function
    | Atom.True _ | Atom.False _ -> ()
    | Atom.App (_, ts, _) -> List.iter ts ~f:(term lets tbl)

  and formula lets tbl = function
    | Formula.Atom (a, _) -> atom lets tbl a
    | Formula.BinaryOp (_, phi1, phi2, _) ->
        formula lets tbl phi1;
        formula lets tbl phi2
    | Formula.UnaryOp (_, phi1, _) | Formula.Bind (_, _, phi1, _) ->
        formula lets tbl phi1
    | Formula.LetRec _ -> failwith "[occur_times_in_formula]unsupported letrec"
    | Formula.LetFormula (var, _, def, body, _) ->
        formula
          (Map.Poly.add_exn lets ~key:var ~data:(of_term lets def))
          tbl body

  let of_atoms atoms =
    let tbl = Hashtbl.Poly.create () in
    Set.iter atoms ~f:(atom Map.Poly.empty tbl);
    tbl

  let of_formula phi =
    let tbl = Hashtbl.Poly.create () in
    formula Map.Poly.empty tbl phi;
    tbl

  let find tbl x = Option.value ~default:0 (Hashtbl.Poly.find tbl x)
end

(* the reduction's clausal form, read in one pass where a formula is one
   clause already, with the union sort environment converted back once and
   each clause's free variables remembered across clauses by physical
   identity; [false] restores the per-formula [cnf_of], the per-clause
   [reduce_sort_map] and the per-clause conversion, which give the same
   clauses (kept for the differential test of the two) *)
let one_pass_clauses : bool Atomic.t = Atomic.make true

(* what the last run of [drop_constant_args] in this process dropped: each
   reduced unknown's name with the dropped positions, by position in its
   signature before the pass.  An instrument for a census that runs the
   preprocessor and asks afterwards what the pass did; nothing in the solver
   reads it *)
let constant_args_log : (string * int list) list Atomic.t = Atomic.make []

(* the number of reductions, over every instance of [Make], in which keeping
   the sequence arguments changed what was erased (read by a census) *)
let kept_sequence_acts = Atomic.make 0

(* Whether the comparison behind [kept_sequence_acts] is computed: set by the
   property tests that read the counter, and by [COAR_KEPT_SEQUENCE_CENSUS] in
   the environment for a census that reads the event [kept-sequence-arg].
   Off otherwise, because the comparison recomputes the whole reduction a
   second time, its result is discarded and nothing in the solver reads it, so
   skipping it changes no clause, no erasure and no fresh name -- and it was a
   third of the reduction stage on a large clausal-product input (33 of
   104 s). *)
let count_kept_sequence_acts =
  Atomic.make (Option.is_some (Sys.getenv "COAR_KEPT_SEQUENCE_CENSUS"))

module Make (Verbose : Debug.Config.ConfigType) = struct
  module Debug = Debug.Make (Verbose)

  type clause =
    Atom.t Set.Poly.t
    * Atom.t Set.Poly.t
    * Formula.t
    * (Ident.tvar, int) Hashtbl.Poly.t (* ns * ps * phi * tvar_occur_times *)

  type erasure = (Ident.pvar, (int * int) Set.Poly.t) Map.Poly.t
  type direct = RAF | FAR

  let enable = true
  let is_raf = function RAF -> true | _ -> false
  let is_far = function FAR -> true | _ -> false
  let str_of_atoms = String.concat_map_set ~sep:", " ~f:Atom.str_of

  let str_of_clause ((ns, ps, phi, _) : clause) =
    sprintf "%s <- %s, %s" (str_of_atoms ps) (str_of_atoms ns)
      (Formula.str_of phi)

  let str_of_pcsp_clause (ps, ns, _) =
    sprintf "%s <- %s"
      (String.concat_map_set ~sep:", " ns ~f:Atom.str_of)
      (String.concat_map_set ~sep:", " ps ~f:Atom.str_of)

  let str_of_erasure (e : erasure) =
    String.concat ~sep:"\n"
    @@ List.filter_map (Map.Poly.to_alist e) ~f:(fun (pvar, is) ->
        if Set.is_empty is then None
        else
          Option.return @@ sprintf "{%s}"
          @@ String.concat_map_set ~sep:", " is
               ~f:
                 (Tuple2.uncurry
                 @@ sprintf "(%s,%d(%d))" (Ident.name_of_pvar pvar)))

  let str_of_times times =
    sprintf "{%s}"
    @@ String.concat_map_list ~sep:";  " ~f:(fun (tvar, time) ->
        sprintf "%s: %d" (Ident.name_of_tvar tvar) time)
    @@ Hashtbl.Poly.to_alist times

  let is_empty = Map.for_all ~f:Set.is_empty

  let size_of =
    Map.Poly.fold ~init:0 ~f:(fun ~key:_ ~data -> ( + ) (Set.length data))

  (* [Atom.occur_times] and [Formula.occur_times], saturating at [max_int]
     where those wrap (see [OccurCounts]); one walk per atom or formula gives
     the counts of all its variables *)
  let counts_of ~f his a =
    match Hashtbl.find his a with
    | Some tbl -> tbl
    | None ->
        let tbl = f a in
        Hashtbl.set his ~key:a ~data:tbl;
        tbl

  let occur_times_in_atoms =
    let check_history = Hashtbl.PolyDeep.create () in
    fun (x : Ident.tvar) (atoms : Atom.t Set.Poly.t) ->
      let ret =
        Set.fold atoms ~init:0 ~f:(fun ret atom ->
            Evaluator.sat_add ret
            @@ OccurCounts.find
                 (counts_of check_history atom ~f:(fun a ->
                      OccurCounts.of_atoms (Set.Poly.singleton a)))
                 x)
      in
      (* Debug.print @@ lazy (sprintf "[occur_times_in_atoms] %s : %d" (Ident.name_of_tvar x) ret); *)
      ret

  let occur_times_in_formula =
    let check_history = Hashtbl.PolyDeep.create () in
    fun x phi ->
      let ret =
        OccurCounts.find
          (counts_of check_history phi ~f:OccurCounts.of_formula)
          x
      in
      (* Debug.print @@ lazy (sprintf "[occur_times_in_formula] %s : %d" (Ident.name_of_tvar x) ret); *)
      ret

  let src_id_of id (param_log : bool array) =
    let len = Array.length param_log in
    (* Debug.print @@ lazy (sprintf "src_id_of: %d" id); *)
    assert (id < len);
    let rec inner step i =
      (* Debug.print @@ lazy (sprintf "step:%d i:%d" step i); *)
      assert (i < len);
      if Array.get param_log i then
        if step = id then i else inner (step + 1) (i + 1)
      else inner step (i + 1)
    in
    inner 0 0

  let init_param_logs_of =
    Map.Poly.to_alist
    >> List.map ~f:(fun (tvar, sort) ->
        let args = Logic.Sort.args_of sort in
        let arr = Array.init (List.length args) ~f:(fun _ -> true) in
        (Ident.tvar_to_pvar tvar, (arr, args)))
    >> Map.Poly.of_alist_exn

  let update_param_logs_with_erasure param_logs =
    Map.Poly.iteri ~f:(fun ~key:pvar ~data:is ->
        let arr, _args = Map.Poly.find_exn param_logs pvar in
        Set.iter is ~f:(fun (_, src_id) -> Array.set arr src_id false))

  let str_of_param_logs param_logs senv =
    Map.Poly.to_alist param_logs
    |> List.filter ~f:(fst >> Ident.pvar_to_tvar >> Map.Poly.mem senv)
    |> String.concat_map_list ~sep:"\n" ~f:(fun (pvar, (arr, _args)) ->
        sprintf "%s(%s)" (Ident.name_of_pvar pvar)
        @@ String.concat_mapi_list (Array.to_list arr) ~sep:"," ~f:(fun i tf ->
            if tf then sprintf "x%d" i else "_"))

  (*let deleted_sort = Sort.SVar (Ident.Svar "##deleted_sort##")
    let deleted_term = Term.mk_var (Ident.Tvar "##deleted_term##") deleted_sort
    let show_and_update_time st_time str =
      Debug.print @@ lazy
        (sprintf "%s : %s" str
           (Time_float.Span.to_short_string @@
            Time_float.abs_diff !st_time (Common.Clock.now_float ())));
      st_time := Common.Clock.now_float ()*)

  let sub_list list is = List.filteri list ~f:(fun i _ -> not @@ Set.mem is i)

  let erase_senv (e : erasure) =
    Map.Poly.mapi ~f:(fun ~key:tvar ~data:sort ->
        (* Debug.print @@ lazy (sprintf "[erase senv] erase %s : %s" (Ident.name_of_tvar tvar) (Logic.ExtTerm.str_of_sort sort)); *)
        match Map.Poly.find e (Ident.tvar_to_pvar tvar) with
        | None -> sort
        | Some is ->
            let sorts' =
              sub_list (Logic.Sort.args_of sort) @@ Set.Poly.map ~f:fst is
            in
            Logic.Sort.mk_fun @@ sorts' @ [ Logic.ExtTerm.SBool ])

  let erase_atom ?(times = None) (e : erasure) = function
    | Atom.App (Predicate.Var (pvar1, sorts), ts, info) ->
        let is =
          match Map.Poly.find e pvar1 with
          | Some is -> Set.Poly.map is ~f:fst
          | None -> Set.Poly.empty
        in
        let sub_times ts is = function
          | None -> ()
          | Some times ->
              List.iteri ts ~f:(fun i t ->
                  if Term.is_var t && Set.mem is i then
                    let (tvar, _), _ = Term.let_var t in
                    Hashtbl.Poly.set times ~key:tvar
                      ~data:(Hashtbl.Poly.find_exn times tvar - 1))
        in
        sub_times ts is times;
        Atom.mk_app ~info
          (Predicate.Var (pvar1, sub_list sorts is))
          (sub_list ts is)
    | atm -> atm

  let erase_atoms ?(times = None) e = Set.Poly.map ~f:(erase_atom ~times e)

  let erase_clause e ((ns, ps, phi, times) : clause) =
    (erase_atoms ~times:(Some times) e ns, erase_atoms e ps, phi, times)

  let find_tks atoms pvar i =
    Set.Poly.filter_map atoms ~f:(function
      | Atom.App (Predicate.Var (pvar1, _), ts, _) when Stdlib.(pvar = pvar1) ->
          Some (List.nth_exn ts i)
      | _ -> None)

  (* [with_erased ~side ~key e clauses]: a function from a predicate [pvar] to the clauses
     whose [key] atoms apply [pvar], in the order [Set.find_map] visits them, each with its
     [side] atoms under the erasure [e], computed at most once.  A round of [raf] or [far]
     asks [find_unsafe_*] about every predicate and every position with one erasure [e]; each
     question scanned every clause and erased the same atoms of the same clause again (about
     half of a run's CPU on a hardness task of SV-COMP with many globals, and the scan alone
     a quarter on a 4,533-predicate RERS task).  A clause whose [key] atoms do not apply
     [pvar] answers [None] there ([find_tks] finds no argument), and [erase_atoms] without
     [times] is a function of [e] and the atoms, so the answers are the same. *)
  let with_erased ~side ~key (e : erasure) clauses =
    let index = Hashtbl.Poly.create () in
    (* the order in which [Set.find_map] visits [clauses], recorded by a visit that never
       stops rather than assumed: the first unsafe clause found decides a round's erasure,
       and [Set.to_list]'s ascending order made different rounds on 56 muCLP inputs (Base
       visits a node before its subtrees) *)
    let visit_order =
      let acc = ref [] in
      ignore (Set.find_map clauses ~f:(fun cl -> acc := cl :: !acc; None) : unit option);
      !acc
    in
    List.iter visit_order ~f:(fun cl ->
        let entry = (cl, lazy (erase_atoms e (side cl))) in
        Set.fold (key cl) ~init:Set.Poly.empty ~f:(fun seen -> function
          | Atom.App (Predicate.Var (pvar1, _), _, _) when not (Set.mem seen pvar1) ->
              Hashtbl.add_multi index ~key:pvar1 ~data:entry;
              Set.add seen pvar1
          | _ -> seen)
        |> ignore);
    fun pvar -> Hashtbl.find_multi index pvar

  (* [clauses_of]: as [with_erased] gives it, keyed on [ns] with [ps] erased by [e] *)
  let find_unsafe_raf clauses_of (pvar, (is : (int * int) Set.Poly.t)) =
    let check_tk erased_ps times t =
      if (not @@ Sort.is_arrow (Term.sort_of t)) (*ToDo*) && Term.is_var t then
        let (x, _), _ = Term.let_var t in
        if Hashtbl.Poly.find_exn times x > 1 then true
        else occur_times_in_atoms x (Lazy.force erased_ps) <> 0
      else true
    in
    List.find_map (clauses_of pvar) ~f:(fun ((ns, _ps, _, times), erased_ps) ->
        Set.filter is
          ~f:(fst >> find_tks ns pvar >> Set.exists ~f:(check_tk erased_ps times))
        |> fun uis -> if Set.is_empty uis then None else Some uis)
    |> function
    | Some uis -> Some (pvar, uis, is)
    | _ -> None

  (* [clauses_of]: as [with_erased] gives it, keyed on [ps] with [ns] erased by [e] *)
  let find_unsafe_far clauses_of (pvar, (is : (int * int) Set.Poly.t)) =
    let check_tk ps erased_ns phi t =
      if (not @@ Sort.is_arrow (Term.sort_of t)) (*ToDo*) && Term.is_var t then
        let (x, _), _ = Term.let_var t in
        if occur_times_in_atoms x ps > 1 then true
        else
          Evaluator.sat_add
            (occur_times_in_atoms x (Lazy.force erased_ns))
            (occur_times_in_formula x phi)
          <> 0
      else true
    in
    List.find_map (clauses_of pvar) ~f:(fun ((_ns, ps, phi, _times), erased_ns) ->
        Set.filter is
          ~f:(fst >> find_tks ps pvar >> Set.exists ~f:(check_tk ps erased_ns phi))
        |> fun uis -> if Set.is_empty uis then None else Some uis)
    |> function
    | Some i -> Some (pvar, i, is)
    | _ -> None

  let is_special_pvar pvs pvar = Set.mem pvs @@ Ident.pvar_to_tvar pvar

  (* When set, no argument of sequence sort is offered for erasure, by either
     filter.  Erasing an argument is satisfiability-preserving both ways (the
     reduced unknown stands for the original with the argument quantified
     existentially), but the solution of the reduced problem is then that
     existential: a loop that keeps its history in ghost sequences, threaded
     through the loop and read by no constraint, has an invariant that names
     them and is quantifier-free over its arguments, while the reduced
     unknown's invariant must say "there is a history such that ...", which
     no template and no generated candidate atom expresses.  Keeping such an
     argument only enlarges the reduced signature: every solution of the
     reduced problem is one of the unreduced problem ignoring the argument.
     [false]: every argument is a candidate, as before the switch existed. *)
  let is_sequence_sort = function T_seq.SSeq _ -> true | _ -> false

  let full_erasure_of_atom ~keep_sequences param_logs _direct bpvs fnpvs = function
    | Atom.App (Predicate.Var (pvar1, sorts), _, _) ->
        if is_special_pvar bpvs pvar1 || is_special_pvar fnpvs pvar1 then
          (* FN predicates take part in neither FAR nor RAF: erasing an
             input by RAF stands for [FN_f'(rest) := exists x. FN_f(x, rest)],
             which is not functional once the head clauses fix different
             outputs for different inputs *)
          None
        else
          let bounds = List.length sorts in
          let param_log, _ = Map.Poly.find_exn param_logs pvar1 in
          (* Debug.print @@ lazy
             (sprintf "[full_erasure_of_atom] %s:(%s)"
             (Ident.name_of_pvar pvar1)
             (String.concat_mapi_list ~sep:"," sorts ~f:(fun i sort -> sprintf "x%d:%s" i @@ Term.str_of_sort sort))); *)
          Some
            ( pvar1,
              List.foldi sorts ~init:Set.Poly.empty ~f:(fun i ret s ->
                  if i < bounds && not (keep_sequences && is_sequence_sort s)
                  then Set.add ret (i, src_id_of i param_log)
                  else ret) )
    | _ -> None

  let full_erasure_of ~keep_sequences param_logs direct bpvs fnpvs =
    Set.fold ~init:Map.Poly.empty ~f:(fun ret (ns, ps, _, _) ->
        Set.fold (Set.union ns ps) ~init:ret ~f:(fun ret atom ->
            match
              full_erasure_of_atom ~keep_sequences param_logs direct bpvs fnpvs
                atom
            with
            | None -> ret
            | Some (pvar, is) -> Map.Poly.set ~key:pvar ~data:is ret))

  let raf ~keep_sequences param_logs bpvs fnpvs clauses : erasure =
    let _st_time = ref (Common.Clock.now_float ()) in
    let rec inner (e : erasure) =
      Debug.print @@ lazy (sprintf "[raf] erase (%d)" (size_of e));
      match
        let clauses_of =
          with_erased ~side:(fun (_, ps, _, _) -> ps) ~key:(fun (ns, _, _, _) -> ns) e clauses
        in
        List.filter_map (Map.Poly.to_alist e) ~f:(find_unsafe_raf clauses_of)
      with
      | [] -> e
      | a ->
          inner
            (List.fold_left a ~init:e ~f:(fun e (pvar, uis, is) ->
                 Map.Poly.set e ~key:pvar ~data:(Set.diff is uis)))
    in
    inner @@ full_erasure_of ~keep_sequences param_logs RAF bpvs fnpvs clauses

  let far ~keep_sequences param_logs bpvs fnpvs clauses : erasure =
    let _st_time = ref (Common.Clock.now_float ()) in
    let rec inner (e : erasure) =
      Debug.print @@ lazy (sprintf "[far] erase (%d)" (size_of e));
      match
        let clauses_of =
          with_erased ~side:(fun (ns, _, _, _) -> ns) ~key:(fun (_, ps, _, _) -> ps) e clauses
        in
        List.filter_map (Map.Poly.to_alist e) ~f:(find_unsafe_far clauses_of)
      with
      | [] -> e
      | a ->
          inner
            (List.fold_left a ~init:e ~f:(fun e (pvar, uis, is) ->
                 Map.Poly.set e ~key:pvar ~data:(Set.diff is uis)))
    in
    inner @@ full_erasure_of ~keep_sequences param_logs FAR bpvs fnpvs clauses

  let record_erasure trail kind (e : erasure) =
    Map.Poly.iteri e ~f:(fun ~key:pvar ~data:is ->
        if not (Set.is_empty is) then
          let src_ids =
            List.sort ~compare:Int.compare @@ List.map (Set.to_list is) ~f:snd
          in
          trail :=
            Map.Poly.update !trail pvar ~f:(function
              | None -> [ (kind, src_ids) ]
              | Some l -> l @ [ (kind, src_ids) ]))

  let rec elim_args ~keep_sequences trail param_logs bpvs fnpvs senv
      (clauses : clause Set.Poly.t) =
    Debug.print @@ lazy "[elim arg] start raf";
    let e_raf = raf ~keep_sequences param_logs bpvs fnpvs clauses in
    record_erasure trail `RAF e_raf;
    update_param_logs_with_erasure param_logs e_raf;
    Debug.print @@ lazy "[elim arg] raf end";
    Debug.print
    @@ lazy
         (sprintf "[elim arg] new raf erasure (%d): \n%s" (size_of e_raf)
            (str_of_erasure e_raf));
    Debug.print
    @@ lazy
         (sprintf "[elim arg] param_logs after raf:\n%s"
            (str_of_param_logs param_logs senv));
    let senv' = erase_senv e_raf senv in
    let clauses' = Set.Poly.map clauses ~f:(erase_clause e_raf) in
    Debug.print @@ lazy "[elim arg] start far";
    let e_far = far ~keep_sequences param_logs bpvs fnpvs clauses' in
    record_erasure trail `FAR e_far;
    update_param_logs_with_erasure param_logs e_far;
    Debug.print @@ lazy "[elim arg] far end";
    Debug.print
    @@ lazy
         (sprintf "[elim arg] new far erasure (%d): \n%s" (size_of e_far)
            (str_of_erasure e_far));
    Debug.print
    @@ lazy
         (sprintf "[elim arg] param_logs after far:\n%s"
            (str_of_param_logs param_logs senv));
    if is_empty e_raf && is_empty e_far then (senv', clauses')
    else
      let senv'' = erase_senv e_far senv' in
      let clauses'' = Set.Poly.map clauses' ~f:(erase_clause e_far) in
      elim_args ~keep_sequences trail param_logs bpvs fnpvs senv'' clauses''

  let init_time_with_atoms times atoms =
    let tvs = Set.concat_map atoms ~f:Atom.tvs_of in
    let counts = lazy (OccurCounts.of_atoms atoms) in
    Set.iter tvs ~f:(fun tvar ->
        let time = OccurCounts.find (Lazy.force counts) tvar in
        match Hashtbl.Poly.find times tvar with
        | Some i ->
            Hashtbl.Poly.set times ~key:tvar ~data:(Evaluator.sat_add i time)
        | _ -> Hashtbl.Poly.add_exn times ~key:tvar ~data:time)

  let init_time_with_formula times phi =
    let counts = lazy (OccurCounts.of_formula phi) in
    Set.iter (Formula.tvs_of phi) ~f:(fun tvar ->
        let time = OccurCounts.find (Lazy.force counts) tvar in
        match Hashtbl.Poly.find times tvar with
        | Some i ->
            Hashtbl.Poly.set times ~key:tvar ~data:(Evaluator.sat_add i time)
        | _ -> Hashtbl.Poly.add_exn times ~key:tvar ~data:time)

  let elim_args ~keep_sequences trail param_logs bpvs fnpvs senv clauses =
    Set.Poly.map clauses ~f:(fun cl ->
        let times = Hashtbl.Poly.create () in
        let ps, ns, phi = cl in
        init_time_with_atoms times ns;
        init_time_with_formula times phi;
        let cl' = (ns, ps, phi, times) in
        Debug.print @@ lazy ("[clause] " ^ str_of_clause cl');
        Debug.print
        @@ lazy
             ("[#occurrences of each unknown in the clause] "
            ^ str_of_times times);
        cl')
    |> elim_args ~keep_sequences trail param_logs bpvs fnpvs senv
    |> fun (senv, cls) ->
    Debug.print @@ lazy "*** args eliminated clauses:";
    ( senv,
      Set.Poly.map cls ~f:(fun ((ns, ps, phi, _) as cl) ->
          Debug.print @@ lazy (str_of_clause cl);
          (ps, ns, phi)) )

  (* Did withholding the sequence positions change the reduction?  With
     [keep_sequences], the reduction is computed a second time on the same
     clauses with that policy false, on a copy of the position logs and with a
     separate erasure trail, so the result that is used is the requested one,
     computed exactly as without this test.  The two kept
     position sets are compared after the real reduction: equal sets mean the
     same arguments were erased, hence the same reduced clauses as with the
     switch off, and only then.  Counted as the event [kept-sequence-arg] and
     in [kept_sequence_acts]; nothing else reads the outcome.  The second
     computation draws no fresh name and asks no solver (the reduction is
     syntactic); it costs the reduction's time once more, only when the switch
     is set and the comparison is asked for ([count_kept_sequence_acts]).
     [None]: the switch is clear, the comparison is not asked for, or the second
     computation raised. *)
  let erasure_without_kept_sequences ~keep_sequences trail param_logs bpvs fnpvs
      senv cls =
    if (not keep_sequences) || not (Atomic.get count_kept_sequence_acts)
    then None
    else
      let copy =
        Map.Poly.map param_logs ~f:(fun (arr, args) -> (Array.copy arr, args))
      in
      try
        let shadow_trail = ref !trail in
        ignore
          (elim_args ~keep_sequences:false shadow_trail copy bpvs fnpvs senv cls);
        Some copy
      with exn when not (Common.Timer.is_async exn) ->
        Debug.print
        @@ lazy
             ("[kept-sequence-arg] the comparison raised: "
             ^ Exn.to_string exn);
        None

  let report_kept_sequences param_logs = function
    | None -> ()
    | Some copy ->
        let differs =
          Map.Poly.existsi param_logs ~f:(fun ~key ~data:(arr, _) ->
              match Map.Poly.find copy key with
              | None -> false
              | Some (arr', _) ->
                  not (Array.equal Bool.equal arr arr'))
        in
        if differs then (
          Atomic.incr kept_sequence_acts;
          Common.PhaseTime.event_here "kept-sequence-arg";
          Debug.print
          @@ lazy
               "[kept-sequence-arg] a sequence argument erased with the switch \
                clear is kept")

  let elim_pcsp_args ?(bpvs = Set.Poly.empty) ~keep_sequences param_logs pcsp =
    if not enable then pcsp
    else
      let penv = ref (PCSP.Problem.params_of pcsp).senv in
      let trail = ref (PCSP.Problem.params_of pcsp).erasure_trail in
      let bpvs =
        Set.filter (PCSP.Problem.pvs_of pcsp) ~f:(fun t ->
            Set.mem bpvs t
            || PCSP.Problem.is_wf_pred pcsp t
            || PCSP.Problem.is_dwf_pred pcsp t
            || PCSP.Problem.is_nwf_pred pcsp t
            || PCSP.Problem.is_parity_pred pcsp t
            || PCSP.Problem.is_tot_pred (*ToDo*) pcsp t
            || PCSP.Problem.is_adm_pred (*ToDo*) pcsp t
            || PCSP.Problem.is_integ_pred (*ToDo*) pcsp t
            (*|| PCSP.Problem.is_int_fun pcsp t
                 || PCSP.Problem.is_regex pcsp t*))
      in
      (* a single-valued ([Uniq]) predicate is excluded with the functional
         ones and for the same reason: erasing another argument by RAF stands
         for an existential over it, which is not single-valued at the kind's
         position once different values of the erased argument fix different
         values there *)
      let fnpvs =
        Set.union (PCSP.Problem.fnpvs_of pcsp) (PCSP.Problem.uniqpvs_of pcsp)
      in
      Debug.print
      @@ lazy
           (sprintf "[elim_pcsp_args] init param_logs:\n%s"
              (str_of_param_logs param_logs (PCSP.Problem.senv_of pcsp)));
      let pcsp =
        PCSP.Problem.map_raw_old_exn pcsp ~f:(fun inp ->
            (* note that phis may contain variables with the same name but different types *)
            let senvs, phis = Set.unzip inp in
            let senv =
              Map.of_set_exn @@ Logic.of_old_sort_env_set
              @@ Set.concat_map ~f:Set.of_map senvs
            in
            (* Debug.print @@ lazy (sprintf "[before elim pcsp args] senv: %s" (Logic.str_of_sort_env_list Logic.ExtTerm.str_of_sort (Map.Poly.to_alist senv))); *)
            (* each input formula is most often one clause already (the
               output of an elimination round), and [cnf_of] tests every
               disjunction node of such a clause for an unknown by walking the
               node's whole subtree, so a clause of k disjuncts was walked k
               times; [cnf_of_clause_tree] returns the same clauses in one
               pass and hands anything else to [cnf_of] *)
            let exi_senv =
              Logic.(to_old_sort_env_map @@ PCSP.Problem.senv_of pcsp)
            in
            let one_pass = Atomic.get one_pass_clauses in
            Set.concat_map phis
              ~f:
                (if one_pass then Formula.cnf_of_clause_tree exi_senv
                 else Formula.cnf_of exi_senv)
            |> (fun cls ->
            (* a predicate applied inside a clause's pure part is not reduced:
               the erasure rewrites the clauses' atoms only, so an erased
               argument would stay in the pure part's application of the
               now shorter predicate, and the candidates for it, built at the
               reduced arity, could not be substituted there.  The
               occurrence counts below read the atoms only and would not have
               seen that the argument is used. *)
            let bpvs =
              let in_pure =
                Set.concat_map cls ~f:(fun (_, _, phi) -> Formula.pvs_of phi)
                |> Set.filter ~f:(Map.Poly.mem param_logs)
                |> Set.Poly.map ~f:Ident.pvar_to_tvar
                |> Fn.flip Set.diff bpvs
              in
              if not (Set.is_empty in_pure) then (
                Common.PhaseTime.event_here "elim-args-pure-part-kept";
                Debug.print
                @@ lazy
                     (sprintf
                        "[elim_pcsp_args] applied inside a pure part, not \
                         reduced: %s"
                        (String.concat_map_set ~sep:", " in_pure
                           ~f:Ident.name_of_tvar)));
              Set.union bpvs in_pure
            in
            let shadow =
              erasure_without_kept_sequences ~keep_sequences trail param_logs
                bpvs fnpvs !penv cls
            in
            let res =
              elim_args ~keep_sequences trail param_logs bpvs fnpvs !penv cls
            in
            report_kept_sequences param_logs shadow;
            res)
            |> (fun (penv', cls) ->
            penv := penv';
            cls)
            |> (let senv_old = lazy (Logic.to_old_sort_env_map senv) in
                let reduce = ClauseOld.reduce_sort_map_shared () in
                Set.Poly.map ~f:(fun (ps, ns, phi) ->
                (* [senv] is the union over every input formula, so each
                   clause is cut back to the variables it mentions: handed
                   the union, every clause of a 450-clause problem carried
                   1,040 sort entries for 31 used variables, and every later
                   phase paid for the 1,009 others -- each conversion to the
                   other term representation, each canonical rebuild of a
                   resolvent's environment (half of the resolution phase's
                   time on that problem), each quantifier sent to Z3 *)
                (* the union is converted back once, not once per clause:
                   the conversion is a function of each sort, so restricting
                   the converted map gives what converting each restriction
                   gave, and a clause's free variables are read through
                   [reduce_sort_map_shared], which remembers those of the
                   large pure disjuncts the clauses share physically *)
                if one_pass then
                  let senv, phi =
                    ClauseOld.to_formula @@ reduce (senv, ps, ns, phi)
                  in
                  ( Map.Poly.mapi senv ~f:(fun ~key ~data:_ ->
                        Map.Poly.find_exn (Lazy.force senv_old) key),
                    phi )
                else
                  let senv, phi =
                    ClauseOld.to_formula
                    @@ ClauseOld.reduce_sort_map (senv, ps, ns, phi)
                  in
                  (Logic.to_old_sort_env_map senv, phi))))
      in
      PCSP.Problem.update_params pcsp
        {
          (PCSP.Problem.params_of pcsp) with
          senv = !penv;
          erasure_trail = !trail;
        }

  let elim_pcsp_args ?(bpvs = Set.Poly.empty) ~keep_sequences param_logs pcsp =
    Debug.set_id @@ PCSP.Problem.id_of pcsp;
    if PCSP.Problem.is_cnf pcsp then (
      (* The reduction rewrites the problem's formulas, and a clausal problem
         has none left to rewrite.  Saying so here is not a new decision: the
         mapping helper used below raises on a clausal problem instead of
         passing it through, and the handler underneath then returned the
         unreduced problem with the reason buried inside a caught exception.
         Measured over 1,296 benchmarks in four input languages (1,391 calls of
         this function), that exception is the only way the reduction was ever
         skipped -- once, on the fourth of four calls on an optimisation
         problem -- and the clash of one variable name at two sorts that the
         comment inside the function warns about never happened once. *)
      Debug.print
      @@ lazy "[elim_pcsp_args] skipped: the problem is already clausal";
      pcsp)
    else
      try elim_pcsp_args ~bpvs ~keep_sequences param_logs pcsp
      with exn when not (Common.Timer.is_async exn) ->
        (* a timeout raised inside the reduction must keep propagating; caught
           here it would continue the solve on the unreduced problem as if the
           budget had not run out *)
        Debug.print @@ lazy (Exn.to_string exn);
        pcsp

  (* Dropping the copied arguments of a functional predicate.

     The reduction above leaves functional ([FN]) and single-valued
     predicates alone, because its erasures stand for a quantifier over the
     erased argument, and neither quantifier preserves single-valuedness.  A
     witness predicate made by skolemising a universal in a clause body takes
     every variable of that clause as an argument, and a clause from a program
     verifier carries many variables that the clause's own equations make
     copies of one another; on one input 985 of the 1,402 arguments of 36 such
     predicates were copies or constants, and building the hypothesis spaces
     over them took most of a two-minute budget.

     The erasure here is of another kind and stands for a substitution, not a
     quantifier.  Argument [i] (never the last, which is the result) of [P] is
     dropped when, at EVERY occurrence of [P] in every clause, it is after the
     clause's own definitions either

     - the same term as one FIXED earlier argument [j] (the same [j] at every
       occurrence), or
     - the same closed term [c] (the same [c] at every occurrence).

     A definition is a premise [x = t] of the clause with [x] a variable not
     free in [t] (a disjunct [x != t] of the clause's pure part); the
     definitions are composed and applied only where scalar substitution is
     safe; otherwise the term stays symbolic. The test is syntactic equality
     in this conservative premise-normal form and never asks a solver.

     Equisatisfiable for the [FN] kind, which constrains only the relation's
     shape in its last argument: given a solution [f] of [P],
     [f'(rest) := f(rest with x_i := x_j)] (or [:= c]) solves the reduced
     problem, because inside each clause the premise makes [a_i = a_j] (or
     [a_i = c]) hold wherever [P] is applied, so [f(a) = f'(a without a_i)];
     conversely a solution [f'] of the reduced problem extends to
     [f(all) := f'(all without x_i)], which keeps totality and
     single-valuedness and agrees with [f'] at every occurrence.  The second
     direction is the one the answer is read through: the argument record
     marks the position as erased, so the printed solution ignores it, which
     is exactly that extension.  Both directions hold model by model, so the
     reduction is sound for [sat] and for [unsat] alike.

     A single-valued ([Uniq]) predicate is not a candidate: its kind names a
     position, which need not be the last and which an erasure before it would
     shift, so the reduced problem would demand single-valuedness of another
     argument.  (The preprocessor replaces every [Uniq] predicate by a
     functional one before this pass, so none reaches it there.)

     An occurrence the test cannot see -- [P] inside the pure part of a
     clause, under a binder or inside a term -- disqualifies [P] entirely.
     Nothing is recorded in the erasure trail, whose two kinds are
     quantifiers; a refutation certificate that needs the reduced predicate's
     definition then finds the trail and the record disagreeing and reports
     the step unchecked rather than guessing. *)
  let fn_copy_erasure param_logs fnpvs
      (clauses : (Atom.t Set.Poly.t * Atom.t Set.Poly.t * Formula.t) list) :
      erasure =
    (* The clause's scalar definitions, applied only where substitution is safe. *)
    let definitions = ClauseCone.definitions in
    let same t1 t2 = try Stdlib.(t1 = t2) with Invalid_argument _ -> false in
    (* per predicate: [None] when disqualified, else the normalised argument
       lists of its occurrences *)
    let occs = Hashtbl.Poly.create () in
    List.iter clauses ~f:(fun (ps, ns, phi) ->
        Set.iter (Formula.pvs_of phi) ~f:(fun pv ->
            if Set.mem fnpvs pv then Hashtbl.Poly.set occs ~key:pv ~data:None);
        let m = lazy (definitions phi) in
        Set.iter (Set.union ps ns) ~f:(function
          | Atom.App (Predicate.Var (pv, _), ts, _) when Set.mem fnpvs pv -> (
              match Hashtbl.Poly.find occs pv with
              | Some None -> ()
              | prev ->
                  let ts =
                    Array.of_list
                    @@ List.map ts
                         ~f:(ClauseCone.substitute_scalar_definitions (Lazy.force m))
                  in
                  let l = match prev with Some (Some l) -> l | _ -> [] in
                  Hashtbl.Poly.set occs ~key:pv ~data:(Some (ts :: l)))
          | _ -> ()));
    Hashtbl.Poly.fold occs ~init:Map.Poly.empty ~f:(fun ~key:pv ~data acc ->
        match (data, Map.Poly.find param_logs pv) with
        | Some (o :: os), Some (param_log, _) ->
            let os = o :: os in
            let n = Array.length o in
            if List.exists os ~f:(fun a -> Array.length a <> n) then acc
            else
              let constant i =
                Set.is_empty (Term.fvs_of o.(i))
                && List.for_all os ~f:(fun a -> same a.(i) o.(i))
              in
              let copy i =
                List.exists (List.range 0 i) ~f:(fun j ->
                    List.for_all os ~f:(fun a -> same a.(i) a.(j)))
              in
              let is =
                List.filter
                  (List.range 0 (n - 1))
                  ~f:(fun i -> constant i || copy i)
              in
              if List.is_empty is then acc
              else
                Map.Poly.set acc ~key:pv
                  ~data:
                    (Set.Poly.of_list
                    @@ List.map is ~f:(fun i -> (i, src_id_of i param_log)))
        | _ -> acc)

  let drop_fn_copy_args ?(bpvs = Set.Poly.empty) param_logs pcsp =
    if PCSP.Problem.is_cnf pcsp then pcsp
    else
      let fnpvs =
        Set.Poly.filter_map (PCSP.Problem.fnpvs_of pcsp) ~f:(fun t ->
            if Set.mem bpvs t then None else Some (Ident.tvar_to_pvar t))
      in
      if Set.is_empty fnpvs then pcsp
      else
        let exi_senv = Logic.to_old_sort_env_map (PCSP.Problem.senv_of pcsp) in
        let erasure = ref Map.Poly.empty in
        try
          let pcsp' =
            PCSP.Problem.map_raw_old_exn pcsp ~f:(fun inp ->
                let cls =
                  Set.to_list inp
                  |> List.concat_map ~f:(fun (uni_senv, phi) ->
                      Set.to_list (Formula.cnf_of exi_senv phi)
                      |> List.map ~f:(fun cl -> (uni_senv, cl)))
                in
                let e =
                  fn_copy_erasure param_logs fnpvs (List.map cls ~f:snd)
                in
                erasure := e;
                if is_empty e then inp
                else
                  Set.Poly.of_list
                  @@ List.map cls ~f:(fun (uni_senv, (ps, ns, phi)) ->
                      let senv, phi =
                        ClauseOld.to_formula
                        @@ ClauseOld.reduce_sort_map
                             ( Logic.of_old_sort_env_map uni_senv,
                               erase_atoms e ps,
                               erase_atoms e ns,
                               phi )
                      in
                      (Logic.to_old_sort_env_map senv, phi)))
          in
          if is_empty !erasure then pcsp
          else (
            update_param_logs_with_erasure param_logs !erasure;
            Debug.print
            @@ lazy
                 (sprintf "[drop_fn_copy_args] dropped (%d):\n%s"
                    (size_of !erasure) (str_of_erasure !erasure));
            PCSP.Problem.update_params pcsp'
              {
                (PCSP.Problem.params_of pcsp') with
                senv = erase_senv !erasure (PCSP.Problem.senv_of pcsp);
              })
        with exn when not (Common.Timer.is_async exn) ->
          Debug.print @@ lazy (Exn.to_string exn);
          pcsp
  (* Dropping the arguments of an ordinary unknown that every derivation fixes
     to one constant.

     An argument [k] of an ordinary unknown [P] is dropped when every clause
     with [P] in its head has [P] as its only head atom and, after the clause's
     own definitions [x = t] (the premises [ClauseCone.definitions] reads,
     and a premise fixing a variable to a closed value in arithmetic normal
     form, [constant_pins]; the test is syntactic and asks no solver), the
     head's argument [k] is either

     - a closed term, the same closed term [c] at every such head (a fact, or
       any clause resetting the argument to [c]), or
     - the same term as argument [k] of some occurrence of [P] in that
       clause's body (a step passing the argument on unchanged),

     with at least one head of the first kind.  Any other head occurrence, an
     occurrence of [P] in a clause's pure part, and an unknown of another kind
     leave [P] alone.

     The reduced problem has a fresh ordinary unknown [P'] over the other
     arguments: a head [P(r, h)] becomes [P'(r)], and a body occurrence
     [P(r, t)] becomes [P'(r)] with the premise [t = c] added to its clause
     (an occurrence at another value is not a state any derivation reaches, so
     the clause demands nothing there).

     Equisatisfiable, model by model.  (1) A solution [S] of the original gives
     [P'(r) := S(r, c)].  A reduced clause holding [P'(r)] and [t = c] in its
     body holds [S(r, t)], so the original clause's instance applies and gives
     its head; a head [P'(r')] is [S(r', c)], and the original head [S(r', h)]
     has [h = c], being [c] after the definitions or a copy of a body argument
     the added premise sets to [c].  Clauses whose head is another unknown or
     [false] only gained premises.  (2) A solution of the reduced problem
     gives [P(r, x) := P'(r) /\ x = c], which solves the original: in a body
     the original occurrence is the reduced one together with its premise
     [t = c]; a head [P(r', h)] needs [P'(r')], which the reduced clause gives,
     and [h = c], which holds by the definitions or because [h] copies a body
     argument that is [c] wherever the body holds.  Both directions hold for
     several positions and several unknowns at once, since each clause is
     argued on its own instances.  Direction (2) is how the answer is read
     back: [P]'s definition is recorded among the eliminated unknowns' and
     closed under the solution of [P']. *)
  (* the variables a premise of the clause [phi] fixes to a closed value: a
     disjunct [t1 != t2] (or [not (t1 = t2)]) whose only variable is [x],
     occurring once under [+], [-] and unary [-], so that the premise is
     [x = c] for the closed term [c] ([Evaluator.isolate_target], exact),
     which is returned simplified.  This reads a definition the arithmetic
     normal form has written as [0 != 10 - x]. *)
  let constant_pins phi =
    List.fold (Formula.disjuncts_list_of phi) ~init:Map.Poly.empty
      ~f:(fun m d ->
        match d with
        | Formula.UnaryOp
            ( Formula.Not,
              Formula.Atom
                (Atom.App (Predicate.Psym T_bool.Eq, [ t1; t2 ], _), _),
              _ )
        | Formula.Atom (Atom.App (Predicate.Psym T_bool.Neq, [ t1; t2 ], _), _)
          -> (
            match
              Set.to_list (Set.union (Term.fvs_of t1) (Term.fvs_of t2))
            with
            | [ x ] when not (Map.Poly.mem m x) -> (
                let is_target = function
                  | Term.Var (y, _, _) -> Ident.tvar_equal x y
                  | _ -> false
                in
                let occurs t = Set.mem (Term.fvs_of t) x in
                match Evaluator.isolate_target ~is_target ~occurs t1 t2 with
                | Some c when Set.is_empty (Term.fvs_of c) ->
                    Map.Poly.set m ~key:x ~data:(Evaluator.simplify_term c)
                | _ -> m)
            | _ -> m)
        | _ -> m)

  let constant_args (ordpvs : Ident.pvar Set.Poly.t)
      (clauses : (Atom.t Set.Poly.t * Atom.t Set.Poly.t * Formula.t) list) :
      (Ident.pvar, (int * Term.t) list) Map.Poly.t =
    let definitions = ClauseCone.definitions in
    let same = ClauseCone.same in
    let disq = Hash_set.Poly.create () in
    let arity = Hashtbl.Poly.create () in
    (* per unknown: each head occurrence's normalised arguments, with the
       normalised arguments of the unknown's occurrences in the same body *)
    let heads = Hashtbl.Poly.create () in
    let note_arity pv n =
      match Hashtbl.Poly.find arity pv with
      | Some n' when n' <> n -> Hash_set.add disq pv
      | Some _ -> ()
      | None -> Hashtbl.Poly.set arity ~key:pv ~data:n
    in
    List.iter clauses ~f:(fun (ps, ns, phi) ->
        Set.iter (Formula.pvs_of phi) ~f:(fun pv ->
            if Set.mem ordpvs pv then Hash_set.add disq pv);
        let m = lazy (definitions phi) in
        let pins = lazy (constant_pins phi) in
        (* a head argument after the definitions, read as its closed value
           where the clause fixes one: a closed term simplified, or a variable
           a premise pins *)
        let norm ts =
          Array.of_list
          @@ List.map ts ~f:(fun t ->
              let t = ClauseCone.substitute_scalar_definitions (Lazy.force m) t in
              if Set.is_empty (Term.fvs_of t) then Evaluator.simplify_term t
              else
                match t with
                | Term.Var (x, _, _) -> (
                    match Map.Poly.find (Lazy.force pins) x with
                    | Some c -> c
                    | None -> t)
                | _ -> t)
        in
        let occs pv atoms =
          List.filter_map (Set.to_list atoms) ~f:(function
            | Atom.App (Predicate.Var (pv', _), ts, _) when Stdlib.(pv = pv') ->
                Some ts
            | _ -> None)
        in
        Set.iter ns ~f:(function
          | Atom.App (Predicate.Var (pv, _), ts, _) when Set.mem ordpvs pv ->
              note_arity pv (List.length ts)
          | _ -> ());
        Set.iter ps ~f:(function
          | Atom.App (Predicate.Var (pv, _), ts, _) when Set.mem ordpvs pv ->
              note_arity pv (List.length ts);
              if Set.length ps <> 1 then Hash_set.add disq pv
              else
                Hashtbl.Poly.add_multi heads ~key:pv
                  ~data:(norm ts, List.map (occs pv ns) ~f:norm)
          | _ -> ()));
    Hashtbl.Poly.fold heads ~init:Map.Poly.empty ~f:(fun ~key:pv ~data acc ->
        if Hash_set.mem disq pv then acc
        else
          let n = Hashtbl.Poly.find_exn arity pv in
          let constant_at k =
            let rec go c = function
              | [] -> c
              | (h, bs) :: rest ->
                  if Set.is_empty (Term.fvs_of h.(k)) then
                    match c with
                    | `None -> go (`Const h.(k)) rest
                    | `Const c' when same c' h.(k) -> go c rest
                    | _ -> `Bad
                  else if List.exists bs ~f:(fun b -> same b.(k) h.(k)) then
                    go c rest
                  else `Bad
            in
            match go `None data with `Const c -> Some (k, c) | _ -> None
          in
          match List.filter_map (List.range 0 n) ~f:constant_at with
          | [] -> acc
          | ks -> Map.Poly.set acc ~key:pv ~data:ks)

  (* one clause of the reduced problem: [dropped] maps a reduced unknown to
     its replacement and the dropped positions with their constants *)
  let rewrite_constant_args
      (dropped : (Ident.pvar, Ident.pvar * (int * Term.t) list) Map.Poly.t)
      ((ps, ns, phi) : Atom.t Set.Poly.t * Atom.t Set.Poly.t * Formula.t) =
    let reduce = function
      | Atom.App (Predicate.Var (pv, sorts), ts, info) as a -> (
          match Map.Poly.find dropped pv with
          | None -> (a, [])
          | Some (q, ks) ->
              let is = Set.Poly.of_list @@ List.map ks ~f:fst in
              ( Atom.mk_app ~info
                  (Predicate.Var (q, sub_list sorts is))
                  (sub_list ts is),
                List.map ks ~f:(fun (k, c) -> Formula.neq (List.nth_exn ts k) c)
              ))
      | a -> (a, [])
    in
    let ns, premises = List.unzip @@ List.map (Set.to_list ns) ~f:reduce in
    ( Set.Poly.map ps ~f:(reduce >> fst),
      Set.Poly.of_list ns,
      match List.concat premises with
      | [] -> phi
      | ds -> Formula.or_of (phi :: ds) )

  (* the original unknown's definition read back from the reduced one's:
     [P(xs) := P'(xs without the dropped) /\ x_k = c for each dropped k] *)
  let constant_args_definition (sort : Logic.Sort.t) (q : Ident.tvar)
      (ks : (int * Term.t) list) : Logic.term =
    let xs =
      List.map (Logic.Sort.args_of sort) ~f:(fun s ->
          (Ident.mk_fresh_tvar (), s))
    in
    let is = Set.Poly.of_list @@ List.map ks ~f:fst in
    Logic.Term.mk_lambda xs
    @@ Logic.BoolTerm.and_of
         (Logic.ExtTerm.mk_var_app q
            (List.map (sub_list xs is) ~f:(fst >> Logic.ExtTerm.mk_var))
         :: List.map ks ~f:(fun (k, c) ->
             let x, s = List.nth_exn xs k in
             Logic.ExtTerm.of_old_formula
             @@ Formula.eq (Term.mk_var x (Logic.ExtTerm.to_old_sort s)) c))

  (* the pass over a problem: the reduced problem and the unknowns it adds,
     with their sorts.  [bpvs] are never reduced. *)
  let drop_constant_args ?(bpvs = Set.Poly.empty) pcsp =
    Atomic.set constant_args_log [];
    if PCSP.Problem.is_cnf pcsp then (pcsp, [])
    else
      let senv = PCSP.Problem.senv_of pcsp in
      let kinds = PCSP.Problem.kind_map_of pcsp in
      let stable = ClauseSet.pvs_of (PCSP.Problem.stable_clauses_of pcsp) in
      let ordpvs =
        Set.Poly.filter_map (Map.key_set senv) ~f:(fun t ->
            match Map.Poly.find kinds t with
            | Some k
              when Kind.is_ord k
                   && (not (Set.mem bpvs t))
                   && not (Set.mem stable t) ->
                Some (Ident.tvar_to_pvar t)
            | _ -> None)
      in
      if Set.is_empty ordpvs then (pcsp, [])
      else
        let exi_senv = Logic.to_old_sort_env_map senv in
        let found = ref Map.Poly.empty in
        try
          let pcsp' =
            PCSP.Problem.map_raw_old_exn pcsp ~f:(fun inp ->
                let cls =
                  Set.to_list inp
                  |> List.concat_map ~f:(fun (uni_senv, phi) ->
                      Set.to_list (Formula.cnf_of exi_senv phi)
                      |> List.map ~f:(fun cl -> (uni_senv, cl)))
                in
                let consts = constant_args ordpvs (List.map cls ~f:snd) in
                if Map.Poly.is_empty consts then inp
                else
                  let dropped =
                    Map.Poly.mapi consts ~f:(fun ~key:pv ~data:ks ->
                        ( Ident.tvar_to_pvar
                          @@ Ident.mk_fresh_tvar
                               ~prefix:(Some (Ident.name_of_pvar pv ^ "_const"))
                               (),
                          ks ))
                  in
                  found := dropped;
                  Set.Poly.of_list
                  @@ List.map cls ~f:(fun (uni_senv, cl) ->
                      let ps, ns, phi = rewrite_constant_args dropped cl in
                      let senv, phi =
                        ClauseOld.to_formula
                        @@ ClauseOld.reduce_sort_map
                             (Logic.of_old_sort_env_map uni_senv, ps, ns, phi)
                      in
                      (Logic.to_old_sort_env_map senv, phi)))
          in
          if Map.Poly.is_empty !found then (pcsp, [])
          else
            let entries =
              Map.Poly.to_alist !found
              |> List.map ~f:(fun (pv, (q, ks)) ->
                  let p = Ident.pvar_to_tvar pv in
                  let q = Ident.pvar_to_tvar q in
                  let sort = Map.Poly.find_exn senv p in
                  let is = Set.Poly.of_list @@ List.map ks ~f:fst in
                  let qsort =
                    Logic.Sort.mk_fun
                      (sub_list (Logic.Sort.args_of sort) is
                      @ [ Logic.ExtTerm.SBool ])
                  in
                  (p, sort, q, qsort, ks))
            in
            Atomic.set constant_args_log
              (List.map entries ~f:(fun (p, _, _, _, ks) ->
                   (Ident.name_of_tvar p, List.map ks ~f:fst)));
            Debug.print
            @@ lazy
                 (sprintf "[drop_constant_args] %s"
                    (String.concat_map_list ~sep:"; " entries
                       ~f:(fun (p, _, q, _, ks) ->
                         sprintf "%s := %s(..) with %s" (Ident.name_of_tvar p)
                           (Ident.name_of_tvar q)
                           (String.concat_map_list ~sep:", " ks
                              ~f:(fun (k, c) ->
                                sprintf "x%d = %s" k (Term.str_of c))))));
            let params = PCSP.Problem.params_of pcsp' in
            (* the declared candidate atoms of [p] go to [q] with each dropped
               argument replaced by its constant: [P(xs) = P'(rest) /\ x_k = c]
               makes [phi] a candidate of [P] iff [phi[c/x_k]] is one of [P'],
               so no atom is lost here *)
            let params =
              List.fold entries ~init:params ~f:(fun params (p, sort, q, _, ks) ->
                  let is = Set.Poly.of_list @@ List.map ks ~f:fst in
                  let keep i = not (Set.mem is i) in
                  PCSP.Params.move_template_tiers
                    ~arity:(List.length (Logic.Sort.args_of sort))
                    ~from:p ~to_:q ~keep
                  @@ PCSP.Params.move_candidate_atoms params ~from:p
                       ~defs:(fun _ -> ks)
                       ~on_lost:(fun lost ->
                         Debug.print
                         @@ lazy
                              (sprintf
                                 "[drop_constant_args] %s: %d declared \
                                  candidate atom(s) not carried to %s: %s"
                                 (Ident.name_of_tvar p) (List.length lost)
                                 (Ident.name_of_tvar q)
                                 (String.concat_map_list ~sep:" | " lost
                                    ~f:Formula.str_of)))
                       ~sorts:
                         (List.map (Logic.Sort.args_of sort)
                            ~f:Logic.ExtTerm.to_old_sort)
                       ~to_:q ~keep)
            in
            let remove m =
              List.fold entries ~init:m ~f:(fun m (p, _, _, _, _) ->
                  Map.Poly.remove m p)
            in
            let added = List.map entries ~f:(fun (_, _, q, qsort, _) -> (q, qsort)) in
            ( PCSP.Problem.update_params pcsp'
                {
                  params with
                  PCSP.Params.senv =
                    Map.force_merge (remove params.PCSP.Params.senv)
                      (Map.Poly.of_alist_exn added);
                  kind_map =
                    Map.force_merge
                      (remove params.PCSP.Params.kind_map)
                      (Map.Poly.of_alist_exn
                      @@ List.map added ~f:(fun (q, _) -> (q, Kind.Ord)));
                  sol_for_eliminated =
                    Map.force_merge params.PCSP.Params.sol_for_eliminated
                      (Map.Poly.of_alist_exn
                      @@ List.map entries ~f:(fun (p, sort, q, _, ks) ->
                          (p, constant_args_definition sort q ks)));
                },
              added )
        with exn when not (Common.Timer.is_async exn) ->
          Debug.print @@ lazy (Exn.to_string exn);
          (pcsp, [])

  (* ---- The split on constant parameters ----

     A *class* is a set of argument positions [(P, i)] of unknowns, Boolean or
     integer, closed under: two positions are in one class when some clause
     applies their unknowns to the same variable there.  A class is *uniform*
     when, in every clause, all its occurrences in that clause are, after the
     clause's own definitions [x = t], one and the same term (a variable or a
     literal): a parameter every derivation passes on unchanged.  Its *values*
     are both truth values for a Boolean class, and for an integer class the
     integer literals [c_1 .. c_m] it is compared with ([x = c], [x <> c] in a
     pure part where [x] is the class's variable) or carries, and the rest
     ("none of them").  A class is split when it is uniform, has a variable
     occurrence somewhere (one that only ever carries a literal is
     [drop_constant_args]'s), and, if it is an integer class, some literal.

     With [literal_positions], a Boolean class whose every occurrence, after
     the clause's definitions, is a literal, with both truth values
     occurring, and in which no well-founded unknown has a position, is split
     too, uniform or not, *per application*: each application of [P] with
     literal [c] at such a position becomes an application of the copy of
     [P] for [c] (with the clause's assignment to its other classes), and no
     clause is instantiated for it.  Exact (both answers): from a solution
     [s], [P_c(xs) := s(P)(xs with c inserted)] gives each rewritten atom the
     truth value of the input atom wherever the clause's definitions hold,
     and the clause is true wherever they fail, by its pure part, which is
     kept; conversely [P(xs) := \/_c (x_i = c /\ s'(P_c)(xs without x_i))]
     gives each input atom, whose argument there is [c], the value of the
     rewritten one.  A position an unknown is only ever applied to one
     literal at is [drop_constant_args]'s.

     The split: for each assignment [w] of values to the split classes, the
     instance of every clause in which each class of the clause has its value
     -- the class's term [t] gains the premise [t = c] (or, for "none of
     them", [t <> c_1 /\ .. /\ t <> c_m]) and every application of an unknown
     [P] becomes an application of the fresh unknown [P_w] (one per
     assignment to [P]'s own classes), without the positions of classes given
     a literal value; a position whose class is "none of them" is kept.  An
     unknown that carries only some of the classes is shared by the instances
     that agree on its classes.

     Equisatisfiable (both answers).  From a solution [s] of the input,
     [P_w(xs) := s(P)(xs with the literal values inserted)] solves each
     instance clause: a valuation either falsifies a premise, or falsifies
     the clause's other premises (and so makes it true), or, by uniformity,
     gives every occurrence of each class of the clause the value of its
     term, which then lies in [w]'s value of the class; each instance atom
     then has the truth value of the input atom.  Conversely, from a solution
     [s'] of the split problem, [P(xs) := \/_w (xs at P's class positions lie
     in w /\ s'(P_w)(xs without the dropped positions))] solves the input: a
     valuation that falsifies the clause's other premises gives all
     occurrences of each class of the clause one value, which lies in exactly
     one value [w_j] of the class; the instance for [w] has every premise
     false and atoms with the truth values of the input's.  Kinds survive: a
     slice of a functional unknown at a value of some of its inputs is a total
     function of the others (the output position is never split), and the
     combination is again total and single-valued since exactly one disjunct
     applies to each argument; a slice of a well-founded relation at one value
     of a position split together with its twin in the other half is a
     subrelation, and a union of well-founded relations on disjoint slices is
     well-founded, as no step leaves its slice.

     Only ordinary, functional and well-founded unknowns are split; any other
     kind, an unknown kept by the caller ([bpvs]) or in a stable clause, an
     unknown applied inside a clause's pure part, and problems with
     dependently quantified universals are left alone.  A split that would
     give one unknown more than [max_copies] copies, or more than
     [max_growth] times the input's clauses, is declined whole. *)

  type split_value = VBool of bool | VInt of Z.t | VRest

  let split_value_tag = function
    | VBool true -> "T"
    | VBool false -> "F"
    | VInt c -> if Z.sign c < 0 then "m" ^ Z.to_string (Z.neg c) else Z.to_string c
    | VRest -> "R"

  (* the variable an argument is, or the literal it is *)
  let arg_shape t =
    match t with
    | Term.Var (x, _, _) -> `Var x
    | _ when T_bool.is_true t -> `Lit (VBool true)
    | _ when T_bool.is_false t -> `Lit (VBool false)
    | Term.FunApp (T_int.Int n, [], _) -> `Lit (VInt n)
    | Term.FunApp (T_int.Neg, [ Term.FunApp (T_int.Int n, [], _) ], _) ->
        `Lit (VInt (Z.neg n))
    | _ -> `Other

  (* the pure atoms [x = c] and [x <> c] of [phi] with [x] an integer
     variable and [c] an integer literal ([Evaluator.isolate_target], exact),
     as pairs [(x, c)] *)
  let literal_tests phi =
    let pos, neg = Formula.atoms_of phi in
    Set.to_list (Set.union pos neg)
    |> List.filter_map ~f:(function
      | Atom.App (Predicate.Psym (T_bool.Eq | T_bool.Neq), [ t1; t2 ], _)
        when Term.is_int_sort (Term.sort_of t1) -> (
          match Set.to_list (Set.union (Term.fvs_of t1) (Term.fvs_of t2)) with
          | [ x ] -> (
              let is_target = function
                | Term.Var (y, _, _) -> Ident.tvar_equal x y
                | _ -> false
              in
              let occurs t = Set.mem (Term.fvs_of t) x in
              match Evaluator.isolate_target ~is_target ~occurs t1 t2 with
              | Some c when Set.is_empty (Term.fvs_of c) -> (
                  match arg_shape (Evaluator.simplify_term c) with
                  | `Lit (VInt n) -> Some (x, n)
                  | _ -> None)
              | _ -> None
              | exception exn_ when not (Common.Timer.is_async exn_) -> None)
          | _ -> None)
      | _ -> None)

  (* the variable pairs [x = y] that [phi] entails ([neg = false]) or that
     its negation entails ([neg = true]), read syntactically: an equation
     between two variables (an integer one through its linear form [x - y]),
     a conjunction entailing what either side does, a disjunction what both
     sides do.  Sound and incomplete.  The pairs are ordered by name. *)
  let rec entailed_var_eqs ~neg phi =
    let pair x y =
      if String.( <= ) (Ident.name_of_tvar x) (Ident.name_of_tvar y) then (x, y)
      else (y, x)
    in
    let inter a b = List.filter a ~f:(fun p -> List.mem b p ~equal:Stdlib.( = )) in
    let var_pair t1 t2 =
      match (t1, t2) with
      | Term.Var (x, _, _), Term.Var (y, _, _) -> Some (pair x y)
      | _ when Term.is_int_sort (Term.sort_of t1) -> (
          match
            Normalizer.linear_int_monomials_of (Value.Int Z.one)
              (T_int.mk_sub t1 t2)
          with
          | monos -> (
              match Map.Poly.to_alist monos with
              | [ (Some (Term.Var (x, _, _)), a); (Some (Term.Var (y, _, _)), b) ]
                when Stdlib.( = ) (Value.add a b) (Value.Int Z.zero)
                     && (Stdlib.( = ) a (Value.Int Z.one)
                        || Stdlib.( = ) b (Value.Int Z.one)) ->
                  Some (pair x y)
              | _ -> None)
          | exception exn_ when not (Common.Timer.is_async exn_) -> None)
      | _ -> None
    in
    match phi with
    | Formula.UnaryOp (Formula.Not, p, _) -> entailed_var_eqs ~neg:(not neg) p
    | Formula.BinaryOp (Formula.And, a, b, _) ->
        let ea = entailed_var_eqs ~neg a and eb = entailed_var_eqs ~neg b in
        if neg then inter ea eb else ea @ eb
    | Formula.BinaryOp (Formula.Or, a, b, _) ->
        let ea = entailed_var_eqs ~neg a and eb = entailed_var_eqs ~neg b in
        if neg then ea @ eb else inter ea eb
    | Formula.Atom (Atom.App (Predicate.Psym T_bool.Eq, [ t1; t2 ], _), _)
      when not neg ->
        Option.to_list (var_pair t1 t2)
    | Formula.Atom (Atom.App (Predicate.Psym T_bool.Neq, [ t1; t2 ], _), _)
      when neg ->
        Option.to_list (var_pair t1 t2)
    | _ -> []

  (* per splittable unknown: its arity and candidate positions, a WF
     unknown's position [i] of the first half standing for itself and its
     twin [i + n]; [ints]: integer positions too *)
  let split_positions ~ints kinds senv pvs =
    Set.fold pvs ~init:Map.Poly.empty ~f:(fun acc pv ->
        let t = Ident.pvar_to_tvar pv in
        let sorts =
          List.map ~f:Logic.ExtTerm.to_old_sort
            (Logic.Sort.args_of (Map.Poly.find_exn senv t))
        in
        let n = List.length sorts in
        let ok i =
          let s = List.nth_exn sorts i in
          Term.is_bool_sort s || (ints && Term.is_int_sort s)
        in
        let positions =
          match Map.Poly.find kinds t with
          | Some Kind.Ord -> List.filter (List.range 0 n) ~f:ok
          | Some Kind.FN -> List.filter (List.range 0 (n - 1)) ~f:ok
          | Some Kind.WF when n mod 2 = 0 ->
              List.filter (List.range 0 (n / 2)) ~f:(fun i ->
                  ok i
                  && Stdlib.( = ) (List.nth_exn sorts i)
                       (List.nth_exn sorts (i + (n / 2))))
          | _ -> []
        in
        if List.is_empty positions then acc
        else Map.Poly.set acc ~key:pv ~data:(n, positions))

  (* the pass over a problem: the split problem and the unknowns it adds, with
     their sorts; the input unchanged and [[]] when no class is split or the
     split is declined.  [bpvs] are never split. *)
  let split_constant_params ?(bpvs = Set.Poly.empty) ?(ints = true)
      ?(literal_positions = false) ?(max_literals = 3) ?(max_copies = 8)
      ?(max_growth = 16) pcsp =
    let none = (pcsp, []) in
    if PCSP.Problem.is_cnf pcsp then none
    else
      let params = PCSP.Problem.params_of pcsp in
      if
        not
          (PCSP.Params.is_empty_dq_universals params.PCSP.Params.dq_universals)
      then none
      else
        let senv = PCSP.Problem.senv_of pcsp in
        let kinds = PCSP.Problem.kind_map_of pcsp in
        let stable = ClauseSet.pvs_of (PCSP.Problem.stable_clauses_of pcsp) in
        let pvs =
          Set.Poly.filter_map (Map.key_set senv) ~f:(fun t ->
              if Set.mem bpvs t || Set.mem stable t then None
              else Some (Ident.tvar_to_pvar t))
        in
        let exi_senv = Logic.to_old_sort_env_map senv in
        let is_wf pv =
          match Map.Poly.find kinds (Ident.pvar_to_tvar pv) with
          | Some Kind.WF -> true
          | _ -> false
        in
        (* filled by the pass: each split unknown with its arity, its split
           positions (first-half indices for a WF unknown) with their
           classes, and its copies *)
        let found = ref [] in
        let declined = ref false in
        let summary = ref "" in
        let n_classes = ref 0 in
        let n_per_app = ref 0 in
        try
          let pcsp' =
            PCSP.Problem.map_raw_old_exn pcsp ~f:(fun inp ->
                let cls =
                  Set.to_list inp
                  |> List.concat_map ~f:(fun (uni_senv, phi) ->
                      Set.to_list (Formula.cnf_of exi_senv phi)
                      |> List.map ~f:(fun cl -> (uni_senv, cl)))
                in
                let in_pure =
                  List.fold cls ~init:Set.Poly.empty
                    ~f:(fun s (_, (_, _, phi)) ->
                      Set.union s (Formula.pvs_of phi))
                in
                let cand = split_positions ~ints kinds senv (Set.diff pvs in_pure) in
                if Map.Poly.is_empty cand then inp
                else
                  (* the key of argument [i] of an application of [pv] with
                     [n] arguments: the unknown and the (first-half) index *)
                  let key_of pv n i =
                    match Map.Poly.find cand pv with
                    | Some (n', ps) when n = n' ->
                        let i = if is_wf pv && i >= n / 2 then i - (n / 2) else i in
                        if List.mem ps i ~equal:( = ) then Some (pv, i) else None
                    | _ -> None
                  in
                  (* each clause's occurrences of candidate positions, with
                     the argument read through the clause's definitions, and
                     the clause's literal tests *)
                  let occs, tests, norms =
                    List.unzip3
                    @@ List.map cls ~f:(fun (_, (ps, ns, phi)) ->
                        let defs = lazy (ClauseCone.definitions phi) in
                        (* the clause's premises' variable equations, each
                           variable read as the least-named one it is
                           equated with: a copy assigned [x' = x] in every
                           arm of a disjunctive premise passes [x] on *)
                        let rep =
                          lazy
                            (let par = Hashtbl.Poly.create () in
                             let rec root x =
                               match Hashtbl.Poly.find par x with
                               | Some y when not (Ident.tvar_equal x y) -> root y
                               | _ -> x
                             in
                             List.iter (entailed_var_eqs ~neg:true phi)
                               ~f:(fun (x, y) ->
                                 let rx = root x and ry = root y in
                                 if not (Ident.tvar_equal rx ry) then
                                   if
                                     String.( <= ) (Ident.name_of_tvar rx)
                                       (Ident.name_of_tvar ry)
                                   then Hashtbl.Poly.set par ~key:ry ~data:rx
                                   else Hashtbl.Poly.set par ~key:rx ~data:ry);
                             root)
                        in
                        let norm t =
                          let t =
                            ClauseCone.substitute_scalar_definitions
                              (Lazy.force defs) t
                          in
                          if Set.is_empty (Term.fvs_of t) then
                            Evaluator.simplify_term t
                          else
                            match t with
                            | Term.Var (x, s, info) ->
                                Term.mk_var ~info ((Lazy.force rep) x) s
                            | _ -> t
                        in
                        ( Set.to_list (Set.union ps ns)
                          |> List.concat_map ~f:(function
                            | Atom.App (Predicate.Var (pv, _), ts, _) ->
                                let n = List.length ts in
                                List.filter_mapi ts ~f:(fun i t ->
                                    Option.map (key_of pv n i) ~f:(fun k ->
                                        (k, norm t)))
                            | _ -> []),
                          lazy
                            (List.map (literal_tests phi) ~f:(fun (x, c) ->
                                 ((Lazy.force rep) x, c))),
                          norm ))
                  in
                  (* a position whose argument is neither a variable nor a
                     literal somewhere is not split *)
                  let bad = Hash_set.Poly.create () in
                  List.iter occs
                    ~f:
                      (List.iter ~f:(fun (k, t) ->
                           match arg_shape t with
                           | `Other -> Hash_set.add bad k
                           | _ -> ()));
                  let occs =
                    List.map occs
                      ~f:(List.filter ~f:(fun (k, _) -> not (Hash_set.mem bad k)))
                  in
                  (* the classes: positions joined by a shared variable *)
                  let parent = Hashtbl.Poly.create () in
                  let rec find k =
                    match Hashtbl.Poly.find parent k with
                    | None -> k
                    | Some k' ->
                        let r = find k' in
                        Hashtbl.Poly.set parent ~key:k ~data:r;
                        r
                  in
                  let union a b =
                    let ra = find a and rb = find b in
                    if not (Stdlib.( = ) ra rb) then
                      Hashtbl.Poly.set parent ~key:ra ~data:rb
                  in
                  List.iter occs ~f:(fun os ->
                      let by_var = Hashtbl.Poly.create () in
                      List.iter os ~f:(fun (k, t) ->
                          match arg_shape t with
                          | `Var x -> (
                              match Hashtbl.Poly.find by_var x with
                              | Some k' -> union k k'
                              | None -> Hashtbl.Poly.set by_var ~key:x ~data:k)
                          | _ -> ()));
                  (* per class: whether it is uniform, has a variable
                     occurrence, and its literals *)
                  let broken = Hash_set.Poly.create () in
                  let has_var = Hash_set.Poly.create () in
                  let lits = Hashtbl.Poly.create () in
                  (* per class: the truth values its Boolean literal
                     occurrences carry, and whether a well-founded unknown
                     has a position in it *)
                  let bool_lits = Hashtbl.Poly.create () in
                  let has_wf = Hash_set.Poly.create () in
                  let add_lit r c =
                    Hashtbl.Poly.update lits r ~f:(function
                      | None -> [ c ]
                      | Some cs -> if List.mem cs c ~equal:Z.equal then cs else c :: cs)
                  in
                  List.iter (List.zip_exn occs tests) ~f:(fun (os, tests) ->
                      let per = Hashtbl.Poly.create () in
                      List.iter os ~f:(fun (k, t) ->
                          let r = find k in
                          (match arg_shape t with
                          | `Var x ->
                              Hash_set.add has_var r;
                              List.iter (Lazy.force tests) ~f:(fun (y, c) ->
                                  if Ident.tvar_equal x y then add_lit r c)
                          | `Lit (VInt c) -> add_lit r c
                          | `Lit (VBool b) ->
                              Hashtbl.Poly.update bool_lits r ~f:(function
                                | None -> [ b ]
                                | Some bs ->
                                    if List.mem bs b ~equal:Bool.equal then bs
                                    else b :: bs)
                          | _ -> ());
                          if is_wf (fst k) then Hash_set.add has_wf r;
                          match Hashtbl.Poly.find per r with
                          | None -> Hashtbl.Poly.set per ~key:r ~data:t
                          | Some t' ->
                              if not (ClauseCone.same t t') then
                                Hash_set.add broken r));
                  let is_int_class r =
                    let pv, i = r in
                    let sorts =
                      Logic.Sort.args_of
                        (Map.Poly.find_exn senv (Ident.pvar_to_tvar pv))
                    in
                    Term.is_int_sort
                      (Logic.ExtTerm.to_old_sort (List.nth_exn sorts i))
                  in
                  (* a Boolean class split per application
                     ([literal_positions]): every occurrence, after the
                     clause's definitions, is a literal, both truth values
                     occur, and no well-founded unknown has a position in it
                     (a slice of such a relation at a pair of distinct values
                     of a position and its twin is not a union of
                     well-founded slices); uniformity is not needed, since
                     each application names its own copy *)
                  let per_application r =
                    literal_positions
                    && (not (Hash_set.mem has_var r))
                    && (not (Hash_set.mem has_wf r))
                    && (not (is_int_class r))
                    &&
                    match Hashtbl.Poly.find bool_lits r with
                    | Some [ _; _ ] -> true
                    | _ -> false
                  in
                  (* the values of each split class *)
                  let domain r =
                    if per_application r then Some [ VBool false; VBool true ]
                    else if Hash_set.mem broken r || not (Hash_set.mem has_var r) then None
                    else if is_int_class r then
                      match Hashtbl.Poly.find lits r with
                      | Some cs when List.length cs <= max_literals ->
                          Some
                            (List.map (List.sort cs ~compare:Z.compare) ~f:(fun c -> VInt c)
                            @ [ VRest ])
                      | _ -> None
                    else Some [ VBool false; VBool true ]
                  in
                  let roots =
                    List.concat occs
                    |> List.map ~f:(fun (k, _) -> find k)
                    |> List.dedup_and_sort ~compare:Stdlib.compare
                    |> List.filter_map ~f:(fun r ->
                        Option.map (domain r) ~f:(fun d -> (r, d)))
                  in
                  let index = Hashtbl.Poly.create () in
                  List.iteri roots ~f:(fun j (r, _) ->
                      Hashtbl.Poly.set index ~key:r ~data:j);
                  let domains = Array.of_list (List.map roots ~f:snd) in
                  let per_app =
                    Array.of_list (List.map roots ~f:(fst >> per_application))
                  in
                  let class_no k = Hashtbl.Poly.find index (find k) in
                  (* per unknown: (arity, [(position, class)]) *)
                  let split =
                    Map.Poly.filter_mapi cand ~f:(fun ~key:pv ~data:(n, ps) ->
                        let pcs =
                          List.filter_map ps ~f:(fun i ->
                              Option.map (class_no (pv, i)) ~f:(fun j -> (i, j)))
                        in
                        if List.is_empty pcs then None else Some (n, pcs))
                  in
                  let classes_of pcs =
                    List.dedup_and_sort ~compare:Int.compare (List.map pcs ~f:snd)
                  in
                  (* the clause's classes with the term each has there (a
                     class split per application has no single term and is
                     not instantiated: each application picks its copy) *)
                  let clause_classes =
                    List.map occs ~f:(fun os ->
                        List.filter_map os ~f:(fun (k, t) ->
                            Option.bind (class_no k) ~f:(fun j ->
                                if per_app.(j) then None else Some (j, t)))
                        |> List.dedup_and_sort ~compare:(fun (a, _) (b, _) ->
                               Int.compare a b))
                  in
                  let size cs =
                    List.fold cs ~init:1 ~f:(fun n j -> n * List.length domains.(j))
                  in
                  let copies_ok =
                    Map.Poly.for_all split ~f:(fun (_, pcs) ->
                        size (classes_of pcs) <= max_copies)
                  in
                  let growth =
                    List.sum (module Int) clause_classes ~f:(fun jc ->
                        size (List.map jc ~f:fst))
                  in
                  if Map.Poly.is_empty split then inp
                  else if
                    (not copies_ok) || growth > max_growth * List.length cls
                  then (
                    declined := true;
                    inp)
                  else
                    let tag_of cs (w : (int, split_value) Map.Poly.t) =
                      String.concat_map_list ~sep:"_" cs ~f:(fun j ->
                          split_value_tag (Map.Poly.find_exn w j))
                    in
                    let assignments cs =
                      List.fold cs ~init:[ Map.Poly.empty ] ~f:(fun ws j ->
                          List.concat_map ws ~f:(fun w ->
                              List.map domains.(j) ~f:(fun v ->
                                  Map.Poly.set w ~key:j ~data:v)))
                    in
                    (* the argument positions an application of [pv] loses
                       under [w]: those of the classes given a literal *)
                    let dropped pv n pcs w =
                      Set.Poly.of_list
                      @@ List.concat_map pcs ~f:(fun (i, j) ->
                          match Map.Poly.find_exn w j with
                          | VRest -> []
                          | _ -> if is_wf pv then [ i; i + (n / 2) ] else [ i ])
                    in
                    let copies =
                      Map.Poly.mapi split ~f:(fun ~key:pv ~data:(n, pcs) ->
                          let cs = classes_of pcs in
                          ( n,
                            pcs,
                            List.map (assignments cs) ~f:(fun w ->
                                let tag = tag_of cs w in
                                ( tag,
                                  w,
                                  dropped pv n pcs w,
                                  Ident.tvar_to_pvar
                                  @@ Ident.mk_fresh_tvar
                                       ~prefix:
                                         (Some
                                            (Ident.name_of_pvar pv ^ "_split" ^ tag ^ "_"))
                                       () )) ))
                    in
                    n_classes := List.length roots;
                    n_per_app := Array.count per_app ~f:Fn.id;
                    summary :=
                      String.concat_map_list ~sep:"; " roots ~f:(fun ((pv, i), d) ->
                          sprintf "class of %s#%d%s: %s" (Ident.name_of_pvar pv) i
                            (if per_application (pv, i) then " (per application)"
                             else "")
                            (String.concat_map_list ~sep:"," d ~f:split_value_tag));
                    found :=
                      Map.Poly.to_alist copies
                      |> List.map ~f:(fun (pv, (n, pcs, qs)) ->
                          ( pv,
                            n,
                            List.map pcs ~f:(fun (i, j) -> (i, j, domains.(j))),
                            qs ));
                    (* [w] gives the clause's instantiated classes their
                       values; a class split per application takes the
                       literal the application itself carries there, read
                       through the clause's definitions ([norm]) *)
                    let rewrite norm w = function
                      | Atom.App (Predicate.Var (pv, sorts), ts, info) as a -> (
                          match Map.Poly.find copies pv with
                          | None -> a
                          | Some (_, pcs, qs) ->
                              let w =
                                List.fold pcs ~init:w ~f:(fun w (i, j) ->
                                    if not per_app.(j) then w
                                    else
                                      match arg_shape (norm (List.nth_exn ts i)) with
                                      | `Lit (VBool _ as v) -> Map.Poly.set w ~key:j ~data:v
                                      | _ ->
                                          failwith
                                            "split_constant_params: a \
                                             per-application position is not \
                                             a literal")
                              in
                              let tag = tag_of (classes_of pcs) w in
                              let _, _, is, q =
                                List.find_exn qs ~f:(fun (tag', _, _, _) ->
                                    String.equal tag tag')
                              in
                              Atom.mk_app ~info
                                (Predicate.Var (q, sub_list sorts is))
                                (sub_list ts is))
                      | a -> a
                    in
                    let lit_term = function
                      | VBool b -> T_bool.make b
                      | VInt c -> T_int.mk_int c
                      | VRest -> assert false
                    in
                    Set.Poly.of_list
                    @@ List.concat_map
                         (List.zip_exn (List.zip_exn cls clause_classes) norms)
                         ~f:(fun (((uni_senv, (ps, ns, phi)), jc), norm) ->
                           List.filter_map
                             (assignments (List.map jc ~f:fst))
                             ~f:(fun w ->
                               (* each class's premise as clause disjuncts:
                                  [t <> c] for a literal value, [t = c_i] for
                                  each literal of the class for the rest; a
                                  literal term decides it outright *)
                               let premises =
                                 List.map jc ~f:(fun (j, t) ->
                                     let v = Map.Poly.find_exn w j in
                                     let lits =
                                       List.filter_map domains.(j) ~f:(function
                                         | VRest -> None
                                         | v -> Some v)
                                     in
                                     match (arg_shape t, v) with
                                     | `Lit v', VRest ->
                                         if List.mem lits v' ~equal:Stdlib.( = )
                                         then `Trivial
                                         else `Ok []
                                     | `Lit v', v ->
                                         if Stdlib.( = ) v v' then `Ok [] else `Trivial
                                     | _, VRest ->
                                         `Ok
                                           (List.map lits ~f:(fun c ->
                                                Formula.eq t (lit_term c)))
                                     | _, v -> `Ok [ Formula.neq t (lit_term v) ])
                               in
                               if
                                 List.exists premises ~f:(function
                                   | `Trivial -> true
                                   | `Ok _ -> false)
                               then None
                               else
                                 let ds =
                                   List.concat_map premises ~f:(function
                                     | `Ok d -> d
                                     | `Trivial -> [])
                                 in
                                 (* under its premise a class whose reading
                                    is a variable may be read as its
                                    literal value: the variable is replaced
                                    by it throughout the clause (the premise
                                    stays, so the clause is equivalent);
                                    without this the instance keeps the
                                    input's case analysis on the value,
                                    with the premise beside it *)
                                 let sub =
                                   Map.Poly.of_alist_reduce
                                     ~f:(fun a _ -> a)
                                     (List.filter_map jc ~f:(fun (j, t) ->
                                          match
                                            (arg_shape t, Map.Poly.find_exn w j)
                                          with
                                          | _, VRest -> None
                                          | `Var x, v -> Some (x, lit_term v)
                                          | _ -> None))
                                 in
                                 let inst a =
                                   if Map.Poly.is_empty sub then a
                                   else Atom.subst sub a
                                 in
                                 let ps = Set.Poly.map ps ~f:(rewrite norm w >> inst) in
                                 let ns = Set.Poly.map ns ~f:(rewrite norm w >> inst) in
                                 let phi =
                                   let phi = Formula.or_of (phi :: ds) in
                                   if Map.Poly.is_empty sub then phi
                                   else Formula.subst sub phi
                                 in
                                 let senv, phi =
                                   ClauseOld.to_formula
                                   @@ ClauseOld.reduce_sort_map
                                        (Logic.of_old_sort_env_map uni_senv, ps, ns, phi)
                                 in
                                 Some (Logic.to_old_sort_env_map senv, phi))))
          in
          if !declined then (
            Common.PhaseTime.event "const-split/declined-size";
            none)
          else if List.is_empty !found then none
          else
            let entries =
              List.map !found ~f:(fun (pv, n, pcs, qs) ->
                  let p = Ident.pvar_to_tvar pv in
                  let sort = Map.Poly.find_exn senv p in
                  let kind = Map.Poly.find_exn kinds p in
                  ( p,
                    sort,
                    kind,
                    n,
                    pcs,
                    List.map qs ~f:(fun (_, w, is, q) ->
                        ( w,
                          is,
                          Ident.pvar_to_tvar q,
                          Logic.Sort.mk_fun
                            (sub_list (Logic.Sort.args_of sort) is
                            @ [ Logic.ExtTerm.SBool ]) )) ))
            in
            Debug.print
            @@ lazy
                 (sprintf "[split_constant_params] %s; %s" !summary
                    (String.concat_map_list ~sep:"; " entries
                       ~f:(fun (p, _, _, _, _, qs) ->
                         sprintf "%s into %s" (Ident.name_of_tvar p)
                           (String.concat_map_list ~sep:"," qs ~f:(fun (_, _, q, _) ->
                                Ident.name_of_tvar q)))));
            Common.PhaseTime.event "const-split/fired";
            Common.PhaseTime.event (sprintf "const-split/classes=%d" !n_classes);
            if !n_per_app > 0 then
              Common.PhaseTime.event
                (sprintf "const-split/per-application-classes=%d" !n_per_app);
            Common.PhaseTime.event
              (sprintf "const-split/unknowns=%d" (List.length entries));
            (* [P(xs) := \/_w (xs at the split positions lie in w /\ P_w(rest))] *)
            let definition (sort, kind, n, pcs, qs) =
              let xs =
                List.map (Logic.Sort.args_of sort) ~f:(fun s ->
                    (Ident.mk_fresh_tvar (), s))
              in
              let var i =
                let x, s = List.nth_exn xs i in
                Term.mk_var x (Logic.ExtTerm.to_old_sort s)
              in
              let guard i v lits =
                match v with
                | VBool b -> Formula.eq (var i) (T_bool.make b)
                | VInt c -> Formula.eq (var i) (T_int.mk_int c)
                | VRest ->
                    Formula.and_of
                      (List.filter_map lits ~f:(function
                        | VInt c -> Some (Formula.neq (var i) (T_int.mk_int c))
                        | _ -> None))
              in
              Logic.Term.mk_lambda xs
              @@ Logic.BoolTerm.or_of
              @@ List.map qs ~f:(fun (w, is, q, _) ->
                  Logic.BoolTerm.and_of
                    (Logic.ExtTerm.mk_var_app q
                       (List.map (sub_list xs is) ~f:(fst >> Logic.ExtTerm.mk_var))
                    :: List.concat_map pcs ~f:(fun (i, j, dom) ->
                        let v = Map.Poly.find_exn w j in
                        let is' =
                          if Kind.is_wf kind then [ i; i + (n / 2) ] else [ i ]
                        in
                        List.map is' ~f:(fun i ->
                            Logic.ExtTerm.of_old_formula (guard i v dom)))))
            in
            let params = PCSP.Problem.params_of pcsp' in
            (* the declared candidate atoms of [p] go to each copy [q] with
               every argument the copy drops replaced by the literal its
               assignment gives it (the copies drop exactly the positions of
               the classes given a literal, so none is lost):
               [P(xs) = \/_w (guards_w /\ P_w(rest))] and [guards_w] fixes
               each dropped position to its literal *)
            let defs_of kind n pcs w =
              List.concat_map pcs ~f:(fun (i, j, _) ->
                  let lit =
                    match Map.Poly.find_exn w j with
                    | VBool b -> Some (T_bool.make b)
                    | VInt c -> Some (T_int.mk_int c)
                    | VRest -> None
                  in
                  match lit with
                  | None -> []
                  | Some t ->
                      List.map
                        (if Kind.is_wf kind then [ i; i + (n / 2) ] else [ i ])
                        ~f:(fun i -> (i, t)))
            in
            let params =
              List.fold entries ~init:params
                ~f:(fun params (p, sort, kind, n, pcs, qs) ->
                  List.fold qs ~init:params ~f:(fun params (w, is, q, _) ->
                      let keep i = not (Set.mem is i) in
                      PCSP.Params.move_template_tiers
                        ~arity:(List.length (Logic.Sort.args_of sort))
                        ~from:p ~to_:q ~keep
                      @@ PCSP.Params.move_candidate_atoms params ~from:p
                           ~defs:(fun _ -> defs_of kind n pcs w)
                           ~on_lost:(fun lost ->
                             Debug.print
                             @@ lazy
                                  (sprintf
                                     "[split_constant_params] %s: %d declared \
                                      candidate atom(s) not carried to %s: %s"
                                     (Ident.name_of_tvar p) (List.length lost)
                                     (Ident.name_of_tvar q)
                                     (String.concat_map_list ~sep:" | " lost
                                        ~f:Formula.str_of)))
                           ~sorts:
                             (List.map (Logic.Sort.args_of sort)
                                ~f:Logic.ExtTerm.to_old_sort)
                           ~to_:q ~keep))
            in
            let remove m =
              List.fold entries ~init:m ~f:(fun m (p, _, _, _, _, _) ->
                  Map.Poly.remove m p)
            in
            let added =
              List.concat_map entries ~f:(fun (_, _, kind, _, _, qs) ->
                  List.map qs ~f:(fun (_, _, q, qsort) -> (q, qsort, kind)))
            in
            ( PCSP.Problem.update_params pcsp'
                {
                  params with
                  PCSP.Params.senv =
                    Map.force_merge (remove params.PCSP.Params.senv)
                      (Map.Poly.of_alist_exn
                      @@ List.map added ~f:(fun (q, s, _) -> (q, s)));
                  kind_map =
                    Map.force_merge
                      (remove params.PCSP.Params.kind_map)
                      (Map.Poly.of_alist_exn
                      @@ List.map added ~f:(fun (q, _, k) -> (q, k)));
                  sol_for_eliminated =
                    Map.force_merge params.PCSP.Params.sol_for_eliminated
                      (Map.Poly.of_alist_exn
                      @@ List.map entries ~f:(fun (p, sort, kind, n, pcs, qs) ->
                          (p, definition (sort, kind, n, pcs, qs))));
                },
              List.map added ~f:(fun (q, s, _) -> (q, s)) )
        with exn when not (Common.Timer.is_async exn) ->
          Debug.print @@ lazy ("[split_constant_params] " ^ Exn.to_string exn);
          none
end
