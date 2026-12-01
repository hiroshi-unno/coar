open Core
open Common
open Common.Ext
open Common.Combinator
open Ast
open Ast.LogicOld

(* ToDo *)
module Debug = Debug.Make ((val Debug.Config.disable))

type query = Formula.t
type t = { preds : Pred.t list; query : query }

(* the shared verdict, kept spellable here because callers have said
   [MuCLP.Problem.Valid] for years; the type equation makes the two the same
   type, so both spellings are interchangeable *)
type solution = Common.Verdict.t = Valid | Invalid | Unknown | Timeout

let make preds query = { preds; query }
exception Syntax_error of string
let flip_solution = Common.Verdict.flip
let str_of_solution = Common.Verdict.str_of
let lts_str_of_solution = Common.Verdict.lts_str_of

(* The SMT-LIB [declare-datatypes] commands this format's reader takes as a
   prelude, one per declaration group of a datatype the problem mentions, so
   that a printed problem over datatypes reads back.  Empty for a problem
   without datatypes, which then prints exactly as before.  The reader takes
   only monomorphic datatypes, and so does this: a parametric one, or a field
   of a sort SMT-LIB's core, integers, reals, arrays and datatypes cannot
   spell, is refused rather than printed as a file that reads differently. *)
let datatype_prelude muclp =
  (* The SMT reader retains bars around literal-like and reserved names. *)
  let symbol name =
    let quoted = String.length name >= 2
      && Char.equal name.[0] '|' && Char.equal name.[String.length name - 1] '|' in
    let plain = not (String.is_empty name) && not (Char.is_digit name.[0])
      && String.for_all name ~f:(fun c ->
          Char.is_alphanum c || String.mem "~!@$%^&*_-+=<>.?/" c) in
    if quoted || plain then name else "|" ^ name ^ "|"
  in
  let rec smt_sort = function
    | T_int.SInt -> "Int"
    | T_bool.SBool -> "Bool"
    | T_real.SReal -> "Real"
    | T_array.SArray (s1, s2) ->
        sprintf "(Array %s %s)" (smt_sort s1) (smt_sort s2)
    | T_dt.SDT dt when List.is_empty (Datatype.params_of dt) ->
        symbol (Datatype.name_of dt)
    | s ->
        failwith
          (sprintf "a datatype field of sort %s has no spelling in this format"
             (Term.str_of_sort s))
  in
  let formulas =
    muclp.query :: List.map muclp.preds ~f:(fun (pred : Pred.t) -> pred.body)
  in
  let roots = DTEnv.of_formulas formulas |> Map.Poly.data in
  let visited = ref Set.Poly.empty in
  let definitions = ref Map.Poly.empty in
  let owners = ref Map.Poly.empty in
  let ordered = ref [] in
  let rec visit_sort = function
    | T_dt.SDT dt when not (Datatype.is_undef dt) -> visit dt
    | T_array.SArray (s1, s2) -> visit_sort s1; visit_sort s2
    | _ -> ()
  and visit t =
    let members =
      List.sort (Datatype.dts_of t) ~compare:(fun a b ->
          String.compare (Datatype.name_of_dt a) (Datatype.name_of_dt b))
    in
    let key =
      List.map members ~f:(fun dt ->
          Datatype.structural_sort_key
            (T_dt.SDT { t with Datatype.name = Datatype.name_of_dt dt }))
    in
    (* Instance keys are nominal; consistency of their definitions is a
       separate obligation, including declarations reached only by metadata. *)
    (match Map.Poly.find !definitions key with
    | Some previous when Stdlib.compare previous (Datatype.dts_of t) <> 0 ->
        failwith (sprintf "distinct datatype groups share the printed sort name %s"
          (Datatype.name_of t))
    | _ -> definitions := Map.Poly.set !definitions ~key ~data:(Datatype.dts_of t));
    if not (Set.mem !visited key) then (
      if not (List.is_empty (Datatype.params_of t)) then
        failwith
          (sprintf "the datatype %s is parametric, which this format cannot declare"
             (Datatype.name_of t));
      (* This syntax has one printed name per sort, with no instance
         annotation. Distinct structural groups cannot share that name. *)
      List.iter members ~f:(fun dt ->
          let name = Datatype.name_of_dt dt in
          match Map.find !owners name with
          | Some old when not (List.equal Sexp.equal old key) ->
              failwith (sprintf "distinct datatype groups share the printed sort name %s" name)
          | _ -> owners := Map.set !owners ~key:name ~data:key);
      visited := Set.add !visited key;
      List.iter (Datatype.dts_of t) ~f:(fun dt ->
          let member = { t with Datatype.name = Datatype.name_of_dt dt } in
          List.iter (Datatype.conses_of_dt dt) ~f:(fun cons ->
              List.iter (Datatype.sorts_of_cons member cons) ~f:visit_sort));
      ordered := t :: !ordered)
  in
  List.iter muclp.preds ~f:(fun (pred : Pred.t) ->
      List.iter pred.args ~f:(fun (_, sort) -> visit_sort sort));
  List.iter formulas ~f:(fun phi ->
      Set.iter (Formula.quantified_sort_env_of phi)
        ~f:(fun (_, sort) -> visit_sort sort));
  List.iter roots ~f:(fun t ->
      if not (Datatype.is_undef t) then visit t);
  let groups = List.rev !ordered in
  List.map groups ~f:(fun t ->
      let dts = Datatype.dts_of t in
      sprintf "(declare-datatypes (%s) (%s))"
        (String.concat_map_list ~sep:" " dts ~f:(fun dt ->
             sprintf "(%s 0)" (symbol (Datatype.name_of_dt dt))))
        (String.concat_map_list ~sep:" " dts ~f:(fun dt ->
             let t = { t with Datatype.name = Datatype.name_of_dt dt } in
             sprintf "(%s)"
             (* the reader keeps constructors in their declared order, so
                printing them in order gives back the declaration and a
                printed file prints again unchanged *)
             @@ String.concat_map_list ~sep:" "
                  (Datatype.conses_of_dt dt)
                  ~f:(fun cons ->
                    sprintf "(%s)"
                    @@ String.concat ~sep:" "
                    @@ symbol (Datatype.name_of_cons cons)
                       :: List.map (Datatype.sels_of_cons cons) ~f:(fun sel ->
                              sprintf "(%s %s)" (symbol (Datatype.name_of_sel sel))
                                (smt_sort (Datatype.sort_of_sel t sel)))))))

let str_of muclp =
  String.concat_map_list (datatype_prelude muclp) ~f:(fun d -> d ^ "\n")
  ^ sprintf "%s\ns.t.\n%s"
      (Formula.str_of muclp.query)
      (Pred.str_of_list muclp.preds)

let has_only_mu muclp =
  List.for_all ~f:(fun pred -> Stdlib.( = ) pred.kind Predicate.Mu) muclp.preds

let has_only_nu muclp =
  List.for_all ~f:(fun pred -> Stdlib.( = ) pred.kind Predicate.Nu) muclp.preds

(* A negated atom is a literal: an IEEE comparison or classification has no
   negated symbol (its negation is not another comparison at NaN), so
   negation normal form leaves [not a] for it. *)
let is_literal fml =
  Formula.is_atom fml
  || Formula.is_neg fml
     &&
     let _, inner, _ = Formula.let_unop fml in
     Formula.is_atom inner

let has_only_exists muclp =
  let rec check fml =
    if is_literal fml then true
    else if Formula.is_and fml || Formula.is_or fml then
      let _, fml_left, fml_right, _ = Formula.let_binop fml in
      check fml_left && check fml_right
    else if Formula.is_forall fml then false
    else if Formula.is_exists fml then check @@ snd3 @@ Formula.let_exists fml
    else failwith "not implemented"
    (*Debug.print @@ lazy (sprintf "not implemented for: %s" @@ Formula.str_of fml)*)
  in
  List.for_all
    ~f:(Evaluator.simplify >> check)
    (muclp.query :: List.map muclp.preds ~f:(fun pred -> pred.body))

let has_only_forall muclp =
  let rec check fml =
    if is_literal fml then true
    else if Formula.is_and fml || Formula.is_or fml then
      let _, fml_left, fml_right, _ = Formula.let_binop fml in
      check fml_left && check fml_right
    else if Formula.is_forall fml then check @@ snd3 @@ Formula.let_forall fml
    else if Formula.is_exists fml then false
    else failwith "not implemented"
  in
  List.for_all ~f:check
    (muclp.query :: List.map muclp.preds ~f:(fun pred -> pred.body))

let has_no_quantifier muclp = has_only_exists muclp && has_only_forall muclp

(* [elim_neg muclp] removes [=>], [<=>], xor and negation from the query and
   the bodies: the formulas are put in negation normal form and a negated
   predicate application [not (P ts)] becomes [P_neg ts], where [P_neg] is the
   dual of [P] (fixpoint operator flipped, body complemented), inserted right
   after [P].  Every backend assumes the atom / and / or / forall / exists
   fragment — [has_only_forall] fails on anything else, MuCyc and MuStrat
   mis-read [not]/[=>] — so this runs once, at parse time.  A problem without
   such constructs is returned
   unchanged. *)
let elim_neg muclp =
  let rec needs = function
    | Formula.Atom (_, _) -> false
    | Formula.UnaryOp (Formula.Not, Formula.Atom (atom, _), _) ->
        Atom.is_pvar_app atom
    | Formula.UnaryOp (Formula.Not, _, _) -> true
    | Formula.BinaryOp ((Formula.Imply | Formula.Iff | Formula.Xor), _, _, _) ->
        true
    | Formula.BinaryOp (_, phi1, phi2, _) -> needs phi1 || needs phi2
    | Formula.Bind (_, _, phi, _) -> needs phi
    | Formula.LetFormula (_, _, _, body, _) -> needs body
    | _ -> false
  in
  let formulas = muclp.query :: List.map muclp.preds ~f:(fun p -> p.body) in
  if not (List.exists formulas ~f:needs) then muclp
  else
    let pvars = Set.Poly.of_list @@ List.map muclp.preds ~f:(fun p -> p.name) in
    (* The dual of [P] is named [P_neg], or [P_neg<k>] with the least [k >= 2]
       that is free, when the input defines that name itself or it is the
       dual of another predicate: a file defining both [P] and [P_neg] and
       negating [P] got two equations named [P_neg], and the occurrences of
       either meant whichever lookup ran first.  Allocated once, in the order
       of the equations, so the names are a function of the input. *)
    let dual_names =
      let taken = ref (Set.Poly.map pvars ~f:Ident.name_of_pvar) in
      List.fold muclp.preds ~init:Map.Poly.empty ~f:(fun duals (pred : Pred.t) ->
          let base = Ident.name_of_pvar pred.name ^ "_neg" in
          let rec draw k =
            let name = if k = 1 then base else base ^ string_of_int k in
            if Set.mem !taken name then draw (k + 1) else name
          in
          let name = draw 1 in
          taken := Set.add !taken name;
          Map.Poly.set duals ~key:pred.name ~data:(Ident.Pvar name))
    in
    let dual_name pvar = Map.Poly.find_exn dual_names pvar in
    let rec elim_iff = function
      | Formula.BinaryOp (Formula.Iff, phi1, phi2, info) ->
          let phi1 = elim_iff phi1 and phi2 = elim_iff phi2 in
          Formula.mk_and ~info
            (Formula.mk_imply phi1 phi2)
            (Formula.mk_imply phi2 phi1)
      | Formula.BinaryOp (Formula.Xor, phi1, phi2, info) ->
          let phi1 = elim_iff phi1 and phi2 = elim_iff phi2 in
          Formula.mk_or ~info
            (Formula.mk_and phi1 (Formula.mk_neg phi2))
            (Formula.mk_and (Formula.mk_neg phi1) phi2)
      | Formula.BinaryOp (op, phi1, phi2, info) ->
          Formula.mk_binop ~info op (elim_iff phi1) (elim_iff phi2)
      | Formula.UnaryOp (op, phi, info) ->
          Formula.mk_unop ~info op (elim_iff phi)
      | Formula.Bind (b, bounds, phi, info) ->
          Formula.mk_bind ~info b bounds (elim_iff phi)
      | Formula.LetFormula (v, s, def, body, info) ->
          Formula.mk_let_formula ~info v s def (elim_iff body)
      | phi -> phi
    in
    (* negation normal form with [not (P ts)] turned into the dual atom;
       returns the set of predicates whose dual was used *)
    let rec dualize used = function
      | Formula.UnaryOp
          ( Formula.Not,
            Formula.Atom (Atom.App (Predicate.Var (pvar, sorts), ts, info), _),
            _ )
        when Set.mem pvars pvar ->
          ( Formula.mk_atom
              (Atom.mk_app ~info (Predicate.Var (dual_name pvar, sorts)) ts),
            Set.add used pvar )
      | Formula.BinaryOp (op, phi1, phi2, info) ->
          let phi1, used = dualize used phi1 in
          let phi2, used = dualize used phi2 in
          (Formula.mk_binop ~info op phi1 phi2, used)
      | Formula.Bind (b, bounds, phi, info) ->
          let phi, used = dualize used phi in
          (Formula.mk_bind ~info b bounds phi, used)
      | Formula.LetFormula (v, s, def, body, info) ->
          let body, used = dualize used body in
          (Formula.mk_let_formula ~info v s def body, used)
      | phi -> (phi, used)
    in
    let normalize used phi = dualize used @@ Formula.nnf_of @@ elim_iff phi in
    let query, used = normalize Set.Poly.empty muclp.query in
    let used, preds =
      List.fold_map muclp.preds ~init:used ~f:(fun used pred ->
          let body, used = normalize used pred.body in
          (used, { pred with body }))
    in
    (* duals of the predicates reached through negation, transitively: the
       body of a dual is the complement of the original body and may itself
       negate other predicates *)
    let dual_of (pred : Pred.t) used =
      let body, used = normalize used (Formula.mk_neg pred.body) in
      ( {
          pred with
          kind = Predicate.flip_fop pred.kind;
          name = dual_name pred.name;
          body;
        },
        used )
    in
    let rec close duals used =
      let missing = Set.diff used (Map.key_set duals) in
      if Set.is_empty missing then duals
      else
        let duals, used =
          Set.fold missing ~init:(duals, used) ~f:(fun (duals, used) pvar ->
              let pred =
                List.find_exn muclp.preds ~f:(fun p -> Stdlib.(p.name = pvar))
              in
              let dual, used = dual_of pred used in
              (Map.Poly.add_exn duals ~key:pvar ~data:dual, used))
        in
        close duals used
    in
    let duals = close Map.Poly.empty used in
    let preds =
      List.concat_map preds ~f:(fun pred ->
          match Map.Poly.find duals pred.name with
          | Some dual -> [ pred; dual ]
          | None -> [ pred ])
    in
    make preds query

let map_formula f muclp = make (Pred.map_list f muclp.preds) (f muclp.query)
let size_of muclp = List.length muclp.preds

(* the formula nodes of the query and of every predicate body
   ([Formula.ast_size]); [size_of] counts predicates only *)
let ast_size_of muclp =
  List.fold muclp.preds ~init:(Formula.ast_size muclp.query) ~f:(fun acc pred ->
      acc + Formula.ast_size pred.Pred.body)

let penv_of ?(init = Map.Poly.empty) muclp =
  Pred.pred_sort_env_map_of_list init muclp.preds

let get_depth_ht muclp =
  let res = Hashtbl.Poly.create ~size:(List.length muclp.preds) () in
  List.iteri muclp.preds ~f:(fun i pred ->
      Hashtbl.Poly.add_exn res ~key:pred.name ~data:i);
  res

let avoid_dup pvar pvars =
  if not @@ List.exists pvars ~f:(Ident.pvar_equal pvar) then pvar
  else
    let suffix = ref 2 in
    while
      List.exists pvars ~f:(fun pvar' ->
          Ident.pvar_equal pvar'
            (Ident.Pvar (Ident.name_of_pvar pvar ^ string_of_int !suffix)))
    do
      suffix := !suffix + 1
    done;
    Ident.Pvar (Ident.name_of_pvar pvar ^ string_of_int !suffix)

(* Every parameter and binder renamed to a fresh name.  Built with
   [Formula.aconv_tvar_shared] and inside a [with_shared_subst] scope, which
   return what [Formula.aconv_tvar] and [Formula.subst] return, value for
   value and draw for draw, keeping the parts no renaming reaches shared with
   the input: a body the optimizer's inlining shares on many paths was
   otherwise copied as a tree (gigabytes on SV-COMP memory-safety inputs). *)
let aconv_tvar_plain muclp =
  make
    (List.map muclp.preds ~f:(fun pred ->
         let map, args =
           List.unzip
           @@ List.map pred.args ~f:(fun (x, sort) ->
               let x' = Ident.mk_fresh_tvar () in
               ((x, Term.mk_var x' sort), (x', sort)))
         in
         {
           pred with
           args;
           body =
             Formula.(subst (Map.Poly.of_alist_exn map) @@ aconv_tvar pred.body);
         }))
    (Formula.aconv_tvar muclp.query)

let aconv_tvar_shared_ muclp =
  make
    (List.map muclp.preds ~f:(fun pred ->
         let map, args =
           List.unzip
           @@ List.map pred.args ~f:(fun (x, sort) ->
               let x' = Ident.mk_fresh_tvar () in
               ((x, Term.mk_var x' sort), (x', sort)))
         in
         {
           pred with
           args;
           body =
             LogicOld.with_shared_subst (fun () ->
                 Formula.(subst (Map.Poly.of_alist_exn map)
                          @@ aconv_tvar_shared pred.body));
         }))
    (Formula.aconv_tvar_shared muclp.query)

let aconv_tvar muclp =
  LogicOld.share_checked "muclp-aconv" ~show:str_of
    ~plain:(fun () -> aconv_tvar_plain muclp)
    ~shared:(fun () -> aconv_tvar_shared_ muclp)

(* [rename_canonically muclp] renames every predicate and every binder of the
   problem to a name drawn from its position alone: the [i]-th equation's
   predicate becomes [P_i], and the [k]-th binder met in a left-to-right,
   outside-in walk of the query and then of each equation in order (the
   equation's parameters first, then its body) becomes [v_k], both with
   indices zero-padded to one width so that the names sort in the order of
   their positions.  A bound variable whose name marks it as a
   nondeterministic choice of a transition system ([LTS.Problem.
   nondet_prefix]) or as a don't-care ([Ident.dontcare_prefix]) keeps that
   prefix in front of its new name, since both are read off the name.

   Contract.  Pre: none.  Post: the result is alpha-equivalent to [muclp] up
   to a bijective renaming of its defined predicates: the equations keep
   their order, fixpoint kinds and parameter sorts, every body is the old
   body under the renaming (each binder's renaming goes through
   [Formula.rename] after the binders inside it are renamed, which cannot
   capture because no new name is spelled anywhere in [muclp]: the bases
   [v_] and [P_] are lengthened by underscores until no name the problem
   spells starts with one), a predicate's declared candidate atoms are
   renamed with its parameters, and a predicate the problem applies but does
   not define and every free variable keep their names; no two binders of the
   result share a name; and the result is a function of [muclp]'s structure
   only: two problems that differ by a renaming of predicates and bound
   variables (and spell no name starting with a base) give the same result,
   and no global fresh-name counter is read.

   Why.  Every collection the strategy-synthesis solver keeps of its unknowns
   -- the Skolem functions named after their predicate and bound variable,
   the ranking unknowns named after their predicate, the bound variables
   themselves -- is a set, map or table keyed by name, so the order in which
   the solver builds templates and strategies, offers candidate terms and
   reads models followed the names the input happened to use: two listings
   of one problem that differ only in the names a frontend or an optimisation
   drew answered in 4 s and failed to answer in 30 s.  Named by position, a
   renamed copy of a problem runs the same search.  The same renaming also
   keeps the binders apart, which a reduction that names something after a
   bound variable and disambiguates repeats by traversal order needs:
   negation-normalising simplification reorders the operands of [and]/[or]
   when it builds the dual, and with every binder named apart first a name
   built from a block's variables denotes the same block on both sides. *)
let rename_canonically muclp =
  let pred_name (pred : Pred.t) = pred.name in
  let formulas =
    muclp.query :: List.map muclp.preds ~f:(fun (pred : Pred.t) -> pred.body)
  in
  let spelled =
    List.concat_map formulas ~f:(fun phi ->
        List.map ~f:Ident.name_of_tvar (Set.to_list (Formula.names_spelled_in phi))
        @ List.map ~f:Ident.name_of_pvar (Set.to_list (Formula.pvs_of phi)))
    @ List.concat_map muclp.preds ~f:(fun (pred : Pred.t) ->
          Ident.name_of_pvar pred.name
          :: List.map pred.args ~f:(fst >> Ident.name_of_tvar))
  in
  let marks = [ LTS.Problem.nondet_prefix; Ident.dontcare_prefix ] in
  let mark_of name = List.find marks ~f:(fun prefix -> String.is_prefix name ~prefix) in
  let unmarked name =
    match mark_of name with
    | Some prefix -> String.drop_prefix name (String.length prefix)
    | None -> name
  in
  let rec base_free base =
    if List.exists spelled ~f:(fun name -> String.is_prefix (unmarked name) ~prefix:base)
    then base_free (base ^ "_")
    else base
  in
  let tbase = base_free "v_" and pbase = base_free "P_" in
  let padded width i = sprintf "%0*d" width i in
  (* evaluates [f] on the elements from the left, which [List.map] does not
     promise *)
  let map_lr l ~f = List.rev @@ List.fold l ~init:[] ~f:(fun acc x -> f x :: acc) in
  (* [walk fresh] renames the binders of a formula in the order above; [fresh
     (Some x)] names binder [x], [fresh None] a binder inside a term *)
  let rec walk fresh phi =
    match phi with
    | Formula.Atom (atom, info) ->
        Formula.mk_atom ~info (Atom.aconv_tvar_norm (fun () -> fresh None) atom)
    | Formula.UnaryOp (op, phi1, info) -> Formula.mk_unop ~info op (walk fresh phi1)
    | Formula.BinaryOp (op, phi1, phi2, info) ->
        let phi1 = walk fresh phi1 in
        let phi2 = walk fresh phi2 in
        Formula.mk_binop ~info op phi1 phi2
    | Formula.Bind (binder, senv, phi1, info) ->
        let senv' = map_lr senv ~f:(fun (x, s) -> (fresh (Some x), s)) in
        let phi1 = walk fresh phi1 in
        Formula.mk_bind ~info binder senv'
          (Formula.rename (ren_of_sort_env_list senv senv') phi1)
    | Formula.LetRec (funcs, phi1, info) ->
        let funcs =
          map_lr funcs ~f:(fun def ->
              let args = map_lr def.Formula.args ~f:(fun (x, s) -> (fresh (Some x), s)) in
              let body = walk fresh def.body in
              {
                def with
                args;
                body = Formula.rename (ren_of_sort_env_list def.args args) body;
              })
        in
        let phi1 = walk fresh phi1 in
        Formula.mk_letrec ~info funcs phi1
    | Formula.LetFormula (x, sort, def, body, info) ->
        let def = Term.aconv_tvar_norm (fun () -> fresh None) def in
        let x' = fresh (Some x) in
        let body = walk fresh body in
        Formula.mk_let_formula ~info x' sort def
          (Formula.rename (Map.Poly.singleton x x') body)
  in
  let pmap =
    let width = String.length (string_of_int (List.length muclp.preds)) in
    Map.Poly.of_alist_exn
    @@ List.mapi muclp.preds ~f:(fun i pred ->
           (pred_name pred, Ident.Pvar (pbase ^ padded width i)))
  in
  (* one pass with tvar indices of width [width]; returns the result and the
     number of binders it named *)
  let pass width =
    let count = ref 0 in
    let fresh x =
      let i = !count in
      incr count;
      let mark =
        Option.value ~default:""
          (Option.bind x ~f:(Ident.name_of_tvar >> mark_of))
      in
      Ident.Tvar (mark ^ tbase ^ padded width i)
    in
    let query = Formula.rename_pvars pmap (walk fresh muclp.query) in
    let preds =
      map_lr muclp.preds ~f:(fun (pred : Pred.t) ->
          let args = map_lr pred.args ~f:(fun (x, s) -> (fresh (Some x), s)) in
          let ren = ren_of_sort_env_list pred.args args in
          let body = walk fresh pred.body in
          {
            pred with
            name = Map.Poly.find_exn pmap pred.name;
            args;
            body = Formula.rename_pvars pmap (Formula.rename ren body);
            candidates = List.map pred.candidates ~f:(Formula.rename ren);
          })
    in
    (make preds query, !count)
  in
  let _, n = pass 1 in
  fst (pass (String.length (string_of_int n)))

let move_quantifiers_to_front = map_formula Formula.move_quantifiers_to_front
let rm_forall = map_formula (Formula.rm_quant ~forall:true >> snd)
let simplify = map_formula Evaluator.simplify
(* Every bound variable's occurrences given the sort of its binder.  Run
   inside one [with_shared_subst] scope, which returns what the plain
   substitutions return, value for value and draw for draw: each atom is
   substituted with the map of the binders above it (a variable sent to
   itself with its binder's sort), and without the scope a term the
   optimizer's inlining shares on many paths was walked as a tree, once per
   path and once per atom, though only the bound variables' occurrences can
   change (a run of SV-COMP uthash_SAX_test3-2 unreach-call spent its whole
   budget in that walk).  In the scope a node met again under the same map is
   not rebuilt, and a term that spells no bound variable of the map is not
   walked. *)
let complete_tsort_plain = map_formula (Formula.complete_tsort Map.Poly.empty)

let complete_tsort muclp =
  LogicOld.share_checked "complete-tsort" ~show:str_of
    ~plain:(fun () -> complete_tsort_plain muclp)
    ~shared:(fun () ->
      LogicOld.with_shared_subst (fun () -> complete_tsort_plain muclp))

(* TODO : this should be applied to hes Parser *)
(* Every predicate variable given its sorts from [uninterp_pvs] and the
   problem's predicates.  The shared arm maps the atoms with one table for
   the query and every body ([Formula.map_atom_shared]): the same values,
   since [Atom.complete_psort] is pure, and a part the optimizer's inlining
   shares on many paths stays one block instead of becoming a copy per path
   (gigabytes on the problem an SV-COMP memory-model task reduces). *)
let complete_psort uninterp_pvs muclp =
  let map = penv_of ~init:uninterp_pvs muclp in
  LogicOld.share_checked "complete-psort" ~show:str_of
    ~plain:(fun () -> map_formula (Formula.complete_psort map) muclp)
    ~shared:(fun () ->
      let tbl = PhysMemo.create () in
      map_formula
        (Formula.map_atom_shared ~tbl
           ~f:(Atom.complete_psort map >> Formula.mk_atom))
        muclp)

let bind_fvs_with_forall muclp =
  make muclp.preds @@ Formula.bind_fvs_with_forall muclp.query

let detect_arity0_preds muclp =
  if List.exists ~f:(fun pred -> List.length pred.args = 0) muclp.preds then
    failwith "arity0 predicates is not supported."
  else make muclp.preds muclp.query

let detect_undefined_preds muclp =
  let check map formula =
    let fpv = LogicOld.Formula.pvs_of formula in
    if false then
      Debug.print
      @@ lazy
           (sprintf "fpvs: %s"
           @@ String.concat_map_set ~sep:"," fpv ~f:Ident.name_of_pvar);
    match Set.find ~f:(Map.Poly.mem map >> not) fpv with
    | Some (Ident.Pvar pid) ->
        (* an ill-formed input, refused in one line rather than raised as an
           internal failure that the command line prints with a backtrace *)
        Common.Refusal.refuse
          "undefined predicate %s: it is applied but no equation defines it"
          pid
    | None -> ()
  in
  let rec mk_env map = function
    | [] -> map
    | pred :: xs ->
        mk_env (Map.Poly.add_exn map ~key:pred.Pred.name ~data:pred.name) xs
  in
  let map = mk_env Map.Poly.empty muclp.preds in
  check map muclp.query;
  List.iter muclp.preds ~f:(fun pred -> check map pred.body);
  muclp

(* [refuse_free_body_vars muclp]: [muclp] unchanged when every term variable
   free in a predicate's body is one of that predicate's parameters; otherwise
   a refusal naming the variable and the predicate.
   An equation [P x =nu ... c ...] whose [c] no parameter or binder binds has
   no meaning of its own: unlike an open query, whose universal closure is the
   standard reading of validity, a variable free in a fixpoint equation could
   be a parameter shared by the whole system (universally closed outside the
   query) or a placeholder for a constant, and the two readings give different
   answers.  Left open it reached the engines unbound, and the conversion of
   the clause set for a constraint solver stopped with an internal failure. *)
let refuse_free_body_vars muclp =
  List.iter muclp.preds ~f:(fun pred ->
      let params = Set.Poly.of_list @@ List.map ~f:fst pred.Pred.args in
      match
        Set.find (Formula.tvs_of pred.body) ~f:(Set.mem params >> not)
      with
      | Some x ->
          Common.Refusal.refuse
            "%s is not bound in the equation of %s: a variable of a \
             predicate's body must be one of its parameters or bound by a \
             quantifier"
            (Ident.name_of_tvar x)
            (Ident.name_of_pvar pred.name)
      | None -> ());
  muclp

(* [thread_universals ~fail decls ~laws preds query]: the problem with the
   functions [decls] universally quantified over the whole problem, and the
   laws [laws] (formulas over [decls]) assumed of them.

   Each declared function is an array-sorted variable (an array is a total
   function, and array equality is extensional).  Contract: every predicate
   gains the declared variables as its first parameters, in declaration order;
   every application of a predicate of [preds] passes them on unchanged; the
   conjunction of [laws] becomes a premise of every body and of the query; and
   the query is closed by [forall] over [decls].  Without declarations and
   laws, [(preds, query)] is returned as it is.

   Exact: no equation changes the value of a declared variable, so for each of
   its values the threaded system defines, at that value, the fixpoint of the
   system with it fixed (the threading).  Where the laws hold at that value,
   [laws => body] is the same function of the predicates as [body], so every
   fixpoint, of either kind and nested, is unchanged; where they fail, the
   query's premise is false and the query holds whatever the predicates are.
   So the query is valid iff the original query holds in every interpretation
   of the functions that satisfies the laws.  The premise in each body is
   redundant for validity; it is there so that an invariant or a ranking
   function synthesised for a predicate may assume the laws instead of having
   to express them.  Dualising a body [not laws \/ body] gives
   [laws /\ dual body], so the laws remain assumed on the dual side.

   Assumes: a predicate of [preds] is applied only as an atom of a body or of
   the query, never inside a term (an [ite] condition, a Boolean argument)
   and never inside a [let], since only atoms are rewritten.  The readers
   that call this function meet that: the [.hes] reader refuses a predicate
   inside a term, and the other callers (the SMT-LIB2 fixpoint reader, the
   TLA+ frontend) are checked here.

   Refused through [fail]: a function declared twice; a declared name that is
   also a predicate, a parameter or a quantified variable (an occurrence would
   mean two things; the SMT-LIB2 fixpoint reader renames bound variables
   apart before this runs, so there a binder named like a declared function
   shadows it instead); a law that applies a predicate of [preds] (the
   argument above needs the laws to depend on the functions alone); a law
   with a free variable that is not a declared function (it would be captured
   by, or escape, the predicate whose body it becomes a premise of); and a
   predicate of [preds] applied inside a term or a [let] (the assumption
   above; the application would keep its arity without the declared
   functions). *)
let thread_universals ~(fail : string -> unit) decls ~laws preds query =
  if List.is_empty decls && List.is_empty laws then (preds, query)
  else
    let names =
      String.Set.of_list
        (List.map decls ~f:(fun (x, _) -> Ident.name_of_tvar x))
    in
    (match
       List.find_a_dup decls ~compare:(fun (x, _) (y, _) ->
           Ident.tvar_compare x y)
     with
    | Some (x, _) ->
        fail
          (sprintf "the function %s is declared twice" (Ident.name_of_tvar x))
    | None -> ());
    let defined =
      String.Set.of_list
        (List.map preds ~f:(fun (pred : Pred.t) -> Ident.name_of_pvar pred.name))
    in
    Set.iter names ~f:(fun x ->
        if Set.mem defined x then
          fail
            (sprintf "%s is declared as a function and defined as a predicate"
               x));
    List.iter laws ~f:(fun law ->
        Set.iter (Formula.pvs_of law) ~f:(fun p ->
            if Set.mem defined (Ident.name_of_pvar p) then
              fail
                (sprintf
                   "a law applies the predicate %s: a law may speak only of \
                    the declared functions"
                   (Ident.name_of_pvar p)));
        Set.iter (Formula.tvs_of law) ~f:(fun x ->
            if not (Set.mem names (Ident.name_of_tvar x)) then
              fail
                (sprintf
                   "the variable %s is free in a law: a law may mention only \
                    the declared functions"
                   (Ident.name_of_tvar x))));
    let refuse_binder x =
      if Set.mem names (Ident.name_of_tvar x) then
        fail
          (sprintf "%s is declared as a function and bound as a variable"
             (Ident.name_of_tvar x))
    in
    let sorts = List.map decls ~f:snd in
    let terms = List.map decls ~f:(fun (x, s) -> Term.mk_var x s) in
    let defined_in pvs = Set.find pvs ~f:(fun p -> Set.mem defined (Ident.name_of_pvar p)) in
    let refuse_in_terms args =
      List.iter args ~f:(fun t ->
          Option.iter (defined_in (Term.pvs_of t)) ~f:(fun p ->
              fail
                (sprintf
                   "the predicate %s is applied inside a term (an ite \
                    condition or a Boolean argument), where the declared \
                    functions are not passed on"
                   (Ident.name_of_pvar p))))
    in
    let rec walk phi =
      (match phi with
      | Formula.Atom (Atom.App (_, args, _), _) -> refuse_in_terms args
      | _ -> ());
      match phi with
      | Formula.Atom
          (Atom.App (Predicate.Var (Ident.Pvar p, ss), args, info), info')
        when Set.mem defined p ->
          Formula.mk_atom ~info:info'
            (Atom.mk_app ~info
               (Predicate.Var (Ident.Pvar p, sorts @ ss))
               (terms @ args))
      | Formula.Atom _ -> phi
      | Formula.UnaryOp (op, phi1, info) -> Formula.mk_unop ~info op (walk phi1)
      | Formula.BinaryOp (op, phi1, phi2, info) ->
          Formula.mk_binop ~info op (walk phi1) (walk phi2)
      | Formula.Bind (b, senv, body, info) ->
          List.iter senv ~f:(fun (x, _) -> refuse_binder x);
          Formula.mk_bind ~info b senv (walk body)
      | Formula.LetRec _ | Formula.LetFormula _ ->
          Option.iter (defined_in (Formula.pvs_of phi)) ~f:(fun p ->
              fail
                (sprintf
                   "the predicate %s is applied inside a let, where the \
                    declared functions are not passed on"
                   (Ident.name_of_pvar p)));
          phi
    in
    let assume =
      if List.is_empty laws then Fn.id
      else
        (* not renamed apart: a law's free variables are declared functions,
           which no binder may reuse, so its binders capture nothing *)
        let premise = Formula.and_of laws in
        fun phi -> Formula.mk_imply premise phi
    in
    ( List.map preds ~f:(fun (pred : Pred.t) ->
          List.iter pred.args ~f:(fun (x, _) -> refuse_binder x);
          { pred with args = decls @ pred.args; body = assume (walk pred.body) }),
      Formula.mk_forall decls (assume (walk query)) )

(* What a muCLP solver validates about its input: MuVal always, MuStrat when
   its config asks for it ([check_problem], set in every dbg_ config).  One
   pass over the problem's formulas.  Only the undefined-predicate
   check runs: a predicate applied in the query or in a body with no definition
   in [preds] used to reach the reducer, which looks its arity up with
   [Hashtbl.find_exn] and died with [Not_found_s "Hashtbl.find_exn: not found"]
   -- an internal error that says nothing about the input being at fault.
   [detect_arity0_preds] stays off: the parser rejects a nullary predicate
   *application* before it can be reached (the atom rule requires at least one
   argument, so `A` alone in a query is a syntax error), which makes its
   message unreachable rather than wrong. *)
let check_problem muclp =
  muclp
  |> (if false then detect_arity0_preds else Fn.id)
  |> detect_undefined_preds
