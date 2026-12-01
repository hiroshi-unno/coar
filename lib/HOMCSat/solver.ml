(* HOMCSat: decides higher-order Boolean satisfiability (and, through it,
   SAT and DQSAT) by higher-order model checking, after Hiroshi Unno, Takeshi
   Tsukada and Jie-Hong Roland Jiang, "Solving Higher-Order Quantified Boolean
   Satisfiability via Higher-Order Model Checking", AAAI 2025.

   [homc_of_hosat] is that paper's reduction of a formula to a recursion
   scheme whose tree is the formula's Boolean evaluation tree: a quantifier
   over [bool] becomes the conjunction or disjunction of its two instances, and
   a quantifier over a function sort [a -> b] becomes nested quantifiers over
   [b] that choose the function's value at each element of [a], joined by
   [and] or [or] (a branching tree over the function space, with no
   recursion).  The specification is a fixed alternating tree automaton whose
   state [qT] accepts exactly the trees that evaluate to true.  Contract: for
   every closed formula whose quantifiers range over sorts built from [bool]
   and arrows, the scheme generates a finite tree, accepted from [qT] iff the
   formula is true (the theorem is stated where the quantifier rules are
   generated).  The answer of the configured model checker is mapped back
   verbatim; a [Sat] SAT answer carries no model, and [incremental_solve] is
   not implemented. *)
open Core
open Common
open Common.Ext
open Common.Util

module type SolverType = sig
  val solve :
    ?print_sol:bool -> SAT.Problem.t -> SAT.Problem.solution Or_error.t

  val incremental_solve : ?print_sol:bool -> SAT.Problem.t -> SAT.Problem.incsol

  val solve_dqsat :
    ?print_sol:bool -> DQSAT.Problem.t -> DQSAT.Problem.solution Or_error.t

  val solve_hosat :
    ?print_sol:bool -> HOSAT.Problem.t -> HOSAT.Problem.solution Or_error.t

  val homc_of_hosat : HOSAT.Problem.t -> HOMC.Problem.t
end

(* [spine [] t] is the head of the application [t] and its arguments, in
   order *)
let rec spine args = function
  | HOMC.RSFD.App (t1, t2) -> spine (t2 :: args) t1
  | t -> (t, args)

(* [prune_parameters ~formula rules] drops every parameter of a formula rule
   (a rule named in [formula]) that the rule's tree does not depend on, and
   the matching argument from every application of the rule.
   Assumes: no rule is recursive (the rules form a DAG), every rule is
   defined once, and a parameter occurs in a body as [Term x] or [Var x] with
   [x] among the rule's parameters (no terminal is spelled like a parameter).
   Needed positions are the least fixpoint of: a parameter is needed when it
   occurs in the body outside every dropped argument, an argument being
   dropped when it sits at an unneeded position of an application of a
   formula rule to at least its arity of arguments.  A rule that is not a
   formula rule, or that occurs anywhere with fewer arguments than its arity
   (a partial application passed as a value), keeps every position.
   Guarantees: the tree generated from every rule is unchanged -- by
   induction on the DAG, two argument tuples that agree on the needed
   positions give the same tree, so dropping the others loses nothing.
   Why: the model checker builds a rule's typings over the values reaching
   each of its parameters, and a parameter the body never reads still
   multiplies them by every value it ranges over. *)
let prune_parameters ~formula (rules : HOMC.RSFD.t) : HOMC.RSFD.t =
  let open HOMC.RSFD in
  let name = Ast.Ident.name_of_tvar in
  let arity = Hashtbl.create (module String) in
  List.iter rules ~f:(fun (f, (ps, _)) ->
      Hashtbl.set arity ~key:(name f) ~data:(List.length ps));
  let partial = Hash_set.create (module String) in
  let rec scan t =
    let h, args = spine [] t in
    (match h with
    | Nonterm g -> (
        match Hashtbl.find arity (name g) with
        | Some n when List.length args < n -> Hash_set.add partial (name g)
        | _ -> ())
    | Case (_, ts) | CaseFd (_, ts) -> List.iter ts ~f:scan
    | _ -> ());
    List.iter args ~f:scan
  in
  List.iter rules ~f:(fun (_, (_, t)) -> scan t);
  let prunable g =
    Set.mem formula (name g) && not (Hash_set.mem partial (name g))
  in
  let needed = Hashtbl.create (module String) in
  List.iter rules ~f:(fun (f, (ps, _)) ->
      Hashtbl.set needed ~key:(name f)
        ~data:(Array.create ~len:(List.length ps) (not (prunable f))));
  (* [keeps h j]: the [j]-th argument of an application headed by [h] is not
     dropped *)
  let keeps h j =
    match h with
    | Nonterm g when prunable g ->
        let nd = Hashtbl.find_exn needed (name g) in
        j >= Array.length nd || nd.(j)
    | _ -> true
  in
  let rec uses acc t =
    let h, args = spine [] t in
    let acc =
      match h with
      | Term x | Var x -> Set.add acc (name x)
      | Case (x, ts) -> List.fold ts ~init:(Set.add acc (name x)) ~f:uses
      | CaseFd (_, ts) -> List.fold ts ~init:acc ~f:uses
      | Nonterm _ | Fd _ | App _ -> acc
    in
    List.foldi args ~init:acc ~f:(fun j acc a ->
        if keeps h j then uses acc a else acc)
  in
  let rec fix () =
    let changed = ref false in
    List.iter rules ~f:(fun (f, (ps, t)) ->
        if prunable f then (
          let nd = Hashtbl.find_exn needed (name f) in
          let u = uses String.Set.empty t in
          List.iteri ps ~f:(fun i x ->
              if (not nd.(i)) && Set.mem u (name x) then (
                nd.(i) <- true;
                changed := true))));
    if !changed then fix ()
  in
  fix ();
  let rec rw t =
    let h, args = spine [] t in
    let h =
      match h with
      | Case (x, ts) -> Case (x, List.map ts ~f:rw)
      | CaseFd (x, ts) -> CaseFd (x, List.map ts ~f:rw)
      | h -> h
    in
    apps h
      (List.filter_mapi args ~f:(fun j a ->
           if keeps h j then Some (rw a) else None))
  in
  List.map rules ~f:(fun (f, (ps, t)) ->
      let nd = Hashtbl.find_exn needed (name f) in
      (f, (List.filteri ps ~f:(fun i _ -> nd.(i)), rw t)))

(* [identity_head ~formula rules] gives every formula rule (named in
   [formula]) that has a parameter but applies none of them a fresh first
   parameter [k] applied to its body, [F k xs = k t], replaces every
   occurrence of such an [F] by [F Id], and adds [Id x = x].
   Assumes: parameters occur as [Term x] or [Var x]; no rule is named [Id].
   Guarantees: [F Id as] reduces to [Id t[as/xs]] and then to [t[as/xs]], so
   the generated tree is unchanged (one more reduction step, no node).
   Why: HorSat2 types a rule none of whose parameters is applied by
   enumerating every type environment its body admits (the product, over its
   subterms, of each one's admissible environments), and a rule with an
   applied parameter only under the argument bindings its flow analysis finds
   reaching it; where several quantified functions meet in one conjunction
   the first is exponential in the conjuncts and the second is bounded by the
   values actually passed. *)
let identity_head ~formula (rules : HOMC.RSFD.t) : HOMC.RSFD.t =
  let open HOMC.RSFD in
  let name = Ast.Ident.name_of_tvar in
  let id = Ast.Ident.Tvar "Id" in
  let is_param ps x = List.mem ps x ~equal:Ast.Ident.tvar_equal in
  let rec applies ps t =
    let h, args = spine [] t in
    (match h with
    | (Term x | Var x) when not (List.is_empty args) -> is_param ps x
    | Case (_, ts) | CaseFd (_, ts) -> List.exists ts ~f:(applies ps)
    | _ -> false)
    || List.exists args ~f:(applies ps)
  in
  let selected =
    String.Set.of_list
    @@ List.filter_map rules ~f:(fun (f, (ps, t)) ->
           if
             Set.mem formula (name f)
             && (not (List.is_empty ps))
             && not (applies ps t)
           then Some (name f)
           else None)
  in
  if Set.is_empty selected then rules
  else
    let rec rw = function
      | Nonterm g when Set.mem selected (name g) -> App (Nonterm g, Nonterm id)
      | App (t1, t2) -> App (rw t1, rw t2)
      | Case (x, ts) -> Case (x, List.map ts ~f:rw)
      | CaseFd (x, ts) -> CaseFd (x, List.map ts ~f:rw)
      | t -> t
    in
    let x = Ast.Ident.Tvar "x" in
    List.map rules ~f:(fun (f, (ps, t)) ->
        if Set.mem selected (name f) then
          let k =
            Ast.Ident.mk_fresh_tvar_avoiding ~prefix:"k" ~taken:(is_param ps)
              ()
          in
          (f, (k :: ps, App (Term k, rw t)))
        else (f, (ps, rw t)))
    @ [ (id, ([ x ], Term x)) ]

module Make (Config : Config.ConfigType) : SolverType = struct
  let config = Config.config

  module Debug =
    Debug.Make ((val Debug.Config.(if config.verbose then enable else disable)))

  let solver =
    let open Or_error in
    ExtFile.unwrap config.solver >>= fun cfg -> Ok (HOMCSolver.Solver.make cfg)

  let homc_of_hosat hosat =
    let spec_arity =
      [
        ("tt", 0);
        ("ff", 0);
        ("not", 1);
        ("and", 2);
        ("or", 2);
        ("imply", 2);
        ("iff", 2);
        ("xor", 2);
        ("if", 3);
      ]
    in
    let spec_rules =
      Automata.ATA.make
        [
          ("qT", ("tt", [ [] ]));
          ("qT", ("ff", []));
          ("qT", ("not", [ [ (1, "qF") ] ]));
          ("qT", ("and", [ [ (1, "qT"); (2, "qT") ] ]));
          ("qT", ("or", [ [ (1, "qT") ]; [ (2, "qT") ] ]));
          ("qT", ("imply", [ [ (1, "qF") ]; [ (2, "qT") ] ]));
          ("qT", ("iff", [ [ (1, "qT"); (2, "qT") ]; [ (1, "qF"); (2, "qF") ] ]));
          ("qT", ("xor", [ [ (1, "qT"); (2, "qF") ]; [ (1, "qF"); (2, "qT") ] ]));
          ("qT", ("if", [ [ (1, "qT"); (2, "qT") ]; [ (1, "qF"); (3, "qT") ] ]));
          ("qF", ("tt", []));
          ("qF", ("ff", [ [] ]));
          ("qF", ("not", [ [ (1, "qT") ] ]));
          ("qF", ("and", [ [ (1, "qF") ]; [ (2, "qF") ] ]));
          ("qF", ("or", [ [ (1, "qF"); (2, "qF") ] ]));
          ("qF", ("imply", [ [ (1, "qT"); (2, "qF") ] ]));
          ("qF", ("iff", [ [ (1, "qT"); (2, "qF") ]; [ (1, "qF"); (2, "qT") ] ]));
          ("qF", ("xor", [ [ (1, "qT"); (2, "qT") ]; [ (1, "qF"); (2, "qF") ] ]));
          ("qF", ("if", [ [ (1, "qT"); (2, "qF") ]; [ (1, "qF"); (3, "qF") ] ]));
        ]
    in
    let rules =
      let open Ast.Logic in
      let open HOMC in
      let tt = RSFD.Term (Ast.Ident.Tvar "tt") in
      let ff = RSFD.Term (Ast.Ident.Tvar "ff") in
      let bnot = RSFD.Term (Ast.Ident.Tvar "not") in
      let band = RSFD.Term (Ast.Ident.Tvar "and") in
      let bor = RSFD.Term (Ast.Ident.Tvar "or") in
      let bimply = RSFD.Term (Ast.Ident.Tvar "imply") in
      let biff = RSFD.Term (Ast.Ident.Tvar "iff") in
      let bxor = RSFD.Term (Ast.Ident.Tvar "xor") in
      let bif = RSFD.Term (Ast.Ident.Tvar "if") in
      let rec str_of_sort = function
        | BoolTerm.SBool -> "B"
        | Sort.SArrow (BoolTerm.SBool, c) -> "B" ^ str_of_sort c.val_type
        | Sort.SArrow (s, c) ->
            "L" ^ str_of_sort s ^ "R" ^ str_of_sort c.val_type
        | _ -> failwith "not supported"
      in
      (* The quantifier at a site over a function sort is a chain of
         nonterminals [<n>Q0], [<n>Q1], ... of its own (defined below), where
         [<n>] is the site's body rule.  Body rules are spelled [S] and digits,
         [Mk<s>] spells a sort with the letters [B], [L], [R] only, so no chain
         name coincides with either. *)
      let chain_name nt j =
        Ast.Ident.Tvar (Ast.Ident.name_of_tvar nt ^ "Q" ^ Int.to_string j)
      in
      (* the sort of each function-sort site whose bound function is passed
         as one parameter ([quantified_function_as_parameter]), keyed by the
         site's body rule; empty otherwise *)
      let param_sites = Hashtbl.create (module String) in
      let input = HOSAT.Problem.term_of hosat in
      (* A bound variable becomes a parameter of the generated rules, which
         the model checker reads by its spelling: a parameter spelled like a
         terminal ([and], [or], [xor], ...) would be confused with it, and one
         that is not an identifier of the scheme's syntax (the [#tvar] names
         capture-avoiding substitution draws, a prime) cannot be read at all,
         and one that shadows an enclosing binder of the same name would make
         a rule with two parameters of one name, so the inner reference could
         be read as the outer value.  Such a binder is renamed apart from
         every name of the input; all other names are kept, so the scheme
         stays readable.  Nonterminals are capitalised and cannot coincide
         with a parameter. *)
      let input_names =
        let rec names acc = function
          | Var (x, _) -> Set.add acc x
          | Con _ -> acc
          | App (t1, t2, _) -> names (names acc t1) t2
          | Bin (_, x, _, t, _) -> names (Set.add acc x) t
          | Let (x, _, t1, t2, _) -> names (names (Set.add acc x) t1) t2
          | TyApp (t, _, _) | TyLam (_, t, _) -> names acc t
        in
        names Set.Poly.empty input
      in
      let binder senv tvar t =
        let s = Ast.Ident.name_of_tvar tvar in
        if
          (not (List.Assoc.mem senv ~equal:Ast.Ident.tvar_equal tvar))
          && (not (String.is_empty s))
          && Char.is_lowercase s.[0]
          && String.for_all s ~f:(fun c -> Char.is_alphanum c || Char.equal c '_')
          && not (List.Assoc.mem spec_arity ~equal:String.equal s)
        then (tvar, t)
        else
          let tvar' =
            Ast.Ident.mk_fresh_tvar_avoiding ~prefix:"v"
              ~taken:(Set.mem input_names) ()
          in
          (tvar', Term.rename (Map.Poly.singleton tvar tvar') t)
      in
      (* [aux senv (t, args)] translates the application of [t] to [args]
         under the binders [senv] (outermost first), each mapped to its sort
         and its digits: a Boolean binder (no digits) is itself a parameter of
         every rule generated below it, a binder of a function sort [s] is
         represented by its [leaves s] digits, which are those parameters in
         its place, and each occurrence of it is [value s] of its digits
         (both functions given to [aux_with]); under
         [quantified_function_as_parameter] it has no digits and is itself
         the parameter, applied where it occurs.  It assumes every
         variable of [t] and [args] is bound in [senv] and that a variable of
         sort [bool] is not applied: the input is closed below, and a variable
         that is free anyway would be printed as a name the scheme does not
         declare, which the model checker reads as an unknown tree constructor
         rather than as a quantified value, so it is refused instead.  It
         returns the translated term, the body rules it generated, and the
         quantifier sites over function sorts (quantifier, body rule,
         enclosing parameters, the bound function's digits) whose chains are
         generated afterwards. *)
      let aux_with ~leaves ~value =
      let params_of senv =
        List.concat_map senv ~f:(fun (x, (_, ds)) ->
            if List.is_empty ds then [ x ] else ds)
      in
      let rec aux senv = function
        | Var (x, _), args ->
            (match List.Assoc.find senv ~equal:Ast.Ident.tvar_equal x with
            | None ->
                failwithf "[aux] variable %s is not bound by a quantifier"
                  (Ast.Ident.name_of_tvar x) ()
            | Some (BoolTerm.SBool, _) when not (List.is_empty args) ->
                failwithf "[aux] the Boolean variable %s is applied to %d \
                           argument(s)"
                  (Ast.Ident.name_of_tvar x) (List.length args) ()
            | Some _ -> ());
            let ts, ruless, sortss =
              List.unzip3 @@ List.map args ~f:(fun t -> aux senv (t, []))
            in
            let head =
              match
                List.Assoc.find_exn senv ~equal:Ast.Ident.tvar_equal x
              with
              | s, (_ :: _ as ds) ->
                  value s (List.map ds ~f:(fun d -> RSFD.Term d))
              | _, [] -> RSFD.Var x
            in
            ( RSFD.apps head ts,
              List.concat ruless,
              Set.Poly.union_list sortss )
        | Con (BoolTerm.True, _), [] -> (tt, [], Set.Poly.empty)
        | Con (BoolTerm.False, _), [] -> (ff, [], Set.Poly.empty)
        | Con (BoolTerm.Not, _), [ t1 ] ->
            let t1, rules1, sorts1 = aux senv (t1, []) in
            (RSFD.apps bnot [ t1 ], rules1, sorts1)
        | Con (BoolTerm.And, _), [ t1; t2 ] ->
            let t1, rules1, sorts1 = aux senv (t1, []) in
            let t2, rules2, sorts2 = aux senv (t2, []) in
            (RSFD.apps band [ t1; t2 ], rules1 @ rules2, Set.union sorts1 sorts2)
        | Con (BoolTerm.Or, _), [ t1; t2 ] ->
            let t1, rules1, sorts1 = aux senv (t1, []) in
            let t2, rules2, sorts2 = aux senv (t2, []) in
            (RSFD.apps bor [ t1; t2 ], rules1 @ rules2, Set.union sorts1 sorts2)
        | Con (BoolTerm.Imply, info), [ t1; t2 ] ->
            if config.encode_bool_ops then
              (* t1 => t2 -> (not t1 or t2) *)
              aux senv (Con (BoolTerm.Or, info), [ BoolTerm.neg_of t1; t2 ])
            else
              let t1, rules1, sorts1 = aux senv (t1, []) in
              let t2, rules2, sorts2 = aux senv (t2, []) in
              ( RSFD.apps bimply [ t1; t2 ],
                rules1 @ rules2,
                Set.union sorts1 sorts2 )
        | ( ( Con (BoolTerm.Iff, info)
            | TyApp (Con (BoolTerm.Eq, info), BoolTerm.SBool, _) ),
            [ t1; t2 ] ) ->
            if config.encode_bool_ops then
              (* t1 <=> t2 -> (not t1 or t2) and (t1 or not t2) *)
              aux senv
                ( Con (BoolTerm.And, info),
                  [
                    BoolTerm.or_of [ BoolTerm.neg_of t1; t2 ];
                    BoolTerm.or_of [ t1; BoolTerm.neg_of t2 ];
                  ] )
            else
              let t1, rules1, sorts1 = aux senv (t1, []) in
              let t2, rules2, sorts2 = aux senv (t2, []) in
              ( RSFD.apps biff [ t1; t2 ],
                rules1 @ rules2,
                Set.union sorts1 sorts2 )
        | ( ( Con (BoolTerm.Xor, info)
            | TyApp (Con (BoolTerm.Neq, info), BoolTerm.SBool, _) ),
            [ t1; t2 ] ) ->
            if config.encode_bool_ops then
              (* t1 xor t2 -> (t1 or t2) and (not t1 or not t2) *)
              aux senv
                ( Con (BoolTerm.And, info),
                  [
                    BoolTerm.or_of [ t1; t2 ];
                    BoolTerm.or_of [ BoolTerm.neg_of t1; BoolTerm.neg_of t2 ];
                  ] )
            else
              let t1, rules1, sorts1 = aux senv (t1, []) in
              let t2, rules2, sorts2 = aux senv (t2, []) in
              ( RSFD.apps bxor [ t1; t2 ],
                rules1 @ rules2,
                Set.union sorts1 sorts2 )
        | App (t1, t2, _), args -> aux senv (t1, t2 :: args)
        | Bin (Forall, tvar, BoolTerm.SBool, t, _), [] ->
            let tvar, t = binder senv tvar t in
            let senv' = senv @ [ (tvar, (BoolTerm.SBool, [])) ] in
            let t, rules, sorts = aux senv' (t, []) in
            let nt = Ast.Ident.mk_fresh_tvar ~prefix:(Some "S") () in
            let cont =
              RSFD.apps (RSFD.Nonterm nt)
                (List.map (params_of senv) ~f:(fun x -> RSFD.Term x))
            in
            ( RSFD.apps band [ RSFD.app cont tt; RSFD.app cont ff ],
              (nt, (params_of senv', t)) :: rules,
              sorts )
        | Bin (Exists, tvar, BoolTerm.SBool, t, _), [] ->
            let tvar, t = binder senv tvar t in
            let senv' = senv @ [ (tvar, (BoolTerm.SBool, [])) ] in
            let t, rules, sorts = aux senv' (t, []) in
            let nt = Ast.Ident.mk_fresh_tvar ~prefix:(Some "S") () in
            let body =
              RSFD.apps (RSFD.Nonterm nt)
                (List.map (params_of senv) ~f:(fun x -> RSFD.Term x))
            in
            ( RSFD.apps bor [ RSFD.app body tt; RSFD.app body ff ],
              (nt, (params_of senv', t)) :: rules,
              sorts )
        | Bin (((Forall | Exists) as q), tvar, s, t, _), [] ->
            (* a quantifier over a function sort [s]: the bound function is
               represented by [leaves s] fresh Boolean digits, which replace it
               as parameters of every rule below, and an occurrence of it is
               [value s] of its digits; the site becomes its own chain
               [<nt>Q0] applied to the enclosing parameters, generated below
               from the recorded site *)
            let is_forall = match q with Forall -> true | _ -> false in
            let tvar, t = binder senv tvar t in
            let xs = params_of senv in
            let taken v =
              Set.mem input_names v
              || List.mem xs v ~equal:Ast.Ident.tvar_equal
            in
            (* with [quantified_function_as_parameter] the binder itself is
               the one parameter (no digits), its occurrences are applications
               of that parameter, and the site is recorded with the binder in
               place of the digits and its sort in [param_sites] *)
            let ds =
              if config.quantified_function_as_parameter then []
              else
                List.init (leaves s) ~f:(fun _ ->
                    Ast.Ident.mk_fresh_tvar_avoiding ~prefix:"d" ~taken ())
            in
            let senv' = senv @ [ (tvar, (s, ds)) ] in
            let t, rules, sites = aux senv' (t, []) in
            let nt = Ast.Ident.mk_fresh_tvar ~prefix:(Some "S") () in
            if config.quantified_function_as_parameter then
              Hashtbl.set param_sites ~key:(Ast.Ident.name_of_tvar nt) ~data:s;
            ( RSFD.apps
                (RSFD.Nonterm (chain_name nt 0))
                (List.map xs ~f:(fun x -> RSFD.Term x)),
              (nt, (params_of senv', t)) :: rules,
              Set.add sites
                ( is_forall,
                  nt,
                  xs,
                  if config.quantified_function_as_parameter then [ tvar ]
                  else ds ) )
        | Bin (Lambda, tvar, _, t, _), arg :: args ->
            aux senv (Term.subst (Map.Poly.singleton tvar arg) t, args)
        | ( TyApp (Con (BoolTerm.IfThenElse, info), BoolTerm.SBool, _),
            [ t1; t2; t3 ] ) ->
            (* if t1 then t2 else t3 -> (not t1 or t2) and (t1 or t3) *)
            aux senv
              ( Con (BoolTerm.And, info),
                [
                  BoolTerm.or_of [ BoolTerm.neg_of t1; t2 ];
                  BoolTerm.or_of [ t1; t3 ];
                ] )
        | TyApp (term, _sort, _), args ->
            (* The [else] branch -- ignore the type argument and recurse -- is
               written but switched off, with a note that [sort] ought to be
               used.  Reaching this arm therefore aborts the run, and an
               [assert false] says nothing about why; this names the term, as
               the catch-all arm below does.  Switching the branch on would be a
               semantic decision (is dropping the type argument sound here?),
               so it is left as the developer left it. *)
            if true then
              failwith
              @@ sprintf "[aux] type application is not supported: %s"
                   (ExtTerm.str_of term)
            else aux senv (term, args) (* ToDo: use [sort] *)
        | Let (tvar, _sort, def, body, _), args ->
            (* ToDo *)
            aux senv (Term.subst (Map.Poly.singleton tvar def) body, args)
        | term, args ->
            failwith
            @@ sprintf "[aux] unknown term: %s(%s)" (ExtTerm.str_of term)
                 (String.concat_map_list ~sep:"," args ~f:ExtTerm.str_of)
      in
      aux
      in
      (* The sorts of HOSAT are [bool] and arrows between them; two are equal
         when their argument and value sorts are, effects being absent. *)
      let rec is_hosat_sort = function
        | BoolTerm.SBool -> true
        | Sort.SArrow (s, c) -> is_hosat_sort s && is_hosat_sort c.val_type
        | _ -> false
      in
      let rec equal_sort s1 s2 =
        match (s1, s2) with
        | BoolTerm.SBool, BoolTerm.SBool -> true
        | Sort.SArrow (a1, c1), Sort.SArrow (a2, c2) ->
            equal_sort a1 a2 && equal_sort c1.val_type c2.val_type
        | _ -> false
      in
      let rec str_of_hosat_sort = function
        | BoolTerm.SBool -> "bool"
        | Sort.SArrow (s, c) ->
            (if Sort.is_arrow s then sprintf "(%s)" else Fn.id)
              (str_of_hosat_sort s)
            ^ " -> "
            ^ str_of_hosat_sort c.val_type
        | s -> ExtTerm.str_of_sort s
      in
      let bb = Sort.mk_arrow BoolTerm.SBool BoolTerm.SBool in
      let bbb = Sort.mk_arrow BoolTerm.SBool bb in
      (* [sort_of senv t] is the sort of [t] when every variable of [t] is
         bound in [senv] (innermost last) at the sort its binder declares,
         and otherwise refuses the input through [Common.Refusal]:
         - an application [t1(t2)] is accepted only when [t1] has an arrow
           sort whose argument sort equals the sort of [t2], so a head is
           never applied to more arguments than its sort takes, and an
           argument of the wrong sort -- a formula where a function is
           expected, a function of the wrong arity -- is refused with the
           application and both sorts named;
         - a quantifier's binder has a sort of [bool] and arrows, and its body
           is of sort [bool].
         A partial application is checked like any other term, so passing
         one where its (arrow) sort is expected is accepted.  The check reads
         the input and builds nothing, so a well-sorted input reaches [aux]
         unchanged; it does not promise that [aux] can translate every
         well-sorted term (a lambda or a connective passed as an argument
         still is not), only that [aux] never meets an ill-sorted one. *)
      let rec sort_of senv = function
        | Var (x, _) -> (
            (* [senv] is outermost first because that is also the parameter
               order of the generated rules.  Lookup is lexical, however, so
               a binder appended later shadows an earlier binder of the same
               name. *)
            match
              List.Assoc.find (List.rev senv) ~equal:Ast.Ident.tvar_equal x
            with
            | Some s -> s
            | None ->
                Common.Refusal.refuse
                  "-p hosat: the variable %s is not bound by a quantifier"
                  (Ast.Ident.name_of_tvar x))
        | Con ((BoolTerm.True | BoolTerm.False), _) -> BoolTerm.SBool
        | Con (BoolTerm.Not, _) -> bb
        | Con
            ( ( BoolTerm.And | BoolTerm.Or | BoolTerm.Imply | BoolTerm.Iff
              | BoolTerm.Xor ),
              _ )
        | TyApp
            (Con ((BoolTerm.Eq | BoolTerm.Neq), _), BoolTerm.SBool, _) ->
            bbb
        | TyApp (Con (BoolTerm.IfThenElse, _), BoolTerm.SBool, _) ->
            Sort.mk_arrow BoolTerm.SBool bbb
        | App (t1, t2, _) as t -> (
            match sort_of senv t1 with
            | Sort.SArrow (sarg, c) ->
                let s2 = sort_of senv t2 in
                if equal_sort sarg s2 then c.val_type
                else
                  Common.Refusal.refuse
                    "-p hosat: ill-sorted application %s: its argument %s has \
                     sort %s where %s of sort %s expects %s"
                    (ExtTerm.str_of t) (ExtTerm.str_of t2) (str_of_hosat_sort s2)
                    (ExtTerm.str_of t1)
                    (str_of_hosat_sort (Sort.SArrow (sarg, c)))
                    (str_of_hosat_sort sarg)
            | s1 ->
                Common.Refusal.refuse
                  "-p hosat: ill-sorted application %s: %s has sort %s, which \
                   takes no argument, and is applied to %s of sort %s"
                  (ExtTerm.str_of t) (ExtTerm.str_of t1) (str_of_hosat_sort s1)
                  (ExtTerm.str_of t2)
                  (str_of_hosat_sort (sort_of senv t2)))
        | Bin (((Forall | Exists) as q), x, s, body, _) ->
            if not (is_hosat_sort s) then
              Common.Refusal.refuse
                "-p hosat: the quantified variable %s has sort %s, which is \
                 not built from bool and arrows"
                (Ast.Ident.name_of_tvar x) (str_of_hosat_sort s);
            let sb = sort_of (senv @ [ (x, s) ]) body in
            if not (equal_sort sb BoolTerm.SBool) then
              Common.Refusal.refuse
                "-p hosat: the body of %s %s has sort %s where bool is expected"
                (match q with Forall -> "forall" | _ -> "exists")
                (Ast.Ident.name_of_tvar x) (str_of_hosat_sort sb);
            BoolTerm.SBool
        | Bin (Lambda, x, s, body, _) ->
            if not (is_hosat_sort s) then
              Common.Refusal.refuse
                "-p hosat: the lambda-bound variable %s has sort %s, which is \
                 not built from bool and arrows"
                (Ast.Ident.name_of_tvar x) (str_of_hosat_sort s);
            Sort.mk_arrow s (sort_of (senv @ [ (x, s) ]) body)
        | Let (x, s, def, body, _) ->
            let sd = sort_of senv def in
            if not (equal_sort sd s) then
              Common.Refusal.refuse
                "-p hosat: let %s is declared of sort %s and defined by %s of \
                 sort %s"
                (Ast.Ident.name_of_tvar x) (str_of_hosat_sort s)
                (ExtTerm.str_of def) (str_of_hosat_sort sd);
            sort_of (senv @ [ (x, s) ]) body
        | t ->
            Common.Refusal.refuse "-p hosat: unsupported term %s"
              (ExtTerm.str_of t)
      in
      let closed =
        (* a free variable is quantified existentially outside the formula,
           the convention [HOSAT.Problem.of_sat] and [of_dqsat] already
           follow, at sort [bool]: one that is applied is refused by the sort
           check below *)
        BoolTerm.exists
          (List.map (Set.to_list @@ Term.fvs_of input) ~f:(fun x ->
               (x, BoolTerm.SBool)))
          input
      in
      (let s = sort_of [] closed in
       if not (equal_sort s BoolTerm.SBool) then
         Common.Refusal.refuse
           "-p hosat: the input has sort %s where a formula (bool) is expected"
           (str_of_hosat_sort s));
      (* The quantifiers over function sorts, in branching form.  Every finite
         sort [s] denotes the full space [D_s] ([D_bool] = {T, F},
         [D_(a -> b)] = all functions [D_a -> D_b]), enumerated without
         repetition by [elem s 0], ..., [elem s (card s - 1)]: [tt], [ff] for
         [bool]; for [a -> b], [Mk<s>] applied to the function's values at
         [elem a 0], ..., [elem a (card a - 1)], the earlier argument the more
         significant digit.
         - [Mk<s> l_1 .. l_k x y_1 .. y_r] (for [s = a -> b], [k = card a], [r]
           the arity of [b]) is [l_j y_1 .. y_r] when [x] denotes
           [elem a (j - 1)]: a decision tree over [x] ([case_term]), which
           asks [if] of a Boolean and, of a function, its values at the
           enumerated elements of its argument sort.
         - [value s [d_1; ..; d_n]] (for [n = leaves s], the number of Boolean
           digits that determine an element of [D_s]) is [d_1] for [bool] and,
           for [a -> b], [Mk<s>] applied to the values of [b] built from the
           [card a] consecutive blocks of [leaves b] digits.
         - A bound function [x : s] is represented by Boolean digits
           [d_1 .. d_n] ([n = leaves s]): every rule below its binder takes
           the digits as parameters in its place, and an occurrence of [x]
           is [value s [d_1; ..; d_n]].
         - A quantifier site [Q x : s. body] whose enclosing binders are
           represented by the parameters [z_1 .. z_m] becomes the chain
           [<nt>Q0 z_1 .. z_m], where [<nt>Qj z_1 .. z_m d_1 .. d_j] is [and]
           ([or] for [exists]) of [<nt>Q(j+1) z_1 .. z_m d_1 .. d_j tt] and
           of the same with [ff], for [j < n], and [<nt>Qn z_1 .. z_m d_1 ..
           d_n] is [nt z_1 .. z_m d_1 .. d_n], [nt] being the body rule.
         Theorem: [value s] maps [{T, F}^(leaves s)] bijectively onto [D_s]
         ([Mk<s>] maps [D_b^k] bijectively onto [D_s]: the decision tree picks
         leaf [j] exactly on the arguments denoting [elem a (j-1)], and a
         function argument is determined by its values at the elements of its
         own argument sort, as [D_a] is a full function space; then induction
         on [s]), so [<nt>Q0 z_1 .. z_m] evaluates to the conjunction
         (disjunction) of the body over [D_s], each instance reading [x] as
         the function its digits denote.  No generated rule is
         recursive, so the scheme's tree is finite for every input, and [qT]
         accepts it iff the formula is true.  The price is size: [Mk<s>] takes
         [card a] parameters and a chain has [leaves s + 1] rules, which is why
         a sort whose argument sort has more elements than an [int] holds is
         refused rather than built.
         Why digits and a chain per site, and not one quantifier per sort
         applied to the body closure [nt z_1 .. z_m], nor a chain that hands
         the body rule the value [value s [d_1; ..; d_n]]: a model checker
         that types a scheme by intersection types (HorSat2's saturation)
         types an argument that is not a variable -- a closure, or a value
         built from variables -- against every arrow of the parameter type it
         is passed to, choosing for each arrow one of its typings under the
         variables' types, and takes the product of these choices.  A body
         closure over two relations captured by a quantifier over a third
         reached 418816 x 418816 type pairs and 6 GB that way, and a value
         built from four digit variables, passed to a body rule with 184
         types, reached 1310720-element products and 6 GB.  With digits every
         argument a rule passes to another is a variable or a Boolean
         constant, and a function value is built only where it is applied. *)
      let rec card = function
        | BoolTerm.SBool -> 2
        | Sort.SArrow (a, c) as s ->
            let base = card c.val_type in
            (* The only bound on size.  [Mk<s>] takes [card a] parameters and
               its decision tree has [card a] leaves, and no smaller bound is
               imposed on purpose: an encoding by enumeration of [D_s] visits
               [card s = card b ^ card a] elements, exponential in the same
               quantity, so a bound here would refuse only inputs that neither
               encoding can handle.  What is refused is an [int] overflow of
               [card], where the digits [elem] computes could not be
               represented. *)
            let rec pow acc e =
              if e = 0 then acc
              else if acc > Int.max_value / base then
                Common.Refusal.refuse
                  "-p hosat: the sort %s has more elements than the reduction \
                   can enumerate"
                  (str_of_hosat_sort s)
              else pow (acc * base) (e - 1)
            in
            pow 1 (card a)
        | _ -> failwith "not supported"
      in
      (* each generated rule is defined once, by name, when first used; the
         name is marked before the body is built, so the recursion through
         [elem], [case_term] and [mk] stops at a rule under construction *)
      let defined = Hashtbl.create (module String) in
      let generated = ref [] in
      let define name rule =
        if not (Hashtbl.mem defined name) then (
          Hashtbl.set defined ~key:name ~data:();
          let r = rule () in
          generated := (Ast.Ident.Tvar name, r) :: !generated);
        RSFD.Nonterm (Ast.Ident.Tvar name)
      in
      let terms = List.map ~f:(fun x -> RSFD.Term x) in
      let params prefix n =
        List.init n ~f:(fun i -> Ast.Ident.Tvar (sprintf "%s%d" prefix (i + 1)))
      in
      let rec elem s i =
        match s with
        | BoolTerm.SBool -> if i = 0 then tt else ff
        | Sort.SArrow (a, c) ->
            let b = c.val_type in
            let nb = card b in
            (* the [card a] digits of [i] in base [nb], most significant first *)
            let rec digits acc i n =
              if n = 0 then acc else digits ((i mod nb) :: acc) (i / nb) (n - 1)
            in
            RSFD.apps (mk s) (List.map (digits [] i (card a)) ~f:(elem b))
        | _ -> failwith "not supported"
      (* [case_term s x leaf] is a tree over the term [x] of sort [s] that
         evaluates to [leaf i] when [x] denotes [elem s i]; it assumes each
         [leaf i] has sort [o] *)
      and case_term s x leaf =
        match s with
        | BoolTerm.SBool -> RSFD.apps bif [ x; leaf 0; leaf 1 ]
        | Sort.SArrow (a, c) ->
            let b = c.val_type in
            let k = card a and nb = card b in
            let rec go j acc =
              if j = k then leaf acc
              else
                case_term b
                  (RSFD.app x (elem a j))
                  (fun i -> go (j + 1) ((acc * nb) + i))
            in
            go 0 0
        | _ -> failwith "not supported"
      and mk s =
        define ("Mk" ^ str_of_sort s) (fun () ->
            match s with
            | Sort.SArrow (a, c) ->
                let ls = Array.of_list @@ params "l" (card a) in
                let x = Ast.Ident.Tvar "x" in
                let ys = params "y" (List.length (Sort.args_of c.val_type)) in
                ( Array.to_list ls @ (x :: ys),
                  case_term a (RSFD.Term x) (fun j ->
                      RSFD.apps (RSFD.Term ls.(j)) (terms ys)) )
            | _ -> failwith "not supported")
      in
      (* the number of Boolean digits [value s] reads,
         [card s = 2 ^ leaves s];
         [card] is asked first, so a sort too large to enumerate is refused
         before [leaves] could overflow *)
      let leaves s =
        ignore (card s);
        let rec go = function
          | BoolTerm.SBool -> 1
          | Sort.SArrow (a, c) -> card a * go c.val_type
          | _ -> failwith "not supported"
        in
        go s
      in
      let rec value s ds =
        match (s, ds) with
        | BoolTerm.SBool, [ d ] -> d
        | Sort.SArrow (_, c), _ ->
            let b = c.val_type in
            RSFD.apps (mk s)
              (List.map (List.chunks_of ds ~length:(leaves b)) ~f:(value b))
        | _ -> failwith "[value] digit count does not match the sort"
      in
      let t, rules, sites = aux_with ~leaves ~value [] (closed, []) in
      (* [flat s] is [Flat<s> l_1 .. l_n y_1 .. y_r = value s [l_1; ..; l_n]
         y_1 .. y_r] ([n = leaves s], [r] the arity of [s]): the element of
         [D_s] its digits denote, taking them one at a time, so that a chain
         can fix them by partial application *)
      let flat s =
        define ("Flat" ^ str_of_sort s) (fun () ->
            let ls = params "l" (leaves s) in
            let ys = params "y" (List.length (Sort.args_of s)) in
            (ls @ ys, RSFD.apps (value s (terms ls)) (terms ys)))
      in
      (* The chain of a site whose bound function is one parameter [p]:
         [<nt>Q0 z_1 .. z_m] is [and] ([or]) of [<nt>Q1 z_1 .. z_m (Flat<s>
         tt)] and the same with [ff]; [<nt>Qj z_1 .. z_m p] is [and] ([or]) of
         [<nt>Q(j+1) z_1 .. z_m (p tt)] and of [... (p ff)] for [0 < j < n];
         [<nt>Qn z_1 .. z_m p] is [nt z_1 .. z_m p].  By induction on [n - j],
         [<nt>Qj z_1 .. z_m (Flat<s> d_1 .. d_j)] is the conjunction
         (disjunction) of [nt z_1 .. z_m (Flat<s> d_1 .. d_n)] over the
         completions [d_(j+1) .. d_n], and [Flat<s> d_1 .. d_n] denotes
         [value s [d_1; ..; d_n]], so the site denotes the same conjunction
         (disjunction) over [D_s] as the digit chain.  Every argument one rule
         passes to another is a variable, the closed [Flat<s> b], or the
         variable [p] applied to a Boolean constant: no closure over several
         variables, no value rebuilt from several digit variables, and the
         body rule takes one parameter per quantified function instead of
         [leaves s] digits. *)
      let param_chain is_forall nt xs p s =
        let n = leaves s in
        let conn = if is_forall then band else bor in
        let pass j arg =
          RSFD.apps (RSFD.Nonterm (chain_name nt j)) (terms xs @ [ arg ])
        in
        List.init (n + 1) ~f:(fun j ->
            ( chain_name nt j,
              if j = 0 then
                ( xs,
                  RSFD.apps conn
                    [
                      pass 1 (RSFD.app (flat s) tt);
                      pass 1 (RSFD.app (flat s) ff);
                    ] )
              else if j = n then
                (xs @ [ p ], RSFD.apps (RSFD.Nonterm nt) (terms (xs @ [ p ])))
              else
                ( xs @ [ p ],
                  RSFD.apps conn
                    [
                      pass (j + 1) (RSFD.app (RSFD.Term p) tt);
                      pass (j + 1) (RSFD.app (RSFD.Term p) ff);
                    ] ) ))
      in
      let chain (is_forall, nt, xs, ds) =
        match Hashtbl.find param_sites (Ast.Ident.name_of_tvar nt) with
        | Some s -> param_chain is_forall nt xs (List.hd_exn ds) s
        | None ->
        let n = List.length ds in
        let conn = if is_forall then band else bor in
        List.init (n + 1) ~f:(fun j ->
            let ps = xs @ List.take ds j in
            ( chain_name nt j,
              ( ps,
                if j = n then RSFD.apps (RSFD.Nonterm nt) (terms ps)
                else
                  let next b =
                    RSFD.apps
                      (RSFD.Nonterm (chain_name nt (j + 1)))
                      (terms ps @ [ b ])
                  in
                  RSFD.apps conn [ next tt; next ff ] ) ))
      in
      let chains = List.concat_map (Set.to_list sites) ~f:chain in
      let all =
        ((Ast.Ident.Tvar "S", ([], t)) :: rules) @ chains @ List.rev !generated
      in
      (* [free_parameters_identity_head]: both rewrites keep the generated
         tree, and are applied to the formula rules only (the body rules and
         the chains), never to the [Mk<s>]/[Flat<s>] helpers *)
      if config.free_parameters_identity_head then
        let formula =
          String.Set.of_list
            (List.map (rules @ chains) ~f:(fun (f, _) ->
                 Ast.Ident.name_of_tvar f))
        in
        identity_head ~formula (prune_parameters ~formula all)
      else all
    in
    (* Only the rules reachable from [S] are kept.  HorSat2 analyses every rule
       it is given, so an unreachable rule costs time without changing the
       answer (unreachable helper rules once turned a 13 s [sat] into no answer
       at 600 s); the rules generated above are defined on first use, so this
       is a guard for the rules [aux] builds and for any later helper. *)
    HOMC.Problem.RSFD
      ( [],
        HOMC.RSFD.reachable (Ast.Ident.Tvar "S") rules,
        Automata.TreeAutomaton.ATA (spec_arity, spec_rules) )

  let solve_hosat ?(print_sol = false) hosat =
    let open Or_error.Monad_infix in
    solver >>= fun (module HOMCSolver : HOMCSolver.Solver.SolverType) ->
    Debug.print
    @@ lazy
         ("input: " ^ Ast.LogicOld.Formula.str_of
         @@ Ast.Logic.ExtTerm.to_old_fml Map.Poly.empty Map.Poly.empty
              (HOSAT.Problem.term_of hosat));
    let homc = homc_of_hosat hosat in
    HOMCSolver.solve ~print_sol:false homc >>= fun sol ->
    let sol =
      match sol with
      | HOMC.Problem.Sat -> HOSAT.Problem.Sat
      | HOMC.Problem.Unsat -> HOSAT.Problem.Unsat
      | HOMC.Problem.Unknown -> HOSAT.Problem.Unknown
    in
    if print_sol then print_endline (HOSAT.Problem.str_of_solution sol);
    Ok sol

  let solve ?(print_sol = false) cnf =
    let open Or_error.Monad_infix in
    cnf |> HOSAT.Problem.of_sat |> solve_hosat ~print_sol:false >>= fun sol ->
    let sol =
      match sol with
      | HOSAT.Problem.Sat -> SAT.Problem.Sat []
      | HOSAT.Problem.Unsat -> SAT.Problem.Unsat
      | HOSAT.Problem.Unknown -> SAT.Problem.Unknown
    in
    if print_sol then print_endline (SAT.Problem.str_of_solution sol);
    Ok sol

  let incremental_solve ?(print_sol = false) cnf =
    ignore print_sol;
    ignore cnf;
    failwith "not implemented"

  let solve_dqsat ?(print_sol = false) dqbf =
    let open Or_error.Monad_infix in
    dqbf |> HOSAT.Problem.of_dqsat |> solve_hosat ~print_sol:false
    >>= fun sol ->
    let sol =
      match sol with
      | HOSAT.Problem.Sat -> DQSAT.Problem.Sat
      | HOSAT.Problem.Unsat -> DQSAT.Problem.Unsat
      | HOSAT.Problem.Unknown -> DQSAT.Problem.Unknown
    in
    if print_sol then print_endline (DQSAT.Problem.str_of_solution sol);
    Ok sol
end

let make (config : Config.t) =
  (module Make (struct
    let config = config
  end) : SolverType)
