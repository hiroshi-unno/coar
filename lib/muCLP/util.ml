open Core
open Common.Ext
open Common.Util
open Common.Combinator
open Ast
open Ast.LogicOld
open Problem

(*val typeinf : print:(string lazy_t -> unit) -> t -> t*)
let typeinf ~print muclp =
  (* ToDo: infer types of mutually recursive predicates *)
  let senv =
    Map.Poly.map_keys_exn
      (Map.Poly.map (penv_of muclp) ~f:(fun sargs ->
           Sort.mk_fun (sargs @ [ T_bool.SBool ])))
      ~f:Ident.pvar_to_tvar
  in
  {
    preds =
      List.map muclp.preds ~f:(fun pred ->
          let args, body, _ =
            Formula.mk_forall pred.args pred.body
            |> Typeinf.typeinf_formula ~print ~senv
                 ~default:(Some T_int.SInt (*ToDo*))
            |> Formula.let_forall
          in
          { pred with args; body });
    query =
      Typeinf.typeinf_formula ~print ~senv ~default:(Some T_int.SInt (*ToDo*))
        muclp.query;
  }

(*val typeinf_query : print:(string lazy_t -> unit) -> query -> query*)
let typeinf_query ~print query =
  Typeinf.typeinf_formula ~print ~default:(Some T_int.SInt (*ToDo*)) query

(* The problem a [.hes] text denotes, with a closed query: a term variable the
   query mentions and no binder binds is universally quantified, the standard
   reading of the validity of an open formula, so [x < 0 \/ P x] is read as
   [forall x. x < 0 \/ P x].  The closing happens here, once, after type
   inference has given each free variable its sort, so that every engine
   receives a closed query; an engine that converted the open query for a
   constraint solver met the variable unbound and crashed, or gave up on it.
   Only the query is closed; a predicate body with a free term variable is
   refused instead ([Problem.refuse_free_body_vars] says why it has no
   reading of its own).  On a closed query and closed bodies this is the
   identity. *)
let parse_from_lexbuf ~print lexbuf =
  try
    Ok
      (Problem.elim_neg @@ Problem.bind_fvs_with_forall
     @@ Problem.refuse_free_body_vars @@ typeinf ~print
      @@ Parser.toplevel Lexer.main lexbuf)
  with
  | Parser.Error ->
      Result.fail
      @@ Error.of_string
           (sprintf "%s: syntax error"
              (LexingHelper.get_position_string lexbuf))
  | Lexer.SyntaxError error ->
      Result.fail
      @@ Error.of_string
           (sprintf "%s: syntax error: %s"
              (LexingHelper.get_position_string lexbuf)
              error)
  | Problem.Syntax_error error ->
      Result.fail
      @@ Error.of_string
           (sprintf "%s: syntax error: %s"
              (LexingHelper.get_position_string lexbuf)
              error)

let parse_query_from_lexbuf ~print lexbuf =
  try Ok (typeinf_query ~print @@ Parser.query Lexer.main lexbuf) with
  | Parser.Error ->
      Result.fail
      @@ Error.of_string
           (sprintf "%s: syntax error"
              (LexingHelper.get_position_string lexbuf))
  | Problem.Syntax_error error ->
      Result.fail
      @@ Error.of_string
           (sprintf "%s: syntax error: %s"
              (LexingHelper.get_position_string lexbuf)
              error)
  | Lexer.SyntaxError error ->
      Result.fail
      @@ Error.of_string
           (sprintf "%s: syntax error: %s"
              (LexingHelper.get_position_string lexbuf)
              error)

(* [split_datatype_prelude text]: the SMT-LIB [declare-datatypes] and
   [declare-datatype] commands that open [text], and [text] with each of them
   blanked.  Only a prelude counts: the scan skips blanks and this format's
   comments and stops at the first other character, so a command after the
   query is left to the grammar, which refuses it.  Blanking keeps every
   newline, so the grammar's positions are still the file's.  A command is
   delimited by balancing parentheses, skipping SMT-LIB's [|...|] symbols and
   [;] comments; an unbalanced one is left in place for the grammar to
   refuse. *)
let split_datatype_prelude text =
  let n = String.length text in
  let buf = Bytes.of_string text in
  let rec skip i =
    if i >= n then i
    else
      match text.[i] with
      | ' ' | '\t' | '\r' | '\n' -> skip (i + 1)
      | '/' when i + 1 < n && Char.equal text.[i + 1] '/' -> (
          match String.index_from text i '\n' with
          | Some j -> skip (j + 1)
          | None -> n)
      | '/' when i + 1 < n && Char.equal text.[i + 1] '*' -> (
          match String.substr_index ~pos:(i + 2) text ~pattern:"*/" with
          | Some j -> skip (j + 2)
          | None -> i)
      | _ -> i
  in
  (* the index just past the parenthesis closing the one at [i] *)
  let rec close depth i =
    if i >= n then None
    else
      match text.[i] with
      | '(' -> close (depth + 1) (i + 1)
      | ')' -> if depth = 1 then Some (i + 1) else close (depth - 1) (i + 1)
      | '|' -> (
          match String.index_from text (i + 1) '|' with
          | Some j -> close depth (j + 1)
          | None -> None)
      | ';' -> (
          match String.index_from text i '\n' with
          | Some j -> close depth (j + 1)
          | None -> None)
      | _ -> close depth (i + 1)
  in
  let is_decl i =
    let rest = String.drop_prefix text i in
    List.exists [ "declare-datatypes"; "declare-datatype" ] ~f:(fun cmd ->
        match String.chop_prefix rest ~prefix:"(" with
        | Some r -> (
            match String.chop_prefix (String.lstrip r) ~prefix:cmd with
            | Some r' ->
                String.is_empty r'
                || not (Char.is_alphanum r'.[0] || Char.equal r'.[0] '-')
            | None -> false)
        | None -> false)
  in
  let rec loop acc i =
    let i = skip i in
    if i < n && is_decl i then
      match close 0 i with
      | Some j ->
          for k = i to j - 1 do
            if not (Char.equal text.[k] '\n') then Bytes.set buf k ' '
          done;
          loop (String.sub text ~pos:i ~len:(j - i) :: acc) j
      | None -> List.rev acc
    else List.rev acc
  in
  let decls = loop [] 0 in
  (decls, Bytes.to_string buf)

(* the size functions ([SizeOf_<name>]) of [dtenv]'s monomorphic datatypes *)
let size_functions dtenv =
  Z3Smt.Z3interface.generated_size_function_map
  @@ List.map ~f:LogicOld.Datatype.size_fun_of
  @@ LogicOld.Datatype.with_reached_instances
  @@ List.filter (Map.Poly.data dtenv) ~f:(Fn.non LogicOld.Datatype.is_poly)

(* Registers the datatypes [dtenv] declares (a [.hes] file's prelude, or the
   [declare-datatype(s)] of an SMT-LIB2 fixpoint file) in the process-wide
   environment, which the grammar reads to resolve constructors, selectors,
   testers and sorts, and which every later stage (the reductions, Z3's
   conversion) reads in turn.  The declarations are read by the SMT-LIB
   reader, so they mean exactly what they mean in an SMT-LIB file.  Each
   monomorphic datatype's size function ([SizeOf_<name>]) is registered as a
   known function as well, as the constraint reader does for an SMT-LIB
   input: a ranking template over a datatype-sorted argument is built from
   it, and a candidate mentioning a function the environment does not define
   has a free name and is refused.  A datatype registered before is accepted
   again only as it was; any other redeclaration of a name is a conflict.
   This runs before any solver domain exists. *)
let register_dtenv dtenv =
  LogicOld.update_dtenv dtenv;
  LogicOld.update_fenv (size_functions dtenv)

let register_datatypes ~print = function
  | [] -> ()
  | decls ->
      let _, (envs : SMT.Problem.envs) =
        SMT.Smtlib2.from_string ~print ~inline:false
          (String.concat ~sep:"\n" decls)
      in
      register_dtenv envs.dtenv

let from_text ~print text =
  let decls, text = split_datatype_prelude text in
  match register_datatypes ~print decls with
  | () -> parse_from_lexbuf ~print (Lexing.from_string text)
  | exception exn_ when not (Common.Timer.is_async exn_) ->
      Result.fail
      @@ Error.of_string
           (sprintf "the datatype declarations could not be read: %s"
              (Exn.to_string exn_))

let from_file ~print filename = from_text ~print (In_channel.read_all filename)
let from_string ~print = from_text ~print

let query_from_string ~print =
  Lexing.from_string >> parse_query_from_lexbuf ~print

(* [lexes_as_name s]: the [.hes] reader reads [s] as exactly one identifier.
   The character classes are the lexer's identifier rule; the lexer itself is
   then asked, because a spelling of that shape can still be a keyword ([int],
   [mu]) or an operator with a width ([add32], [sle8]), which lex as other
   tokens.  The lexer steps the fresh-name counter past an identifier it reads,
   as it does for every identifier of a file; the names asked about here are
   already in the problem or are about to be. *)
let name_char c =
  Char.is_alphanum c || List.mem [ '\''; '_'; '#'; '@' ] c ~equal:Char.equal

let name_start c = Char.is_alpha c || Char.equal c '#' || Char.equal c '_'

let lexes_as_name s =
  (not (String.is_empty s))
  && name_start s.[0]
  && String.for_all s ~f:name_char
  &&
  let lexbuf = Lexing.from_string s in
  match Lexer.main lexbuf with
  | Parser.ID s' -> (
      String.equal s s'
      && match Lexer.main lexbuf with Parser.EOF -> true | _ -> false)
  | _ -> false
  | exception Lexer.SyntaxError _ -> false

(* [readable_names muclp]: [muclp] with every name the [.hes] reader would
   not read back as that name -- a term variable, bound or free, or a
   predicate -- renamed to one it reads.  A transition system's variables and
   locations keep the spelling of the program they came from, and T2 and
   LLVM spell names with '.' and '!' ([x.0], [bb1.i], [x!1]), which this
   format's lexer reads as other tokens: '.' ends a quantifier's binder list,
   and accepting it inside a name would make [forall x. P] read [x.] as a name.

   Contract.  Pre: none.  Post: the identity when every name lexes as itself;
   otherwise each offending name [n] becomes [s] or [s_k], where [s] is [n]
   with every character outside the identifier class replaced by '_' (and a
   prefix [v_] when [n] does not start like an identifier), and [k] is the
   least positive integer that gives a name which lexes as itself and is
   spelled nowhere in the problem and by no earlier renaming.  So the renaming
   is injective, avoids every name of the problem, and is a function of the
   problem alone: names are renamed in their sorted order and no global
   counter is read.  The result is the same problem up to that renaming of
   its predicates and of its variables, bound and free; one name used as a
   term variable and as a predicate gets one target in both name spaces.
   Not covered: a quantifier inside an embedded formula term ([T_bool.Formula])
   keeps its binder's name, since the formula renaming stops at such a
   binder; no translation of a transition system builds one. *)
let readable_names muclp =
  let formulas =
    muclp.query :: List.map muclp.preds ~f:(fun pred -> pred.Pred.body)
  in
  let spelled =
    Set.Poly.union_list
      (Set.Poly.of_list
         (List.concat_map muclp.preds ~f:(fun pred ->
              Ident.pvar_to_tvar pred.Pred.name :: List.map ~f:fst pred.args))
      :: List.map formulas ~f:Formula.names_spelled_in)
    |> Set.Poly.map ~f:Ident.name_of_tvar
  in
  let bad = Set.filter spelled ~f:(Fn.non lexes_as_name) in
  if Set.is_empty bad then muclp
  else
    let taken = Hash_set.Poly.of_list (Set.to_list spelled) in
    let target name =
      let body = String.map name ~f:(fun c -> if name_char c then c else '_') in
      let base =
        if (not (String.is_empty body)) && name_start body.[0] then body
        else "v_" ^ body
      in
      let rec draw k =
        let cand = if k = 0 then base else sprintf "%s_%d" base k in
        if Hash_set.mem taken cand || not (lexes_as_name cand) then draw (k + 1)
        else (
          Hash_set.add taken cand;
          cand)
      in
      draw 0
    in
    let names = List.map (Set.to_list bad) ~f:(fun name -> (name, target name)) in
    let tmap =
      Map.Poly.of_alist_exn
      @@ List.map names ~f:(fun (n, n') -> (Ident.Tvar n, Ident.Tvar n'))
    in
    let pmap =
      Map.Poly.of_alist_exn
      @@ List.map names ~f:(fun (n, n') -> (Ident.Pvar n, Ident.Pvar n'))
    in
    let rename_var x = Option.value ~default:x (Map.Poly.find tmap x) in
    let rename_senv = List.map ~f:(fun (x, s) -> (rename_var x, s)) in
    (* each binder renamed with its scope's occurrences, inner binders first;
       no capture, since every target is spelled nowhere in the problem *)
    let restrict senv =
      Map.Poly.filter_keys tmap ~f:(fun x ->
          List.exists senv ~f:(fst >> Ident.tvar_equal x))
    in
    let binders =
      Formula.fold
        ~f:
          (object
             method fatom atom = Formula.mk_atom atom
             method fnot phi1 = Formula.mk_neg phi1
             method fand phi1 phi2 = Formula.mk_and phi1 phi2
             method for_ phi1 phi2 = Formula.mk_or phi1 phi2
             method fimply phi1 phi2 = Formula.mk_imply phi1 phi2
             method fiff phi1 phi2 = Formula.mk_iff phi1 phi2
             method fxor phi1 phi2 = Formula.mk_xor phi1 phi2

             method fbind binder senv phi1 =
               Formula.mk_bind binder (rename_senv senv)
                 (Formula.rename (restrict senv) phi1)

             method fletrec funcs phi1 =
               Formula.mk_letrec
                 (List.map funcs ~f:(fun def ->
                      {
                        def with
                        Formula.args = rename_senv def.Formula.args;
                        body = Formula.rename (restrict def.args) def.body;
                      }))
                 phi1

             method flet x sort def body =
               Formula.mk_let_formula (rename_var x) sort def
                 (Formula.rename (restrict [ (x, sort) ]) body)
          end)
    in
    (* then the free occurrences: a predicate's parameters, the query's
       variables, and the predicates *)
    let rename phi =
      Formula.rename_pvars pmap @@ Formula.rename tmap @@ binders phi
    in
    make
      (List.map muclp.preds ~f:(fun pred ->
           {
             pred with
             Pred.name =
               Option.value ~default:pred.Pred.name
                 (Map.Poly.find pmap pred.Pred.name);
             args = rename_senv pred.Pred.args;
             body = rename pred.Pred.body;
           }))
      (rename muclp.query)

(* [get_dual_with_pairs muclp]: the dual problem (each fixpoint flipped, each
   body and the query negated with every predicate occurrence complemented),
   and the negations the simplifier made, as pairs (the negation as a formula,
   the simplifier's result), so that a caller can check each is an
   equivalence instead of trusting [Evaluator.simplify_neg]. *)
(* Built inside one sharing scope of the negation substitution and of the
   simplifier ([LogicOld.with_shared_negs], [Evaluator.with_shared_simplify_scope]):
   both remember a node's result by identity and are exact (the same values,
   the same fresh-name draws), so the dual is the same problem; a part the
   input shares on many paths is negated and simplified once and stays shared
   instead of becoming a copy per path. *)
let rec get_dual_with_pairs muclp =
  LogicOld.share_checked "dual" ~show:(fun (p, _) -> str_of p)
    ~plain:(fun () -> get_dual_with_pairs_unshared muclp)
    ~shared:(fun () ->
      LogicOld.with_shared_negs @@ fun () ->
      Evaluator.with_shared_simplify_scope @@ fun () ->
      get_dual_with_pairs_unshared muclp)

and get_dual_with_pairs_unshared muclp =
  let pvars = List.map muclp.preds ~f:(fun pred -> pred.name) in
  let pvars = Set.Poly.of_list pvars in
  let subst formula = Formula.subst_negs pvars formula in
  let pairs = ref [] in
  let neg phi =
    let phi' = Evaluator.simplify_neg phi in
    pairs := (Formula.mk_neg phi, phi') :: !pairs;
    phi'
  in
  let dual =
    make
      (List.map muclp.preds ~f:(fun pred ->
           {
             pred with
             kind = Predicate.flip_fop pred.kind;
             (* Detached bodies need the Boolean scope stored in pred.args. *)
             body =
               neg
                 (Formula.subst_negs_scoped pvars
                    (Term.complement_bound_nullaries Set.Poly.empty pred.args)
                    pred.body);
           }))
      (neg (subst muclp.query))
  in
  (dual, List.rev !pairs)

(*val get_dual : t -> t*)
let get_dual muclp = fst (get_dual_with_pairs muclp)

(* [defining_value_of x phi]: [Some t] when [phi] is an equation that reads
   as [x = t] with [t] free of [x] (isolated through sums and differences),
   [None] otherwise. *)
let defining_value_of x phi =
  match phi with
  | Formula.Atom (Atom.App (Predicate.Psym T_bool.Eq, [ t1; t2 ], _), _) ->
      let occurs t = Set.mem (Term.tvs_of t) x in
      Option.filter ~f:(Fn.non occurs)
      @@ Evaluator.isolate_target
           ~is_target:(function
             | Term.Var (y, _, _) -> Ident.tvar_equal x y | _ -> false)
           ~occurs t1 t2
  | _ -> None

(* [definition_of x g]: [Some v] when [g] holds exactly when [x = v], whatever
   the other variables and the predicate variables are, [v] a term free of
   [x]; [None] when [g] is not recognised as such.  Two shapes are
   recognised: [x = t] (value [t]), and [(c1 /\ x = a) \/ (c2 /\ x = b)] where
   [c1], [c2], [a], [b] are free of [x] and [c2] is, as the simplifier writes
   it, the negation of [c1] (value [ite(c1, a, b)]: exactly one disjunct's
   condition holds, and its equation fixes [x]).  Terms denote in every
   model, so [v] always has a value. *)
let definition_of x g =
  let free_of_x phi = not (Set.mem (Formula.tvs_of phi) x) in
  match defining_value_of x g with
  | Some t -> Some t
  | None -> (
      match Formula.disjuncts_list_of g with
      | [ d1; d2 ] -> (
          let split d =
            let eqs, rest =
              List.partition_tf (Formula.conjuncts_list_of d) ~f:(fun l ->
                  Option.is_some (defining_value_of x l))
            in
            match List.filter_map eqs ~f:(defining_value_of x) with
            | [ t ]
              when (not (List.is_empty rest)) && List.for_all rest ~f:free_of_x
              ->
                Some (Formula.and_of rest, t)
            | _ -> None
          in
          match (split d1, split d2) with
          | Some (c1, a), Some (c2, b) ->
              let same p q =
                String.equal (Formula.str_of p) (Formula.str_of q)
              in
              if
                same (Evaluator.simplify_neg c1) (Evaluator.simplify c2)
                || same (Evaluator.simplify_neg c2) (Evaluator.simplify c1)
              then Some (T_bool.ifte c1 a b)
              else None
          | _ -> None)
      | _ -> None)

(* [defines x g]: [g] holds for exactly one value of [x] whatever the other
   variables are ([definition_of] finds that value). *)
let defines x g = Option.is_some (definition_of x g)

(* [definitional_exists_as_forall phi]: [phi] with every existential
   [exists x. g /\ psi] whose conjunct [g] defines [x] ([defines]) written as
   the universal [forall x. not g \/ psi].

   Why it is an equivalence: when [g] holds for exactly one value [v] of [x],
   both [exists x. g /\ psi] and [forall x. g => psi] say [psi] at [v].

   Why: a frontend that names a conditional value [v = ite(c, a, b)] by a
   universal [forall x. (c /\ x = a) \/ (not c /\ x = b) => k x] (one copy of
   the rest [k] instead of two) gives a problem whose dual, the negation,
   holds an existential per name; eliminating those existentials rebuilt the
   whole rest under each of them.  Read as universals, the dual has the
   primal's shape.

   A block [exists x1 .. xn. body] is read variable by variable: those no
   conjunct defines ([U]) stay existential and outermost; the others are
   taken outermost first, each [xi] by a conjunct [gi] defining it that
   mentions no variable of the block still to be taken, giving
   [exists U. forall xi1. not gi1 \/ (.. forall xik. not gik \/ exists L. psi)],
   [L] the definable variables left over and [psi] the other conjuncts.  Each
   step is the equivalence above, after [exists Z. g /\ psi'] is read as
   [g /\ exists Z. psi'] for [g] free of [Z].

   Walks [phi] as the graph it is in memory (a node met again gets the
   result it got the first time), so a shared subformula is rewritten once
   and stays shared.  [count] is told [`Rewritten] for each variable taken
   and [`Declined (x, body)] for each one left existential.  Bodies of [LetRec] and [LetFormula]
   nodes are left as they are. *)
let definitional_exists_as_forall ?(count = fun _ -> ()) phi =
  let module Phys = Stdlib.Hashtbl.Make (struct
    type t = Formula.t

    let equal = phys_equal
    let hash = Common.Ext.Hashtbl.phys_hash
  end) in
  let memo = Phys.create 1024 in
  let rec go phi =
    match Phys.find_opt memo phi with
    | Some r -> r
    | None ->
        let r =
          match phi with
          | Formula.Atom _ | LetRec _ | LetFormula _ -> phi
          | UnaryOp (op, p, info) ->
              let p' = go p in
              if phys_equal p p' then phi else Formula.mk_unop ~info op p'
          | BinaryOp (op, a, b, info) ->
              let a' = go a and b' = go b in
              if phys_equal a a' && phys_equal b b' then phi
              else Formula.mk_binop ~info op a' b'
          | Bind (Formula.Exists, senv, body, info) -> (
              let body' = go body in
              let conj = Formula.conjuncts_list_of body' in
              (* the bound variables no conjunct defines stay existential,
                 outermost; the others are taken outermost first, each by a
                 defining conjunct that mentions no bound variable still to
                 be taken *)
              let undefinable =
                List.filter senv ~f:(fun (x, _) ->
                    not (List.exists conj ~f:(defines x)))
              in
              let in_undef x =
                List.exists undefinable ~f:(fun (y, _) -> Ident.tvar_equal x y)
              in
              let rec take picked todo conj =
                let mentions_todo x g =
                  let tvs = Formula.tvs_of g in
                  List.exists todo ~f:(fun (y, _) ->
                      (not (Ident.tvar_equal x y)) && Set.mem tvs y)
                in
                let found =
                  List.find_map todo ~f:(fun (x, s) ->
                      List.find conj ~f:(fun g ->
                          defines x g && not (mentions_todo x g))
                      |> Option.map ~f:(fun g -> (x, s, g)))
                in
                match found with
                | None -> (List.rev picked, todo, conj)
                | Some (x, s, g) ->
                    take ((x, s, g) :: picked)
                      (List.filter todo ~f:(fun (y, _) ->
                           not (Ident.tvar_equal x y)))
                      (List.filter conj ~f:(fun h -> not (phys_equal h g)))
              in
              let picked, left, rest =
                take []
                  (List.filter senv ~f:(fun (x, _) -> not (in_undef x)))
                  conj
              in
              List.iter undefinable ~f:(fun (x, _) -> count (`Declined (x, body')));
              List.iter left ~f:(fun (x, _) -> count (`Declined (x, body')));
              if List.is_empty picked then
                if phys_equal body body' then phi
                else Formula.mk_bind ~info Formula.Exists senv body'
              else (
                List.iter picked ~f:(fun _ -> count `Rewritten);
                let inner =
                  let psi = Formula.and_of rest in
                  if List.is_empty left then psi
                  else Formula.mk_bind ~info Formula.Exists left psi
                in
                let univ =
                  List.fold_right picked ~init:inner ~f:(fun (x, s, g) acc ->
                      Formula.mk_bind ~info Formula.Forall [ (x, s) ]
                        (Formula.or_of [ Evaluator.simplify_neg g; acc ]))
                in
                if List.is_empty undefinable then univ
                else Formula.mk_bind ~info Formula.Exists undefinable univ))
          | Bind (binder, senv, body, info) ->
              let body' = go body in
              if phys_equal body body' then phi
              else Formula.mk_bind ~info binder senv body'
        in
        Phys.replace memo phi r;
        r
  in
  go phi

(* [definitional_exists_as_forall_problem muclp]: [definitional_exists_as_forall]
   on every body and the query; the predicates, their kinds and order are
   kept.  Returns the problem and how many existentials were rewritten and
   declined. *)
let definitional_exists_as_forall_problem muclp =
  let rewritten = ref 0 and declined = ref 0 in
  (* [COAR_DUAL_DEFN_TRACE] set (a diagnostic): each declined existential's
     variable and the start of its body on stderr *)
  let trace = Option.is_some (Sys.getenv "COAR_DUAL_DEFN_TRACE") in
  let count = function
    | `Rewritten -> incr rewritten
    | `Declined (x, body) ->
        incr declined;
        if trace then
          Out_channel.eprintf "[dual-definitional-declined] %s: %s\n%!"
            (Ident.name_of_tvar x)
            (String.prefix (Formula.str_of body) 300)
  in
  let f = definitional_exists_as_forall ~count in
  let muclp =
    make
      (List.map muclp.preds ~f:(fun pred -> { pred with body = f pred.body }))
      (f muclp.query)
  in
  (muclp, !rewritten, !declined)

(* [branch_conjunctive ?count phi]: [phi] with every two-way branch that is
   written as a disjunction rewritten as a conjunction.  A disjunction with
   two disjuncts [G1 /\ E1] and [x /\ E2], where [x] is a conjunct that
   mentions no predicate variable, the conjuncts of [Evaluator.simplify_neg x]
   (each compared structurally after [Evaluator.simplify]) are distinct
   conjuncts of the first disjunct ([G1] their conjunction, [E1] the first
   disjunct's other conjuncts, [E2] the second's, an empty conjunction being
   [true]), and [E1] or [E2] mentions a predicate variable, has the pair
   replaced by [(G1 \/ E2) /\ (x \/ E1)] (a conjunct that is [true] left
   out); its other disjuncts are kept, before the replaced pairs.  Bottom-up,
   under every connective and binder; [let] formulas and fixpoint
   definitions are kept as they are.  [count] is called once per rewritten
   pair.
   Assumes: [Evaluator.simplify_neg x] is equivalent to the negation of [x]
   and [Evaluator.simplify] preserves meaning (both are relied on throughout
   the tree).
   Guarantees: the result is equivalent to [phi] under every interpretation
   of the predicate variables and every assignment of the free variables:
   with [G1] equivalent to [not x], where [x] holds both sides are [E2] and
   where it does not both are [E1]; the replacement lies in the same scope as
   the pair, so nothing is captured.
   Why: the two forms are the same if-then-else, and the clausal form treats
   them differently.  The clausal form of a disjunction is the product of its
   operands' clause sets, so a chain of n branches written as disjunctions,
   [(not g1 /\ ((not g2 /\ ...) \/ (g2 /\ R2))) \/ (g1 /\ R1)], has about
   2^n clauses, and written as conjunctions,
   [(g1 \/ ((g2 \/ ...) /\ (not g2 \/ R2))) /\ (not g1 \/ R1)], about n.  A
   program's conditional reaches a fixpoint problem in one form and its
   negation in the other, since negating either gives the other, so one side
   of a primal-dual pair carries the disjunctive form: on the RERS 2012
   event-condition-action programs (a chain of 114 rule guards in one
   function) that side never finished its clausal form within 600 s, and
   with the chain rewritten by hand it did in about 10 s. *)
let branch_conjunctive ?(count = fun () -> ()) phi =
  let module Phys = Stdlib.Hashtbl.Make (struct
    type t = Formula.t

    let equal = phys_equal
    let hash = Common.Ext.Hashtbl.phys_hash
  end) in
  let memo = Phys.create 1024 in
  let is_pure psi = Set.is_empty (Formula.pvs_of psi) in
  (* each disjunct read once: its conjuncts, each with its simplified form,
     and, for a pure conjunct, the simplified conjuncts of its negation *)
  let digest d =
    Formula.conjuncts_list_of d
    |> List.map ~f:(fun c ->
        let negs =
          if is_pure c then
            Some
              (Formula.conjuncts_list_of (Evaluator.simplify_neg c)
              |> List.map ~f:Evaluator.simplify)
          else None
        in
        (c, Evaluator.simplify c, negs))
  in
  (* [pair d1 d2]: [Some (g1, x, e1, e2)] when [d2] has a pure conjunct [x]
     whose negation's conjuncts are distinct conjuncts of [d1], and what is
     left of the two mentions a predicate variable *)
  let pair d1 d2 =
    List.find_map d2 ~f:(fun (x, _, negs) ->
        match negs with
        | None | Some [] -> None
        | Some negs -> (
            let rec take negs rest picked =
              match negs with
              | [] -> Some (List.rev picked, rest)
              | n :: negs' -> (
                  match List.findi rest ~f:(fun _ (_, s, _) -> Stdlib.( = ) s n) with
                  | None -> None
                  | Some (i, (c, _, _)) ->
                      take negs'
                        (List.filteri rest ~f:(fun j _ -> j <> i))
                        (c :: picked))
            in
            match take negs d1 [] with
            | None -> None
            | Some (g1, rest1) ->
                let e1 = List.map rest1 ~f:fst3 in
                let e2 =
                  List.filter_map d2 ~f:(fun (c, _, _) ->
                      if phys_equal c x then None else Some c)
                in
                if List.for_all e1 ~f:is_pure && List.for_all e2 ~f:is_pure
                then None
                else Some (Formula.and_of g1, x, e1, e2)))
  in
  let branch (g1, x, e1, e2) =
    (* [G1 \/ E2] and [x \/ E1], an empty side's conjunct being [true] *)
    let side guard = function
      | [] -> None
      | es -> Some (Formula.or_of [ guard; Formula.and_of es ])
    in
    Formula.and_of (List.filter_opt [ side g1 e2; side x e1 ])
  in
  let rewrite_disjuncts ds =
    (* pair greedily, in order: each disjunct with the first later one that
       makes a branch with it, either way round *)
    let rec go acc_rest acc_pairs = function
      | [] -> (List.rev acc_rest, List.rev acc_pairs)
      | (d, dg) :: ds -> (
          let found =
            List.find_mapi ds ~f:(fun i (_, dg') ->
                match pair dg dg' with
                | Some p -> Some (i, p)
                | None -> Option.map (pair dg' dg) ~f:(fun p -> (i, p)))
          in
          match found with
          | None -> go (d :: acc_rest) acc_pairs ds
          | Some (i, p) ->
              count ();
              go acc_rest (branch p :: acc_pairs)
                (List.filteri ds ~f:(fun j _ -> j <> i)))
    in
    let rest, pairs = go [] [] ds in
    if List.is_empty pairs then None else Some (Formula.or_of (rest @ pairs))
  in
  let rec go phi =
    match Phys.find_opt memo phi with
    | Some r -> r
    | None ->
        let r =
          match phi with
          | Formula.Atom _ | LetRec _ | LetFormula _ -> phi
          | UnaryOp (op, p, info) ->
              let p' = go p in
              if phys_equal p p' then phi else Formula.mk_unop ~info op p'
          | BinaryOp (Or, _, _, _) -> (
              let ds = Formula.disjuncts_list_of phi in
              let ds' = List.map ds ~f:go in
              let changed = not (List.for_all2_exn ds ds' ~f:phys_equal) in
              (* only a disjunction with two or more disjuncts that mention a
                 predicate variable can hold a branch worth rewriting *)
              let impure = List.count ds' ~f:(Fn.non is_pure) in
              match
                if impure >= 1 && List.length ds' >= 2 then
                  rewrite_disjuncts (List.map ds' ~f:(fun d -> (d, digest d)))
                else None
              with
              | Some r -> r
              | None -> if changed then Formula.or_of ds' else phi)
          | BinaryOp (op, a, b, info) ->
              let a' = go a and b' = go b in
              if phys_equal a a' && phys_equal b b' then phi
              else Formula.mk_binop ~info op a' b'
          | Bind (binder, senv, body, info) ->
              let body' = go body in
              if phys_equal body body' then phi
              else Formula.mk_bind ~info binder senv body'
        in
        Phys.replace memo phi r;
        r
  in
  go phi

(* [branch_conjunctive_problem muclp]: [branch_conjunctive] on every body
   and the query; the predicates, their kinds and order are kept.  Returns
   the problem and how many branches were rewritten. *)
let branch_conjunctive_problem muclp =
  let rewritten = ref 0 in
  let f = branch_conjunctive ~count:(fun () -> incr rewritten) in
  let muclp =
    make
      (List.map muclp.preds ~f:(fun pred -> { pred with body = f pred.body }))
      (f muclp.query)
  in
  (muclp, !rewritten)

(* [definitional_binder ?tvs_of binder senv body]: for the block
   [binder senv. body] ([binder] [Forall] or [Exists]), [Some (x, v, rest)]
   when a guard [g] of the body defines a variable [x] of [senv] with a value
   [v] that mentions no variable of [senv] ([definition_of]), [rest] (forced
   only when wanted) being the body without that guard; [None] otherwise.
   The guards of a universal are the premise of [g => r] and each disjunct
   [not g] of a disjunction of at least two (also in negation normal form: a
   disjunct [x <> t], or a conjunction of at most 64 nodes whose simplified
   negation is [g]); those of an existential are its conjuncts.

   Guarantee: [forall senv. body] is equivalent to
   [forall (senv - x). rest[v/x]] and [exists senv. body] to
   [exists (senv - x). rest[v/x]], under every valuation of the other free
   variables and every interpretation of the predicate variables (the
   one-point rule: [g] holds exactly when [x = v], and quantifiers of one
   block commute).  [tvs_of] must return [Term.tvs_of]'s set (a caller may
   pass a memoised version). *)
let definitional_binder ?(tvs_of = Term.tvs_of) binder senv body =
  (* whether [phi] has at most [n] formula nodes (an atom counts one) *)
  let size_at_most n phi =
    let rec go budget phi =
      if budget < 0 then budget
      else
        match phi with
        | Formula.Atom _ -> budget - 1
        | UnaryOp (_, p, _) -> go (budget - 1) p
        | BinaryOp (_, a, b, _) -> go (go (budget - 1) a) b
        | Bind (_, _, b, _) -> go (budget - 1) b
        | LetRec _ | LetFormula _ -> -1
    in
    go n phi >= 0
  in
  (* the candidate guards of a universal's body, each with the rest of the
     body (lazily: most candidates define nothing) *)
  let forall_guards body =
    match body with
    | Formula.BinaryOp (Formula.Imply, g, r, _) -> [ (g, lazy r) ]
    | _ ->
        let ds = Formula.disjuncts_list_of body in
        if List.length ds < 2 then []
        else
          List.filter_mapi ds ~f:(fun i d ->
              let g =
                match d with
                | Formula.UnaryOp (Formula.Not, g, _) -> Some g
                | Formula.Atom
                    (Atom.App (Predicate.Psym T_bool.Neq, [ t1; t2 ], _), _) ->
                    Some (Formula.eq t1 t2)
                | Formula.BinaryOp (Formula.And, _, _, _) when size_at_most 64 d ->
                    Some (Evaluator.simplify_neg d)
                | _ -> None
              in
              Option.map g ~f:(fun g ->
                  ( g,
                    lazy
                      (Formula.or_of (List.filteri ds ~f:(fun j _ -> j <> i)))
                  )))
  in
  let exists_guards body =
    let cs = Formula.conjuncts_list_of body in
    List.mapi cs ~f:(fun i c ->
        (c, lazy (Formula.and_of (List.filteri cs ~f:(fun j _ -> j <> i)))))
  in
  let guards =
    match binder with
    | Formula.Forall -> forall_guards body
    | Formula.Exists -> exists_guards body
    | Formula.Random _ -> []
  in
  let in_block v =
    let tvs = tvs_of v in
    List.exists senv ~f:(fun (y, _) -> Set.mem tvs y)
  in
  List.find_map guards ~f:(fun (g, rest) ->
      List.find_map senv ~f:(fun (x, _) ->
          match definition_of x g with
          | Some v when not (in_block v) -> Some (x, v, rest)
          | _ -> None))

(* The substitution [definitional_binders_as_values] carries down a formula:
   each name taken so far mapped to its value, and the free variables of
   those values (a superset is allowed: it is used only to detect a binder
   that could capture one of them). *)
type definitional_subst = {
  sub : (Ident.tvar, Term.t) Map.Poly.t;
  range_fvs : Ident.tvar Set.Poly.t;
}

(* [definitional_binders_as_values phi]: [phi] with every bound variable
   that a guard of its binder defines replaced by its value: [forall X. body]
   where [body] is [g => r], or has a disjunct [not g] (also in negation
   normal form: a disjunct [x <> t], or a small conjunction whose simplified
   negation is [g]), and [g] defines [x] in [X] with value [v]
   ([definition_of]), becomes [forall (X - x). r'[v/x]] ([r'] the other
   disjuncts); [exists X. body] with a conjunct [g] likewise.  [v] must not
   mention the other variables of [X].

   Why it is an equivalence: [g] holds exactly when [x = v], so
   [forall x. g => r] and [exists x. g /\ r] both say [r] at [v] (the
   one-point rule), and universals (existentials) of one block commute.
   Every step holds at every interpretation of the predicate variables.

   Why: a frontend that names a conditional value [ite(c, a, b)] by
   [forall x. (c /\ x = a) \/ (not c /\ x = b) => k x] writes the rest [k]
   once, which a bounded search for a violating path reads well; but the
   ground solve declines any quantifier over a non-Boolean variable, and
   the clausal forms of the primal and the dual multiply such guards out.
   This turns each name back into the conditional term [k (ite(c, a, b))].
   The muCLP optimizer's one-point step reads only literal equations, so it
   leaves these binders in place.

   The substitution is carried down and applied at the atoms; a binder that
   could capture a variable of its range has its subtree rewritten afresh
   and the substitution applied by [Formula.subst], which renames.  [LetRec]
   and [LetFormula] nodes get the substitution and nothing is taken inside
   them.  A node met again under the same substitution gets its first
   result, so sharing is kept.  [count] is told [`Rewritten] for each
   variable replaced and [`Kept n] for each quantifier block left with [n]
   variables. *)
let definitional_binders_as_values ?(count = fun _ -> ()) phi =
  let module Phys = Stdlib.Hashtbl.Make (struct
    type t = Formula.t

    let equal = phys_equal
    let hash = Common.Ext.Hashtbl.phys_hash
  end) in
  let memo : (definitional_subst * Formula.t) list Phys.t = Phys.create 1024 in
  let module PhysTerm = Stdlib.Hashtbl.Make (struct
    type t = Term.t

    let equal = phys_equal
    let hash = Common.Ext.Hashtbl.phys_hash
  end) in
  (* [tvs_of v] is [Term.tvs_of v] (an equal set), with a subterm met again
     by physical identity answered from a table that lives for this call.
     [Term.tvs_of] reads only the term and the set of defined function
     names, which nothing here changes.  Why: each value taken has the
     values taken before it substituted in, physically shared, so a chain of
     definitions (a program's conditional values, each named and used by the
     next) makes values that are small as graphs and exponential as trees,
     and reading their variables as trees took minutes on an SV-COMP input
     (uthash_SAX_test3-2). *)
  let tvs_tbl : Ident.tvar Set.Poly.t PhysTerm.t = PhysTerm.create 1024 in
  let rec tvs_of (t : Term.t) =
    match t with
    | Var (x, _, _) -> Set.Poly.singleton x
    | FunApp (_, [], _) -> tvs_node t
    | _ -> (
        match PhysTerm.find_opt tvs_tbl t with
        | Some s -> s
        | None ->
            let s = tvs_node t in
            PhysTerm.replace tvs_tbl t s;
            s)
  and tvs_node (t : Term.t) =
    match t with
    | Var (x, _, _) -> Set.Poly.singleton x
    | FunApp (fsym, args, _) -> (
        let args = List.map args ~f:tvs_of in
        Set.Poly.union_list
        @@
        match fsym with
        | FVar (tvar, _, _)
          when not @@ LogicOld.is_defined_fvar tvar ->
            Set.Poly.singleton tvar :: args
        | T_bool.Formula phi -> Formula.tvs_of phi :: args
        | T_array.ALambda ((x, _), _) -> List.map args ~f:(Fn.flip Set.remove x)
        | _ -> args)
    | LetTerm (tvar, _, def, body, _) ->
        Set.union (tvs_of def) (Set.remove (tvs_of body) tvar)
  in
  let empty = { sub = Map.Poly.empty; range_fvs = Set.Poly.empty } in
  let apply env phi =
    if Map.Poly.is_empty env.sub then phi else Formula.subst env.sub phi
  in
  let rec go env phi =
    let cached =
      match Phys.find_opt memo phi with
      | Some l ->
          List.find_map l ~f:(fun (e, r) ->
              if phys_equal e env then Some r else None)
      | None -> None
    in
    match cached with
    | Some r -> r
    | None ->
        let r =
          match phi with
          | Formula.Atom _ | LetRec _ | LetFormula _ -> apply env phi
          | UnaryOp (op, p, info) ->
              let p' = go env p in
              if phys_equal p p' then phi else Formula.mk_unop ~info op p'
          | BinaryOp (op, a, b, info) ->
              let a' = go env a and b' = go env b in
              if phys_equal a a' && phys_equal b b' then phi
              else Formula.mk_binop ~info op a' b'
          | Bind (((Formula.Forall | Formula.Exists) as binder), senv, body, info)
            -> (
              match definitional_binder ~tvs_of binder senv body with
              | Some (x, v, rest) ->
                  count `Rewritten;
                  let v =
                    if Map.Poly.is_empty env.sub then v
                    else Term.subst env.sub v
                  in
                  let env' =
                    {
                      sub = Map.Poly.set env.sub ~key:x ~data:v;
                      range_fvs = Set.union env.range_fvs (tvs_of v);
                    }
                  in
                  let senv' =
                    List.filter senv ~f:(fun (y, _) ->
                        not (Ident.tvar_equal x y))
                  in
                  go env'
                    (Formula.mk_bind_if_bounded ~info binder senv'
                       (Lazy.force rest))
              | None ->
                  count (`Kept (List.length senv));
                  rebind env phi binder senv body info)
          | Bind (binder, senv, body, info) -> rebind env phi binder senv body info
        in
        Phys.replace memo phi
          ((env, r) :: Option.value (Phys.find_opt memo phi) ~default:[]);
        r
  (* a binder nothing is taken from: the substitution goes under it, minus
     the variables it binds, unless it could capture a variable of the
     substitution's range or binds a [Random] variable (whose distribution's
     parameters are outside its scope), when its subtree is rewritten afresh
     and the substitution applied by [Formula.subst] *)
  and rebind env phi binder senv body info =
    let bound = List.map senv ~f:fst in
    if Map.Poly.is_empty env.sub then
      let body' = go empty body in
      if phys_equal body body' then phi
      else Formula.mk_bind ~info binder senv body'
    else
      let random = match binder with Formula.Random _ -> true | _ -> false in
      if random || List.exists bound ~f:(Set.mem env.range_fvs) then
        apply env (Formula.mk_bind ~info binder senv (go empty body))
      else
        let env' =
          if List.exists bound ~f:(Map.Poly.mem env.sub) then
            { env with sub = Map.remove_keys env.sub bound }
          else env
        in
        Formula.mk_bind ~info binder senv (go env' body)
  in
  go empty phi

(* [definitional_binders_as_values_problem muclp]:
   [definitional_binders_as_values] on every body and the query; the
   predicates, their kinds, arguments and order are kept.  Returns the
   problem, how many bound variables were replaced and how many quantifier
   blocks were left (each counted once, a shared one too). *)
let definitional_binders_as_values_problem muclp =
  let rewritten = ref 0 and kept = ref 0 in
  let count = function `Rewritten -> incr rewritten | `Kept _ -> incr kept in
  let f = definitional_binders_as_values ~count in
  let muclp =
    make
      (List.map muclp.preds ~f:(fun pred -> { pred with body = f pred.body }))
      (f muclp.query)
  in
  (muclp, !rewritten, !kept)

(* [havoc_summaries muclp]: the problem with every predicate of [summaries]
   given the body [false] (name, kind, arguments and order kept), and the list
   of those predicates.

   [summaries] is the greatest set [S] of predicates such that every occurrence
   of a member outside the bodies of [S]'s members is in summary position: an
   atom [X(..)] that is a disjunct of the body of a universal [forall ys. ..]
   and has every variable of [ys] among its arguments as a bare variable.
   That is the shape of a call's return summary [forall r. T(x, r) \/ k(r)]
   (the continuation [k] holds of every result [r] that [T] does not exclude),
   and [false] for such a summary is the continuation holding of every result
   of the call: the callee's effect havocked.  Predicates referred to only
   from members' bodies are members too.

   Guarantee: the query of the result implies the query of [muclp] at every
   interpretation of the remaining predicates' fixpoints.  A muCLP is monotone
   in its predicates, and [false] lies below every fixpoint; so a valid result
   means a valid [muclp] (sound for [Valid] only; an [Invalid] of the result
   says nothing).  The choice of [S] decides only what is tried: any set gives
   the guarantee.  A problem with a predicate application that may stand at a
   negative position (beneath a negation, in an operand of an implication or
   an equivalence, or in a [LetRec] or [LetFormula]) is returned unchanged with
   no summaries, since monotonicity is not checked there.

   Walks each formula as the graph it is in memory (a node met again gets its
   first result).  The bodies of [LetRec] and [LetFormula] nodes count every
   predicate they mention as an occurrence outside summary position. *)
let havoc_summaries muclp =
  let module Phys = Stdlib.Hashtbl.Make (struct
    type t = Formula.t

    let equal = phys_equal
    let hash = Common.Ext.Hashtbl.phys_hash
  end) in
  let memo = Phys.create 1024 in
  let summary_shaped senv = function
    | Formula.Atom (Atom.App (Predicate.Var _, args, _), _) ->
        (not (List.is_empty senv))
        && List.for_all senv ~f:(fun (y, _) ->
               List.exists args ~f:(function
                 | Term.Var (x, _, _) -> Ident.tvar_equal x y
                 | _ -> false))
    | _ -> false
  in
  (* the predicates with an occurrence in [phi] outside summary position *)
  let rec plain phi =
    match Phys.find_opt memo phi with
    | Some r -> r
    | None ->
        let r =
          match phi with
          | Formula.Atom (Atom.App (Predicate.Var (p, _), _, _), _) ->
              Set.Poly.singleton p
          | Atom _ -> Set.Poly.empty
          | LetRec _ | LetFormula _ -> Formula.pvs_of phi
          | UnaryOp (_, a, _) -> plain a
          | BinaryOp (_, a, b, _) -> Set.union (plain a) (plain b)
          | Bind (Formula.Forall, senv, body, _) ->
              Set.Poly.union_list
                (List.map (Formula.disjuncts_list_of body) ~f:(fun d ->
                     if summary_shaped senv d then Set.Poly.empty else plain d))
          | Bind (_, _, body, _) -> plain body
        in
        Phys.replace memo phi r;
        r
  in
  (* whether a predicate application in [phi] may stand at a negative
     position (beneath a negation, or in an operand of an implication or an
     equivalence): monotonicity, which the guarantee rests on, holds only of
     positive occurrences, so such a problem gets no summaries *)
  let memo_neg = Phys.create 1024 in
  let rec nonpositive phi =
    match Phys.find_opt memo_neg phi with
    | Some r -> r
    | None ->
        let r =
          match phi with
          | Formula.Atom _ -> false
          | LetRec _ | LetFormula _ -> true
          | UnaryOp (_, a, _) -> Fn.non Set.is_empty (Formula.pvs_of a)
          | BinaryOp ((Formula.And | Formula.Or), a, b, _) ->
              nonpositive a || nonpositive b
          | BinaryOp (_, a, b, _) ->
              Fn.non Set.is_empty (Formula.pvs_of a)
              || Fn.non Set.is_empty (Formula.pvs_of b)
          | Bind (_, _, body, _) -> nonpositive body
        in
        Phys.replace memo_neg phi r;
        r
  in
  if
    nonpositive muclp.query
    || List.exists muclp.preds ~f:(fun (pred : Pred.t) -> nonpositive pred.body)
  then (muclp, [])
  else
  let of_query = plain muclp.query in
  let of_pred =
    List.map muclp.preds ~f:(fun (pred : Pred.t) -> (pred.name, plain pred.body))
  in
  (* greatest fixpoint: drop a member that occurs outside summary position in
     the query or in a non-member's body, until nothing changes *)
  let rec shrink s =
    let outside =
      List.fold of_pred ~init:of_query ~f:(fun acc (p, occ) ->
          if Set.mem s p then acc else Set.union acc occ)
    in
    let s' = Set.diff s outside in
    if Set.length s' = Set.length s then s else shrink s'
  in
  let s =
    shrink (Set.Poly.of_list (List.map muclp.preds ~f:(fun (p : Pred.t) -> p.name)))
  in
  ( make
      (List.map muclp.preds ~f:(fun (pred : Pred.t) ->
           if Set.mem s pred.name then { pred with body = Formula.mk_false () }
           else pred))
      muclp.query,
    List.filter_map muclp.preds ~f:(fun (pred : Pred.t) ->
        if Set.mem s pred.name then Some pred.name else None) )

(*val get_greatest_approx : t -> t*)
let get_greatest_approx muclp =
  make
    (List.map muclp.preds ~f:(fun pred -> { pred with kind = Predicate.Nu }))
    muclp.query

(* Usage: let query, preds, _ = muclp_of_formula_with_env [] [] [] fml *)
(* Note: bound_tvars: term variables bound by fixpoint predicates *)
let rec of_formula_with_env preds env used_pvars bound_tvars =
  let open Formula in
  function
  | Atom (atom, info) as fml -> (
      match atom with
      | App (Fixpoint def, outer_args, info') ->
          (* (fp pvar(bounds). body)(args) *)
          let new_pvar = avoid_dup def.name used_pvars in
          let used_pvars = new_pvar :: used_pvars in
          let env = (def.name, new_pvar) :: env in
          let bound_tvars = Set.union bound_tvars (Set.Poly.of_list def.args) in
          let body, preds, used_pvars =
            of_formula_with_env preds env used_pvars bound_tvars def.body
          in

          let fvs_of_body = Formula.term_sort_env_of body in
          let additional_params =
            Set.to_list
            @@ Set.diff fvs_of_body
                 (Set.inter bound_tvars (Set.Poly.of_list def.args))
          in

          let new_bounds = def.args @ additional_params in
          let new_outer_args =
            outer_args @ Term.of_sort_env additional_params
          in
          let new_inner_args = Term.of_sort_env new_bounds in
          let new_sorts = List.map ~f:snd new_bounds in

          let new_pvar_app =
            Formula.mk_atom
            @@ Atom.mk_pvar_app new_pvar new_sorts new_inner_args
          in
          let new_arg_names = Pred.tvars_of_list new_bounds in
          let body =
            Formula.subst_preds
              (Map.Poly.singleton def.name (def.args, new_pvar_app))
              body
          in
          ( Formula.mk_atom ~info
            @@ Atom.mk_pvar_app new_pvar new_sorts new_outer_args ~info:info',
            Pred.make def.kind new_pvar new_bounds
              ~arg_original_names:new_arg_names body
            :: preds,
            used_pvars )
      | App (Var (pvar, sorts), args, info') ->
          ( Formula.mk_atom
              (Atom.mk_pvar_app
                 (List.Assoc.find_exn ~equal:Stdlib.( = ) env pvar)
                 sorts args ~info:info')
              ~info,
            preds,
            used_pvars )
      | _ -> (fml, preds, used_pvars))
  | UnaryOp (op, fml, info) ->
      let query, preds, used_pvars =
        of_formula_with_env preds env used_pvars bound_tvars fml
      in
      (Formula.mk_unop op query ~info, preds, used_pvars)
  | BinaryOp (op, lhs, rhs, info) ->
      let left_query, preds, used_pvars =
        of_formula_with_env preds env used_pvars bound_tvars lhs
      in
      let right_query, preds, used_pvars =
        of_formula_with_env preds env used_pvars bound_tvars rhs
      in
      (Formula.mk_binop op left_query right_query ~info, preds, used_pvars)
  | Bind (binder, bounds, body, info) ->
      let query, preds, used_pvars =
        of_formula_with_env preds env used_pvars bound_tvars body
      in
      (Formula.mk_bind binder bounds query ~info, preds, used_pvars)
  | LetRec (letrec_preds, body, _) ->
      let env, used_pvars =
        List.fold ~init:(env, used_pvars) letrec_preds
          ~f:(fun (env, used_pvars) def ->
            let new_pvar = avoid_dup def.name used_pvars in
            let used_pvars = new_pvar :: used_pvars in
            ((def.name, new_pvar) :: env, used_pvars))
      in
      let query, preds, used_pvars =
        of_formula_with_env preds env used_pvars bound_tvars body
      in
      let preds, used_pvars =
        List.fold ~init:(preds, used_pvars) letrec_preds
          ~f:(fun (preds, used_pvars) def ->
            let body, preds, used_pvars =
              of_formula_with_env preds env used_pvars bound_tvars def.body
            in
            ( Pred.make def.kind
                (List.Assoc.find_exn ~equal:Stdlib.( = ) env def.name)
                def.args
                ~arg_original_names:(Pred.tvars_of_list def.args)
                body
              :: preds,
              used_pvars ))
      in
      (query, preds, used_pvars)
  | LetFormula _ -> failwith @@ "'LetFormula' is not supported yet" (* TODO *)

(*val of_formula : Formula.t -> t*)
let of_formula phi =
  let query, preds, _ = of_formula_with_env [] [] [] Set.Poly.empty phi in
  make preds query

(* [rename_args group]: one predicate's defining clauses, or the goal clauses,
   with the head's arguments replaced by shared fresh variables and the
   equations to the old arguments added to the body.  Assumes [group] is
   non-empty and either every clause has no positive atom (the goals) or every
   clause has exactly one, an application of the same predicate variable --
   which [of_chc] establishes by refusing a clause with two or more positive
   atoms before it groups the clauses; the two [assert false] arms are that
   assumption, not reachable input shapes. *)
let rename_args group =
  let _, a1, _, _ = List.hd_exn group in
  match Set.to_list a1 with
  | [] ->
      List.map group ~f:(fun (senv, ps, ns, phi) ->
          assert (Set.is_empty ps);
          (senv, None, ns, Evaluator.simplify_neg phi))
  | [ Atom.App (Predicate.Var (_, sorts), _args0, _) ] ->
      let new_vars = mk_fresh_sort_env_list sorts in
      let args' = Term.of_sort_env new_vars in
      List.map group ~f:(fun (uni_senv, ps, ns, phi) ->
          match Set.to_list ps with
          | [ Atom.App (Predicate.Var (p, _), args, _) ] ->
              ( Map.force_merge uni_senv @@ Map.of_list_exn
                @@ Logic.of_old_sort_env_list new_vars,
                Some (p, new_vars),
                ns,
                Formula.and_of
                @@ Evaluator.simplify_neg phi
                   :: List.map2_exn args args' ~f:Formula.eq )
          | _ -> assert false)
  | _ -> assert false

(*val of_chc : ?only_pos:bool -> PCSP.Problem.t -> t*)
let of_chc ~print ?(only_pos = true) ?(fixpoints = []) chc =
  ignore print;
  (* A fixpoint-logic problem has no datatype or function environment, so what
     the constraint problem carries in its own would be dropped here and never
     reach the constraint problem this is reduced back to.  Register them in
     the process-wide environments instead, which is where every other front
     end puts them and where the conversion of a term for the solver reads them
     -- without this an input whose constructors are all declared in its own
     file ends in an uncaught failure naming a datatype, because the set the
     lookup searches has size zero.  The merging writer rather than the blind
     one: this runs before any solving, but the blind one would discard
     whatever else the process had registered. *)
  LogicOld.update_dtenv (PCSP.Problem.dtenv_of chc);
  LogicOld.update_fenv (PCSP.Problem.fenv_of chc);
  let chc = PCSP.Problem.(to_cnf @@ to_nnf chc) in
  let clauses =
    chc |> PCSP.Problem.clauses_of
    |> Ast.ClauseSet.to_old_clause_set (PCSP.Problem.senv_of chc)
    |> Set.to_list
  in
  (* The reduction reads each predicate as the least fixpoint of the
     disjunction of its defining clauses' bodies, which is a solution of the
     clauses -- and the least one, so the goals can be checked there alone --
     only when every clause has at most one unknown in its head.  A clause
     [P(x) \/ Q(y) <= phi] has no least solution in general (the
     interpretations making either disjunct true are incomparable), so a
     problem with one is outside what this reduction can state, whatever the
     back end, and the grouping below assumes it away.  Such clauses are
     ordinary input: extended CHC with disjunctive heads is what ReTHFL
     (Katsura et al., APLAS 2020) writes for non-termination.  The check runs
     here rather than at a back end's entry because a caller's preprocessing
     may resolve such clauses away first. *)
  (match List.find clauses ~f:(fun (_, ps, _, _) -> Set.length ps > 1) with
  | None -> ()
  | Some (_, ps, _, _) ->
      Common.Refusal.refuse
        "the reduction of a predicate constraint problem to fixpoint logic \
         needs every clause to have at most one predicate variable in its \
         head, but a clause has %d (%s).  Use PCSat."
        (Set.length ps)
        (String.concat_map_list ~sep:" \\/ " (Set.to_list ps) ~f:(fun atm ->
             if Atom.is_pvar_app atm then Ident.name_of_pvar (Atom.pvar_of atm)
             else Atom.str_of atm)));
  let groups =
    clauses
    |> List.classify (fun (_, ps1, _, _) (_, ps2, _, _) ->
        match (Set.to_list ps1, Set.to_list ps2) with
        | [], [] -> true
        | [ atm1 ], [ atm2 ] ->
            assert (Atom.is_pvar_app atm1 && Atom.is_pvar_app atm2);
            Ident.pvar_equal (Atom.pvar_of atm1) (Atom.pvar_of atm2)
        | _, _ -> false)
    |> List.map ~f:rename_args
  in
  let goals, defs =
    List.partition_tf groups ~f:(function
      | [] -> assert false
      | (_senv, p, _ns, _phi) :: _group -> Option.is_none p)
  in
  let preds =
    List.map defs ~f:(function
      | (_, Some (p, args), _, _) :: _ as group ->
          Pred.make Predicate.Mu p args
            (Normalizer.normalize @@ Evaluator.simplify @@ Formula.or_of
            @@ List.map group ~f:(fun (senv, _, ns, phi) ->
                let phi =
                  Formula.and_of
                  @@ Evaluator.simplify phi
                     :: List.map (Set.to_list ns) ~f:Formula.mk_atom
                in
                let senv =
                  Map.Poly.filter_keys senv ~f:(Set.mem @@ Formula.fvs_of phi)
                in
                let senv, phi =
                  Tuple2.map_snd ~f:Evaluator.simplify_neg
                  @@ Ast.Qelim.elim_free_univ_vars_old
                       (Map.of_list_exn @@ Logic.ExtTerm.of_old_sort_env args)
                       (PCSP.Problem.senv_of chc)
                       (senv, Evaluator.simplify_neg phi)
                in
                let unbound =
                  Map.to_alist @@ Logic.to_old_sort_env_map
                  @@ Map.Poly.filter_keys senv
                       ~f:(Fn.non @@ List.Assoc.mem ~equal:Stdlib.( = ) args)
                in
                Formula.exists unbound phi))
      | _ -> assert false)
  in
  let query =
    match goals with
    | [] -> Formula.mk_false ()
    | [ goals ] ->
        Normalizer.normalize @@ Evaluator.simplify @@ Formula.or_of
        @@ List.map goals ~f:(fun (senv, _, ns, phi) ->
            let senv, phi =
              let phi =
                Formula.and_of
                @@ Evaluator.simplify phi
                   :: List.map (Set.to_list ns) ~f:Formula.mk_atom
              in
              let senv =
                Map.Poly.filter_keys senv
                  ~f:(Set.mem @@ Formula.tvs_of phi (*ToDo:also use pvs?*))
              in
              Tuple2.map_snd ~f:Evaluator.simplify_neg
              @@ Ast.Qelim.elim_free_univ_vars_old Map.Poly.empty
                   (PCSP.Problem.senv_of chc)
                   (senv, Evaluator.simplify_neg phi)
            in
            let unbound =
              Logic.to_old_sort_env_list @@ Map.Poly.to_alist senv
            in
            Formula.exists unbound phi)
    | _ -> assert false
  in
  let fixpoint_names =
    List.map fixpoints ~f:(fun (pred : Pred.t) -> pred.name)
  in
  let undef_preds =
    let def_preds =
      List.map preds ~f:(fun pred -> pred.name) @ fixpoint_names
    in
    PCSP.Problem.senv_of chc
    |> Map.Poly.filter_keys
         ~f:(Ident.tvar_to_pvar >> List.mem def_preds ~equal:Stdlib.( = ) >> not)
    |> Map.Poly.mapi ~f:(fun ~key:(Ident.Tvar n) ~data ->
        let sorts =
          List.map ~f:Logic.ExtTerm.to_old_sort @@ Logic.Sort.args_of data
        in
        let args sorts =
          let flag = ref 0 in
          List.map sorts ~f:(fun sort ->
              flag := !flag + 1;
              (Ident.Tvar ("x" ^ string_of_int !flag), sort))
        in
        Pred.make Predicate.Mu (*ToDo*) (Ident.Pvar n) (args sorts)
          (Formula.mk_false ()))
    |> Map.Poly.data
  in
  (* a predicate a fixpoint definition applies that neither a clause nor a
     definition defines: as for [undef_preds], the least fixpoint [false] *)
  let undef_body_preds =
    let known =
      Set.Poly.of_list
      @@ List.map preds ~f:(fun pred -> pred.name)
      @ List.map undef_preds ~f:(fun pred -> pred.name)
      @ fixpoint_names
    in
    fixpoints
    |> List.concat_map ~f:(fun (pred : Pred.t) ->
        Set.to_list @@ Formula.pred_sort_env_of pred.body)
    |> List.dedup_and_sort ~compare:Stdlib.compare
    |> List.filter ~f:(fun (p, _) -> not (Set.mem known p))
    |> List.map ~f:(fun (p, sorts) ->
        Pred.make Predicate.Mu p
          (List.mapi sorts ~f:(fun i sort ->
               (Ident.Tvar ("x" ^ string_of_int (i + 1)), sort)))
          (Formula.mk_false ()))
  in
  let preds = preds @ undef_preds @ undef_body_preds @ fixpoints in
  if only_pos then get_dual @@ make preds query
  else make preds (Evaluator.simplify_neg query)

(* [of_chc_with_fixpoints ~print ~fixpoints chc] is the fixpoint-logic validity
   problem equivalent to the satisfiability of [chc] when the predicates named
   by [fixpoints] are not unknowns but are interpreted by those least and
   greatest fixpoint definitions, whose bodies may apply the unknowns of [chc]
   and each other.  [Error reason] when the shape the equivalence needs is not
   there; nothing is approximated.

   The equivalence, for each model of the background theory: write U for the
   unknowns and F(U) for the fixpoint predicates as functions of them.  When
   (1) every unknown is ordinary (no kind), (2) every clause has at most one
   positive unknown and no positive fixpoint predicate, and (3) every
   predicate applied in a fixpoint body occurs there positively, the clauses
   with a positive unknown define a monotone operator on U (the fixpoint
   predicates in their bodies are monotone in U by (3)), and the other clauses
   are antitone in U.  So a U satisfying all clauses is a prefixed point of
   the operator and lies above its least fixpoint U*, at which the antitone
   clauses then hold too; conversely U* satisfies the defining clauses.  The
   clauses are satisfiable iff they hold at U*.  The equation system puts the
   unknowns' least-fixpoint equations first, which is outermost, and the
   fixpoint definitions after them, so each fixpoint predicate is read as a
   function of U and U* is the least fixpoint of the composed operator.  The
   definitions are ordered so that a definition precedes the definitions it
   applies, and (4) a least and a greatest definition never apply each other
   mutually, so each mutually recursive group is of one kind and its place
   among the others does not change what it denotes.  Definitions no clause
   reaches are dropped.  The problem is built as [of_chc] builds it, with the
   same dual on the way out. *)
let of_chc_with_fixpoints ~print ~(fixpoints : Pred.t list) chc =
  let open Result.Monad_infix in
  let fpvs = Set.Poly.of_list @@ List.map fixpoints ~f:(fun p -> p.Pred.name) in
  let def_of =
    Map.Poly.of_alist_reduce
      ~f:(fun p _ -> p)
      (List.map fixpoints ~f:(fun p -> (p.Pred.name, p)))
  in
  (match
     List.filter (PCSP.Problem.non_ord_kinds_of chc) ~f:(fun (v, _) ->
         not (Set.mem fpvs (Ident.tvar_to_pvar v)))
   with
    | [] -> Ok ()
    | (v, k) :: _ ->
        Error
          (sprintf "the unknown %s has the kind %s" (Ident.name_of_tvar v)
             (Kind.str_of k)))
  >>= fun () ->
  let clauses =
    let chc = PCSP.Problem.(to_cnf @@ to_nnf chc) in
    chc |> PCSP.Problem.clauses_of
    |> Ast.ClauseSet.to_old_clause_set (PCSP.Problem.senv_of chc)
    |> Set.to_list
  in
  (match
     List.find_map clauses ~f:(fun (_, ps, _, _) ->
         if Set.length ps > 1 then Some "a clause has two positive unknowns"
         else
           Set.find_map ps ~f:(fun atm ->
               if Atom.is_pvar_app atm && Set.mem fpvs (Atom.pvar_of atm) then
                 Some
                   (sprintf
                      "the fixpoint predicate %s occurs positively in a clause"
                      (Ident.name_of_pvar (Atom.pvar_of atm)))
               else None))
   with
    | None -> Ok ()
    | Some reason -> Error reason)
  >>= fun () ->
  (match
     List.find_map fixpoints ~f:(fun (pred : Pred.t) ->
         let negative = ref [] in
         match
           Formula.map_atom_polarity pred.body true ~f:(fun polarity atm ->
               if (not polarity) && Atom.is_pvar_app atm then
                 negative := Atom.pvar_of atm :: !negative;
               Formula.mk_atom atm)
         with
         | exception exn_ when not (Common.Timer.is_async exn_) ->
             Some
               (sprintf "the polarity of the body of %s cannot be read"
                  (Ident.name_of_pvar pred.name))
         | _ -> (
             match !negative with
             | [] -> None
             | p :: _ ->
                 Some
                   (sprintf "%s occurs negatively in the body of %s"
                      (Ident.name_of_pvar p)
                      (Ident.name_of_pvar pred.name))))
   with
    | None -> Ok ()
    | Some reason -> Error reason)
  >>= fun () ->
  let uses p =
    match Map.Poly.find def_of p with
    | None -> Set.Poly.empty
    | Some (pred : Pred.t) -> Set.inter fpvs @@ Formula.pvs_of pred.body
  in
  let reach_from roots =
    let rec go seen = function
      | [] -> seen
      | p :: ps ->
          if Set.mem seen p then go seen ps
          else go (Set.add seen p) (Set.to_list (uses p) @ ps)
    in
    go Set.Poly.empty (Set.to_list roots)
  in
  let reached =
    reach_from @@ Set.inter fpvs @@ Set.Poly.union_list
    @@ List.map clauses ~f:(fun (_, ps, ns, _) ->
        Set.Poly.map ~f:Atom.pvar_of
        @@ Set.filter ~f:Atom.is_pvar_app (Set.union ps ns))
  in
  (match
     Set.find_map reached ~f:(fun p ->
         let kp = (Map.Poly.find_exn def_of p).Pred.kind in
         Set.find_map
           (reach_from (uses p))
           ~f:(fun q ->
             let kq = (Map.Poly.find_exn def_of q).Pred.kind in
             if Stdlib.(kp <> kq) && Set.mem (reach_from (uses q)) p then
               Some
                 (sprintf
                    "%s and %s, of different fixpoint kinds, apply each other"
                    (Ident.name_of_pvar p) (Ident.name_of_pvar q))
             else None))
   with
    | None -> Ok ()
    | Some reason -> Error reason)
  >>= fun () ->
  (* A guard, not a condition of the equivalence: every unknown a reached
     definition applies has a defining clause.  One without is interpreted as
     [false], which is exact for the clauses as given, but every disjunct of a
     definition through it is then vacuous, and that is how a constraint the
     generator lost shows itself: a definition that cannot hold makes the
     goals over it hold, and the answer would be a proof about a problem that
     is not the program's.  Declining costs an answer, never a wrong one. *)
  (let defined =
     Set.Poly.of_list
     @@ List.concat_map clauses ~f:(fun (_, ps, _, _) ->
         List.map ~f:Atom.pvar_of
         @@ List.filter ~f:Atom.is_pvar_app (Set.to_list ps))
   in
   match
     Set.find_map reached ~f:(fun p ->
         Set.find (Formula.pvs_of (Map.Poly.find_exn def_of p).Pred.body)
           ~f:(fun q -> (not (Set.mem fpvs q)) && not (Set.mem defined q))
         |> Option.map ~f:(fun q ->
             sprintf
               "the unknown %s, applied in the definition of %s, has no \
                defining clause"
               (Ident.name_of_pvar q) (Ident.name_of_pvar p)))
   with
   | None -> Ok ()
   | Some reason -> Error reason)
  >>= fun () ->
  (* reverse postorder of the depth-first search along [uses]: a definition
     before the definitions it applies *)
  let ordered =
    let visited = ref Set.Poly.empty in
    let post = ref [] in
    let rec visit p =
      if not (Set.mem !visited p) then (
        visited := Set.add !visited p;
        Set.iter (uses p) ~f:visit;
        post := p :: !post)
    in
    List.iter fixpoints ~f:(fun (pred : Pred.t) ->
        if Set.mem reached pred.name then visit pred.name);
    List.map !post ~f:(Map.Poly.find_exn def_of)
  in
  Ok (of_chc ~print ~fixpoints:ordered chc)

(* [lts_conversion_scope f]: [f ()] inside one memo scope of the simplifier
   (formulas and terms) and one of the normaliser, each keyed by node
   identity ([Evaluator.with_shared_simplify_scope],
   [Normalizer.with_shared_normalize]).  Exact: both memos store a node's
   result only when computing it drew no fresh name, and a node's simplified
   or normal form is a function of the node and of environments neither pass
   changes, so every result and every draw is the one without the scope; the
   results are only more shared.
   Why: the weakest preconditions of a transition system's location are a
   DAG whose tree is far larger (the continuation of a choice is shared by
   its branches), and a simplifier or normaliser without a memo returns the
   tree.  On a C program translated through LLVM to a transition system the
   preconditions of all locations were 135 thousand blocks (8 thousand
   distinct) after the weakest precondition, 6.9 million after simplifying
   and 10.5 million after normalising, and the larger of two such programs
   reached 29 million.  [COAR_LTS_SHARED_CONVERSION=0] turns the scope off,
   for checking that the converted problem is the same. *)
let lts_shared_conversion =
  match Sys.getenv "COAR_LTS_SHARED_CONVERSION" with
  | Some v -> not (String.equal (String.strip v) "0")
  | None -> true

let lts_conversion_scope f =
  if not lts_shared_conversion then f ()
  else
    Evaluator.with_sharing_policy ~formulas:true ~terms:true @@ fun () ->
    Evaluator.with_shared_simplify_scope @@ fun () ->
    Normalizer.with_normalize_policy true @@ fun () ->
    Normalizer.with_shared_normalize f

(*val of_lts :
    ?live_vars:(string -> sort_env_set) option ->
    ?cut_points:string Set.Poly.t option ->
    LTS.Problem.t ->
    t*)
let rec of_lts ~print ?(live_vars = None) ?(cut_points = None) = function
  | lts, LTS.Problem.Term -> (
      let ( start,
            (*ignored*) _types,
            (*ignored*) _error,
            (*ignored*) _cutpoint,
            transitions,
            (*ignored*) _buchi ) =
        lts
      in
      let pvar_of s = Ident.Pvar ("state_" ^ s) in
      let tenv_of =
        match live_vars with
        | None ->
            let tenv =
              Set.to_list
              @@ Set.filter
                   ~f:
                     (fst >> Ident.name_of_tvar
                     >> String.is_prefix ~prefix:LTS.Problem.nondet_prefix
                     >> not)
              @@ LTS.Problem.term_sort_env_of lts
            in
            fun _ -> tenv
        | Some live_vars -> (
            fun s ->
              try Set.to_list (live_vars s)
              with Stdlib.Not_found -> failwith ("not found: " ^ s))
      in
      print @@ lazy (sprintf "LTS:\n%s" @@ LTS.Problem.str_of_lts lts);
      (* with COAR_SHARE_CENSUS set, the sharing of the transitions and of
         each step's outputs over all of them (an instrument: the values are
         only held longer) *)
      let census_wp = ref [] and census_simp = ref [] and census_norm = ref [] in
      let census_keep r l =
        if Common.DagCensus.enabled then r := l :: !r;
        l
      in
      let census_keep1 r x = if Common.DagCensus.enabled then r := x :: !r in
      Common.DagCensus.report
        ~items:(List.length transitions)
        "of_lts: transitions" transitions;
      let preds_nu, preds_mu =
        lts_conversion_scope @@ fun () ->
        transitions
        |> List.classify (fun (s1, _, _) (s2, _, _) -> String.(s1 = s2))
        |> List.partition_map ~f:(function
          | [] -> assert false
          | (from, c, to_) :: trs -> (
              let next =
                (c, to_) :: List.map trs ~f:(fun (_, c, to_) -> (c, to_))
                |> List.map ~f:(fun (c, to_) ->
                    let pvar = pvar_of to_ in
                    let senv = tenv_of to_ in
                    Common.PhaseTime.with_phase "wp" @@ fun () ->
                    LTS.Problem.wp c
                      (Formula.mk_atom @@ Atom.pvar_app_of_senv pvar senv))
                |> census_keep census_wp
                |> Formula.and_of
                |> fun phi ->
                Common.PhaseTime.with_phase "simplify" @@ fun () ->
                let phi = Evaluator.simplify phi in
                census_keep1 census_simp phi;
                let phi = Normalizer.normalize phi in
                census_keep1 census_norm phi;
                phi
              in
              match cut_points with
              | Some cut_points when not @@ Set.mem cut_points from ->
                  First
                    (let sort_env_list = tenv_of from in
                     let arg_original_names =
                       Pred.tvars_of_list sort_env_list
                     in
                     Pred.make Predicate.MuOrNu (pvar_of from) sort_env_list
                       ~arg_original_names (* Insert metadata around here *)
                       next)
              | _ ->
                  Second
                    (let sort_env_list = tenv_of from in
                     let arg_original_names =
                       Pred.tvars_of_list sort_env_list
                     in
                     Pred.make Predicate.Mu (pvar_of from) sort_env_list
                       ~arg_original_names next)))
      in
      Common.DagCensus.report "of_lts: after wp" !census_wp;
      Common.DagCensus.report "of_lts: after simplify" !census_simp;
      Common.DagCensus.report "of_lts: after normalize" !census_norm;
      match start with
      | None ->
          assert (List.is_empty transitions);
          make [] (Formula.mk_true ())
      | Some start ->
          let undef_preds =
            Set.diff
              (Set.add (Set.Poly.of_list @@ List.map transitions ~f:trd3) start)
              (Set.Poly.of_list @@ List.map transitions ~f:fst3)
            |> Set.Poly.map ~f:(fun from ->
                let sort_env_list = tenv_of from in
                let arg_original_names = Pred.tvars_of_list sort_env_list in
                Pred.make Predicate.MuOrNu (pvar_of from) sort_env_list
                  ~arg_original_names (Formula.mk_true ()))
            |> Set.to_list
          in
          let query =
            let tenv = tenv_of start in
            Formula.mk_forall_if_bounded tenv
            @@ Formula.mk_atom
            @@ Atom.pvar_app_of_senv (pvar_of start) tenv
          in
          (*typeinf ~print:Debug.print
            @@*)
          make (preds_mu @ preds_nu @ undef_preds) query)
  | lts, LTS.Problem.NonTerm ->
      get_dual @@ of_lts ~print ~live_vars ~cut_points (lts, LTS.Problem.Term)
  | lts, LTS.Problem.Safe -> (
      let ( start,
            (*ignored*) _types,
            error,
            (*ignored*) _cutpoint,
            transitions,
            (*ignored*) _buchi ) =
        lts
      in
      let pvar_of s = Ident.Pvar ("state_" ^ s) in
      let tenv_of =
        match live_vars with
        | None ->
            let tenv =
              Set.to_list
              @@ Set.filter
                   ~f:
                     (fst >> Ident.name_of_tvar
                     >> String.is_prefix ~prefix:LTS.Problem.nondet_prefix
                     >> not)
              @@ LTS.Problem.term_sort_env_of lts
            in
            fun _ -> tenv
        | Some live_vars -> (
            fun s ->
              try Set.to_list (live_vars s)
              with Stdlib.Not_found -> failwith ("not found: " ^ s))
      in
      print @@ lazy (sprintf "LTS:\n%s" @@ LTS.Problem.str_of_lts lts);
      let preds_nu, preds_mu =
        lts_conversion_scope @@ fun () ->
        transitions
        |> List.classify (fun (s1, _, _) (s2, _, _) -> String.(s1 = s2))
        |> List.partition_map ~f:(function
          | [] -> assert false
          | (from, c, to_) :: trs -> (
              let next =
                (c, to_) :: List.map trs ~f:(fun (_, c, to_) -> (c, to_))
                |> List.map ~f:(fun (c, to_) ->
                    let post =
                      match error with
                      | Some error_state when String.(to_ = error_state) ->
                          Formula.mk_false ()
                      | _ ->
                          let pvar = pvar_of to_ in
                          let senv = tenv_of to_ in
                          Formula.mk_atom @@ Atom.pvar_app_of_senv pvar senv
                    in
                    LTS.Problem.wp c post)
                |> Formula.and_of |> Evaluator.simplify |> Normalizer.normalize
              in
              match cut_points with
              | Some cut_points when not @@ Set.mem cut_points from ->
                  First
                    (let sort_env_list = tenv_of from in
                     let arg_original_names =
                       Pred.tvars_of_list sort_env_list
                     in
                     Pred.make Predicate.MuOrNu (pvar_of from) sort_env_list
                       ~arg_original_names next)
              | _ ->
                  Second
                    (let sort_env_list = tenv_of from in
                     let arg_original_names =
                       Pred.tvars_of_list sort_env_list
                     in
                     Pred.make Predicate.Nu (pvar_of from) sort_env_list
                       ~arg_original_names next)))
      in
      match start with
      | None ->
          assert (List.is_empty transitions);
          make [] (Formula.mk_true ())
      | Some start ->
          let undef_preds =
            Set.diff
              (Set.add (Set.Poly.of_list @@ List.map transitions ~f:trd3) start)
              (Set.Poly.of_list @@ List.map transitions ~f:fst3)
            |> Set.Poly.map ~f:(fun from ->
                let sort_env_list = tenv_of from in
                let arg_original_names = Pred.tvars_of_list sort_env_list in
                Pred.make Predicate.MuOrNu (pvar_of from) sort_env_list
                  ~arg_original_names (Formula.mk_true ()))
            |> Set.to_list
          in
          let query =
            let tenv = tenv_of start in
            Formula.mk_forall_if_bounded tenv
            @@ Formula.mk_atom
            @@ Atom.pvar_app_of_senv (pvar_of start) tenv
          in
          make (preds_mu @ preds_nu @ undef_preds) query)
  | lts, LTS.Problem.NonSafe ->
      get_dual @@ of_lts ~print ~live_vars ~cut_points (lts, LTS.Problem.Safe)
  | lts, LTS.Problem.Buchi ->
      universal_parity ~print ~live_vars ~cut_points ~accepting:Predicate.Nu
        ~rejecting:Predicate.Mu lts
  | lts, LTS.Problem.ExBuchi ->
      (* some run visits B infinitely often iff not every run visits it
         finitely often: the dual of the universal co-Buechi system *)
      get_dual
      @@ universal_parity ~print ~live_vars ~cut_points ~accepting:Predicate.Mu
           ~rejecting:Predicate.Nu lts
  | _, LTS.Problem.(MuCal | Rel) -> failwith "not implemented"

(* [universal_parity ~accepting ~rejecting lts]: the muCLP system stating that
   every run of [lts] from an initial state satisfies the parity condition
   with two priorities, the [BUCHI] locations B at the more significant one.
   - [~accepting:Nu ~rejecting:Mu]: every run visits B infinitely often
     (Buechi): B at priority 0, the other locations at 1.
   - [~accepting:Mu ~rejecting:Nu]: every run visits B only finitely often
     (co-Buechi): B at 1, the others at 2.
   It is [parity_of_lts] with that priority, B as the significant locations and the
   less significant priority as [top]. *)
and universal_parity ~print ~live_vars ~cut_points ~accepting ~rejecting lts =
  let _, _, _, _, _, buchi = lts in
  let buchi =
    match buchi with
    | Some b -> Set.Poly.of_list b
    | None ->
        Common.Refusal.refuse
          "a Buechi mode needs a BUCHI line naming the Buechi locations"
  in
  let p_b, top =
    match (accepting, rejecting) with
    | Predicate.Nu, Predicate.Mu -> (0, 1)
    | Predicate.Mu, Predicate.Nu -> (1, 2)
    | _ -> failwith "universal_parity: one fixpoint of each kind expected"
  in
  parity_of_lts ~print ~live_vars ~cut_points ~significant:buchi
    ~priority:(fun l -> if Set.mem buchi l then p_b else top)
    lts

(* [parity_of_lts ~significant ~priority lts]: the muCLP system stating that every
   run of [lts] from an initial state satisfies the min-even parity
   condition of [priority] (a run is accepted iff the least priority of the
   locations it visits infinitely often is even).
   Assumes: [priority l] is the same value [top] for every location not in
   [significant], and [top] is at least every other priority; when the
   system was contracted by [LTS.Problem.analyze], [significant] were kept
   as vertices (it keeps the start and the [BUCHI] locations).
   Each location l has one predicate [state_l] over its live variables,
   defined as the conjunction over l's transitions of the weakest
   precondition of the successor's predicate (the universal next-state
   operator); a location without transitions is [true], since no run passes
   it.  The equations of the cut points come in increasing priority, the
   least (most significant) outermost, each a greatest fixpoint when its
   priority is even and a least one when it is odd: the standard reduction
   of a parity condition to a hierarchical equation system (Emerson and
   Jutla, FOCS 1991; the outermost equation unfolded infinitely often on a
   run is the one of the least priority visited infinitely often).  Within
   a priority, the locations keep the order of their first transition.
   Locations that are not cut points are [MuOrNu] and come after every cut
   point: every cycle passes a cut point, so it decides no run's parity.
   This holds only because [significant] is added to the cut points: a
   cycle's least priority is then that of a cut point on it (a location
   outside [significant] is at [top], the greatest).  The query is
   [forall x. state_start(x)]. *)
and parity_of_lts ~print ~live_vars ~cut_points ~significant ~priority lts =
  let start, _types, _error, _cutpoint, transitions, _ = lts in
  let pvar_of s = Ident.Pvar ("state_" ^ s) in
  let tenv_of =
    match live_vars with
    | None ->
        let tenv =
          Set.to_list
          @@ Set.filter
               ~f:
                 (fst >> Ident.name_of_tvar
                 >> String.is_prefix ~prefix:LTS.Problem.nondet_prefix
                 >> not)
          @@ LTS.Problem.term_sort_env_of lts
        in
        fun _ -> tenv
    | Some live_vars -> (
        fun s ->
          try Set.to_list (live_vars s)
          with Stdlib.Not_found -> failwith ("not found: " ^ s))
  in
  let cut_points = Option.map cut_points ~f:(Set.union significant) in
  print @@ lazy (sprintf "LTS:\n%s" @@ LTS.Problem.str_of_lts lts);
  let classified =
    lts_conversion_scope @@ fun () ->
    transitions
    |> List.classify (fun (s1, _, _) (s2, _, _) -> String.(s1 = s2))
    |> List.map ~f:(function
      | [] -> assert false
      | (from, _, _) :: _ as trs ->
          let body =
            List.map trs ~f:(fun (_, c, to_) ->
                Common.PhaseTime.with_phase "wp" @@ fun () ->
                LTS.Problem.wp c
                  (Formula.mk_atom
                  @@ Atom.pvar_app_of_senv (pvar_of to_) (tenv_of to_)))
            |> Formula.and_of
            |> fun phi ->
            Common.PhaseTime.with_phase "simplify" @@ fun () ->
            Normalizer.normalize @@ Evaluator.simplify phi
          in
          let rank =
            match cut_points with
            | Some cps when not (Set.mem cps from) -> None
            | _ -> Some (priority from)
          in
          let kind =
            match rank with
            | None -> Predicate.MuOrNu
            | Some p -> if p % 2 = 0 then Predicate.Nu else Predicate.Mu
          in
          let senv = tenv_of from in
          ( rank,
            Pred.make kind (pvar_of from) senv
              ~arg_original_names:(Pred.tvars_of_list senv) body ))
  in
  let ranks =
    List.dedup_and_sort ~compare:Int.compare
      (List.filter_map classified ~f:fst)
  in
  let ordered rank =
    List.filter_map classified ~f:(fun (r, p) ->
        if Option.equal Int.equal r rank then Some p else None)
  in
  match start with
  | None ->
      assert (List.is_empty transitions);
      make [] (Formula.mk_true ())
  | Some start ->
      let undef_preds =
        Set.diff
          (Set.add (Set.Poly.of_list @@ List.map transitions ~f:trd3) start)
          (Set.Poly.of_list @@ List.map transitions ~f:fst3)
        |> Set.Poly.map ~f:(fun from ->
            let senv = tenv_of from in
            Pred.make Predicate.MuOrNu (pvar_of from) senv
              ~arg_original_names:(Pred.tvars_of_list senv) (Formula.mk_true ()))
        |> Set.to_list
      in
      let query =
        let tenv = tenv_of start in
        Formula.mk_forall_if_bounded tenv
        @@ Formula.mk_atom
        @@ Atom.pvar_app_of_senv (pvar_of start) tenv
      in
      make
        (List.concat_map ranks ~f:(fun r -> ordered (Some r))
        @ ordered None @ undef_preds)
        query
