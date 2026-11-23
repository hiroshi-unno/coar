(* Which integer argument positions of the ordinary unknowns range over a
   finite set of literals, read off the clauses syntactically.

   A position [i] of an unknown [P] is finite-domain when, in every clause,
   every application of [P] has at [i] either an integer literal or a variable
   whose every other occurrence in that clause is benign: at a finite-domain
   position of an application of an unknown, or in a pure atom [x = c] or
   [x <> c] with a literal [c] (in whatever normal form the clause spells it,
   [0 != -2 + x] included).  Positions are unmarked until the condition holds
   of every marked position (a greatest fixpoint), and a position that never
   carries a literal is not marked, since its finiteness would then rest on
   nothing visible.  The control positions of a thread-interleaving encoding
   ([t0_pc = 2 => S(3, ...)]) are the shape this is written for: every clause
   tests such an argument against a literal and sets it to a literal, so a
   value at the position is only ever a literal of the problem or copied from
   one.  Where a clause tests one through an inequality, adds to it, or
   equates it with another variable, the position is not marked.

   Guarantees: every position returned has an integer sort; the result is a
   map from unknown to its marked positions, ascending, with no empty entries.
   The inference is a heuristic for choosing a template and nothing else
   depends on it being complete: a position wrongly left out costs a weaker
   template, a position marked that is in fact unbounded only lets a lookup
   table keyed on it grow with the examples.  Neither affects soundness, as
   every candidate a template proposes is checked against the clauses. *)
open Core
open Common.Ext
open Ast
open Ast.LogicOld

(* [x = c] or [x <> c] for an integer variable [x] and a literal [c] *)
let is_var_literal_test = function
  | Atom.App (Predicate.Psym (T_bool.Eq | T_bool.Neq), [ t1; t2 ], _)
    when Term.is_int_sort (Term.sort_of t1) -> (
      match
        Normalizer.linear_int_monomials_of (Value.Int Z.one)
          (T_int.mk_sub t1 t2)
      with
      | monos ->
          let vars = List.filter (Map.Poly.keys monos) ~f:Option.is_some in
          List.length vars = 1
          && List.for_all vars ~f:(function
            | Some (Term.Var _) -> true
            | _ -> false)
      | exception exn_ when not (Common.Timer.is_async exn_) -> false)
  | _ -> false

let int_literal_of = function
  | Term.FunApp (T_int.Int n, [], _) -> Some n
  | Term.FunApp (T_int.Neg, [ Term.FunApp (T_int.Int n, [], _) ], _) ->
      Some (Z.neg n)
  | _ -> None

(* [positions_of senv clauses]: the finite-domain positions of each unknown
   of [senv] (the problem's sort environment, unknown to its sort), from
   [clauses]. *)
let positions_of (senv : Logic.sort_env_map) (clauses : ClauseOld.t list) :
    (Ident.tvar, int list) Map.Poly.t =
  let apps_of (_, ps, ns, _) =
    List.filter_map
      (Set.to_list (Set.union ps ns))
      ~f:(function
        | Atom.App (Predicate.Var (Ident.Pvar name, _), args, _) ->
            Some (Ident.Tvar name, args)
        | _ -> None)
  in
  let clause_apps = List.map clauses ~f:apps_of in
  (* the initial marking: every integer position that carries a literal in
     some clause *)
  let marked =
    Map.Poly.filter_mapi senv ~f:(fun ~key:tvar ~data:sort ->
        let sorts =
          List.map ~f:Logic.ExtTerm.to_old_sort (Logic.Sort.args_of sort)
        in
        let positions =
          List.filter_mapi sorts ~f:(fun i s ->
              if
                Term.is_int_sort s
                && List.exists clause_apps ~f:(fun apps ->
                    List.exists apps ~f:(fun (p, args) ->
                        Ident.tvar_equal p tvar
                        && Option.is_some
                             (Option.bind (List.nth args i) ~f:int_literal_of)))
              then Some i
              else None)
        in
        if List.is_empty positions then None
        else Some (Set.Poly.of_list positions))
  in
  let is_marked marked p i =
    match Map.Poly.find marked p with Some s -> Set.mem s i | None -> false
  in
  let rec fix marked =
    (* per clause, the variables with an occurrence that is not benign under
       the current marking *)
    let bad_of marked (_, _, _, phi) apps =
      let pos, neg = Formula.atoms_of phi in
      let pure_bad =
        Set.concat_map (Set.union pos neg) ~f:(fun atm ->
            if is_var_literal_test atm then Set.Poly.empty else Atom.tvs_of atm)
      in
      let app_bad =
        Set.Poly.union_list
        @@ List.concat_map apps ~f:(fun (p, args) ->
            List.mapi args ~f:(fun i t ->
                match t with
                | Term.Var (x, _, _) ->
                    if is_marked marked p i then Set.Poly.empty
                    else Set.Poly.singleton x
                | t when Option.is_some (int_literal_of t) -> Set.Poly.empty
                | t -> Term.tvs_of t))
      in
      Set.union pure_bad app_bad
    in
    let marked' =
      List.fold2_exn clauses clause_apps ~init:marked
        ~f:(fun marked clause apps ->
          let bad = bad_of marked clause apps in
          List.fold apps ~init:marked ~f:(fun marked (p, args) ->
              Map.Poly.change marked p ~f:(function
                | None -> None
                | Some s ->
                    let s =
                      Set.filter s ~f:(fun i ->
                          match List.nth args i with
                          | Some (Term.Var (x, _, _)) -> not (Set.mem bad x)
                          | Some t -> Option.is_some (int_literal_of t)
                          | None -> false)
                    in
                    if Set.is_empty s then None else Some s)))
    in
    if Map.Poly.equal Set.equal marked marked' then marked else fix marked'
  in
  Map.Poly.map (fix marked) ~f:Set.to_list

(* [literals_at clauses tvar i]: the integer literals at argument position
   [i] of the applications of the unknown [tvar] in [clauses], ascending and
   without duplicates.  For a finite-domain position these are the values a
   clause sets the position to (and the initial ones), so two positions with
   the same set are the same control flow graph's locations -- threads
   running one function -- which is what the counting indicator terms of the
   tuple table group by.  A heuristic for building a template only. *)
let literals_at (clauses : ClauseOld.t list) (tvar : Ident.tvar) (i : int) :
    Z.t list =
  List.dedup_and_sort ~compare:Z.compare
  @@ List.concat_map clauses ~f:(fun (_, ps, ns, _) ->
      List.filter_map
        (Set.to_list (Set.union ps ns))
        ~f:(function
          | Atom.App (Predicate.Var (Ident.Pvar name, _), args, _)
            when Ident.tvar_equal (Ident.Tvar name) tvar ->
              Option.bind (List.nth args i) ~f:int_literal_of
          | _ -> None))

(* [owned_args clauses tvar ~positions ~members]: for each position [p] of
   [members] (finite-domain positions of the unknown [tvar], typically one
   class of threads running one function), the argument positions it OWNS,
   ascending: the positions [j] outside [positions] such that [p] is the one
   member whose argument changes in every clause in which [j] changes.  An
   argument changes in a clause when some application of [tvar] among the
   clause's positive atoms (the head) and some among its negative atoms (the
   body) disagree at it: not the same variable, not the same literal.  In a
   thread-interleaving encoding a thread's local variables change only in
   that thread's steps and in the step of the thread that creates it, both of
   which move that thread's control position, while a shared variable is
   written by several threads and has no owner.

   Guarantees: the lists are disjoint and avoid [positions]; an argument that
   never changes, or that two members could own, is owned by nobody.  A
   heuristic for building a template only: a wrong owner only lets the
   template rename the wrong arguments, which changes which candidates are
   proposed and never which are accepted. *)
let owned_args (clauses : ClauseOld.t list) (tvar : Ident.tvar)
    ~(positions : int list) ~(members : int list) : (int * int list) list =
  let apps atoms =
    List.filter_map (Set.to_list atoms) ~f:(function
      | Atom.App (Predicate.Var (Ident.Pvar name, _), args, _)
        when Ident.tvar_equal (Ident.Tvar name) tvar ->
          Some args
      | _ -> None)
  in
  let same t1 t2 =
    match (t1, t2) with
    | Term.Var (x, _, _), Term.Var (y, _, _) -> Ident.tvar_equal x y
    | _ -> (
        match (int_literal_of t1, int_literal_of t2) with
        | Some a, Some b -> Z.equal a b
        | _ -> false)
  in
  (* per clause, the argument positions that change in it *)
  let changes =
    List.map clauses ~f:(fun (_, ps, ns, _) ->
        let heads = apps ps and bodies = apps ns in
        List.fold heads ~init:Int.Set.empty ~f:(fun acc h ->
            List.fold bodies ~init:acc ~f:(fun acc b ->
                match List.zip h b with
                | Unequal_lengths -> acc
                | Ok pairs ->
                    List.foldi pairs ~init:acc ~f:(fun j acc (t1, t2) ->
                        if same t1 t2 then acc else Set.add acc j))))
  in
  let clauses_changing j =
    List.filter_mapi changes ~f:(fun i s ->
        if Set.mem s j then Some i else None)
  in
  let arity =
    List.fold clauses ~init:0 ~f:(fun acc (_, ps, ns, _) ->
        List.fold
          (apps (Set.union ps ns))
          ~init:acc
          ~f:(fun acc args -> max acc (List.length args)))
  in
  let member_changes =
    List.map members ~f:(fun p -> (p, Int.Set.of_list (clauses_changing p)))
  in
  let owner j =
    match clauses_changing j with
    | [] -> None
    | cs -> (
        match
          List.filter member_changes ~f:(fun (_, mc) ->
              List.for_all cs ~f:(Set.mem mc))
        with
        | [ (p, _) ] -> Some p
        | _ -> None)
  in
  let owners =
    List.filter_map (List.init arity ~f:Fn.id) ~f:(fun j ->
        if List.mem positions j ~equal:Int.equal then None
        else Option.map (owner j) ~f:(fun p -> (p, j)))
  in
  List.map members ~f:(fun p ->
      ( p,
        List.filter_map owners ~f:(fun (p', j) ->
            if Int.equal p p' then Some j else None) ))
