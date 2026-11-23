(* A translation of a predicate constraint problem with functional and
   well-founded unknowns (a pfwnCSP) into a universally quantified Horn system
   (the clause class of [UchcRefine]), sound for refutation only: when the goal
   of the translated system is in its least solution over the standard
   integers, the pfwnCSP has no solution in the standard model, so it is
   unsatisfiable.  A satisfiable translated system says nothing about the
   input.

   The reading.  The input is read as a game between a refuter, who picks
   clause instances, and the solution, which picks the value of every
   functional unknown, the disjunct of every head disjunction and the truth of
   every atom.  One ordinary unknown, the *carrier*, must be recursive; its
   atoms are the game's states.  The other ordinary unknowns are *auxiliary*:
   they occur next to a carrier body atom (a scheduler choosing which copy
   steps) and are read as the solution's choices at that state.  The
   translated system has one predicate [Lose(x, n)] over the carrier's
   parameters [x] and, for each *projected* well-founded unknown [R], an
   integer [n_R], the rank the solution gives to [pi_R(x)]:
     Lose(x, n) <= forall z. Viol(x, z) \/ \/_t (truth_t(z) /\ Next_t)
   where [z] holds the solution's choices at [x] (one integer per
   syntactically distinct functional read, one Boolean per syntactically
   distinct auxiliary, carrier or well-founded atom of the instances at [x]);
   [Viol] says that some instance whose body holds has a false head, or that
   a true well-founded atom relates a tuple to itself (a well-founded relation
   is irreflexive); [t] ranges over the carrier atoms of the instances' heads,
   the moves the refuter may take when the solution makes them true.  For a
   projected [R], the move to [t] keeps the rank when [pi_R t = pi_R x] and no
   true atom [R(pi_R x, pi_R t)] is among the instances, lowers it below
   [n_R] when there is one, and lets the solution pick any rank otherwise.
   The goal holds when, for some instance of a fact, every choice of the
   functional values it reads makes the fact's body true and the refuter wins
   from its head at every rank.
   Why it is sound: a solution [sigma] of the input gives the solution's side
   a strategy (its functions, its truth values, and as a fresh rank the
   longest run of consecutive [R] moves the refuter can still make, finite by
   Koenig's lemma since the refuter has finitely many instances per state and
   [sigma]'s [R] is well-founded) under which no [Viol] ever holds and no rank
   guard is empty, so the refuter never wins; a derivation of the goal in the
   least solution would be a finite win.  The argument needs that no rank
   occurs in an instance term, a [Viol] or a move's truth: a refuter allowed
   to pick a loop count equal to the rank wins against every finite rank on
   a system that a well-founded relation of height omega + 1 solves.  The
   translation refuses when that fails ([check_rank_free]); by construction
   it cannot, since instance terms are built from the clauses' own terms.

   What is approximated, always in the solution's favour (so only refutations
   are lost): single-valuedness of a functional unknown is kept only among
   reads at one state whose argument text is the same; a well-founded atom of
   an unknown that is not projected only contributes irreflexivity; a clause
   outside the shapes read here is left out (a weaker problem has more
   solutions).  The refuter's instances are chosen by a heuristic: for each
   variable a body match leaves unbound, the right-hand sides of the
   equations the clause states for it, the state's own value when it is a
   carrier argument of the head (the frame value), both truth values for a
   Boolean, and [0] and [1] otherwise; more instances only strengthen the
   refuter.

   [split_bools]: the carrier is split into one predicate per valuation of
   its Boolean parameters (an exact renaming), so that a region or a bound
   may differ between control locations, which an affine template over the
   numeric parameters cannot express otherwise. *)

open Core
open Common.Ext
open Ast
open Ast.LogicOld

type role = Carrier | Aux | Fn | Wf

type atom = { pvar : Ident.pvar; sorts : Sort.t list; args : Term.t list }

let atom_of = function
  | Atom.App (Predicate.Var (pvar, sorts), args, _) -> Some { pvar; sorts; args }
  | _ -> None

let key_of name args =
  sprintf "%s(%s)" name
    (String.concat ~sep:"," (List.map args ~f:Term.str_of))

(* the result: the assertions, the predicates they define, and what the
   side-condition test reads *)
type t = {
  phis : Formula.t list;
  exi_senv : sort_env_map;
  carriers : (Ident.pvar * Sort.t list) list;
      (** the translated carrier predicates (one, or one per Boolean valuation) *)
  ranks : int;  (** rank arguments, the last ones of every carrier predicate *)
  rank_vars : Ident.tvar Set.Poly.t;
      (** every variable that holds a rank (parameters and fresh picks) *)
  summary : string;
}

exception Out_of_shape of string

let out fmt = Printf.ksprintf (fun s -> raise (Out_of_shape s)) fmt

(* the choices' table of one state: a variable per key *)
type choices = {
  vars : (string, Ident.tvar * Sort.t) Hashtbl.t;
  mutable order : (Ident.tvar * Sort.t) list;
}

let new_choices () = { vars = Hashtbl.create (module String); order = [] }

let choice ch key sort =
  match Hashtbl.find ch.vars key with
  | Some (v, s) -> Term.mk_var v s
  | None ->
      let v = Ident.mk_fresh_tvar () in
      Hashtbl.set ch.vars ~key ~data:(v, sort);
      ch.order <- (v, sort) :: ch.order;
      Term.mk_var v sort

let truth ch a =
  Formula.mk_atom
    (Atom.of_bool_term
       (choice ch ("@" ^ key_of (Ident.name_of_pvar a.pvar) a.args) T_bool.SBool))

let simp_term t = Evaluator.simplify_term t
let simp phi = Evaluator.simplify phi

(* one input clause, read *)
type clause = {
  senv : (Ident.tvar * Sort.t) list;
  body_carrier : Term.t list option;
  body_aux : atom list;
  body_fn : atom list;
  heads : atom list;  (** carrier, auxiliary and well-founded head atoms *)
  premise : Formula.t;  (** the negated pure part, in NNF *)
}

let ints_of_sort s =
  if Term.is_int_sort s then Some [ T_int.zero (); T_int.one () ]
  else if Term.is_real_sort s then
    Some [ T_real.mk_real Q.zero; T_real.mk_real Q.one ]
  else if Term.is_bool_sort s then
    Some [ T_bool.mk_true (); T_bool.mk_false () ]
  else None

(* [instances ~cap ~unbound ~frame cl]: substitutions for [unbound] (B.11.8's
   heuristic, above), at most [cap] of them; the second component says whether
   the cap cut the enumeration *)
let instances ~print ~cap ~unbound ~frame (premise : Formula.t) =
  let eqs =
    (* an equation occurs positively, or as a negated disequation (the
       normal form writes [not (a != b)]) *)
    let pos, neg = Formula.atoms_of ~pos:true premise in
    List.filter_map (Set.to_list pos) ~f:(function
      | Atom.App (Predicate.Psym T_bool.Eq, [ t1; t2 ], _) -> Some (t1, t2)
      | _ -> None)
    @ List.filter_map (Set.to_list neg) ~f:(function
        | Atom.App (Predicate.Psym T_bool.Neq, [ t1; t2 ], _) -> Some (t1, t2)
        | _ -> None)
    |> List.concat_map ~f:(function
         | t1, t2 ->
             let side v e =
               match v with
               | Term.Var (x, _, _) when List.Assoc.mem unbound ~equal:Ident.tvar_equal x ->
                   [ (x, e) ]
               | _ -> []
             in
             (* a linear equation is solved for each unbound variable with
                coefficient 1 or -1 (the normaliser writes [x' = x + 1] as
                [x' - x - 1 = 0]) *)
             let solved =
               let diff =
                 if T_int.is_sint t1 then Some (T_int.mk_sub t1 t2)
                 else if T_real.is_sreal t1 then Some (T_real.mk_rsub t1 t2)
                 else None
               in
               match diff with
               | None -> []
               | Some d ->
                   List.concat_map unbound ~f:(fun (x, srt) ->
                       if Set.mem (Term.tvs_of d) x then
                         Set.to_list
                           (AffineTerm.extract_term ~exact_coeff:true (x, srt)
                              simp_term d)
                         |> List.map ~f:(fun r -> (x, r))
                       else [])
             in
             side t1 t2 @ side t2 t1 @ solved)
  in
  print
  @@ lazy
       (sprintf "[pfwn-uchc] instances: unbound %s; equations %s; frame %s; premise %s"
          (String.concat ~sep:","
             (List.map unbound ~f:(fun (x, _) -> Ident.name_of_tvar x)))
          (String.concat ~sep:", "
             (List.map eqs ~f:(fun (x, e) ->
                  Ident.name_of_tvar x ^ ":=" ^ Term.str_of e)))
          (String.concat ~sep:", "
             (List.map frame ~f:(fun (x, e) ->
                  Ident.name_of_tvar x ^ ":=" ^ Term.str_of e)))
          (Formula.str_of premise));
  let lhs = Set.Poly.of_list (List.map eqs ~f:fst) in
  let count = ref 0 in
  let cut = ref false in
  let rec go assigned remaining =
    if !count >= cap then (
      cut := true;
      [])
    else
      match remaining with
      | [] ->
          incr count;
          [ assigned ]
      | _ ->
          let open_vars =
            Set.Poly.of_list (List.map remaining ~f:(fun (x, _) -> x))
          in
          let closed x =
            List.filter_map eqs ~f:(fun (y, e) ->
                if Ident.tvar_equal x y then
                  let e = Term.subst assigned e in
                  if Set.is_empty (Set.inter (Term.tvs_of e) open_vars) then
                    Some (simp_term e)
                  else None
                else None)
          in
          let frame_of x =
            List.filter_map frame ~f:(fun (y, e) ->
                if Ident.tvar_equal x y then Some e else None)
          in
          let cands (x, s) =
            if Term.is_bool_sort s then Option.value_exn (ints_of_sort s)
            else closed x @ frame_of x
          in
          let pick =
            match
              List.find remaining ~f:(fun (x, s) ->
                  (not (Term.is_bool_sort s)) && not (List.is_empty (cands (x, s))))
            with
            | Some v -> v
            | None -> (
                match
                  List.find remaining ~f:(fun (x, _) -> not (Set.mem lhs x))
                with
                | Some v -> v
                | None -> List.hd_exn remaining)
          in
          let x, s = pick in
          let cs =
            match cands pick with
            | [] -> (
                match ints_of_sort s with
                | Some l -> l
                | None -> out "a variable of sort %s" (Term.str_of_sort s))
            | l -> l
          in
          let cs =
            List.dedup_and_sort cs ~compare:(fun a b ->
                String.compare (Term.str_of a) (Term.str_of b))
          in
          let rest =
            List.filter remaining ~f:(fun (y, _) -> not (Ident.tvar_equal x y))
          in
          List.concat_map cs ~f:(fun c ->
              go (Map.Poly.set assigned ~key:x ~data:c) rest)
  in
  let r = go Map.Poly.empty unbound in
  (r, !cut)

(* [check_rank_free ~ranks phi]: [phi], a formula T built from instance terms,
   choices and the state, mentions no rank variable *)
let check_rank_free ~what ~rank_vars phi =
  if not (Set.is_empty (Set.inter (Formula.tvs_of phi) rank_vars)) then
    Common.Refusal.refuse
      "the pfwnCSP translation would put a rank into %s (the side condition \
       of its soundness): %s"
      what (Formula.str_of phi)

let check_rank_free_term ~what ~rank_vars t =
  if not (Set.is_empty (Set.inter (Term.tvs_of t) rank_vars)) then
    Common.Refusal.refuse
      "the pfwnCSP translation would put a rank into %s (the side condition \
       of its soundness): %s"
      what (Term.str_of t)

let translate ~print ?(projection = true) ?(split_bools = false)
    ?(max_instances = 256) (pcsp : PCSP.Problem.t) : t =
  (* the clausal form the constraint solver reads (a reader's raw formulas are
     implications, which the clause split does not see through) *)
  let pcsp =
    PCSP.Problem.to_cnf @@ PCSP.Problem.to_nnf @@ PCSP.Problem.normalize pcsp
  in
  let exi = PCSP.Problem.senv_of pcsp in
  (match
     List.filter (PCSP.Problem.non_ord_kinds_of pcsp) ~f:(fun (x, _) ->
         not
           (PCSP.Problem.is_fn_pred pcsp x || PCSP.Problem.is_wf_pred pcsp x))
   with
  | [] -> ()
  | (x, k) :: _ ->
      Common.Refusal.refuse
        "the pfwnCSP translation reads functional and well-founded unknowns \
         only; %s is %s"
        (Ident.name_of_tvar x) (Kind.str_of k));
  let clauses =
    Set.to_list
      (ClauseSet.to_old_clause_set exi (PCSP.Problem.clauses_of pcsp))
  in
  let role p =
    let x = Ident.pvar_to_tvar p in
    if PCSP.Problem.is_fn_pred pcsp x then `Fn
    else if PCSP.Problem.is_wf_pred pcsp x then `Wf
    else `Ord
  in
  let atoms s = List.filter_map (Set.to_list s) ~f:atom_of in
  let carrier =
    let rec_ =
      List.concat_map clauses ~f:(fun (_, ps, ns, _) ->
          let pn = List.map (atoms ns) ~f:(fun a -> a.pvar) in
          List.filter_map (atoms ps) ~f:(fun a ->
              if
                Stdlib.( = ) (role a.pvar) `Ord
                && List.mem pn a.pvar ~equal:Ident.pvar_equal
              then Some a.pvar
              else None))
      |> List.dedup_and_sort ~compare:Ident.pvar_compare
    in
    match rec_ with
    | [ p ] -> p
    | ps ->
        let names side =
          List.concat_map clauses ~f:(fun cl ->
              List.map (atoms (side cl)) ~f:(fun a -> Ident.name_of_pvar a.pvar))
          |> List.dedup_and_sort ~compare:String.compare
          |> String.concat ~sep:","
        in
        Common.Refusal.refuse
          "the pfwnCSP translation needs exactly one recursive ordinary \
           unknown, found %d (%d clause(s); in heads: %s; in bodies: %s)"
          (List.length ps) (List.length clauses)
          (names (fun (_, ps, _, _) -> ps))
          (names (fun (_, _, ns, _) -> ns))
  in
  let rl p =
    if Ident.pvar_equal p carrier then Carrier
    else match role p with `Fn -> Fn | `Wf -> Wf | `Ord -> Aux
  in
  let carrier_sorts =
    List.find_map_exn clauses ~f:(fun (_, ps, ns, _) ->
        List.find_map
          (atoms ps @ atoms ns)
          ~f:(fun a -> if Ident.pvar_equal a.pvar carrier then Some a.sorts else None))
  in
  let dropped = ref [] in
  let drop why cl =
    dropped := why :: !dropped;
    print
    @@ lazy
         (sprintf "[pfwn-uchc] left out (%s): %s" why
            (ClauseOld.str_of cl));
    None
  in
  let read ((_, ps, ns, phi) as cl) =
    let pa = atoms ps and na = atoms ns in
    if List.length pa <> Set.length ps || List.length na <> Set.length ns then
      drop "an atom that is not an unknown's application" cl
    else
      let by r l = List.filter l ~f:(fun a -> Stdlib.( = ) (rl a.pvar) r) in
      let senv =
        List.filter ~f:(fun (x, _) -> not (Map.Poly.mem exi x))
        @@ Set.to_list
          (Formula.sort_env_of
             (Formula.and_of
                (phi
                :: List.map (pa @ na) ~f:(fun a ->
                    Formula.mk_atom
                      (Atom.mk_pvar_app a.pvar a.sorts a.args)))))
      in
      let premise = Formula.nnf_of (Formula.mk_neg phi) in
      if not (List.is_empty (by Wf na)) then
        drop "a well-founded atom in the body" cl
      else if not (List.is_empty (by Fn pa)) then
        drop "a functional atom in the head" cl
      else
        match by Carrier na with
        | [] ->
            if not (List.is_empty (by Aux na) && List.is_empty (by Aux pa @ by Wf pa))
            then drop "a fact with an auxiliary or well-founded atom" cl
            else if List.is_empty (by Carrier pa) then
              drop "a clause without the carrier" cl
            else
              Some
                {
                  senv;
                  body_carrier = None;
                  body_aux = [];
                  body_fn = by Fn na;
                  heads = by Carrier pa;
                  premise;
                }
        | [ c ] ->
            let vars =
              List.filter_map c.args ~f:(function
                | Term.Var (x, _, _) -> Some x
                | _ -> None)
            in
            if
              List.length vars <> List.length c.args
              || List.contains_dup vars ~compare:Ident.tvar_compare
            then drop "a carrier body atom whose arguments are not distinct variables" cl
            else
              Some
                {
                  senv;
                  body_carrier = Some c.args;
                  body_aux = by Aux na;
                  body_fn = by Fn na;
                  heads = by Carrier pa @ by Aux pa @ by Wf pa;
                  premise;
                }
        | _ -> drop "two carrier atoms in the body" cl
  in
  let read cl =
    try read cl with Out_of_shape why -> drop why cl
  in
  let read_clauses = List.filter_map clauses ~f:read in
  let facts, steps =
    List.partition_tf read_clauses ~f:(fun c -> Option.is_none c.body_carrier)
  in
  if List.is_empty facts then
    Common.Refusal.refuse "the pfwnCSP translation found no fact of the carrier";
  (* the state *)
  let xs = List.map carrier_sorts ~f:(fun s -> (Ident.mk_fresh_tvar (), s)) in
  let xterms = List.map xs ~f:(fun (x, s) -> Term.mk_var x s) in
  (* [instantiate ~ch ~state cl]: the instances of [cl] at [state] (the
     carrier body matched to it), each its premise with the functional reads
     made choices of [ch], its body auxiliary atoms and its head atoms; the
     number cut by the cap *)
  let instantiate ~extra ~ch ~state cl =
    let sigma0 =
      match cl.body_carrier with
      | None -> Map.Poly.empty
      | Some args ->
          List.fold2_exn args state ~init:Map.Poly.empty ~f:(fun m a t ->
              match a with
              | Term.Var (x, _, _) -> Map.Poly.set m ~key:x ~data:t
              | _ -> assert false)
    in
    let fn_outs =
      List.filter_map cl.body_fn ~f:(fun a ->
          match List.last_exn a.args with
          | Term.Var (x, _, _) when not (Map.Poly.mem sigma0 x) -> Some x
          | _ -> None)
      |> List.dedup_and_sort ~compare:Ident.tvar_compare
    in
    let unbound =
      List.filter cl.senv ~f:(fun (x, _) ->
          (not (Map.Poly.mem sigma0 x))
          && not (List.mem fn_outs x ~equal:Ident.tvar_equal))
    in
    let frame =
      List.concat_map cl.heads ~f:(fun a ->
          if Ident.pvar_equal a.pvar carrier && Option.is_some cl.body_carrier
          then
            List.filter_map (List.zip_exn a.args state) ~f:(fun (h, t) ->
                match h with Term.Var (x, _, _) -> Some (x, t) | _ -> None)
          else [])
      @ extra unbound
    in
    let premise0 = Formula.subst sigma0 cl.premise in
    let insts, cut =
      instances ~print ~cap:max_instances ~unbound ~frame premise0
    in
    let insts =
      List.filter_map insts ~f:(fun assigned ->
          let sigma =
            Map.Poly.merge sigma0 assigned ~f:(fun ~key:_ -> function
              | `Left v | `Right v | `Both (_, v) -> Some v)
          in
          (* the functional reads, in an order where each one's arguments
             are known *)
          let rec fns sigma eqs pending =
            let ready, waiting =
              List.partition_tf pending ~f:(fun (a : atom) ->
                  let ins = List.drop_last_exn a.args in
                  List.for_all ins ~f:(fun t ->
                      Set.for_all (Term.tvs_of (Term.subst sigma t)) ~f:(fun v ->
                          not (List.mem fn_outs v ~equal:Ident.tvar_equal)
                          || Map.Poly.mem sigma v)))
            in
            if List.is_empty ready then
              if List.is_empty waiting then Some (sigma, eqs) else None
            else
              let sigma, eqs =
                List.fold ready ~init:(sigma, eqs) ~f:(fun (sigma, eqs) a ->
                    let ins =
                      List.map (List.drop_last_exn a.args) ~f:(fun t ->
                          simp_term (Term.subst sigma (Term.subst sigma t)))
                    in
                    let sort = List.last_exn a.sorts in
                    let z =
                      choice ch (key_of (Ident.name_of_pvar a.pvar) ins) sort
                    in
                    match List.last_exn a.args with
                    | Term.Var (x, _, _)
                      when List.mem fn_outs x ~equal:Ident.tvar_equal
                           && not (Map.Poly.mem sigma x) ->
                        (Map.Poly.set sigma ~key:x ~data:z, eqs)
                    | o -> (sigma, Formula.eq z (Term.subst sigma o) :: eqs))
              in
              fns sigma eqs waiting
          in
          match fns sigma [] cl.body_fn with
          | None -> None
          | Some (sigma, eqs) ->
              (* an instance value may mention a functional read's output (a
                 root of [x' = x + c] with [c] read), which the simultaneous
                 substitution leaves in place: substitute into the values
                 first, so that no clause variable is left free *)
              let sigma =
                Map.Poly.map sigma ~f:(fun t -> Term.subst sigma t)
              in
              let prem =
                simp
                  (Formula.subst sigma
                     (Formula.and_of (cl.premise :: eqs)))
              in
              if Formula.is_false prem then None
              else
                let inst (a : atom) =
                  {
                    a with
                    args = List.map a.args ~f:(fun t -> simp_term (Term.subst sigma t));
                  }
                in
                Some
                  ( prem,
                    List.map cl.body_aux ~f:inst,
                    List.map cl.heads ~f:inst ))
    in
    (insts, cut)
  in
  let cut_total = ref 0 in
  let n_insts = ref 0 in
  (* the state clauses at the generic state, to choose the projections *)
  let generic =
    let ch = new_choices () in
    List.concat_map steps ~f:(fun cl ->
        let insts, cut = instantiate ~extra:(fun _ -> []) ~ch ~state:xterms cl in
        if cut then incr cut_total;
        n_insts := !n_insts + List.length insts;
        insts)
  in
  let wf_occs insts =
    List.concat_map insts ~f:(fun (_, _, heads) ->
        List.filter heads ~f:(fun a -> Stdlib.( = ) (rl a.pvar) Wf))
  in
  let half a =
    let k = List.length a.args / 2 in
    (List.take a.args k, List.drop a.args k)
  in
  let xset = Set.Poly.of_list (List.map xs ~f:fst) in
  let projected =
    if not projection then []
    else
      wf_occs generic
      |> List.map ~f:(fun a -> a.pvar)
      |> List.dedup_and_sort ~compare:Ident.pvar_compare
      |> List.filter_map ~f:(fun r ->
          let us =
            List.filter_map (wf_occs generic) ~f:(fun a ->
                if Ident.pvar_equal a.pvar r then Some (fst (half a)) else None)
          in
          let u = List.hd_exn us in
          let str l = String.concat ~sep:"," (List.map l ~f:Term.str_of) in
          if
            List.for_all us ~f:(fun u' -> String.equal (str u) (str u'))
            && List.for_all u ~f:(fun t -> Set.is_subset (Term.tvs_of t) ~of_:xset)
          then Some (r, u)
          else (
            print
            @@ lazy
                 (sprintf
                    "[pfwn-uchc] %s not projected: its atoms' first halves \
                     differ or are not terms of the state"
                    (Ident.name_of_pvar r));
            None))
  in
  let ns = List.map projected ~f:(fun _ -> (Ident.mk_fresh_tvar (), T_int.SInt)) in
  let nterms = List.map ns ~f:(fun (n, s) -> Term.mk_var n s) in
  let rank_vars = ref (Set.Poly.of_list (List.map ns ~f:fst)) in
  let pi_at (_, u) state =
    let sub =
      Map.Poly.of_alist_exn (List.map2_exn (List.map xs ~f:fst) state ~f:(fun x t -> (x, t)))
    in
    List.map u ~f:(fun t -> simp_term (Term.subst sub t))
  in
  (* the carrier predicates *)
  let bool_pos =
    if split_bools then
      List.filter_mapi carrier_sorts ~f:(fun i s ->
          if Term.is_bool_sort s then Some i else None)
    else []
  in
  if List.length bool_pos > 6 then
    Common.Refusal.refuse
      "the pfwnCSP translation splits at most 6 Boolean parameters, found %d"
      (List.length bool_pos);
  let valuations =
    List.fold bool_pos ~init:[ [] ] ~f:(fun acc _ ->
        List.concat_map acc ~f:(fun v -> [ v @ [ true ]; v @ [ false ] ]))
  in
  let rest_sorts =
    List.filteri carrier_sorts ~f:(fun i _ -> not (List.mem bool_pos i ~equal:Int.equal))
  in
  let lose_of v =
    let suffix =
      String.concat (List.map v ~f:(fun b -> if b then "T" else "F"))
    in
    Ident.Pvar
      (sprintf "pfwn_lose_%s%s" (Ident.name_of_pvar carrier)
         (if String.is_empty suffix then "" else "_" ^ suffix))
  in
  let lose_sorts = rest_sorts @ List.map ns ~f:snd in
  let carriers = List.map valuations ~f:(fun v -> (lose_of v, lose_sorts)) in
  (* [lose_at state ranks]: the guarded applications of the carrier
     predicates at [state] *)
  let lose_at state ranks =
    let bools = List.map bool_pos ~f:(List.nth_exn state) in
    let rest =
      List.filteri state ~f:(fun i _ -> not (List.mem bool_pos i ~equal:Int.equal))
    in
    List.filter_map valuations ~f:(fun v ->
        let guard =
          simp
            (Formula.and_of
               (List.map2_exn bools v ~f:(fun t b ->
                    Formula.eq t (if b then T_bool.mk_true () else T_bool.mk_false ()))))
        in
        if Formula.is_false guard then None
        else
          Some
            ( guard,
              Formula.mk_atom
                (Atom.mk_pvar_app (lose_of v) lose_sorts (rest @ ranks)) ))
  in
  (* a premise [forall ms. guard /\ g => Lose(t, ms)] for each guarded
     application *)
  let next ~fresh_guard t =
    let ms = List.map ns ~f:(fun _ -> (Ident.mk_fresh_tvar (), T_int.SInt)) in
    rank_vars := Set.union !rank_vars (Set.Poly.of_list (List.map ms ~f:fst));
    let mterms = List.map ms ~f:(fun (m, s) -> Term.mk_var m s) in
    let g = fresh_guard mterms in
    Formula.and_of
      (List.map (lose_at t mterms) ~f:(fun (bg, app) ->
           Formula.mk_forall_if_bounded ms
             (Formula.mk_imply (Formula.and_of [ g; bg ]) app)))
  in
  let zero = T_int.zero () in
  let n_moves = ref 0 and n_choices = ref 0 in
  (* the clause of the carrier at the state [state] (the parameters [xs], or
     with Booleans fixed by a valuation) *)
  let state_clause state =
    let ch = new_choices () in
    (* more frame candidates for the unbound variables: none (the mutation
       check of the side-condition test puts a rank here) *)
    let extra _unbound = [] in
    let insts =
      List.concat_map steps ~f:(fun cl ->
          fst (instantiate ~extra ~ch ~state cl))
    in
    let viol =
      List.map insts ~f:(fun (prem, aux, heads) ->
          Formula.and_of
            ((prem :: List.map aux ~f:(truth ch))
            @ List.map heads ~f:(fun a -> Formula.mk_neg (truth ch a))))
      @ List.map (wf_occs insts) ~f:(fun a ->
          let u, v = half a in
          Formula.and_of (truth ch a :: List.map2_exn u v ~f:Formula.eq))
    in
    let viol = Formula.or_of viol in
    check_rank_free ~what:"a violation" ~rank_vars:!rank_vars viol;
    let succs =
      List.concat_map insts ~f:(fun (_, _, heads) ->
          List.filter heads ~f:(fun a -> Ident.pvar_equal a.pvar carrier))
      |> List.dedup_and_sort ~compare:(fun a b ->
          String.compare (key_of "" a.args) (key_of "" b.args))
    in
    let moves =
      List.map succs ~f:(fun a ->
          List.iter a.args
            ~f:(check_rank_free_term ~what:"an instance term" ~rank_vars:!rank_vars);
          let guard ms =
            Formula.and_of
              (List.map2_exn (List.zip_exn projected nterms) ms
                 ~f:(fun ((r, u), n) m ->
                   let pt = pi_at (r, u) a.args and px = pi_at (r, u) state in
                   let step =
                     Formula.or_of
                       (List.filter_map (wf_occs insts) ~f:(fun w ->
                            if Ident.pvar_equal w.pvar r then
                              Some
                                (Formula.and_of
                                   (truth ch w
                                   :: List.map2_exn (snd (half w)) pt ~f:Formula.eq))
                            else None))
                   in
                   let same = Formula.and_of (List.map2_exn pt px ~f:Formula.eq) in
                   check_rank_free ~what:"a move's step test" ~rank_vars:!rank_vars
                     (Formula.mk_and step same);
                   Formula.or_of
                     [
                       Formula.and_of
                         [ step; Formula.leq zero m; Formula.lt m n ];
                       Formula.and_of
                         [ Formula.mk_neg step; same; Formula.eq m n ];
                       Formula.and_of
                         [
                           Formula.mk_neg step;
                           Formula.mk_neg same;
                           Formula.leq zero m;
                         ];
                     ]))
          in
          Formula.and_of [ truth ch a; next ~fresh_guard:guard a.args ])
    in
    n_moves := !n_moves + List.length moves;
    let body = Formula.or_of (viol :: moves) in
    let used = Formula.tvs_of body in
    let zs = List.filter (List.rev ch.order) ~f:(fun (z, _) -> Set.mem used z) in
    n_choices := !n_choices + List.length zs;
    Formula.mk_forall_if_bounded zs body
  in
  let state_phis =
    List.concat_map valuations ~f:(fun v ->
        let state =
          List.mapi xterms ~f:(fun i t ->
              match List.findi bool_pos ~f:(fun _ j -> j = i) with
              | Some (k, _) ->
                  if List.nth_exn v k then T_bool.mk_true () else T_bool.mk_false ()
              | None -> t)
        in
        let body = state_clause state in
        let params =
          List.filteri xs ~f:(fun i _ -> not (List.mem bool_pos i ~equal:Int.equal))
          @ ns
        in
        let head =
          Formula.mk_atom
            (Atom.mk_pvar_app (lose_of v) lose_sorts
               (List.map params ~f:(fun (x, s) -> Term.mk_var x s)))
        in
        [ Formula.mk_forall_if_bounded params (Formula.mk_imply body head) ])
  in
  (* the goal: one clause per instance of a fact *)
  let n_seeds = ref 0 in
  let goal_phis =
    List.concat_map facts ~f:(fun cl ->
        let ch0 = new_choices () in
        let insts, cut =
          instantiate ~extra:(fun _ -> []) ~ch:ch0 ~state:[] cl
        in
        if cut then incr cut_total;
        List.map insts ~f:(fun (prem, _, heads) ->
            incr n_seeds;
            let ch = ch0 in
            List.iter heads ~f:(fun a ->
                List.iter a.args
                  ~f:(check_rank_free_term ~what:"a seed" ~rank_vars:!rank_vars));
            let fresh ms =
              Formula.and_of (List.map ms ~f:(fun m -> Formula.leq zero m))
            in
            let win =
              match heads with
              | [ a ] -> next ~fresh_guard:fresh a.args
              | _ ->
                  Formula.or_of
                    (Formula.and_of
                       (List.map heads ~f:(fun a -> Formula.mk_neg (truth ch a)))
                    :: List.map heads ~f:(fun a ->
                        Formula.and_of [ truth ch a; next ~fresh_guard:fresh a.args ]))
            in
            let body = Formula.and_of [ prem; win ] in
            let used = Formula.tvs_of body in
            let zs =
              List.filter (List.rev ch.order) ~f:(fun (z, _) -> Set.mem used z)
            in
            Formula.mk_neg (Formula.mk_forall_if_bounded zs body)))
  in
  if List.is_empty goal_phis then
    Common.Refusal.refuse "the pfwnCSP translation found no instance of a fact";
  let summary =
    sprintf
      "carrier %s (%d parameter(s)%s); %d state clause(s), %d fact(s), %d \
       left out; %d instance(s) at the generic state; per carrier predicate on \
       average %d move(s) and %d choice variable(s); %d seed(s); projected: \
       %s; %d enumeration(s) cut at %d"
      (Ident.name_of_pvar carrier) (List.length xs)
      (if List.is_empty bool_pos then ""
       else sprintf ", split over %d Boolean(s)" (List.length bool_pos))
      (List.length steps) (List.length facts) (List.length !dropped) !n_insts
      (!n_moves / List.length valuations)
      (!n_choices / List.length valuations)
      !n_seeds
      (if List.is_empty projected then "none"
       else
         String.concat ~sep:","
           (List.map projected ~f:(fun (r, _) -> Ident.name_of_pvar r)))
      !cut_total max_instances
  in
  {
    phis = state_phis @ goal_phis;
    exi_senv =
      Term.pred_to_sort_env_map (Map.Poly.of_alist_exn carriers);
    carriers;
    ranks = List.length ns;
    rank_vars = !rank_vars;
    summary;
  }
