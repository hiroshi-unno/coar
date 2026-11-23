(* A diagnostic, off by default, that asks of a QFL upper-bound check whether
   a pre-fixed point of a fixed template shape proves it, and says so on
   stderr without changing any answer.  It is switched on by the environment
   variable [QFL_AFFINE_TEMPLATE_DIAG]:
   - ["1"] or ["affine"]: one affine template [c_0 + c_1 x_1 + ... + c_n x_n]
     per function, its annotations ignored; prints
     [affine_template: infeasible|feasible|unknown (<reason>)];
   - ["pieces"]: the template is the if-then-else over the function's own
     annotations ([F (x : real) : real | g_1, ..., g_k =mu ...]), each
     branch an independent affine template:
     [if g_1 then A_1 else if g_2 then A_2 ... else A_(k+1)]; prints
     [pieces_template: ...] in the same form.
   [QFL_AFFINE_TEMPLATE_DIAG_TIMEOUT] is the Z3 budget in seconds (60);
   [QFL_AFFINE_TEMPLATE_DIAG_ONLY] stops the run after the diagnostic.

   The question.  For a system of least fixed points [P_i =mu B_i] over real
   arguments and a check [forall params. left => P(a) <= p] (or [<]), the
   template [U] (unknown real coefficients [c]) proves the check by Park's
   induction when
     (N) [U_P(x) >= 0] for every [x] (a value of the lattice [0, inf]),
     (I) [U_P(x) >= B_P[U](x)] for every [x] (a pre-fixed point), and
     (Q) [forall params. left => U_P(a) <= p];
   then the least solution is below [U] and the bound holds.  Conversely
   this is the whole question: a coefficient vector meeting (N), (I), (Q) is
   what "a template of this shape proves the bound" means.

   The translation of (I) into entailments over polynomials, in order:
   [U] is substituted for every function; every supremum [sup w. G] is
   replaced by [G] with [w] a fresh universal (exact: the supremum occurs
   only under [+], under a product with a non-negative constant, under
   conditionals whose guards do not mention it, and under draws whose
   variables its body does not mention, so the term is [A + B * sup_w G]
   with [A], [B >= 0] free of [w] at every draw, and
   [U >= A + B * sup_w G] iff [forall w. U >= A + B * G(w)]; any other
   position is refused); every draw [rnd z in [lo, hi] ~ d. F] becomes
   [unif r. (hi - lo) * d(lo + (hi - lo) r) * F(lo + (hi - lo) r)] and is
   integrated in closed form by [QFL.Unif.integrate], which is exact or
   refuses; a [max] or [min] left in a monotone position is distributed
   out ([U >= C[max(a, b)]] iff [U >= C[a]] and [U >= C[b]];
   [U >= C[min(a, b)]] iff [U >= C[a]] or [U >= C[b]], a disjunctive
   conclusion, encoded with the emptiness certificates); the
   remaining conditionals are split into cases
   ([Term.elim_ite]).  Each case is an entailment handed to
   [PolyQEnt.Native.encode] at degree 1 and solved by [PolyQEnt.Native.solve].

   Contract.  [feasible] only when Z3 gives a model of the encoding (the
   model is then also checked against every entailment, and the reason says
   whether it passed): by the encoder's soundness the entailments hold over
   the reals at those coefficients, so a template of the shape proves the
   bound.  [infeasible] only when Z3 answers unsatisfiable AND every
   function's arguments are real, every function is a least fixed point,
   the check is an upper bound, the translation above refused nothing, every
   encoded case is affine in its universals (Farkas' lemma, exact), and no
   unknown-free premise was left undecided: then no coefficient vector
   meets (N), (I), (Q).  Everything else is [unknown] with the reason.  The
   diagnostic catches every non-asynchronous exception and reports it as
   [unknown]; it returns unit and the solver proceeds as without it. *)
open Core
open Common
open Common.Ext
open Ast
open Ast.LogicOld

exception Out_of_fragment of string

let out fmt = Printf.ksprintf (fun s -> raise (Out_of_fragment s)) fmt

type mode = Affine | Pieces | Check of string

let mode () =
  match Sys.getenv "QFL_AFFINE_TEMPLATE_DIAG" with
  | Some ("1" | "affine") -> Some Affine
  | Some "pieces" -> Some Pieces
  | Some "check" -> (
      match Sys.getenv "QFL_AFFINE_TEMPLATE_DIAG_CERT" with
      | Some path -> Some (Check path)
      | None ->
          prerr_endline
            "cert_check: unknown (QFL_AFFINE_TEMPLATE_DIAG=check needs \
             QFL_AFFINE_TEMPLATE_DIAG_CERT)";
          None)
  | _ -> None

(* ---- a reader of the SMT-LIB fragment a printed certificate uses ---- *)

type sexp = Atom of string | List of sexp list

let sexp_of_string str =
  let n = String.length str in
  let pos = ref 0 in
  let rec skip () =
    if !pos < n && Char.is_whitespace str.[!pos] then (
      incr pos;
      skip ())
  in
  let rec read () =
    skip ();
    if !pos >= n then out "SMT-LIB: unexpected end of %s" str
    else if Char.equal str.[!pos] '(' then (
      incr pos;
      let rec items acc =
        skip ();
        if !pos >= n then out "SMT-LIB: unclosed parenthesis in %s" str
        else if Char.equal str.[!pos] ')' then (
          incr pos;
          List (List.rev acc))
        else items (read () :: acc)
      in
      items [])
    else
      let start = !pos in
      while
        !pos < n
        && (not (Char.is_whitespace str.[!pos]))
        && (not (Char.equal str.[!pos] '('))
        && not (Char.equal str.[!pos] ')')
      do
        incr pos
      done;
      Atom (String.sub str ~pos:start ~len:(!pos - start))
  in
  let e = read () in
  skip ();
  if !pos < n then out "SMT-LIB: trailing text in %s" str;
  e

(* [term_of_sexp vars e]: the real term [e] denotes, [vars] mapping the
   certificate's variable names to terms *)
let rec term_of_sexp vars = function
  | Atom a -> (
      match List.Assoc.find vars ~equal:String.equal a with
      | Some t -> t
      | None -> (
          match Q.of_string a with
          | q -> T_real.mk_real q
          | exception exn_ when not (Timer.is_async exn_) -> (
              (* a decimal numeral such as [0.125] *)
              match String.lsplit2 a ~on:'.' with
              | Some (i, f)
                when String.for_all i ~f:Char.is_digit
                     && String.for_all f ~f:Char.is_digit
                     && not (String.is_empty i) ->
                  T_real.mk_real
                    (Q.of_string
                       (sprintf "%s%s/1%s" i f
                          (String.make (String.length f) '0')))
              | _ -> out "SMT-LIB: unknown symbol %s" a)))
  | List [ Atom "-"; a ] -> T_real.mk_rneg (term_of_sexp vars a)
  | List (Atom (("+" | "-" | "*" | "/") as op) :: a :: rest) ->
      let f =
        match op with
        | "+" -> T_real.mk_radd
        | "-" -> T_real.mk_rsub
        | "*" -> T_real.mk_rmul
        | _ -> T_real.mk_rdiv
      in
      List.fold rest ~init:(term_of_sexp vars a) ~f:(fun acc b ->
          f acc (term_of_sexp vars b))
  | List [ Atom "ite"; c; a; b ] ->
      T_bool.mk_if_then_else
        (T_bool.of_formula (formula_of_sexp vars c))
        (term_of_sexp vars a) (term_of_sexp vars b)
  | e -> out "SMT-LIB: not a real term: %s" (str_of_sexp e)

and formula_of_sexp vars = function
  | Atom "true" -> Formula.mk_true ()
  | Atom "false" -> Formula.mk_false ()
  | List (Atom "and" :: es) ->
      Formula.and_of (List.map es ~f:(formula_of_sexp vars))
  | List (Atom "or" :: es) ->
      Formula.or_of (List.map es ~f:(formula_of_sexp vars))
  | List [ Atom "not"; e ] -> Formula.mk_neg (formula_of_sexp vars e)
  | List [ Atom "=>"; a; b ] ->
      Formula.mk_imply (formula_of_sexp vars a) (formula_of_sexp vars b)
  | List [ Atom op; a; b ]
    when List.mem [ "="; "<="; ">="; "<"; ">" ] op ~equal:String.equal ->
      let f =
        match op with
        | "=" -> Formula.eq
        | "<=" -> Formula.leq
        | ">=" -> Formula.geq
        | "<" -> Formula.lt
        | _ -> Formula.gt
      in
      f (term_of_sexp vars a) (term_of_sexp vars b)
  | e -> out "SMT-LIB: not a formula: %s" (str_of_sexp e)

and str_of_sexp = function
  | Atom a -> a
  | List es -> "(" ^ String.concat ~sep:" " (List.map es ~f:str_of_sexp) ^ ")"

(* [read_certificate path]: the pieces of each function, from lines
   [name TAB arity TAB smt_guard TAB smt_value] over the variables
   [x0 .. x(arity-1)], in order; other lines are ignored *)
let read_certificate path =
  In_channel.read_lines path
  |> List.filter_map ~f:(fun line ->
      match String.split line ~on:'\t' with
      | [ name; arity; guard; value ] -> (
          match Int.of_string_opt arity with
          | Some k -> Some (name, k, guard, value)
          | None -> None)
      | _ -> None)

let timeout_ms () =
  match
    Option.bind
      (Sys.getenv "QFL_AFFINE_TEMPLATE_DIAG_TIMEOUT")
      ~f:Int.of_string_opt
  with
  | Some s when s > 0 -> s * 1000
  | _ -> 60_000

let rvar x = Term.mk_var x T_real.SReal

let rec has_sup t =
  Option.is_some (QFL.StochBinders.let_sup t)
  ||
  match t with
  | Term.Var _ -> false
  | Term.FunApp (T_bool.Formula phi, [], _) ->
      QFL.StochBinders.formula_mentions phi
  | Term.FunApp (_, ts, _) -> List.exists ts ~f:has_sup
  | Term.LetTerm (_, _, a, b, _) -> has_sup a || has_sup b

(* a non-negative rational the term denotes, if it is a closed constant *)
let nonneg_constant t =
  if not (Set.is_empty (Term.tvs_of t)) then None
  else
    match Evaluator.simplify_term t with
    | t when T_real.is_real t ->
        let q = T_real.let_real t in
        if Q.(q >= zero) then Some q else None
    | t when T_int.is_int t ->
        let q = Q.of_bigint (T_int.let_int t) in
        if Q.(q >= zero) then Some q else None
    | _ -> None

(* [lift ~fresh ~draws t]: [(ws, t')] with every supremum of [t] replaced by
   its body over a fresh variable of [ws], under the positions the header
   lists; [draws] are the variables of the draws and integrals enclosing
   [t] *)
let rec lift ~fresh ~draws t =
  if not (has_sup t) then ([], t)
  else
    match QFL.StochBinders.let_sup t with
    | Some (w, body) ->
        if not (Set.is_empty (Set.inter (Term.tvs_of body) draws)) then
          out
            "a supremum whose body mentions an enclosing draw (the adversary \
             sees the draw)";
        let w' = fresh () in
        let body = Term.subst (Map.Poly.singleton w (rvar w')) body in
        let ws, body = lift ~fresh ~draws body in
        (w' :: ws, body)
    | None -> (
        match QFL.StochBinders.let_rnd t with
        | Some (z, lo, hi, density, body) ->
            if has_sup lo || has_sup hi || has_sup density then
              out "a supremum in a draw's bounds or density";
            let ws, body = lift ~fresh ~draws:(Set.add draws z) body in
            (ws, QFL.StochBinders.mk_rnd ~density z lo hi body)
        | None -> (
            match QFL.Unif.let_unif t with
            | Some (r, body) ->
                let ws, body = lift ~fresh ~draws:(Set.add draws r) body in
                (ws, QFL.Unif.mk r body)
            | None -> (
                match t with
                | Term.FunApp (T_bool.IfThenElse, [ c; a; b ], _) ->
                    if has_sup c then out "a supremum inside a guard";
                    let wa, a = lift ~fresh ~draws a in
                    let wb, b = lift ~fresh ~draws b in
                    (wa @ wb, T_bool.mk_if_then_else c a b)
                | Term.FunApp (((T_real.RAdd | T_num.NAdd _) as f), [ a; b ], _)
                  ->
                    let wa, a = lift ~fresh ~draws a in
                    let wb, b = lift ~fresh ~draws b in
                    (wa @ wb, Term.mk_fsym_app f [ a; b ])
                | Term.FunApp (((T_real.RSub | T_num.NSub _) as f), [ a; b ], _)
                  when not (has_sup b) ->
                    let wa, a = lift ~fresh ~draws a in
                    (wa, Term.mk_fsym_app f [ a; b ])
                | Term.FunApp (((T_real.RMul | T_num.NMul _) as f), [ a; b ], _)
                  when Option.is_some (nonneg_constant a) ->
                    let wb, b = lift ~fresh ~draws b in
                    (wb, Term.mk_fsym_app f [ a; b ])
                | Term.FunApp (((T_real.RMul | T_num.NMul _) as f), [ a; b ], _)
                  when Option.is_some (nonneg_constant b) ->
                    let wa, a = lift ~fresh ~draws a in
                    (wa, Term.mk_fsym_app f [ a; b ])
                | Term.FunApp (T_real.RDiv, [ a; b ], _)
                  when Option.exists (nonneg_constant b) ~f:(fun q ->
                           Q.(q > zero)) ->
                    let wa, a = lift ~fresh ~draws a in
                    (wa, Term.mk_fsym_app T_real.RDiv [ a; b ])
                | _ ->
                    out
                      "a supremum in a position where it does not commute with \
                       the bound: %s"
                      (Term.str_of t))))

(* every draw [rnd z in [lo, hi] ~ d. F] as the integral over [0, 1] it
   denotes *)
let rnd_to_unif =
  Term.map_term true ~f:(fun t ->
      match QFL.StochBinders.let_rnd t with
      | None -> t
      | Some (z, lo, hi, density, body) ->
          let r =
            Ident.mk_fresh_tvar_avoiding ~prefix:"affdiag_r"
              ~taken:(fun v ->
                List.exists [ lo; hi; density; body ] ~f:(fun t ->
                    Set.mem (Term.tvs_of t) v))
              ()
          in
          let width = T_real.mk_rsub hi lo in
          let at =
            Map.Poly.singleton z
              (T_real.mk_radd lo (T_real.mk_rmul width (rvar r)))
          in
          QFL.Unif.mk r
            (T_real.mk_rmul width
               (T_real.mk_rmul (Term.subst at density) (Term.subst at body))))

let rec mentions_minmax t =
  match t with
  | Term.Var _ -> false
  | Term.FunApp (FVar (Ident.Tvar ("min" | "max"), _, _), _, _) -> true
  | Term.FunApp (_, ts, _) -> List.exists ts ~f:mentions_minmax
  | Term.LetTerm (_, _, a, b, _) -> mentions_minmax a || mentions_minmax b

(* [split_max t]: [t] as a maximum of minima, [[[t_11; ...]; ...]] with
   [t = max_i min_j t_ij] at every point, free of [min] and [max]: every
   [min] and [max] in a monotone position (under [+], a product with a
   non-negative constant, a branch of a conditional whose guard has none) is
   distributed out, by the lattice laws [min(A, max(B, C)) = max(min(A, B),
   min(A, C))], [A + max(B, C) = max(A + B, A + C)] (likewise for [min]),
   [c * max(A, B) = max(c * A, c * B)] for [c >= 0], and
   [ite(g, max_i A_i, max_k B_k) = max_(i,k) ite(g, A_i, B_k)].  Exact, so
   [U >= t] iff for every [i] some [j] has [U >= t_ij].  Any other position
   is refused. *)
let rec split_max t : Term.t list list =
  if not (mentions_minmax t) then [ [ t ] ]
  else
    let pairs a b f =
      List.concat_map (split_max a) ~f:(fun ai ->
          List.map (split_max b) ~f:(fun bk -> f ai bk))
    in
    match t with
    | Term.FunApp (FVar (Ident.Tvar "max", _, _), [ a; b ], _) ->
        split_max a @ split_max b
    | Term.FunApp (FVar (Ident.Tvar "min", _, _), [ a; b ], _) ->
        pairs a b (fun ai bk -> ai @ bk)
    | Term.FunApp (((T_real.RAdd | T_num.NAdd _) as f), [ a; b ], _) ->
        pairs a b (fun ai bk ->
            List.concat_map ai ~f:(fun x ->
                List.map bk ~f:(fun y -> Term.mk_fsym_app f [ x; y ])))
    | Term.FunApp (((T_real.RMul | T_num.NMul _) as f), [ a; b ], _)
      when Option.is_some (nonneg_constant a) ->
        List.map (split_max b)
          ~f:(List.map ~f:(fun y -> Term.mk_fsym_app f [ a; y ]))
    | Term.FunApp (((T_real.RMul | T_num.NMul _) as f), [ a; b ], _)
      when Option.is_some (nonneg_constant b) ->
        List.map (split_max a)
          ~f:(List.map ~f:(fun x -> Term.mk_fsym_app f [ x; b ]))
    | Term.FunApp (T_bool.IfThenElse, [ c; a; b ], _)
      when not (mentions_minmax c) ->
        pairs a b (fun ai bk ->
            List.concat_map ai ~f:(fun x ->
                List.map bk ~f:(fun y -> T_bool.mk_if_then_else c x y)))
    | _ -> out "a min or max in a non-monotone position: %s" (Term.str_of t)

let rec mentions_fvar t =
  match t with
  | Term.Var _ -> false
  | Term.FunApp (FVar _, _, _) -> true
  | Term.FunApp (T_bool.Formula phi, [], _) ->
      Set.exists (Formula.funsyms_of phi) ~f:(function
        | FVar _ -> true
        | _ -> false)
  | Term.FunApp (_, ts, _) -> List.exists ts ~f:mentions_fvar
  | Term.LetTerm (_, _, a, b, _) -> mentions_fvar a || mentions_fvar b

let run (qfl : QFL.Problem.t) mode =
  let label =
    match mode with
    | Affine -> "affine_template"
    | Pieces -> "pieces_template"
    | Check _ -> "cert_check"
  in
  let say verdict reason =
    prerr_endline (sprintf "%s: %s (%s)" label verdict reason)
  in
  let undecided reason = say "unknown" reason in
  try
    let check =
      match qfl.query with
      | Check ({ kind = QFL.Problem.UB; _ } as c) -> c
      | Check _ -> out "a lower-bound check"
      | _ -> out "not a bound check"
    in
    List.iter qfl.preds ~f:(fun (p : QFL.Pred.t) ->
        (match p.kind with
        | Predicate.Mu -> ()
        | _ -> out "%s is not a least fixed point" (Ident.name_of_tvar p.name));
        if not (List.is_empty p.arg_constrs) then
          out "%s has a [requires] domain" (Ident.name_of_tvar p.name);
        List.iter p.args ~f:(fun (x, s) ->
            if not (Term.is_real_sort s) then
              out
                "the argument %s of %s is not real (integer universals: \
                 Farkas' lemma over the reals is a relaxation)"
                (Ident.name_of_tvar x)
                (Ident.name_of_tvar p.name)));
    (* the templates *)
    let counter = ref 0 in
    let unknowns = ref [] in
    let coeff () =
      incr counter;
      let c = Ident.Tvar (sprintf "affdiag_c%d" !counter) in
      unknowns := c :: !unknowns;
      rvar c
    in
    let affine args =
      List.fold args ~init:(coeff ()) ~f:(fun acc (x, _) ->
          T_real.mk_radd acc (T_real.mk_rmul (coeff ()) (rvar x)))
    in
    let cert =
      match mode with Check path -> read_certificate path | _ -> []
    in
    (* in [Check] mode, the coverage conditions [g_1 \/ ... \/ g_k] of each
       function's pieces, asked valid with the other obligations: the pieces
       are read as the conditional [if g_1 then v_1 else ... else v_k], which
       is the certificate's function only where some guard holds *)
    let coverage = ref [] in
    let templates =
      List.map qfl.preds ~f:(fun (p : QFL.Pred.t) ->
          let t =
            match mode with
            | Check _ -> (
                let name = Ident.name_of_tvar p.name in
                let vars =
                  List.mapi p.args ~f:(fun i (x, _) ->
                      (sprintf "x%d" i, rvar x))
                in
                let pieces =
                  List.filter_map cert ~f:(fun (n, k, g, v) ->
                      if String.equal n name then (
                        if k <> List.length p.args then
                          out "the certificate gives %s arity %d" name k;
                        Some
                          ( formula_of_sexp vars (sexp_of_string g),
                            term_of_sexp vars (sexp_of_string v) ))
                      else None)
                in
                match List.rev pieces with
                | [] -> out "the certificate has no piece for %s" name
                | (_, last) :: rest ->
                    coverage :=
                      Formula.or_of (List.map pieces ~f:fst) :: !coverage;
                    List.fold rest ~init:last ~f:(fun acc (g, v) ->
                        T_bool.mk_if_then_else (T_bool.of_formula g) v acc))
            | Affine | Pieces ->
                let guards = match mode with Pieces -> p.annots | _ -> [] in
                List.fold_right guards ~init:(affine p.args) ~f:(fun g t ->
                    T_bool.mk_if_then_else (T_bool.of_formula g) (affine p.args)
                      t)
          in
          (p.name, (p.args, t)))
    in
    let n_pieces =
      List.fold qfl.preds ~init:0 ~f:(fun acc p ->
          acc + 1
          +
          match mode with
          | Affine -> 0
          | Pieces -> List.length p.annots
          | Check _ ->
              List.count cert ~f:(fun (n, _, _, _) ->
                  String.equal n (Ident.name_of_tvar p.name))
              - 1)
    in
    let fsub = Map.Poly.of_alist_exn templates in
    let unknown_names =
      Set.Poly.of_list (List.map !unknowns ~f:Ident.name_of_tvar)
    in
    let is_unknown v = Set.mem unknown_names (Ident.name_of_tvar v) in
    let wcount = ref 0 in
    let fresh () =
      incr wcount;
      Ident.Tvar (sprintf "affdiag_w%d" !wcount)
    in
    (* [t >= 0] (or [> 0]) under [ants], for all its non-unknown variables,
       as entailments, one per case of its conditionals *)
    let ents_of ?(strict = false) ants t =
      List.map (Term.elim_ite t) ~f:(fun (cond, t) ->
          let concl =
            (if strict then Formula.gt else Formula.geq) t (T_real.rzero ())
          in
          let ants = cond :: ants in
          let vars =
            Set.filter
              (Set.Poly.union_list
                 (Term.tvs_of t :: List.map ants ~f:Formula.tvs_of))
              ~f:(Fn.non is_unknown)
          in
          (vars, ants, [ concl ]))
    in
    (* [t_1 >= 0 \/ ... \/ t_m >= 0] for all its non-unknown variables, one
       entailment per combination of the cases of the terms' conditionals *)
    let ents_of_alts ts =
      match ts with
      | [ t ] -> ents_of [] t
      | _ ->
          let rec combos = function
            | [] -> [ ([], []) ]
            | t :: rest ->
                List.concat_map (Term.elim_ite t) ~f:(fun (cond, t) ->
                    List.map (combos rest) ~f:(fun (conds, concs) ->
                        (cond :: conds, Formula.geq t (T_real.rzero ()) :: concs)))
          in
          List.map (combos ts) ~f:(fun (ants, concs) ->
              let vars =
                Set.filter
                  (Set.Poly.union_list
                     (List.map (ants @ concs) ~f:Formula.tvs_of))
                  ~f:(Fn.non is_unknown)
              in
              (vars, ants, concs))
    in
    let head (p : QFL.Pred.t) =
      snd (List.Assoc.find_exn templates ~equal:Ident.tvar_equal p.name)
    in
    let nonneg = List.concat_map qfl.preds ~f:(fun p -> ents_of [] (head p)) in
    let inductive =
      List.concat_map qfl.preds ~f:(fun p ->
          let body = Term.subst_funcs fsub p.body in
          let _ws, body = lift ~fresh ~draws:Set.Poly.empty body in
          let body = rnd_to_unif body in
          let body =
            try QFL.Unif.integrate body
            with Refusal.Refused msg -> out "integration refused: %s" msg
          in
          List.concat_map (split_max body) ~f:(fun alts ->
              List.iter alts ~f:(fun body ->
                  if
                    QFL.StochBinders.term_mentions body
                    || QFL.Unif.term_mentions body
                    || mentions_fvar body
                  then
                    out
                      "a term left after the translation (an application or a \
                       binder): %s"
                      (Term.str_of body));
              ents_of_alts
                (List.map alts ~f:(fun body -> T_real.mk_rsub (head p) body))))
    in
    let query =
      let p =
        List.find_exn qfl.preds ~f:(fun (p : QFL.Pred.t) ->
            Ident.tvar_equal p.name check.name)
      in
      let at =
        Map.Poly.of_alist_exn
          (List.map2_exn p.args check.args ~f:(fun (x, _) a -> (x, a)))
      in
      ents_of ~strict:check.strict
        (Option.to_list check.left)
        (T_real.mk_rsub check.bound (Term.subst at (head p)))
    in
    let all = nonneg @ inductive @ query in
    match mode with
    | Check _ ->
        let cover =
          List.map !coverage ~f:(fun phi -> (Formula.tvs_of phi, [], [ phi ]))
        in
        let invalid = ref 0 and undecided_n = ref 0 in
        List.iter (cover @ all) ~f:(fun (_, ants, concs) ->
            let phi =
              Formula.mk_imply (Formula.and_of ants) (Formula.or_of concs)
            in
            match
              Z3Smt.Z3interface.is_valid_exn
                ~timeout:(Some (timeout_ms ()))
                ~id:None (get_fenv ()) phi
            with
            | true -> ()
            | false -> incr invalid
            | exception exn_ when not (Timer.is_async exn_) -> incr undecided_n);
        let detail =
          sprintf
            "%d coverage + %d nonnegativity + %d inductiveness + %d threshold \
             obligations; %d invalid, %d undecided; %d pieces"
            (List.length cover) (List.length nonneg) (List.length inductive)
            (List.length query) !invalid !undecided_n n_pieces
        in
        if !invalid > 0 then say "invalid" detail
        else if !undecided_n > 0 then say "unknown" detail
        else say "valid" detail
    | Affine | Pieces -> (
        let plain, ents =
          List.partition_map all ~f:(fun (vars, ants, concs) ->
              if Set.is_empty vars then
                First
                  (Formula.mk_imply (Formula.and_of ants) (Formula.or_of concs))
              (* the encoder's second component lists the Int-sorted universals, read only by its
                 [int_tighten] option, which this diagnostic leaves off: empty is exact here *)
              else Second (vars, Set.Poly.empty, ants, concs))
        in
        let system, st =
          try
            (* with a disjunctive conclusion (a [min]) the other disjuncts move
           onto the premise with the unknowns in them, and an emptiness
           certificate is then needed for completeness *)
            PolyQEnt.Native.encode ~degree:1
              ~infeasibility:
                (List.exists ents ~f:(fun (_, _, _, concs) ->
                     List.length concs > 1))
              ~unknowns:unknown_names ents
          with PolyQEnt.Native.Unreadable msg -> out "not polynomial: %s" msg
        in
        let goal = Formula.and_of (plain @ [ system ]) in
        let stats =
          sprintf
            "%d functions, %d affine pieces, %d universals lifted from \
             suprema; %s"
            (List.length qfl.preds) n_pieces !wcount
            (PolyQEnt.Native.str_of_stats st)
        in
        let exact =
          st.PolyQEnt.Native.affine + st.PolyQEnt.Native.dropped
          = st.PolyQEnt.Native.cases
          && st.PolyQEnt.Native.undecided = 0
        in
        match
          PolyQEnt.Native.solve
            ~timeout:(Some (timeout_ms ()))
            ~unknowns:unknown_names
            (PolyQEnt.Native.smtlib_of goal)
        with
        | `Unsat when exact ->
            say "infeasible" ("exact: every case affine; " ^ stats)
        | `Unsat ->
            undecided
              ("unsat, but not every case is affine or a premise was \
                undecided, so the relaxation may lose solutions; " ^ stats)
        | `Unknown reason -> undecided ("Z3: " ^ reason ^ "; " ^ stats)
        | `Sat values ->
            let sub =
              Map.Poly.of_alist_exn
                (List.map !unknowns ~f:(fun c ->
                     ( c,
                       T_real.mk_real
                         (Option.value_map ~default:Q.zero
                            ~f:PolyQEnt.Native.approx
                            (List.Assoc.find values ~equal:String.equal
                               (Ident.name_of_tvar c))) )))
            in
            let failed =
              List.count all ~f:(fun (_, ants, concs) ->
                  let phi =
                    Formula.subst sub
                      (Formula.mk_imply (Formula.and_of ants)
                         (Formula.or_of concs))
                  in
                  not
                    (try
                       Z3Smt.Z3interface.is_valid_exn ~timeout:(Some 5000)
                         ~id:None (get_fenv ()) phi
                     with exn_ when not (Timer.is_async exn_) -> false))
            in
            let values =
              String.concat ~sep:", "
                (List.rev_map !unknowns ~f:(fun c ->
                     sprintf "%s=%s" (Ident.name_of_tvar c)
                       (Term.str_of (Map.Poly.find_exn sub c))))
            in
            say "feasible"
              (sprintf "model %s against the %d entailments (%s); %s"
                 (if failed = 0 then "checked valid"
                  else sprintf "NOT checked: %d undecided or failing" failed)
                 (List.length all) values stats))
  with
  | Out_of_fragment msg -> undecided ("outside the fragment: " ^ msg)
  | Refusal.Refused msg -> undecided ("refused: " ^ msg)
  | exn_ when not (Timer.is_async exn_) ->
      undecided ("crash: " ^ Exn.to_string exn_)

(* [run_if_enabled qfl]: [run] under the mode the environment names; with
   [QFL_AFFINE_TEMPLATE_DIAG_ONLY] also set, the problem is then refused, so
   that a diagnostic batch does not spend its budget on the solver (the
   answer of such a run is a refusal, by request; unset, the solver proceeds
   as without the diagnostic) *)
let run_if_enabled qfl =
  Option.iter (mode ()) ~f:(fun m ->
      run qfl m;
      if Option.is_some (Sys.getenv "QFL_AFFINE_TEMPLATE_DIAG_ONLY") then
        Refusal.refuse
          "stopped after the template diagnostic \
           (QFL_AFFINE_TEMPLATE_DIAG_ONLY)")
