(* Probabilistic QFL problems from a transition system with a Buechi
   acceptance condition (the T2 dialect with [BUCHI] and [PRE] lines of
   LTL-VerP, Chatterjee, Goharshady, Goharshady, Karrabi and Zikelic, "Sound
   and Complete Witnesses for Template-Based Verification of LTL Properties on
   Polynomial Programs", FM 2024), made probabilistic by a choice of noise.

   Definition.  Let the system have locations L, start location l0, initial
   condition PRE (true without a [PRE] line), Buechi locations B, and variables
   x1 ... xn, every one of them read as a real (the reader types them as
   integers; the integers are relaxed to the reals, so a state with a
   non-integer value is a state of the problem, and from such a state no
   integer transition need be enabled).  Each location l gets one equation

     X_l (x1 : real) ... (xn : real) : real =fix
       if g1 then T1 else if g2 then T2 ... else 0.0

   whose branches are l's outgoing transitions in file order.  A transition's
   commands run in sequence, as the T2 reader reads them: an [assume(c)] is a
   conjunct of the guard [g], evaluated on the variables as updated by the
   assignments before it, and [x := e] updates [x] at once, so a later command
   of the same transition reads the new value.  [T] is the target location's
   equation applied to the updated variables.  So:
   - when the guards of several transitions hold, the first in file order is
     taken (a deterministic scheduler, where the source system is
     nondeterministic and its universal question asks about every scheduler);
   - a state at which no transition is enabled is worth 0: a stuck run is
     rejected (the source's reading is the opposite, a state without successor
     ends no run, so the two readings differ exactly on the states that can
     get stuck);
   - [=fix] is [=nu] for a location of B and [=mu] for every other, and the
     equations of B come first, then the others (in the order the locations
     first appear in the file within each group).  An earlier equation has the
     higher priority, so a run's value is decided by the earliest equation it
     unfolds infinitely often: X_l0 is the probability that a run from the
     state visits B infinitely often (the vector form of nu X. mu Y.
     (B /\ next X) \/ (not B /\ next Y)).
   The query is [forall x1 ... xn. PRE => X_l0 x1 ... xn >= 1.0]: from every
   initial state the Buechi condition holds with probability 1.

   Noise.  [Plain] adds none (every value is 0 or 1).
   - [Loop]: at every location (p, q) of the product whose program location p
     is not the terminal one, the body B becomes [0.5 * B + 0.5 * X_l xs]:
     the step is skipped with probability 1/2 and the state kept.  Locations
     are named [1000 * p + q], q the automaton state; the terminal program
     location is the one introduced so that every run is infinite, recognised
     by its shape: the unique p all of whose transitions stay at p and assign
     nothing.  (The [CUTPOINT] line cannot tell the two kinds apart: it lists
     every location.)  Skipping with probability 1/2 at a location repeats
     only finitely often with probability 1, so this variant has the same
     value as [Plain]; it differs in the certificate a solver has to find.
   - [Assign]: every assignment [x := e] whose right side is not [x] becomes
     [x := e + (2 r - 1)], r drawn uniformly from [0, 1] by QFL's integral
     binder [unif r. F], one fresh r per assignment, the integrals taken
     around the successor term.  A transition with an [assume] after a noisy
     assignment is refused: its guard would depend on the sample.
   - [Normal]: Gaussian noise; refused, QFL has no binder for it.

   Refused, each by name ([Common.Refusal]): a nondeterministic value or a
   nondeterministic choice in a command, a division by anything but a nonzero
   constant (a division by a constant is exact, as in LTL-VerP's reading of
   [/], since the variables are reals), a remainder or any other operator
   without a real reading, a variable of a sort other than int or real, and,
   for [Loop], location names outside the product numbering. *)
open Core
open Common.Ext
open Ast
open Ast.LogicOld

type noise = Plain | Loop | Assign | Normal [@@deriving yojson]

let refuse = Common.Refusal.refuse

let str_of_noise = function
  | Plain -> "plain"
  | Loop -> "loop"
  | Assign -> "assign"
  | Normal -> "normal"

(** {2 The real reading of terms and formulas} *)

let real_of_q q = T_real.mk_real q

(* the value of a closed term built from numerals by -, +, * (after
   [real_term]), if it is one *)
let rec const_q = function
  | Term.FunApp (T_real.Real q, [], _) -> Some q
  | Term.FunApp (T_real.RNeg, [ a ], _) -> Option.map (const_q a) ~f:Q.neg
  | Term.FunApp (T_real.RAdd, [ a; b ], _) ->
      Option.map2 (const_q a) (const_q b) ~f:Q.add
  | Term.FunApp (T_real.RSub, [ a; b ], _) ->
      Option.map2 (const_q a) (const_q b) ~f:Q.sub
  | Term.FunApp (T_real.RMul, [ a; b ], _) ->
      Option.map2 (const_q a) (const_q b) ~f:Q.mul
  | _ -> None

(* [real_term t]: [t] with every variable and numeral read as a real.
   Preserves the value of [t] at every integer valuation, a division read as
   exact (it divides by a nonzero constant, so it is multiplication by the
   reciprocal); refuses every other operator. *)
let rec real_term t =
  match t with
  | Term.Var (x, s, _) ->
      (match s with
      | T_int.SInt | T_real.SReal | Sort.SVar _ -> ()
      | _ ->
          refuse "the variable %s has sort %s, which has no real reading"
            (Ident.name_of_tvar x) (Term.str_of_sort s));
      if String.is_prefix (Ident.name_of_tvar x) ~prefix:"#nondet" then
        refuse
          "a nondeterministic value has no reading in a probabilistic QFL \
           problem";
      Term.mk_var x T_real.SReal
  | FunApp (T_int.Int n, [], _) -> real_of_q (Q.of_bigint n)
  | FunApp (T_real.Real _, [], _) -> t
  | FunApp (T_num.Value (n, _), [], _) -> real_of_q (Q.of_string n)
  | FunApp ((T_int.Add | T_real.RAdd | T_num.NAdd _), [ a; b ], _) ->
      T_real.mk_radd (real_term a) (real_term b)
  | FunApp ((T_int.Sub | T_real.RSub | T_num.NSub _), [ a; b ], _) ->
      T_real.mk_rsub (real_term a) (real_term b)
  | FunApp ((T_int.Mul | T_real.RMul | T_num.NMul _), [ a; b ], _) ->
      T_real.mk_rmul (real_term a) (real_term b)
  | FunApp ((T_int.Neg | T_real.RNeg | T_num.NNeg _), [ a ], _) ->
      T_real.mk_rneg (real_term a)
  | FunApp ((T_int.Div _ | T_real.RDiv | T_num.NDiv _), [ a; c ], _) -> (
      match const_q (real_term c) with
      | Some q when not (Q.equal q Q.zero) ->
          T_real.mk_rmul (real_of_q (Q.inv q)) (real_term a)
      | _ ->
          refuse "the division %s is not by a nonzero constant" (Term.str_of t))
  | FunApp (T_irb.IntToReal, [ a ], _) -> real_term a
  | _ -> refuse "the term %s has no real reading here" (Term.str_of t)

let real_atom atom =
  match atom with
  | Atom.True _ | Atom.False _ -> Formula.mk_atom atom
  | Atom.App (Predicate.Psym sym, [ a; b ], _) -> (
      let a = real_term a and b = real_term b in
      match sym with
      | T_int.Leq | T_real.RLeq | T_num.NLeq _ ->
          Formula.mk_atom (T_real.mk_rleq a b)
      | T_int.Geq | T_real.RGeq | T_num.NGeq _ ->
          Formula.mk_atom (T_real.mk_rgeq a b)
      | T_int.Lt | T_real.RLt | T_num.NLt _ ->
          Formula.mk_atom (T_real.mk_rlt a b)
      | T_int.Gt | T_real.RGt | T_num.NGt _ ->
          Formula.mk_atom (T_real.mk_rgt a b)
      | T_bool.Eq -> Formula.eq a b
      | T_bool.Neq -> Formula.neq a b
      | _ ->
          refuse "the atom %s has no real reading here"
            (Formula.str_of (Formula.mk_atom atom)))
  | _ ->
      refuse "the atom %s has no real reading here"
        (Formula.str_of (Formula.mk_atom atom))

let rec real_formula phi =
  match phi with
  | Formula.Atom (atom, _) -> real_atom atom
  | UnaryOp (Not, a, _) -> Formula.mk_neg (real_formula a)
  | BinaryOp (And, a, b, _) -> Formula.mk_and (real_formula a) (real_formula b)
  | BinaryOp (Or, a, b, _) -> Formula.mk_or (real_formula a) (real_formula b)
  | BinaryOp (Imply, a, b, _) ->
      Formula.mk_imply (real_formula a) (real_formula b)
  | BinaryOp (Iff, a, b, _) -> Formula.mk_iff (real_formula a) (real_formula b)
  | _ -> refuse "the formula %s has no real reading here" (Formula.str_of phi)

(** {2 Transitions} *)

(* The effect of one transition's command on the state, read in sequence.
   [sigma] maps each variable to its value after the commands so far, as a
   real term over the values before the transition (identity on a variable
   not yet assigned); [guards] are the assumptions so far, each over those
   same values; [noise] the sample variables introduced so far, newest
   first. *)
type step = {
  sigma : (Ident.tvar, Term.t) Map.Poly.t;
  guards : Formula.t list;
  noise : Ident.tvar list;
}

let value sigma x =
  match Map.Poly.find sigma x with
  | Some t -> t
  | None -> Term.mk_var x T_real.SReal

let noise_name k = Ident.Tvar (sprintf "#noise%d" k)

(* [run ~noise eff c]: [eff] followed by [c].  Under [Assign], an assignment
   [x := e] with [e] not the variable [x] adds [2 r - 1] for a fresh sample
   variable [r]. *)
let rec run ~noise eff = function
  | LTS.Problem.Skip -> eff
  | Assume phi ->
      (match noise with
      | Assign when not (List.is_empty eff.noise) ->
          refuse
            "an assumption after a noisy assignment in one transition would \
             make the guard depend on the sample"
      | _ -> ());
      {
        eff with
        guards = eff.guards @ [ Formula.subst eff.sigma (real_formula phi) ];
      }
  | Subst ((x, _), t) ->
      let e = Term.subst eff.sigma (real_term t) in
      let is_self =
        match t with Term.Var (y, _, _) -> Ident.tvar_equal x y | _ -> false
      in
      if Stdlib.(noise = Assign) && not is_self then
        let r = noise_name (List.length eff.noise) in
        let u =
          T_real.mk_rsub
            (T_real.mk_rmul
               (real_of_q (Q.of_int 2))
               (Term.mk_var r T_real.SReal))
            (real_of_q Q.one)
        in
        {
          eff with
          sigma = Map.Poly.set eff.sigma ~key:x ~data:(T_real.mk_radd e u);
          noise = r :: eff.noise;
        }
      else { eff with sigma = Map.Poly.set eff.sigma ~key:x ~data:e }
  | Seq (c1, c2) -> run ~noise (run ~noise eff c1) c2
  | Choice _ ->
      refuse
        "a nondeterministic choice in a command has no reading in a \
         probabilistic QFL problem"

let fun_name loc = Ident.Tvar ("X_" ^ loc)

let app_of vars loc args =
  Term.mk_fvar_app (fun_name loc)
    (List.map vars ~f:(fun _ -> T_real.SReal))
    T_real.SReal args

(* the branch of one transition: its guard and its successor term, the
   samples integrated around the successor *)
let branch ~noise vars (_, c, target) =
  let eff = run ~noise { sigma = Map.Poly.empty; guards = []; noise = [] } c in
  let succ = app_of vars target (List.map vars ~f:(value eff.sigma)) in
  (* [eff.noise] is newest first, so the oldest sample is bound outermost *)
  let succ = List.fold eff.noise ~init:succ ~f:(fun t r -> Unif.mk r t) in
  (Formula.and_of eff.guards, succ)

(* [if g1 then T1 else if g2 then T2 ... else 0.0]; a branch whose guard is
   [true] ends the chain, since no later branch can be taken *)
let chain branches =
  List.fold_right branches ~init:(T_real.rzero ()) ~f:(fun (g, t) rest ->
      if Formula.is_true g then t
      else T_bool.mk_if_then_else (T_bool.of_formula g) t rest)

(** {2 The product numbering} *)

(* [program_part loc] is [Some p] for a location named [1000 * p + q] with
   p >= 1 *)
let program_part loc =
  match Int.of_string_opt loc with
  | Some n when n >= 1000 -> Some (n / 1000)
  | _ -> None

(* The program locations whose product locations get the [Loop] noise: all
   but the terminal one, the unique p every transition of which stays at p
   and assigns nothing. *)
let looping_program_parts locs trans =
  let part loc =
    match program_part loc with
    | Some p -> p
    | None ->
        refuse
          "the location %s is not named 1000 * p + q, the product numbering \
           the loop noise reads"
          loc
  in
  let parts =
    List.dedup_and_sort ~compare:Int.compare (List.map locs ~f:part)
  in
  let rec assigns = function
    | LTS.Problem.Subst _ -> true
    | Seq (c1, c2) | Choice (c1, c2) -> assigns c1 || assigns c2
    | Skip | Assume _ -> false
  in
  let terminal =
    List.filter parts ~f:(fun p ->
        List.for_all trans ~f:(fun (src, c, dst) ->
            part src <> p || (part dst = p && not (assigns c))))
  in
  match terminal with
  | [ t ] -> List.filter parts ~f:(( <> ) t)
  | ts ->
      refuse
        "the loop noise needs exactly one terminal program location, and %d \
         have its shape"
        (List.length ts)

(** {2 The problem} *)

(* [of_lts ~noise lts] is the QFL problem of the header.  Assumes [lts] is as
   the T2 reader returns it: a [PRE] line is a fresh start location whose
   name begins with [__pre], with one transition [assume(PRE)] into the
   stated start and no transition into it. *)
let of_lts ~noise ((start, _, _, _, trans, buchi) : LTS.Problem.lts) =
  (match noise with
  | Normal ->
      refuse
        "the normal-noise variant is not implemented: QFL has no binder for a \
         normal distribution"
  | Plain | Loop | Assign -> ());
  let buchi =
    match buchi with
    | Some b -> b
    | None -> refuse "the transition system has no BUCHI line"
  in
  let start =
    match start with
    | Some s -> s
    | None -> refuse "the transition system has no START line"
  in
  let pre, main, trans =
    match List.filter trans ~f:(fun (src, _, _) -> String.equal src start) with
    | [ (_, LTS.Problem.Assume phi, s1) ]
      when String.is_prefix start ~prefix:"__pre"
           && not
                (List.exists trans ~f:(fun (_, _, dst) ->
                     String.equal dst start)) ->
        ( Some phi,
          s1,
          List.filter trans ~f:(fun (src, _, _) -> not (String.equal src start))
        )
    | _ -> (None, start, trans)
  in
  let locs =
    List.stable_dedup ~compare:String.compare
      (main :: List.concat_map trans ~f:(fun (src, _, dst) -> [ src; dst ]))
  in
  let vars =
    Set.to_list
      (Set.Poly.union_list
         (Option.value_map pre ~default:Set.Poly.empty ~f:Formula.tvs_of
         :: List.map trans ~f:LTS.Problem.tvs_of_transition))
    |> List.sort ~compare:(fun a b ->
        String.compare (Ident.name_of_tvar a) (Ident.name_of_tvar b))
  in
  let senv = List.map vars ~f:(fun x -> (x, T_real.SReal)) in
  let xs = List.map vars ~f:(fun x -> Term.mk_var x T_real.SReal) in
  let looping =
    match noise with Loop -> looping_program_parts locs trans | _ -> []
  in
  let half = real_of_q (Q.of_ints 1 2) in
  let equation loc =
    let body =
      chain
        (List.filter_map trans ~f:(fun ((src, _, _) as tr) ->
             if String.equal src loc then Some (branch ~noise vars tr) else None))
    in
    let body =
      match program_part loc with
      | Some p when List.mem looping p ~equal:Int.equal ->
          T_real.mk_radd (T_real.mk_rmul half body)
            (T_real.mk_rmul half (app_of vars loc xs))
      | _ -> body
    in
    let fix =
      if List.mem buchi loc ~equal:String.equal then Predicate.Nu
      else Predicate.Mu
    in
    Pred.make fix (fun_name loc) senv body
  in
  let accepting, rest =
    List.partition_tf locs ~f:(List.mem buchi ~equal:String.equal)
  in
  let preds = List.map (accepting @ rest) ~f:equation in
  let query =
    Problem.Check
      {
        eparams = [];
        econstr = Formula.mk_true ();
        params = senv;
        left = Option.map pre ~f:real_formula;
        kind = LB;
        name = fun_name main;
        args = xs;
        bound = T_real.rone ();
        strict = false;
      }
  in
  Problem.make preds query
