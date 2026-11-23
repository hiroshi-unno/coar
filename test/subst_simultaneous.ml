(* Substitution is simultaneous: evaluate each replacement in the ORIGINAL
   valuation, then evaluate the input in the extended valuation. In particular
   a Boolean replacement must not be substituted into for a second time.
   This oracle interprets the Boolean fragment directly, without a solver or
   either production substitution implementation. *)
open Core
open Ast
open Ast.LogicOld

let tv s = Ident.Tvar s
let bv s = Formula.of_bool_var (tv s)
let p s = Formula.mk_atom (Atom.mk_pvar_app (Ident.Pvar s) [] [])
let term = T_bool.of_formula

let rec eval env = function
  | Formula.Atom (Atom.True _, _) -> true
  | Formula.Atom (Atom.False _, _) -> false
  | Formula.Atom (Atom.App (Predicate.Var (pv, []), [], _), _) ->
      Map.Poly.find_exn env (Ident.pvar_to_tvar pv)
  | Formula.Atom (Atom.App (Predicate.Psym T_bool.Eq, [ a; b ], _), _) ->
      Bool.equal (eval_term env a) (eval_term env b)
  | Formula.Atom (Atom.App (Predicate.Psym T_bool.Neq, [ a; b ], _), _) ->
      not (Bool.equal (eval_term env a) (eval_term env b))
  | Formula.UnaryOp (Not, phi, _) -> not (eval env phi)
  | Formula.BinaryOp (op, a, b, _) -> (
      let a = eval env a and b = eval env b in
      match op with
      | And -> a && b
      | Or -> a || b
      | Imply -> (not a) || b
      | Iff -> Bool.equal a b
      | Xor -> not (Bool.equal a b))
  | Formula.Bind (((Forall | Exists) as binder), bounds, body, _) ->
      let rec loop env = function
        | [] -> eval env body
        | (x, T_bool.SBool) :: xs ->
            let a = loop (Map.Poly.set env ~key:x ~data:false) xs
            and b = loop (Map.Poly.set env ~key:x ~data:true) xs in
            if Stdlib.(binder = Forall) then a && b else a || b
        | _ -> failwith "non-Boolean bound in test oracle"
      in
      loop env bounds
  | Formula.LetFormula (x, T_bool.SBool, def, body, _) ->
      eval (Map.Poly.set env ~key:x ~data:(eval_term env def)) body
  | _ -> failwith "unsupported formula in test oracle"

and eval_term env = function
  | Term.Var (x, T_bool.SBool, _) -> Map.Poly.find_exn env x
  | Term.FunApp (T_bool.Formula phi, [], _) -> eval env phi
  | Term.LetTerm (x, T_bool.SBool, def, body, _) ->
      eval_term (Map.Poly.set env ~key:x ~data:(eval_term env def)) body
  | _ -> failwith "unsupported term in test oracle"

let ok = ref 0
let bad = ref 0

let check name sub phi =
  let holds =
    try
      let got =
        Common.Timer.enable_timeout 2 Fn.id ignore
          (fun () -> Formula.subst sub phi)
          (fun _ got -> got)
          (fun _ exn_ -> raise exn_)
      in
      List.for_all (List.range 0 8) ~f:(fun bits ->
          let env =
            Map.Poly.of_alist_exn
              (List.mapi [ "x"; "y"; "z" ] ~f:(fun i x ->
                   (tv x, bits land (1 lsl i) <> 0)))
          in
          let expected_env =
            Map.Poly.fold sub ~init:env ~f:(fun ~key ~data acc ->
                Map.Poly.set acc ~key ~data:(eval_term env data))
          in
          Bool.equal (eval env got) (eval expected_env phi))
    with Common.Timer.Timeout | Stack_overflow -> false
  in
  if holds then incr ok
  else (
    incr bad;
    printf "FAIL %s\n%!" name)

let sub xs =
  Map.Poly.of_alist_exn (List.map xs ~f:(fun (x, phi) -> (tv x, term phi)))

(* Force the alpha-renamer's next draw to equal an unrelated free input.
   The expected result uses the finite Boolean interpreter above, never a
   second production substitution or an assumption about fresh spellings. *)
let capture_refresh_checks () =
  let report label holds =
    if holds then incr ok
    else (
      incr bad;
      printf "FAIL %s\n%!" label)
  in
  let x = tv "refresh_x" and y = tv "refresh_y" in
  let value name = Term.mk_var name T_bool.SBool in
  let replacement = Map.Poly.singleton x (value y) in
  let next_name () =
    tv (Ident.default_tvar_prefix ^ string_of_int (Atomic.get Ident.tvar_count))
  in
  let body b =
    Formula.mk_and
      (Formula.neq (value y) (value b))
      (Formula.eq (value x) (value x))
  in
  let valuations b f =
    List.for_all (List.range 0 8) ~f:(fun bits ->
        let env =
          Map.Poly.of_alist_exn
            (List.mapi [ x; y; b ] ~f:(fun i name ->
                 (name, bits land (1 lsl i) <> 0)))
        in
        f env)
  in
  List.iter [ Formula.Exists; Formula.Forall ] ~f:(fun binder ->
      let b = next_name () in
      let quant_body =
        if Stdlib.(binder = Formula.Exists) then body b
        else
          Formula.mk_or
            (Formula.eq (value y) (value b))
            (Formula.neq (value x) (value x))
      in
      let phi = Formula.mk_bind binder [ (y, T_bool.SBool) ] quant_body in
      let got = Formula.subst replacement phi in
      report
        (if Stdlib.(binder = Formula.Exists) then
           "exists alpha-refresh avoids an unrelated free name"
         else "forall alpha-refresh avoids an unrelated free name")
        (valuations b (fun env ->
             let expected =
               eval
                 (Map.Poly.set env ~key:x ~data:(Map.Poly.find_exn env y))
                 phi
             in
             Bool.equal expected (eval env got))));
  let b = next_name () in
  let phi =
    Formula.mk_let_formula y T_bool.SBool
      (T_bool.of_formula (Formula.mk_false ()))
      (body b)
  in
  let got = Formula.subst replacement phi in
  report "formula-let alpha-refresh avoids an unrelated free name"
    (valuations b (fun env ->
         Bool.equal (eval env got)
           (eval (Map.Poly.set env ~key:x ~data:(Map.Poly.find_exn env y)) phi)));
  let b = next_name () in
  let definition : Formula.t Formula.def =
    {
      kind = Predicate.Mu;
      name = Ident.Pvar "refresh_local";
      args = [ (y, T_bool.SBool) ];
      body = body b;
    }
  in
  let got =
    Formula.subst replacement
      (Formula.mk_letrec [ definition ] (Formula.mk_true ()))
  in
  report "letrec formal alpha-refresh avoids an unrelated free name"
    (match got with
    | Formula.LetRec ([ def ], _, _) ->
        valuations b (fun env -> eval env (Formula.mk_exists def.args def.body))
    | _ -> false);
  (* Exercise the separate Term and Atom allocators directly. Their bodies
     contain no inner binders, so Formula's allocator cannot hide a collision. *)
  let expected_at_false b env =
    eval
      (Map.Poly.set
         (Map.Poly.set env ~key:x ~data:(Map.Poly.find_exn env y))
         ~key:y ~data:false)
      (body b)
  in
  let b = next_name () in
  let original =
    Term.mk_let_term y T_bool.SBool (T_bool.mk_false ())
      (T_bool.of_formula (body b))
  in
  let got = Term.subst replacement original in
  report "term-let alpha-refresh avoids an unrelated free name"
    (valuations b (fun env ->
         Bool.equal (expected_at_false b env) (eval_term env got)));
  let b = next_name () in
  let original =
    Term.mk_fsym_app
      (T_array.ALambda ((y, T_bool.SBool), T_bool.SBool))
      [ T_bool.of_formula (body b) ]
  in
  let got = Term.subst replacement original in
  report "array-lambda alpha-refresh avoids an unrelated free name"
    (match got with
    | Term.FunApp (T_array.ALambda ((formal, _), _), [ result ], _) ->
        valuations b (fun env ->
            Bool.equal (expected_at_false b env)
              (eval_term (Map.Poly.set env ~key:formal ~data:false) result))
    | _ -> false);
  let b = next_name () in
  let definition : Formula.t Formula.def =
    {
      kind = Predicate.Mu;
      name = Ident.Pvar "refresh_inline";
      args = [ (y, T_bool.SBool) ];
      body = body b;
    }
  in
  let original =
    Atom.mk_app (Predicate.Fixpoint definition) [ T_bool.mk_false () ]
  in
  let got = Atom.subst replacement original in
  report "fixpoint formal alpha-refresh avoids an unrelated free name"
    (match got with
    | Atom.App (Predicate.Fixpoint def, [ actual ], _) -> (
        match def.args with
        | [ (formal, _) ] ->
            valuations b (fun env ->
                Bool.equal (expected_at_false b env)
                  (eval
                     (Map.Poly.set env ~key:formal ~data:(eval_term env actual))
                     def.body))
        | _ -> false)
    | _ -> false);
  let expected_name = next_name () in
  let ordinary =
    Formula.mk_exists [ (y, T_bool.SBool) ] (Formula.eq (value y) (value x))
  in
  report "noncolliding alpha-refresh preserves the first fresh draw"
    (match Formula.subst replacement ordinary with
    | Formula.Bind (_, [ (actual, _) ], _, _) ->
        Ident.tvar_equal actual expected_name
    | _ -> false)

(* A replay draws names independently of the process-wide counter. A free
   source name can therefore equal its first draw. Check meanings at every
   Boolean valuation, rather than requiring any particular renamed binder. *)
let logic_replay_capture_checks () =
  let scope = "#unsplitpin0r" in
  let q = tv (scope ^ "0") in
  let x = tv "replay_x" and y = tv "replay_y" in
  let value name = Term.mk_var name T_bool.SBool in
  let collision_body =
    Formula.mk_and
      (Formula.eq (value x) (value y))
      (Formula.neq (value q) (value y))
  in
  let forall_body =
    Formula.mk_or
      (Formula.neq (value x) (value y))
      (Formula.eq (value q) (value y))
  in
  let cases =
    [
      ("exists", Formula.mk_exists [ (y, T_bool.SBool) ] collision_body);
      ("forall", Formula.mk_forall [ (y, T_bool.SBool) ] forall_body);
      ( "let",
        Formula.mk_let_formula y T_bool.SBool (T_bool.mk_false ())
          collision_body );
      ( "noncolliding exists",
        Formula.mk_exists [ (y, T_bool.SBool) ] (Formula.eq (value x) (value y))
      );
    ]
  in
  let replacement =
    Map.Poly.singleton x (Logic.ExtTerm.of_old_term (value y))
  in
  let variables =
    Map.Poly.of_alist_exn
      (List.map [ x; y; q ] ~f:(fun name ->
           (name, Logic.ExtTerm.of_old_sort T_bool.SBool)))
  in
  List.iter [ true; false ] ~f:(fun replay ->
      List.iter cases ~f:(fun (label, original) ->
          List.iter
            [
              ("subst", fun input -> Logic.Term.subst replacement input);
              ( "subst_rename_on_capture",
                Logic.Term.subst_rename_on_capture replacement );
              ( "subst_sharing_linear",
                Logic.Term.subst_sharing_linear replacement );
            ]
            ~f:(fun (api, substitute) ->
              let actual_q =
                if replay then q
                else
                  tv
                    (Ident.default_tvar_prefix
                    ^ Int.to_string (Atomic.get Ident.tvar_count))
              in
              let original =
                Formula.subst (Map.Poly.singleton q (value actual_q)) original
              in
              let input = Logic.ExtTerm.of_old_formula original in
              if
                (not replay)
                && not
                     (Ident.tvar_equal actual_q
                        (tv
                           (Ident.default_tvar_prefix
                           ^ Int.to_string (Atomic.get Ident.tvar_count))))
              then failwith "raw-counter fixture construction drew a fresh name";
              let output =
                if replay then
                  Ident.with_replayed_fresh_names ~scope (fun () ->
                      substitute input)
                else substitute input
              in
              let variables =
                Map.Poly.set
                  (Map.Poly.remove variables q)
                  ~key:actual_q
                  ~data:(Logic.ExtTerm.of_old_sort T_bool.SBool)
              in
              let got =
                Logic.ExtTerm.to_old_fml Map.Poly.empty variables output
              in
              let holds =
                List.for_all (List.range 0 8) ~f:(fun bits ->
                    let env =
                      Map.Poly.of_alist_exn
                        (List.mapi [ x; y; actual_q ] ~f:(fun i name ->
                             (name, bits land (1 lsl i) <> 0)))
                    in
                    let expected_env =
                      Map.Poly.set env ~key:x ~data:(Map.Poly.find_exn env y)
                    in
                    Bool.equal (eval expected_env original) (eval env got))
              in
              if holds then incr ok
              else (
                incr bad;
                printf "FAIL Logic.%s %s %s preserves valuations\n%!" api
                  (if replay then "replay" else "raw counter")
                  label))))

(* Refresh changes a free environment's names without changing the formula's
   Boolean meaning. Raw binder names may already spell the next generator draw. *)
let logic_environment_refresh_checks () =
  let report label holds =
    if holds then incr ok
    else (
      incr bad;
      printf "FAIL %s\n%!" label)
  in
  let x = tv "environment_refresh_x" in
  let bool_sort = Logic.ExtTerm.of_old_sort T_bool.SBool in
  let value name = Term.mk_var name T_bool.SBool in
  List.iter [ true; false ] ~f:(fun existential ->
      let start = Atomic.get Ident.tvar_count in
      let q = tv (Ident.default_tvar_prefix ^ Int.to_string start) in
      let original =
        if existential then
          Formula.mk_exists
            [ (q, T_bool.SBool) ]
            (Formula.neq (value x) (value q))
        else
          Formula.mk_forall
            [ (q, T_bool.SBool) ]
            (Formula.eq (value x) (value q))
      in
      let input = Logic.ExtTerm.of_old_formula original in
      if Atomic.get Ident.tvar_count <> start then
        failwith "refresh fixture construction drew a fresh name";
      let refreshed_env, output =
        Logic.Term.refresh (Map.Poly.singleton x bool_sort, input)
      in
      let renamed_x =
        match Map.Poly.keys refreshed_env with
        | [ name ] -> name
        | _ -> failwith "refresh changed environment cardinality"
      in
      let got = Logic.ExtTerm.to_old_fml Map.Poly.empty refreshed_env output in
      let holds =
        List.for_all [ false; true ] ~f:(fun x_value ->
            Bool.equal
              (eval (Map.Poly.singleton x x_value) original)
              (eval (Map.Poly.singleton renamed_x x_value) got))
      in
      report
        (if existential then "Logic.refresh preserves existential meaning"
         else "Logic.refresh preserves universal meaning")
        holds);
  let original = Formula.eq (value x) (T_bool.mk_true ()) in
  let input = Logic.ExtTerm.of_old_formula original in
  let expected =
    tv (Ident.default_tvar_prefix ^ Int.to_string (Atomic.get Ident.tvar_count))
  in
  let refreshed_env, output =
    Logic.Term.refresh (Map.Poly.singleton x bool_sort, input)
  in
  let got = Logic.ExtTerm.to_old_fml Map.Poly.empty refreshed_env output in
  report "Logic.refresh noncolliding first draw preserves valuations"
    (Map.Poly.mem refreshed_env expected
    && List.for_all [ false; true ] ~f:(fun x_value ->
        Bool.equal
          (eval (Map.Poly.singleton x x_value) original)
          (eval (Map.Poly.singleton expected x_value) got)))

(* Compare the batched and one-step beta paths from the same raw-name
   counter. The first skipped draw would collide with a free source name. *)
let logic_multi_beta_collision_checks () =
  let report label holds =
    if holds then incr ok
    else (
      incr bad;
      printf "FAIL %s\n%!" label)
  in
  let start = Atomic.get Ident.tvar_count in
  let q = tv (Ident.default_tvar_prefix ^ Int.to_string start) in
  let a = tv "batch_a" and b = tv "batch_b" and y = tv "batch_y" in
  let f = tv "batch_f" in
  let value name = Term.mk_var name T_bool.SBool in
  let original =
    Formula.mk_exists
      [ (y, T_bool.SBool) ]
      (Formula.mk_and
         (Formula.eq (value a) (value y))
         (Formula.neq (value q) (value y)))
  in
  let bool_sort = Logic.ExtTerm.of_old_sort T_bool.SBool in
  let lambda =
    Logic.Term.mk_lambda
      [ (a, bool_sort); (b, bool_sort) ]
      (Logic.ExtTerm.of_old_formula original)
  in
  let input =
    Logic.Term.mk_apps (Logic.Term.mk_var f)
      [
        Logic.ExtTerm.of_old_term (T_bool.mk_true ());
        Logic.ExtTerm.of_old_term (T_bool.mk_false ());
      ]
  in
  let env = Map.Poly.singleton f lambda in
  if Atomic.get Ident.tvar_count <> start then
    failwith "batched-beta fixture construction drew a fresh name";
  let saved_multi = Atomic.get Logic.Term.multi_beta in
  let run enabled =
    Atomic.set Ident.tvar_count start;
    Atomic.set Logic.Term.multi_beta enabled;
    let before = Atomic.get Logic.Term.multi_beta_taken in
    let result = Logic.Term.subst env input in
    let finish = Atomic.get Ident.tvar_count in
    let taken = Atomic.get Logic.Term.multi_beta_taken - before in
    (result, finish, taken)
  in
  let slow, slow_end, _ = run false in
  let fast, fast_end, fast_taken = run true in
  Atomic.set Ident.tvar_count (Int.max slow_end fast_end);
  Atomic.set Logic.Term.multi_beta saved_multi;
  let semantic result =
    let result =
      Logic.ExtTerm.to_old_fml Map.Poly.empty
        (Map.Poly.singleton q bool_sort)
        result
    in
    List.for_all [ false; true ] ~f:(fun q_value ->
        let env =
          Map.Poly.of_alist_exn [ (a, true); (b, false); (q, q_value) ]
        in
        Bool.equal (eval env original) (eval env result))
  in
  report "one-step beta avoids a raw future source name" (semantic slow);
  report "batched beta avoids a raw future source name" (semantic fast);
  report "raw collision keeps batched and one-step draw counts equal"
    (slow_end = fast_end);
  report "raw collision declines arithmetic skipped draws" (fast_taken = 0)

let () =
  capture_refresh_checks ();
  logic_replay_capture_checks ();
  logic_multi_beta_collision_checks ();
  logic_environment_refresh_checks ();
  let overlap =
    sub [ ("x", Formula.mk_neg (bv "y")); ("y", Formula.mk_true ()) ]
  in
  check "overlap at nullary predicate" overlap (p "x");
  check "overlap at term variable" overlap (bv "x");
  check "overlap inside a Boolean term" overlap
    (Formula.mk_atom (T_bool.mk_eq (term (p "x")) (T_bool.mk_true ())));
  check "self-reference is finite"
    (sub [ ("x", Formula.mk_neg (p "x")) ])
    (p "x");
  check "cyclic range is simultaneous"
    (sub [ ("x", Formula.mk_neg (p "y")); ("y", Formula.mk_neg (p "x")) ])
    (Formula.mk_and (p "x") (p "y"));
  check "range is not rewritten under a quantifier" overlap
    (Formula.mk_forall
       [ (tv "z", T_bool.SBool) ]
       (Formula.mk_or (p "x") (bv "z")));
  check "capture avoidance" overlap
    (Formula.mk_exists
       [ (tv "y", T_bool.SBool) ]
       (Formula.mk_iff (p "x") (bv "y")));
  check "shadowing" overlap
    (Formula.mk_forall [ (tv "x", T_bool.SBool) ] (bv "x"));
  check "let definition and body" overlap
    (Formula.mk_let_formula (tv "z") T_bool.SBool
       (term (p "x"))
       (Formula.mk_iff (bv "z") (p "y")));
  let rng = Random.State.make [| 306; 8 |] in
  let rec formula depth =
    if depth = 0 then
      let x = List.nth_exn [ "x"; "y"; "z" ] (Random.State.int rng 3) in
      if Random.State.bool rng then p x else bv x
    else
      match Random.State.int rng 6 with
      | 0 -> Formula.mk_neg (formula (depth - 1))
      | 1 -> Formula.mk_and (formula (depth - 1)) (formula (depth - 1))
      | 2 -> Formula.mk_or (formula (depth - 1)) (formula (depth - 1))
      | 3 -> Formula.mk_iff (formula (depth - 1)) (formula (depth - 1))
      | 4 -> Formula.mk_true ()
      | _ -> Formula.mk_false ()
  in
  if !bad = 0 then
    for n = 1 to 300 do
      let sub = sub [ ("x", formula 2); ("y", formula 2) ] in
      check (sprintf "Boolean valuation %d" n) sub (formula 2)
    done;
  printf "subst_simultaneous: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
