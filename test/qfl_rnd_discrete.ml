(* Is a discrete draw read as the finite weighted sum it denotes?

   [QFL.StochBinders.discretise_term] replaces [rnd u in [a, b] ~ p. F],
   with constant [a < b] and [p] and [u] compared only with constants, by
   [sum_i p * (a_i - a_{i-1}) * F_i] ([F_i] the body on the i-th interval
   between the cut points).  MuVal's QFL solver reads a problem only after
   that rewrite, so the rewrite must give each equation the same right-hand
   side as a function of the function variables.

   Checked here, with no solver run:
   1. on the ten in-house files of benchmarks/QFL/bounds/exact_values whose draws
      are all discrete, against their weighted twins in test/qfl_rnd_discrete/
      (the same equations written by hand as weighted sums): after the rewrite
      no binder is left, and every equation's body and the query's bound
      evaluate to the same exact rational as the twin's at 200 random states,
      under a random interpretation of the function variables (each
      application's value a random rational keyed by the function and its
      argument values);
   2. hand cases: weights on a non-unit interval, thresholds outside the
      interval, a constant density, comparisons written [c op u]; continuous
      draws (the draw used as a value, a density in the draw, a
      state-dependent threshold), which become an integral over the unit
      interval whose closed form is compared with the value computed by hand;
      and the shapes that must be left with a reason (a non-constant interval
      end, [sup]).

   With [--verdicts WRAPPER EXE CONFIG SECS] it instead solves each original
   and its twin with [WRAPPER timeout SECS EXE -c CONFIG -p qfl] and prints the
   two verdicts side by side (one run each, a draw, not a count); it exits 1
   when two decided verdicts differ.

   Run from the repository root:
     ./_build/default/test/qfl_rnd_discrete.exe
     ./_build/default/test/qfl_rnd_discrete.exe --verdicts env ./_build/default/main.exe \
       config/solver/muval_qfl_native_deg1.json 300 *)

open Core
open Ast
open Ast.LogicOld
module Silent = Common.Debug.Make ((val Common.Debug.Config.disable))

let names =
  [
    "coins_matching_below_half_invalid";
    "coins_matching_half_valid";
    "conditioned_coin_below_third_invalid";
    "conditioned_coin_third_valid";
    "event_mass_below_eighth_invalid";
    "event_mass_eighth_valid";
    "integer_countdown_below_quarter_invalid";
    "integer_countdown_three_tenths_valid";
    "unbounded_walk_reach_zero_below_one_third_invalid";
    "unbounded_walk_reach_zero_one_third_valid";
  ]

let original n = "benchmarks/QFL/bounds/exact_values/" ^ n ^ ".qhes"
let twin n = "test/qfl_rnd_discrete/" ^ n ^ ".qhes"
let failures = ref 0
let checks = ref 0

let check what ok =
  incr checks;
  if not ok then (
    incr failures;
    printf "FAIL %s\n%!" what)

(* ---- an exact evaluator, independent of the solver's ---- *)

exception Unsupported of string

let rand_q () = Q.of_ints (Random.int 65 - 32) 8

(* a random interpretation of the function variables: the value of [f(vs)]
   is drawn once per (f, vs) and remembered *)
let interp : (string, Q.t) Hashtbl.t = Hashtbl.create (module String)

let app_value f vs =
  let key =
    f ^ "(" ^ String.concat ~sep:"," (List.map vs ~f:Q.to_string) ^ ")"
  in
  Hashtbl.find_or_add interp key ~default:(fun () ->
      Q.of_ints (Random.int 64) 16)

let rec ev env t =
  match t with
  | Term.Var (x, _, _) -> (
      match Map.Poly.find env x with
      | Some v -> v
      | None ->
          (* a nullary function variable is read as a term variable *)
          app_value (Ident.name_of_tvar x) [])
  | FunApp (T_real.Real q, [], _) -> q
  | FunApp (T_int.Int n, [], _) -> Q.of_bigint n
  | FunApp ((T_real.RNeg | T_int.Neg | T_num.NNeg _), [ a ], _) ->
      Q.neg (ev env a)
  | FunApp (T_irb.IntToReal, [ a ], _) -> ev env a
  | FunApp ((T_real.RAdd | T_int.Add | T_num.NAdd _), [ a; b ], _) ->
      Q.add (ev env a) (ev env b)
  | FunApp ((T_real.RSub | T_int.Sub | T_num.NSub _), [ a; b ], _) ->
      Q.sub (ev env a) (ev env b)
  | FunApp ((T_real.RMul | T_int.Mul | T_num.NMul _), [ a; b ], _) ->
      Q.mul (ev env a) (ev env b)
  | FunApp ((T_real.RDiv | T_num.NDiv _), [ a; b ], _) ->
      Q.div (ev env a) (ev env b)
  | FunApp (T_bool.IfThenElse, [ c; a; b ], _) ->
      if evc env c then ev env a else ev env b
  | FunApp (FVar (Ident.Tvar "max", _, _), ts, _) ->
      List.reduce_exn (List.map ts ~f:(ev env)) ~f:Q.max
  | FunApp (FVar (Ident.Tvar "min", _, _), ts, _) ->
      List.reduce_exn (List.map ts ~f:(ev env)) ~f:Q.min
  | FunApp (FVar (Ident.Tvar f, _, _), ts, _) ->
      if String.(f = "rnd" || f = "sup" || f = "unif") then
        raise (Unsupported ("binder " ^ f))
      else app_value f (List.map ts ~f:(ev env))
  | _ -> raise (Unsupported (Term.str_of t))

and evc env = function
  | Term.FunApp (T_bool.Formula phi, [], _) -> evf env phi
  | t -> raise (Unsupported (Term.str_of t))

and evf env phi =
  match phi with
  | Formula.Atom (Atom.True _, _) -> true
  | Atom (Atom.False _, _) -> false
  | Atom (Atom.App (Predicate.Psym p, [ a; b ], _), _) -> (
      match QFL.StochBinders.compare_of_psym p with
      | Some cmp -> cmp (ev env a) (ev env b)
      | None -> raise (Unsupported (Formula.str_of phi)))
  | UnaryOp (Not, p, _) -> not (evf env p)
  | BinaryOp (And, p, q, _) -> evf env p && evf env q
  | BinaryOp (Or, p, q, _) -> evf env p || evf env q
  | BinaryOp (Imply, p, q, _) -> (not (evf env p)) || evf env q
  | _ -> raise (Unsupported (Formula.str_of phi))

let same_function ~what ~args t1 t2 =
  let ok = ref true in
  (try
     for _ = 1 to 200 do
       let env =
         Map.Poly.of_alist_exn (List.map args ~f:(fun (x, _) -> (x, rand_q ())))
       in
       let v1 = ev env t1 and v2 = ev env t2 in
       if not (Q.equal v1 v2) then (
         if !ok then
           printf "  %s: %s against %s at %s\n" what (Q.to_string v1)
             (Q.to_string v2)
             (String.concat ~sep:", "
                (List.map (Map.Poly.to_alist env) ~f:(fun (x, v) ->
                     Ident.name_of_tvar x ^ " = " ^ Q.to_string v)));
         ok := false)
     done
   with Unsupported s ->
     printf "  %s: cannot evaluate %s\n" what s;
     ok := false);
  check what !ok

let read file =
  match QFL.Util.from_file ~print:Silent.print file with
  | Ok [ qfl ] -> qfl
  | Ok _ -> failwithf "%s: more than one problem" file ()
  | Error e -> failwithf "%s: %s" file (Error.to_string_hum e) ()

let pairs () =
  List.iter names ~f:(fun n ->
      let o = read (original n) and t = read (twin n) in
      check
        (n ^ ": the original has a draw")
        (List.exists o.preds ~f:(fun p -> QFL.StochBinders.term_mentions p.body));
      check (n ^ ": same functions")
        (List.equal Ident.tvar_equal
           (List.map o.preds ~f:(fun p -> p.name))
           (List.map t.preds ~f:(fun p -> p.name)));
      List.iter2_exn o.preds t.preds ~f:(fun po pt ->
          let body, why = QFL.StochBinders.discretise_term po.body in
          check
            (sprintf "%s: %s rewritten with nothing left (%s)" n
               (Ident.name_of_tvar po.name)
               (String.concat ~sep:"; " why))
            (List.is_empty why && not (QFL.StochBinders.term_mentions body));
          same_function
            ~what:(sprintf "%s: body of %s" n (Ident.name_of_tvar po.name))
            ~args:po.args body pt.body);
      match (o.query, t.query) with
      | Check qo, Check qt ->
          same_function ~what:(n ^ ": query bound") ~args:[] qo.bound qt.bound;
          check (n ^ ": query arguments")
            (List.length qo.args = List.length qt.args)
      | _ -> check (n ^ ": both queries are bound checks") false)

(* ---- hand cases ---- *)

let read_string s =
  match QFL.Util.from_string ~print:Silent.print s with
  | Ok [ qfl ] -> qfl
  | _ -> failwithf "cannot read %s" s ()

let parse_body text =
  let qfl =
    read_string
      (sprintf "F 0.0 <= 1.0\ns.t.\nF (x : real) : real =mu %s;\n" text)
  in
  (List.hd_exn qfl.preds).body

let x = Ident.Tvar "x"

let exact name ~rnd ~sum =
  let body, why = QFL.StochBinders.discretise_term (parse_body rnd) in
  check (name ^ ": nothing left") (List.is_empty why);
  check
    (name ^ ": a weighted sum, no integral")
    (not (QFL.Unif.term_mentions body));
  same_function ~what:name ~args:[ (x, T_real.SReal) ] body (parse_body sum)

(* a continuous draw becomes an integral over the unit interval; its closed
   form ([QFL.Unif.integrate]) is compared with the value computed by hand *)
let integral name ~rnd ~value =
  let body, why = QFL.StochBinders.discretise_term (parse_body rnd) in
  check (name ^ ": nothing left") (List.is_empty why);
  check (name ^ ": an integral")
    (QFL.Unif.term_mentions body && not (QFL.StochBinders.term_mentions body));
  match QFL.Unif.integrate body with
  | closed ->
      same_function ~what:name
        ~args:[ (x, T_real.SReal) ]
        closed (parse_body value)
  | exception e ->
      check (sprintf "%s: integrated (%s)" name (Exn.to_string e)) false

let left name ~rnd ~reason =
  let body, why = QFL.StochBinders.discretise_term (parse_body rnd) in
  check
    (sprintf "%s: left with a reason containing %S (got: %s)" name reason
       (String.concat ~sep:"; " why))
    (QFL.StochBinders.term_mentions body
    && List.exists why ~f:(fun w -> String.is_substring w ~substring:reason))

let hand () =
  exact "three-way chain"
    ~rnd:
      "rnd u in [0.0, 1.0]. if u <= 0.25 then F x else if u <= 0.5 then 1.0 \
       else 0.0"
    ~sum:"0.25 * F x + 0.25 * 1.0";
  exact "non-unit interval"
    ~rnd:"rnd u in [0.0, 0.5]. if u <= 0.125 then F (x + 1.0) else F (x - 1.0)"
    ~sum:"0.25 * F (x + 1.0) + 0.75 * F (x - 1.0)";
  exact "thresholds outside the interval"
    ~rnd:
      "rnd u in [1.0, 3.0]. if u <= 0.5 then 7.0 else if u <= 2.5 then F x \
       else 9.0"
    ~sum:"0.75 * F x + 0.25 * 9.0";
  exact "constant tied density"
    ~rnd:"rnd u in [0.0, 2.0] ~ (0.5). if 1.5 < u then F x else 2.0"
    ~sum:"0.25 * F x + 0.75 * 2.0";
  exact "state condition beside the draw"
    ~rnd:"rnd u in [0.0, 1.0]. if u <= 0.5 and x >= 0.0 then F x else 3.0"
    ~sum:"if x >= 0.0 then 0.5 * F x + 0.5 * 3.0 else 3.0";
  exact "nested draws"
    ~rnd:
      "rnd u in [0.0, 1.0]. if u <= 0.5 then (rnd v in [0.0, 1.0]. if v <= \
       0.25 then 1.0 else F x) else F (x + 1.0)"
    ~sum:"0.5 * (0.25 + 0.75 * F x) + 0.5 * F (x + 1.0)";
  exact "no draw variable in the body" ~rnd:"rnd u in [0.0, 1.0]. F x"
    ~sum:"F x";
  integral "draw used as a value" ~rnd:"rnd u in [1.0, 3.0]. x * u"
    ~value:"2.0 * x";
  integral "density in the draw" ~rnd:"rnd u in [0.0, 1.0] ~ (2.0 * u). u"
    ~value:"2.0 / 3.0";
  integral "polynomial density on a non-unit interval"
    ~rnd:"rnd z in [0.0, 0.5] ~ (4.0 - 8.0 * z). x + z" ~value:"x + 1.0 / 6.0";
  integral "state-dependent threshold"
    ~rnd:"rnd u in [0.0, 1.0]. if u <= x then 1.0 else 0.0"
    ~value:"if x <= 0.0 then 0.0 else if x >= 1.0 then 1.0 else x";
  left "non-constant interval end"
    ~rnd:"rnd u in [0.0, x]. if u <= 0.5 then F x else 0.0"
    ~reason:"not a constant interval";
  left "sup" ~rnd:"sup z. if z <= 1.0 then F (x + z) else 0.0"
    ~reason:"supremum"

(* ---- verdicts ---- *)

let verdict ~wrapper ~exe ~config ~secs file =
  let cmd =
    sprintf "%s timeout -s TERM %d %s -c %s -p qfl %s 2>&1" wrapper secs
      (Filename.quote exe) (Filename.quote config) (Filename.quote file)
  in
  let ic = Core_unix.open_process_in cmd in
  let lines = In_channel.input_lines ic in
  let status = Core_unix.close_process_in ic in
  let is_verdict l =
    List.exists [ "valid"; "invalid"; "unknown"; "timeout" ] ~f:(fun p ->
        String.is_prefix l ~prefix:p)
  in
  match List.find lines ~f:is_verdict with
  | Some l -> List.hd_exn (String.split l ~on:',')
  | None -> (
      match status with
      | Error (`Exit_non_zero 124) -> "timeout"
      | _ ->
          sprintf "none (%s: %s)"
            (Core_unix.Exit_or_signal.to_string_hum status)
            (Option.value ~default:""
               (List.find lines ~f:(fun l ->
                    let l = String.lowercase l in
                    String.is_substring l ~substring:"error"
                    || String.is_substring l ~substring:"refus")))
          |> fun s -> String.prefix s 200)

let verdicts ~wrapper ~exe ~config ~secs =
  let differ = ref 0 in
  List.iter names ~f:(fun n ->
      let vo = verdict ~wrapper ~exe ~config ~secs (original n)
      and vt = verdict ~wrapper ~exe ~config ~secs (twin n) in
      let decided v = String.(v = "valid" || v = "invalid") in
      let mark =
        if String.(vo = vt) then "same"
        else if decided vo && decided vt then (
          incr differ;
          "DIFFER")
        else "differ (undecided)"
      in
      printf "%s\toriginal %s\ttwin %s\t%s\n%!" n vo vt mark);
  printf "decided verdicts that differ: %d\nDONE\n" !differ;
  if !differ > 0 then exit 1

let () =
  Random.init 20261113;
  match List.tl_exn (Array.to_list (Sys.get_argv ())) with
  | [ "--verdicts"; wrapper; exe; config; secs ] ->
      verdicts ~wrapper ~exe ~config ~secs:(Int.of_string secs)
  | [] ->
      pairs ();
      hand ();
      printf "%d checks, %d failures\nDONE\n" !checks !failures;
      if !failures > 0 then exit 1
  | _ ->
      prerr_endline
        "usage: qfl_rnd_discrete.exe [--verdicts WRAPPER EXE CONFIG SECS]";
      exit 2
