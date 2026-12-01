(* Does the guess of closed-form polynomial lemmas
 * ([PCSatCommon.RecFunClosedForm]) fit exactly what it is given, and does
 * the check ([PCSatCommon.RecFunReconstruct.prove_lemmas ~closed_form])
 * record only true lemmas?  What is held:
 *   - the fit against brute force: for random polynomials [P] in at most 3
 *     variables of total degree at most 3 with coefficients in [-5, 5] and a
 *     random divisor [L], sampled on the grid of a random region, the fit
 *     returns [P / L] exactly, and its integer form is [P] and [L] up to
 *     their common factor;
 *   - no polynomial fits [2^x] (a fit there would be a false candidate that
 *     only the check could drop);
 *   - the guess on [sum(x) = x + sum(x - 1)] for [x > 0], [x + sum(x + 1)]
 *     for [x < 0], [0] at [0], evaluated by OCaml: on [x >= 0] it gives
 *     [2 v = x^2 + x], on [x <= 0] [2 v = x - x^2]; on [true]
 *     the five-point grid [0, +-1, +-2] alone fits the false [6 v = x^3 + 5x]
 *     and the held-out points must reject it;
 *   - subsumption keeps the larger of two boxes with the same polynomial;
 *   - soundness against brute force, with Z3 as the oracle: definitions
 *     inside the class whose closed form the guess finds ([sum], a sum of
 *     squares, [mult], twelve random [b] / [q(x) + f(x - 1)] recursions) and
 *     outside it (step 2, a call times 2, a spike [f(at) = f(at - 1) + at +
 *     100]) pass the totality check and every recorded lemma is true at
 *     every point of [[-12, 12]^k] by ground unfolding; each class
 *     instance's closed form is recorded (a lost lemma fails); a spike at
 *     12, beyond the grid and held-out points [0 .. 9] of [x >= 0], has
 *     [2 v = x^2 + x] on [x >= 0] fitted and not recorded, and a spike at 5
 *     has it held out; a call times 2 gives no candidate;
 *   - the teeth: with an oracle that answers "valid", the spike's false fit
 *     is recorded and the evaluation finds it;
 *   - stage 1 unchanged: on two functions applying no other, the pass asks
 *     the same questions and draws the same number of names up to the end
 *     of every function's stage 1 with and without the closed form, keeps
 *     every lemma it kept without it, and adds one for [sum];
 *   - kept when covered: after elimination, with compositions and
 *     [~keep_covered:true], a pending repeated-addition [mult] is applied by
 *     no kept function (the first pass, the control, composes them), is
 *     kept when its closed forms cover its domain and refused, with no
 *     lemma published, when they cannot (degree 1).
 *   dune build test/closed_form.exe && ./_build/default/test/closed_form.exe *)

open Core
module CF = PCSatCommon.RecFunClosedForm

let failures = ref 0
let oks = ref 0

let check name b =
  if b then incr oks
  else (
    incr failures;
    printf "FAILED %s\n%!" name)

let eval_poly poly point =
  List.fold poly ~init:Z.zero ~f:(fun acc (e, c) ->
      Z.add acc (Z.mul c (CF.eval_monomial point e)))

let random_region rng k =
  List.init k ~f:(fun _ ->
      match Random.State.int rng 3 with
      | 0 -> CF.Top
      | 1 -> CF.Ge (Random.State.int rng 7 - 3)
      | _ -> CF.Le (Random.State.int rng 7 - 3))

let fit_against_brute_force () =
  let rng = Random.State.make [| 20261126 |] in
  for trial = 1 to 300 do
    let k = 1 + Random.State.int rng 3 in
    let d = 3 in
    let monos = CF.monomials ~k ~d in
    let p =
      List.filter_map monos ~f:(fun e ->
          (* about half the monomials, so low degrees are exercised too *)
          if Random.State.bool rng then None
          else
            let c = Random.State.int rng 11 - 5 in
            if c = 0 then None else Some (e, Z.of_int c))
    in
    let l = Z.of_int (1 + Random.State.int rng 6) in
    let region = random_region rng k in
    let samples =
      List.map (CF.grid ~n:(d + 2) region) ~f:(fun pt -> (pt, eval_poly p pt))
    in
    let name = sprintf "fit trial %d (k=%d)" trial k in
    match CF.fit ~k ~d samples with
    | None -> check (name ^ ": no fit") false
    | Some coeffs -> (
        let exact =
          List.for_all coeffs ~f:(fun (e, q) ->
              let want =
                match List.Assoc.find p e ~equal:(List.equal Int.equal) with
                | Some c -> Q.of_bigint c
                | None -> Q.zero
              in
              Q.equal q want)
        in
        check (name ^ ": coefficients") exact;
        (* integer coefficients: the integer form is [P] itself *)
        let lp, poly = CF.integer_form coeffs in
        check (name ^ ": integer form")
          (Z.equal lp Z.one
          && List.equal
               (fun (e, c) (e', c') ->
                 List.equal Int.equal e e' && Z.equal c c')
               poly p);
        (* rational values: P / L at each point, fitted; L * fit = P *)
        let rat_rows =
          List.map
            (CF.grid ~n:(d + 2) region)
            ~f:(fun pt ->
              ( Array.of_list_map monos ~f:(fun e ->
                    Q.of_bigint (CF.eval_monomial pt e)),
                Q.make (eval_poly p pt) l ))
        in
        match CF.solve rat_rows with
        | None -> check (name ^ ": rational fit") false
        | Some sol ->
            check
              (name ^ ": rational fit is P / L")
              (List.for_all2_exn monos (Array.to_list sol) ~f:(fun e q ->
                   let c =
                     Option.value ~default:Z.zero
                       (List.Assoc.find p e ~equal:(List.equal Int.equal))
                   in
                   Q.equal q (Q.make c l)));
            (* its integer form [l' v = P'] is [L v = P] scaled: l' P = L P'
               and l' divides L *)
            let l', poly' =
              CF.integer_form (List.zip_exn monos (Array.to_list sol))
            in
            check
              (name ^ ": integer form of P / L")
              (Z.divisible l l'
              && List.for_all monos ~f:(fun e ->
                  let find q =
                    Option.value ~default:Z.zero
                      (List.Assoc.find q e ~equal:(List.equal Int.equal))
                  in
                  Z.equal (Z.mul l' (find p)) (Z.mul l (find poly')))))
  done

let no_fit_for_exponential () =
  List.iter [ 1; 2; 3 ] ~f:(fun k ->
      List.iter
        [ List.init k ~f:(fun _ -> CF.Top); List.init k ~f:(fun _ -> CF.Ge 0) ]
        ~f:(fun region ->
          let samples =
            List.map (CF.grid ~n:5 region) ~f:(fun pt ->
                (pt, Z.pow (Z.of_int 2) (abs (List.hd_exn pt))))
          in
          check
            (sprintf "no fit for 2^x (k=%d)" k)
            (Option.is_none (CF.fit ~k ~d:3 samples))))

let rec sum x =
  if x > 0 then x + sum (x - 1) else if x < 0 then x + sum (x + 1) else 0

let bounds =
  CF.
    {
      max_degree = 3;
      max_arity = 3;
      thresholds = 2;
      max_regions = 27;
      max_candidates = 8;
      fuel = 4096;
    }

let guess_on_sum () =
  let eval = function [ x ] -> Some (Z.of_int (sum x)) | _ -> None in
  let x = Ast.Ident.Tvar "x" in
  let cands =
    CF.guess
      ~stats:CF.{ regions = 0; fitted = 0 }
      ~bounds ~eval ~xs:[ x ] ~atoms:[]
  in
  let has region l poly =
    List.exists cands ~f:(fun c ->
        List.equal
          (fun a b ->
            match (a, b) with
            | CF.Top, CF.Top -> true
            | CF.Ge s, CF.Ge t | CF.Le s, CF.Le t -> s = t
            | _ -> false)
          c.CF.region region
        && Z.equal c.l (Z.of_int l)
        && List.equal
             (fun (e, a) (e', b) -> List.equal Int.equal e e' && Z.equal a b)
             c.poly
             (List.map poly ~f:(fun (e, a) -> ([ e ], Z.of_int a))))
  in
  check "sum on x >= 0 gives 2 v = x^2 + x"
    (has [ CF.Ge 0 ] 2 [ (1, 1); (2, 1) ]);
  check "sum on x <= 0 gives 2 v = x - x^2"
    (has [ CF.Le 0 ] 2 [ (1, 1); (2, -1) ]);
  check "sum on true: no candidate (the odd fit is held out)"
    (not (List.exists cands ~f:(fun c -> CF.is_top (List.hd_exn c.region))));
  (* the false odd fit the held-out check removes: the grid alone fits it *)
  let grid = CF.grid ~n:5 [ CF.Top ] in
  match
    CF.fit ~k:1 ~d:3
      (List.map grid ~f:(fun p -> (p, Z.of_int (sum (List.hd_exn p)))))
  with
  | None -> check "odd fit on the symmetric grid exists" false
  | Some coeffs ->
      let l, poly = CF.integer_form coeffs in
      check "the symmetric grid fits 6 v = x^3 + 5 x"
        (Z.equal l (Z.of_int 6)
        && List.equal
             (fun (e, a) (e', b) -> List.equal Int.equal e e' && Z.equal a b)
             poly
             [ ([ 1 ], Z.of_int 5); ([ 3 ], Z.one) ])

let subsumption () =
  let c region =
    CF.{ region; l = Z.of_int 2; poly = [ ([ 2 ], Z.one); ([ 1 ], Z.one) ] }
  in
  let small = c [ CF.Ge 3 ] and large = c [ CF.Ge 0 ] in
  let kept = CF.subsumed [ small; large ] in
  check "subsumption keeps the larger box only"
    (List.length kept = 1 && Stdlib.( = ) (List.hd_exn kept).region [ CF.Ge 0 ]);
  let other = CF.{ (c [ CF.Ge 0 ]) with l = Z.one } in
  check "subsumption needs the same polynomial"
    (List.length (CF.subsumed [ small; other ]) = 2)

(* ---------------------------------------------------------------------- *)
(* The check: [RecFunReconstruct.prove_lemmas ~closed_form], with Z3       *)

module R = PCSatCommon.RecFunReconstruct
open Ast
open Ast.LogicOld

let int = T_int.SInt
let num = T_int.from_int
let ( +! ) = T_int.mk_add
let ( -! ) = T_int.mk_sub
let ( *! ) = T_int.mk_mul
let ite c a b = T_bool.mk_if_then_else (T_bool.of_formula c) a b

(* A definition: its name, arity and body given the function's application
   and the formals' terms. *)
type def = {
  name : string;
  arity : int;
  body : (Term.t list -> Term.t) -> Term.t list -> Term.t;
}

let formal_names = [ "x"; "y"; "z" ]
let def_count = ref 0

(* [def]'s function in an environment of its own, with its formals *)
let env_of d =
  incr def_count;
  let f = Ident.Tvar (sprintf "%s_cf%d" d.name !def_count) in
  let formals =
    List.map (List.take formal_names d.arity) ~f:(fun x -> (Ident.Tvar x, int))
  in
  let sargs = List.map formals ~f:snd in
  let app args = Term.mk_fvar_app f sargs int args in
  let vars = List.map formals ~f:(fun (x, s) -> Term.mk_var x s) in
  let body = d.body app vars in
  ( f,
    formals,
    Map.Poly.singleton f (formals, int, body, true, Formula.mk_true ()) )

let rec points k =
  if k = 0 then [ [] ]
  else
    List.concat_map
      (List.init 25 ~f:(fun i -> i - 12))
      ~f:(fun v -> List.map (points (k - 1)) ~f:(fun tl -> v :: tl))

(* the first point of [-12, 12]^k where a recorded lemma is false or cannot
   be evaluated, with the lemma *)
let first_false ~fenv formals invs =
  List.find_map invs ~f:(fun inv ->
      List.find_map
        (points (List.length formals))
        ~f:(fun pt ->
          let ground =
            Formula.subst
              (Map.Poly.of_alist_exn
                 (List.map2_exn formals pt ~f:(fun (x, _) v -> (x, num v))))
              inv
          in
          match Evaluator.unfold_rec_apps_why ~fenv ground with
          | Ok phi when Formula.is_true phi -> None
          | Ok _ | Error _ -> Some (Formula.str_of inv, pt)))

let same_cand region l poly (c : CF.candidate) =
  List.equal
    (fun a b ->
      match (a, b) with
      | CF.Top, CF.Top -> true
      | CF.Ge s, CF.Ge t | CF.Le s, CF.Le t -> s = t
      | _ -> false)
    c.region region
  && Z.equal c.l (Z.of_int l)
  && List.equal
       (fun (e, a) (e', b) -> List.equal Int.equal e e' && Z.equal a b)
       (List.sort c.poly ~compare:(fun (e, _) (e', _) ->
            List.compare Int.compare e e'))
       (List.sort
          (List.map poly ~f:(fun (e, a) -> (e, Z.of_int a)))
          ~compare:(fun (e, _) (e', _) -> List.compare Int.compare e e'))

(* [d] run through the totality check and [prove_lemmas ~closed_form]:
   every recorded lemma is evaluated at every point of [-12, 12]^k; each of
   [expected] (region, l, poly) must be recorded, each of [unproved] must be
   a candidate and not recorded, each of [held_out] must not be a candidate.
   Returns the recorded lemmas and the environment. *)
let not_total = ref 0

let run_def ?(expected = []) ?(unproved = []) ?(held_out = [])
    ?(no_candidates = false) ?(must_be_total = true) d =
  let f, formals, fenv = env_of d in
  (match R.check_total ~fenv ~total:Set.Poly.empty f with
  | Ok () -> check (d.name ^ ": total") true
  | Error why ->
      if must_be_total then check (sprintf "%s: total (%s)" d.name why) false
      else (
        incr not_total;
        printf "note %s: not proved total (%s); lemmas not asked\n" d.name why));
  let cands = ref [] and recorded = ref [] in
  let on_closed_form ~candidates ~recorded:r =
    cands := candidates;
    recorded := r
  in
  let total = Result.is_ok (R.check_total ~fenv ~total:Set.Poly.empty f) in
  let invs =
    if not total then []
    else
      R.prove_lemmas ~builtin:true ~on_closed_form ~closed_form:bounds ~fenv f
  in
  let show cs = String.concat ~sep:"; " (List.map cs ~f:(CF.str_of ~formals)) in
  (match first_false ~fenv formals invs with
  | None -> check (d.name ^ ": every recorded lemma true on [-12, 12]^k") true
  | Some (inv, pt) ->
      check
        (sprintf "%s: recorded %s false at (%s)" d.name inv
           (String.concat ~sep:"," (List.map pt ~f:Int.to_string)))
        false);
  List.iter expected ~f:(fun (region, l, poly) ->
      check
        (sprintf
           "%s: expected closed form recorded (candidates: %s; recorded: %s)"
           d.name (show !cands) (show !recorded))
        ((not total)
        || List.exists !recorded ~f:(fun c ->
            (* the expected form, or the same form on a larger box that
                  subsumed it *)
            same_cand c.CF.region l poly c
            && List.for_all2_exn region c.CF.region ~f:CF.box_le)));
  List.iter unproved ~f:(fun (region, l, poly) ->
      check
        (sprintf "%s: the false fit is a candidate" d.name)
        (List.exists !cands ~f:(same_cand region l poly));
      check
        (sprintf "%s: the false fit is not recorded" d.name)
        (not (List.exists !recorded ~f:(same_cand region l poly))));
  List.iter held_out ~f:(fun (region, l, poly) ->
      check
        (sprintf "%s: the fit the held-out points see is no candidate" d.name)
        (not (List.exists !cands ~f:(same_cand region l poly))));
  if no_candidates then
    check (d.name ^ ": not eligible, no candidate") (List.is_empty !cands);
  (invs, fenv, formals)

(* [sum] of the guess test, as a definition *)
let sum_def =
  {
    name = "sum";
    arity = 1;
    body =
      (fun app -> function
        | [ x ] ->
            ite
              (Formula.eq x (num 0))
              (num 0)
              (ite
                 (Formula.gt x (num 0))
                 (x +! app [ x -! num 1 ])
                 (x +! app [ x +! num 1 ]))
        | _ -> assert false);
  }

(* [f(x) = x + f(x - 1)] above 0 with [f(at) = f(at - 1) + x + 100]: the
   grid and the held-out points of [x >= 0] are [0 .. 9] *)
let spike_def at =
  {
    name = sprintf "spike%d" at;
    arity = 1;
    body =
      (fun app -> function
        | [ x ] ->
            ite
              (Formula.leq x (num 0))
              (num 0)
              (ite
                 (Formula.eq x (num at))
                 (x +! app [ x -! num 1 ] +! num 100)
                 (x +! app [ x -! num 1 ]))
        | _ -> assert false);
  }

let soundness_and_class () =
  ignore
    (run_def
       ~expected:
         [
           ([ CF.Ge 0 ], 2, [ ([ 2 ], 1); ([ 1 ], 1) ]);
           ([ CF.Le 0 ], 2, [ ([ 2 ], -1); ([ 1 ], 1) ]);
         ]
       sum_def);
  ignore
    (run_def
       ~expected:[ ([ CF.Ge 0 ], 6, [ ([ 3 ], 2); ([ 2 ], 3); ([ 1 ], 1) ]) ]
       {
         name = "squares";
         arity = 1;
         body =
           (fun app -> function
             | [ x ] ->
                 ite
                   (Formula.leq x (num 0))
                   (num 0)
                   ((x *! x) +! app [ x -! num 1 ])
             | _ -> assert false);
       });
  ignore
    (run_def
       ~expected:[ ([ CF.Top; CF.Ge 0 ], 1, [ ([ 1; 1 ], 1) ]) ]
       {
         name = "mult";
         arity = 2;
         body =
           (fun app -> function
             | [ n; m ] ->
                 ite (Formula.leq m (num 0)) (num 0) (n +! app [ n; m -! num 1 ])
             | _ -> assert false);
       });
  (* random members of the class: [f(x) = b] for [x <= t], [q(x) + f(x - 1)]
     above, closed form on [x >= t] of degree [deg q + 1 <= 3] *)
  let rng = Random.State.make [| 4282 |] in
  for i = 1 to 12 do
    let t = Random.State.int rng 5 - 2 in
    let b = Random.State.int rng 7 - 3 in
    let c0 = Random.State.int rng 5 - 2
    and c1 = Random.State.int rng 5 - 2
    and c2 = Random.State.int rng 5 - 2 in
    let q x = num c0 +! (num c1 *! x) +! (num c2 *! (x *! x)) in
    let qv x = c0 + (c1 * x) + (c2 * x * x) in
    let rec fv x = if x <= t then b else qv x + fv (x - 1) in
    (* the expected closed form, fitted to the OCaml model on [x >= t] *)
    let samples =
      List.map (CF.grid ~n:5 [ CF.Ge t ]) ~f:(fun p ->
          (p, Z.of_int (fv (List.hd_exn p))))
    in
    let expected =
      match CF.fit ~k:1 ~d:3 samples with
      | Some coeffs ->
          let l, poly = CF.integer_form coeffs in
          [
            ( [ CF.Ge t ],
              Z.to_int l,
              List.map poly ~f:(fun (e, c) -> (e, Z.to_int c)) );
          ]
      | None ->
          check (sprintf "class instance %d: model fits" i) false;
          []
    in
    ignore
      (run_def ~expected ~must_be_total:false
         {
           name = sprintf "class%d(t=%d,b=%d,q=%d+%dx+%dx^2)" i t b c0 c1 c2;
           arity = 1;
           body =
             (fun app -> function
               | [ x ] ->
                   ite
                     (Formula.leq x (num t))
                     (num b)
                     (q x +! app [ x -! num 1 ])
               | _ -> assert false);
         })
  done;
  check
    (sprintf "class instances: at most 4 of 12 not proved total (%d)" !not_total)
    (!not_total <= 4);
  (* outside the class *)
  ignore
    (run_def
       {
         name = "step2";
         arity = 1;
         body =
           (fun app -> function
             | [ x ] ->
                 ite (Formula.leq x (num 0)) (num 0) (x +! app [ x -! num 2 ])
             | _ -> assert false);
       });
  ignore
    (run_def ~no_candidates:true
       {
         name = "times2";
         arity = 1;
         body =
           (fun app -> function
             | [ x ] ->
                 ite
                   (Formula.leq x (num 0))
                   (num 1)
                   (num 2 *! app [ x -! num 1 ])
             | _ -> assert false);
       });
  let sum_fit = ([ CF.Ge 0 ], 2, [ ([ 2 ], 1); ([ 1 ], 1) ]) in
  (* the spike beyond the grid and the held-out points: fitted, refuted *)
  ignore (run_def ~unproved:[ sum_fit ] (spike_def 12));
  (* the spike at 5 is among the held-out points of [x >= 0] *)
  ignore (run_def ~held_out:[ sum_fit ] (spike_def 5))

(* the teeth: with an oracle that answers every question "valid", the
   spike's false fit is recorded and the evaluation finds it *)
let mutation () =
  let saved = !R.oracle in
  (R.oracle := fun ~fenv:_ _ -> true);
  Exn.protect
    ~finally:(fun () -> R.oracle := saved)
    ~f:(fun () ->
      let f, formals, fenv = env_of (spike_def 12) in
      let invs = R.prove_lemmas ~builtin:true ~closed_form:bounds ~fenv f in
      check
        "mutation: a lying oracle records a false lemma the evaluation finds"
        (Option.is_some (first_false ~fenv formals invs)))

(* Stage 1 unchanged by the closed form, within its scope: two first-pass
   functions applying no other; the pass with and without the closed form
   asks the same stage-1 questions,
   draws the same number of names before the end of stage 1, and keeps every
   lemma it keeps without it *)
let stage1_unchanged () =
  let text =
    {|(set-logic HORN)
(define-fun-rec sumcf ((x Int)) Int (ite (<= x 0) 0 (+ x (sumcf (- x 1)))))
(define-fun-rec multcf ((n Int) (m Int)) Int (ite (<= m 0) 0 (+ n (multcf n (- m 1)))))
(declare-fun P (Int Int) Bool)
(assert (forall ((x Int) (n Int)) (P (sumcf x) (multcf n x))))
(assert (forall ((y Int) (z Int)) (=> (P y z) (>= y 0))))
(check-sat)
|}
  in
  let file = Filename_unix.temp_file "closed_form" ".smt2" in
  Out_channel.write_all file ~data:text;
  let saved_fenv = get_fenv () and saved_dtenv = get_dtenv () in
  let side closed_form =
    Exn.protect
      ~finally:(fun () ->
        set_fenv saved_fenv;
        set_dtenv saved_dtenv)
      ~f:(fun () ->
        let pcsp =
          PCSP.Parser.from_smt2_file
            ~print:(fun _ -> ())
            ~inline:true ~skolem_pred:true file
        in
        let q0 = Atomic.get R.questions and s0 = Ident.fresh_stamp () in
        Atomic.set R.stage1_end (-1, -1);
        let out =
          R.reconstruct ?closed_form ~functions:false ~replace:false
            ~lemmas:true pcsp
        in
        let q1, s1 = Atomic.get R.stage1_end in
        ( q1 - q0,
          s1 - s0,
          q1 >= 0,
          List.map out.R.lemmas ~f:(fun (f, invs) ->
              (Ident.name_of_tvar f, List.map invs ~f:Formula.str_of)) ))
  in
  Exn.protect
    ~finally:(fun () -> Sys_unix.remove file)
    ~f:(fun () ->
      let q_off, s_off, ran_off, l_off = side None in
      let q_on, s_on, ran_on, l_on = side (Some bounds) in
      check "stage 1: the lemma step ran on both sides" (ran_off && ran_on);
      check
        (sprintf "stage 1: same questions (%d off, %d on)" q_off q_on)
        (q_off = q_on);
      check
        (sprintf "stage 1: same names drawn (%d off, %d on)" s_off s_on)
        (s_off = s_on);
      check "stage 1: every lemma kept without the closed form is kept with it"
        (List.for_all l_off ~f:(fun (f, invs) ->
             match List.Assoc.find l_on f ~equal:String.equal with
             | None -> false
             | Some invs' ->
                 List.for_all invs ~f:(List.mem invs' ~equal:String.equal)));
      check "stage 2: the closed form adds a lemma for sumcf"
        (match
           ( List.Assoc.find l_off "sumcf" ~equal:String.equal,
             List.Assoc.find l_on "sumcf" ~equal:String.equal )
         with
        | off, Some on ->
            List.length on > List.length (Option.value off ~default:[])
        | _, None -> false))

(* The pass after elimination with the closed form and
   [~keep_covered:true]: [rmult] is a repeated-addition recursion, held
   pending while the other unknowns are tried, so [rsqsum], whose defining
   clause applies it, is never read through it (with compositions on, which
   would otherwise compose them); [rmult] stays when its closed forms
   ([v = 0] on [y <= 0], [v = x y] on [y >= 0]) cover its domain, and is
   refused when they cannot (degree 1).  The control: in the first pass,
   where nothing is pending, [rsqsum] is read through [rmult]. *)
let pending_never_known () =
  let text =
    {|(set-logic HORN)
(declare-fun rmult (Int Int Int) Bool)
(declare-fun rsqsum (Int Int) Bool)
(assert (forall ((x Int) (y Int)) (=> (<= y 0) (rmult x y 0))))
(assert (forall ((x Int) (y Int) (r Int))
  (=> (and (> y 0) (rmult x (- y 1) r)) (rmult x y (+ x r)))))
(assert (forall ((n Int)) (=> (<= n 0) (rsqsum n 0))))
(assert (forall ((n Int) (s Int) (m Int))
  (=> (and (> n 0) (rsqsum (- n 1) s) (rmult n n m)) (rsqsum n (+ s m)))))
(assert (forall ((n Int) (s Int)) (=> (and (rsqsum n s) (< s 0)) false)))
(check-sat)
|}
  in
  let file = Filename_unix.temp_file "closed_form" ".smt2" in
  Out_channel.write_all file ~data:text;
  let saved_fenv = get_fenv () and saved_dtenv = get_dtenv () in
  let run ~drop ?closed_form ~keep_covered () =
    Exn.protect
      ~finally:(fun () ->
        set_fenv saved_fenv;
        set_dtenv saved_dtenv)
      ~f:(fun () ->
        let pcsp =
          PCSP.Parser.from_smt2_file
            ~print:(fun _ -> ())
            ~inline:true ~skolem_pred:true file
        in
        R.reconstruct ~compositions:true ~drop_other_unknowns:drop
          ?closed_form ~keep_covered ~functions:true ~replace:false
          ~lemmas:true pcsp)
  in
  let find out p =
    List.find out.R.reconstructed ~f:(fun r ->
        String.equal (Ident.name_of_pvar r.R.pvar) p)
  in
  let refused_why out p =
    List.find_map out.R.refused ~f:(fun (q, why) ->
        if String.equal (Ident.name_of_pvar q) p then Some why else None)
  in
  let applied body =
    Set.Poly.filter_map (Term.fvar_apps_of body) ~f:(function
      | Term.FunApp (FVar (g, _, _), _, _) -> Some (Ident.name_of_tvar g)
      | _ -> None)
  in
  (* no kept function's body applies a function the pass did not keep *)
  let closed out =
    let kept =
      Set.Poly.of_list
        (List.map out.R.reconstructed ~f:(fun r -> Ident.name_of_tvar r.R.fname))
    in
    List.for_all out.R.reconstructed ~f:(fun r ->
        Set.is_subset (applied r.R.body) ~of_:kept)
  in
  let mentions_rmult out r =
    match find out "rmult" with
    | None -> false
    | Some m -> Set.mem (applied r.R.body) (Ident.name_of_tvar m.R.fname)
  in
  Exn.protect
    ~finally:(fun () -> Sys_unix.remove file)
    ~f:(fun () ->
      let control = run ~drop:false ~keep_covered:false () in
      check "pending: control, the first pass reads rsqsum through rmult"
        (match find control "rsqsum" with
        | Some r -> mentions_rmult control r
        | None -> false);
      let off = run ~drop:true ~closed_form:bounds ~keep_covered:false () in
      check "pending: keep_covered off, rmult is refused as repeated addition"
        (match refused_why off "rmult" with
        | Some why -> String.is_substring why ~substring:"repeated-addition"
        | None -> false);
      let on = run ~drop:true ~closed_form:bounds ~keep_covered:true () in
      check "pending: covered, rmult is kept"
        (Option.is_some (find on "rmult"));
      check "pending: covered, no kept function applies rmult"
        (List.for_all on.R.reconstructed ~f:(fun r ->
             String.equal (Ident.name_of_pvar r.R.pvar) "rmult"
             || not (mentions_rmult on r)));
      check "pending: covered, kept bodies apply only kept functions"
        (closed on);
      let low =
        run ~drop:true
          ~closed_form:{ bounds with CF.max_degree = 1 }
          ~keep_covered:true ()
      in
      check "pending: uncovered (degree 1), rmult is refused"
        (Option.is_none (find low "rmult")
        &&
        match refused_why low "rmult" with
        | Some why -> String.is_substring why ~substring:"no covering"
        | None -> false);
      check "pending: uncovered, kept bodies apply only kept functions"
        (closed low);
      check "pending: uncovered, no lemma is published for rmult"
        (List.for_all low.R.lemmas ~f:(fun (f, _) ->
             List.exists low.R.reconstructed ~f:(fun r ->
                 Ident.tvar_equal r.R.fname f))))

let () =
  fit_against_brute_force ();
  no_fit_for_exponential ();
  guess_on_sum ();
  subsumption ();
  soundness_and_class ();
  mutation ();
  stage1_unchanged ();
  pending_never_known ();
  printf "closed_form: %d ok, %d failed\n" !oks !failures;
  if !failures > 0 then exit 1
