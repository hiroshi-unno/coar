(* Parse-only census of the recursive function definitions an input carries
 * and of the constraints applying them; no solver is asked.
 *
 * For each file argument it reads the input as the solver does
 * ([PCSP.Parser.from_smt2_file ~inline:true ~skolem_pred:true]) and prints:
 *
 *   DEF <file> <name> <shape> <in-problem>
 *     one line per recursive definition the reader registered (datatype size
 *     functions excluded), where <shape> is
 *       counted     -- [PCSP.RecFunGraph.counted_defs] accepts it (the body is
 *                      [ite (k <= c) base step] with one recursive call at
 *                      [k - 1], every other argument passed on);
 *       structural  -- not counted, and some parameter of datatype or sequence
 *                      sort receives, at every recursive call to the function
 *                      itself, a selector applied to that formal or a
 *                      [seq.extract] of it (a syntactic test: a structural
 *                      decrease is suggested, not proved);
 *       other       -- recursive, neither of the above (mutual recursion with
 *                      no self call included);
 *       nonrec      -- registered as recursive but applying neither itself
 *                      nor anything that reaches it;
 *     and <in-problem> says whether the problem's own environment keeps it
 *     (the reader keeps only what the clauses reach);
 *
 *   FILE <file> key=value ...
 *     the counts per shape, the number of constraints, and of those applying a
 *     counted function, whether each mentions an unknown ([apply_counted_unk],
 *     [apply_counted_free]); the same for any recursive function
 *     ([apply_rec_unk], [apply_rec_free]); and how many graph unknowns
 *     [PCSP.RecFunGraph.encode] introduces with every constraint
 *     ([enc_all]) and with only the unknown-free ones ([enc_free]);
 *
 *   ERROR <file> <message>
 *     when the reader raises.
 *
 * Run from the repository root with
 *   dune build test/recfun_census.exe && ./_build/default/test/recfun_census.exe FILE...
 * Without arguments it checks the shape classifier on three small inputs and
 * prints a tally. *)

open Core
open Ast
open Ast.LogicOld

let parse file =
  PCSP.Parser.from_smt2_file
    ~print:(fun _ -> ())
    ~inline:true ~skolem_pred:true file

let applied t =
  Set.Poly.filter_map (Term.fvar_apps_of t) ~f:(function
    | Term.FunApp (FVar (g, _, _), args, _) -> Some (g, args)
    | _ -> None)

(* the functions [g]'s body reaches through the environment, [g] excluded
   unless it is reached again *)
let reaches (fenv : FunEnv.t) g =
  let rec go seen = function
    | [] -> seen
    | h :: rest -> (
        match Map.Poly.find fenv h with
        | None -> go seen rest
        | Some (_, _, body, _, _) ->
            let next =
              Set.to_list
              @@ Set.Poly.filter_map (applied body) ~f:(fun (h', _) ->
                     if Set.mem seen h' then None else Some h')
            in
            go (Set.union seen (Set.Poly.of_list next)) (next @ rest))
  in
  go Set.Poly.empty [ g ]

let is_formal x = function
  | Term.Var (y, _, _) -> Ident.tvar_equal x y
  | _ -> false

(* a selector chain ending at the formal [x], or [seq.extract x ..] *)
let rec smaller_than x = function
  | Term.FunApp (T_dt.DTSel _, [ t ], _) -> is_formal x t || smaller_than x t
  | Term.FunApp (T_seq.SqExtract _, t :: _, _) -> is_formal x t
  | _ -> false

let structural name (params, _, body, _, _) =
  let self_calls =
    Set.to_list
    @@ Set.Poly.filter_map (applied body) ~f:(fun (g, args) ->
           if Ident.tvar_equal g name then Some args else None)
  in
  (not (List.is_empty self_calls))
  && List.existsi params ~f:(fun i (x, s) ->
         (T_dt.is_sdt s || T_seq.is_sseq s)
         && List.for_all self_calls ~f:(fun args ->
                match List.nth args i with
                | Some a -> smaller_than x a
                | None -> false))

let shape_of ~fenv ~counted name def =
  if not (Set.mem (reaches fenv name) name) then "nonrec"
  else if Map.Poly.mem counted name then "counted"
  else if structural name def then "structural"
  else "other"

let census file =
  LogicOld.init_fenv ();
  match parse file with
  | exception exn_ when not (Common.Timer.is_async exn_) ->
      printf "ERROR %s %s\n%!" file
        (String.tr ~target:'\n' ~replacement:' ' (Exn.to_string exn_))
  | pcsp ->
      let gfenv = LogicOld.get_fenv () in
      let params = PCSP.Problem.params_of pcsp in
      let pfenv = params.PCSP.Params.fenv in
      let fenv =
        Map.Poly.filter_keys
          (Map.Poly.fold pfenv ~init:gfenv ~f:(fun ~key ~data m ->
               Map.Poly.set m ~key ~data))
          ~f:(fun g -> not (Ident.is_size_fun_var g))
      in
      let counted = PCSP.RecFunGraph.counted_defs fenv in
      let shapes =
        Map.Poly.mapi fenv ~f:(fun ~key ~data -> shape_of ~fenv ~counted key data)
      in
      Map.Poly.iteri shapes ~f:(fun ~key ~data ->
          printf "DEF %s %s %s %b\n" file (Ident.name_of_tvar key) data
            (Map.Poly.mem pfenv key));
      let count s = Map.Poly.count shapes ~f:(String.equal s) in
      let recs =
        Map.Poly.key_set
        @@ Map.Poly.filter shapes ~f:(fun s -> not (String.equal s "nonrec"))
      in
      let counted_names = Map.Poly.key_set counted in
      let exi_senv = params.PCSP.Params.senv in
      let phis =
        if PCSP.Problem.is_raw pcsp then
          Set.to_list (PCSP.Problem.formulas_of ~full_clauses:false pcsp)
        else []
      in
      let tally names =
        List.fold phis ~init:(0, 0) ~f:(fun (u, f) (uni_senv, t) ->
            let phi = Logic.ExtTerm.to_old_fml exi_senv uni_senv t in
            let hits =
              Set.exists (Formula.fvar_apps_of phi) ~f:(function
                | Term.FunApp (FVar (g, _, _), _, _) -> Set.mem names g
                | _ -> false)
            in
            if not hits then (u, f)
            else if
              Set.exists (Logic.ExtTerm.fvs_of t) ~f:(Map.Poly.mem exi_senv)
            then (u + 1, f)
            else (u, f + 1))
      in
      let cu, cf = tally counted_names in
      let ru, rf = tally recs in
      let enc ~unknown_free_only =
        match PCSP.RecFunGraph.encode ~unknown_free_only pcsp with
        | _, added -> string_of_int (List.length added)
        | exception exn_ when not (Common.Timer.is_async exn_) -> "raised"
      in
      printf
        "FILE %s defs=%d counted=%d structural=%d other=%d nonrec=%d \
         constraints=%d raw=%b apply_counted_unk=%d apply_counted_free=%d \
         apply_rec_unk=%d apply_rec_free=%d enc_all=%s enc_free=%s\n%!"
        file (Map.Poly.length fenv) (count "counted") (count "structural")
        (count "other") (count "nonrec") (List.length phis)
        (PCSP.Problem.is_raw pcsp) cu cf ru rf
        (enc ~unknown_free_only:false)
        (enc ~unknown_free_only:true)

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n%!" name)
  else (
    incr bad;
    printf "FAIL %s\n%!" name)

let self_test () =
  let text =
    {|(set-logic HORN)
(declare-datatypes ((L 0)) (((nil) (cons (hd Int) (tl L)))))
(define-fun-rec cnt ((x Int) (k Int)) Int (ite (<= k 0) 0 (+ (cnt x (- k 1)) x)))
(define-fun-rec len ((l L)) Int (ite ((_ is nil) l) 0 (+ 1 (len (tl l)))))
(define-fun-rec sl ((s (Seq Int))) Int (ite (= (seq.len s) 0) 0 (+ (seq.nth s 0) (sl (seq.extract s 1 (- (seq.len s) 1))))))
(define-fun-rec fib ((k Int)) Int (ite (<= k 1) k (+ (fib (- k 1)) (fib (- k 2)))))
(declare-fun p (Int) Bool)
(assert (forall ((x Int)) (p x)))
(assert (forall ((x Int)) (=> (p x) (>= (cnt x 3) (* 3 x)))))
(assert (forall ((l L) (s (Seq Int))) (>= (+ (len l) (sl s) (fib 3)) (- 0 1000000))))
(assert (forall ((x Int)) (= (cnt x 2) (+ x x))))
(check-sat)
|}
  in
  let file = Filename_unix.temp_file "recfun_census" ".smt2" in
  Out_channel.write_all file ~data:text;
  let out =
    Exn.protect
      ~finally:(fun () -> Sys_unix.remove file)
      ~f:(fun () ->
        let buf = Buffer.create 1024 in
        (* capture by re-running the classifier directly *)
        LogicOld.init_fenv ();
        let pcsp = parse file in
        let fenv =
          Map.Poly.filter_keys
            (Map.Poly.fold (PCSP.Problem.params_of pcsp).PCSP.Params.fenv
             ~init:(LogicOld.get_fenv ()) ~f:(fun ~key ~data m ->
               Map.Poly.set m ~key ~data))
            ~f:(fun g -> not (Ident.is_size_fun_var g))
        in
        let counted = PCSP.RecFunGraph.counted_defs fenv in
        Map.Poly.iteri fenv ~f:(fun ~key ~data ->
            Buffer.add_string buf
              (sprintf "%s=%s;" (Ident.name_of_tvar key)
                 (shape_of ~fenv ~counted key data)));
        census file;
        Buffer.contents buf)
  in
  printf "shapes: %s\n" out;
  let has s = String.is_substring out ~substring:s in
  check "cnt is counted" (has "cnt=counted;");
  check "len is structural (selector)" (has "len=structural;");
  check "sl is structural (seq.extract)" (has "sl=structural;");
  check "fib is other (two calls, not counted)" (has "fib=other;")

let () =
  match List.tl_exn (Array.to_list (Sys.get_argv ())) with
  | [] ->
      self_test ();
      printf "recfun_census: %d ok, %d failed\n" !ok !bad;
      if !bad > 0 then exit 1
  | files -> List.iter files ~f:census
