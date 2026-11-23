(* Does PCSat's linear-programming candidate for a well-founded unknown keep
   its contract, and did moving MuStrat's ranking constructions into PCSat's
   common library leave MuStrat's answers as they were?

   - The candidate [PCSatCommon.WfLp.candidate] builds from a set of unit
     positive examples -- ground pairs and parametric regions -- contains
     every example's region: for each example, Z3 proves
     [forall p. cond(p) => W(s(p), t(p))] valid with the candidate for [W].
   - A parametric example whose guard fixes its parameter is the same demand
     as the ground pair it fixes: the construction answers alike on the two
     forms.
   - A mutant that reads a region without its parameters' columns (so the
     multipliers need not cancel them, and the containment it states is of
     another set) is caught: its candidate misses some example.
   - The moved [RankingCheck] in its integer form builds, for rows of two
     states, the very constraints the frozen copy built (compared with the
     fresh names numbered by first occurrence), reads regions to the same
     rows, and gives the same outcome (a ranking of the same depth, or none)
     on random point sets.  The components themselves are a Z3 model, which
     moves with the fresh names of the question; how often they differ is
     printed beside how often two calls of the frozen copy differ.
   - The rational form ([~rational:true]) answers wherever the integer form
     does, and its components rank every pair.  Both forms are timed.

   With WF_LP_REPLAY=<file> it instead replays the question sets a run dumped
   under COAR_DUMP_LEX_RANKING, timing the integer and the rational forms of
   each, and checks nothing.

   No benchmark states this: the examples are what a run accumulates. *)

open Core
open Common.Ext
open Ast
open Ast.LogicOld
module R = PCSatCommon.RankingCheck
let wf_region_state = PCSatCommon.WfRegion.create ()
module Old = Wf_lp_reference_ranking

let fails = ref 0
let oks = ref 0

let check name b =
  if b then incr oks
  else (
    incr fails;
    printf "FAIL %s\n%!" name)

let ivar n = (Ident.Tvar n, T_int.SInt)
let var (v, s) = Term.mk_var v s
let i k = T_int.mk_int (Z.of_int k)
let names pre k = List.init k ~f:(fun j -> ivar (sprintf "%s%d" pre (j + 1)))

(* the printed formula with every fresh name of the ranking constructions
   numbered by its first occurrence *)
let normalise str =
  let tbl = Hashtbl.create (module String) in
  let buf = Buffer.create (String.length str) in
  let len = String.length str in
  let rec go pos =
    if pos >= len then ()
    else
      let prefix =
        List.find [ "RL_"; "RX_"; "RN_"; "RC_"; "RP_" ] ~f:(fun p ->
            String.is_substring_at str ~pos ~substring:p)
      in
      match prefix with
      | Some p ->
          let stop = ref (pos + String.length p) in
          while !stop < len && not (Char.is_whitespace str.[!stop] || Char.equal str.[!stop] ')') do
            incr stop
          done;
          let name = String.sub str ~pos ~len:(!stop - pos) in
          let k =
            Hashtbl.find_or_add tbl name ~default:(fun () -> Hashtbl.length tbl)
          in
          Buffer.add_string buf (sprintf "#%d" k);
          go !stop
      | None ->
          Buffer.add_char buf str.[pos];
          go (pos + 1)
  in
  go 0;
  Buffer.contents buf

let point_rows_new gx gy (a, b) =
  R.region_rows gx gy
    (Formula.and_of (List.map2_exn (gx @ gy) (a @ b) ~f:(fun v k -> Formula.eq (var v) (i k))))

let point_rows_old gx gy (a, b) =
  Old.region_rows gx gy
    (Formula.and_of (List.map2_exn (gx @ gy) (a @ b) ~f:(fun v k -> Formula.eq (var v) (i k))))

let holds gx gy fs (a, b) =
  Formula.is_true @@ Evaluator.simplify
  @@ Formula.subst
       (Map.Poly.of_alist_exn (List.map2_exn (gx @ gy) (a @ b) ~f:(fun (v, _) k -> (v, i k))))
       (R.template_order (List.map gx ~f:var) (List.map gy ~f:var) fs)

let now () = Common.PhaseTime.now ()

let timed r f =
  let t = now () in
  let v = f () in
  r := !r +. (now () -. t);
  v

(* ---------------------------------------------------------------- replay *)

let replay file =
  let parse_rows str =
    String.split str ~on:';'
    |> List.map ~f:String.strip
    |> List.map ~f:(fun region ->
           String.split region ~on:' '
           |> List.filter ~f:(fun s -> not (String.is_empty s))
           |> List.map ~f:(fun row ->
                  match String.lsplit2 row ~on:':' with
                  | Some (ks, b) ->
                      ( List.map (String.split ks ~on:',') ~f:Z.of_string,
                        Z.of_string b )
                  | None -> failwith ("bad row " ^ row)))
  in
  let lines = In_channel.read_lines file in
  let ti = ref 0. and tr = ref 0. and tif = ref 0. and trf = ref 0. in
  let agree = ref 0 and differ = ref 0 in
  List.iteri lines ~f:(fun k line ->
      match String.lsplit2 line ~on:'|' with
      | None -> ()
      | Some (head, body) -> (
          match String.split (String.strip head) ~on:' ' with
          | [ n; depth; bound; direct ] ->
              let n = Int.of_string n and depth = Int.of_string depth in
              let coef_bound = if String.equal bound "-" then None else Some (Z.of_string bound) in
              let direct_points = Bool.of_string direct in
              let rows = if String.is_empty (String.strip body) then [] else parse_rows body in
              let run ~rational ~direct_points r =
                timed r (fun () ->
                    R.lex_ranking ~timeout_ms:60000 ~rational ?coef_bound ~direct_points ~depth ~n rows)
              in
              let t0i = !ti and t0r = !tr in
              let a = run ~rational:false ~direct_points ti in
              let b = run ~rational:true ~direct_points tr in
              (* the Farkas statement for every region, as before direct points *)
              let af = run ~rational:false ~direct_points:false tif in
              let bf = run ~rational:true ~direct_points:false trf in
              let len = Option.map ~f:List.length in
              if Stdlib.( = ) (len a) (len b) then incr agree else incr differ;
              printf
                "q%d n=%d regions=%d bound=%s direct=%b: int %.3f s (%s), rational %.3f s (%s); \
                 Farkas form: int %s, rational %s\n%!"
                k n (List.length rows) bound direct_points (!ti -. t0i)
                (match len a with None -> "none" | Some d -> sprintf "%d comp" d)
                (!tr -. t0r)
                (match len b with None -> "none" | Some d -> sprintf "%d comp" d)
                (match len af with None -> "none" | Some d -> sprintf "%d comp" d)
                (match len bf with None -> "none" | Some d -> sprintf "%d comp" d)
          | _ -> ()));
  printf
    "replay: %d question sets; as dumped: int %.2f s, rational %.2f s; Farkas form: int %.2f s, \
     rational %.2f s; same component count %d, different %d\nDONE\n"
    (List.length lines) !ti !tr !tif !trf !agree !differ

(* With WF_LP_REPLAY_PROD=<file>: each dumped question set asked as MuStrat's
   chain-pair lexicographic candidate asks it under config/solver/mustrat.json
   (a set dumped with coefficient bound 1: the integer form, constant rung 1;
   one dumped without: the rational form, no rung; 1000 ms a question), once
   as it is and once with [~level_refutation], printing for each the
   components found and the seconds taken, and whether the two agree.  The
   refutation only skips questions that would all be unsat, so a difference
   is a question undecided within its budget in one of the two. *)
let replay_prod file =
  let parse_rows str =
    String.split str ~on:';'
    |> List.map ~f:String.strip
    |> List.map ~f:(fun region ->
           String.split region ~on:' '
           |> List.filter ~f:(fun s -> not (String.is_empty s))
           |> List.map ~f:(fun row ->
                  match String.lsplit2 row ~on:':' with
                  | Some (ks, b) ->
                      ( List.map (String.split ks ~on:',') ~f:Z.of_string,
                        Z.of_string b )
                  | None -> failwith ("bad row " ^ row)))
  in
  let only = Option.map (Sys.getenv "WF_LP_REPLAY_ONLY") ~f:Int.of_string in
  let lines = In_channel.read_lines file in
  let same = ref 0 and differ = ref 0 and t_seq = ref 0. and t_bis = ref 0. in
  List.iteri lines ~f:(fun k line ->
      match String.lsplit2 line ~on:'|' with
      | None -> ()
      | Some _ when Option.exists only ~f:(fun j -> j <> k + 1) -> ()
      | Some (head, body) -> (
          match String.split (String.strip head) ~on:' ' with
          | [ n; depth; bound; direct ] ->
              let n = Int.of_string n and depth = Int.of_string depth in
              let unit = not (String.equal bound "-") in
              let direct_points = Bool.of_string direct in
              let rows = if String.is_empty (String.strip body) then [] else parse_rows body in
              let run level_refutation =
                let t0 = Common.PhaseTime.now () in
                let r =
                  if unit then
                    R.lex_ranking ~timeout_ms:1000 ~coef_bound:Z.one
                      ~const_first:[ Z.one ] ~direct_points ~level_refutation
                      ~depth ~n rows
                  else
                    R.lex_ranking ~timeout_ms:1000 ~rational:true ~direct_points
                      ~level_refutation ~depth ~n rows
                in
                (r, Common.PhaseTime.now () -. t0)
              in
              let str = function None -> "none" | Some fs -> R.str_of_components fs in
              (* WF_LP_REPLAY_ARM_ONLY: the arm alone, for a set whose
                 construction as it is takes longer than the replay may *)
              let a, ta =
                match Sys.getenv "WF_LP_REPLAY_ARM_ONLY" with
                | Some _ -> (None, 0.)
                | None -> run false
              in
              let b, tb = run true in
              t_seq := !t_seq +. ta;
              t_bis := !t_bis +. tb;
              let eq = String.equal (str a) (str b) in
              if eq then incr same else incr differ;
              printf "q%d n=%d regions=%d bound=%s: base %.3f s %s; arm %.3f s %s; %s\n%!"
                (k + 1) n (List.length rows) bound ta (str a) tb (str b)
                (if eq then "same" else "DIFFER")
          | _ -> ()));
  printf "replay-prod: %d sets; base %.2f s, arm %.2f s; same %d, differ %d\nDONE\n"
    (List.length lines) !t_seq !t_bis !same !differ

(* -------------------------------------------------------- the candidate *)

let wvar = Ident.Pvar "W"

(* a parametric unit positive example of [W]: one integer parameter [p] with
   [lo <= p <= hi], source [a + c p], target [b + d p] *)
let pex ~n (lo, hi) (a, c) (b, d) =
  let p = (Ident.Tvar "$p", T_int.SInt) in
  let pt = var p in
  let lin base coef = T_int.mk_add (i base) (T_int.mk_mul (i coef) pt) in
  let args = List.map2_exn a c ~f:lin @ List.map2_exn b d ~f:lin in
  let cond = Formula.and_of [ Formula.geq pt (i lo); Formula.leq pt (i hi) ] in
  ExClause.mk_unit_pos
    (ExAtom.mk_ppapp
       (Map.Poly.singleton (fst p) (snd p), cond)
       wvar (List.init (2 * n) ~f:(fun _ -> T_int.SInt)) args)

let ground ~n (a, b) =
  ExClause.mk_unit_pos
    (ExAtom.mk_papp wvar (List.init (2 * n) ~f:(fun _ -> T_int.SInt)) (List.map (a @ b) ~f:i))

(* whether the lambda [lam] satisfies the unit positive example [cl], by Z3 *)
let satisfies lam (cl : ExClause.t) =
  match Set.to_list cl.positive with
  | [ atom ] -> (
      let params, body = Logic.Term.let_lam lam in
      let body =
        Logic.ExtTerm.to_old_fml Map.Poly.empty (Map.Poly.of_alist_exn params) body
      in
      let args = Option.value_exn (ExAtom.args_of atom) in
      let inst =
        Formula.subst
          (Map.Poly.of_alist_exn (List.map2_exn params args ~f:(fun (v, _) t -> (v, t))))
          body
      in
      let phi =
        match atom with
        | ExAtom.PPApp ((_, cond), _) -> Formula.mk_imply cond inst
        | _ -> inst
      in
      match Z3Smt.Z3interface.check_valid ~id:None (get_fenv ()) phi with
      | `Valid -> true
      | _ -> false)
  | _ -> false

let candidate ?(rational = true) ?(mixed = true) ~n examples =
  PCSatCommon.WfLp.candidate wf_region_state ~timeout_ms:5000 ~rational ~mixed
    ~depth:3 ~unit_first:true
    ~direct_points:true
    ~sorts:(List.init (2 * n) ~f:(fun _ -> T_int.SInt))
    wvar (Set.Poly.of_list examples)

let () =
  match (Sys.getenv "WF_LP_REPLAY", Sys.getenv "WF_LP_REPLAY_PROD") with
  | _, Some file when not (String.is_empty file) -> replay_prod file
  | Some file, _ when not (String.is_empty file) -> replay file
  | _ ->
      let st = Random.State.make [| 20261016 |] in
      (* ---- the candidate contains every example it was built from *)
      let built = ref 0 and none = ref 0 and mutant_caught = ref 0 in
      for trial = 1 to 30 do
        let n = 2 + Random.State.int st 2 in
        let m = 2 + Random.State.int st 4 in
        let small () = Random.State.int st 7 - 3 in
        let examples =
          List.init m ~f:(fun k ->
              (* the first position falls along the examples, so that a
                 ranking usually exists *)
              let a = (10 * (m - k)) :: List.init (n - 1) ~f:(fun _ -> small ())
              and b = (10 * (m - k) - 1 - Random.State.int st 3) :: List.init (n - 1) ~f:(fun _ -> small ()) in
              if Random.State.bool st then ground ~n (a, b)
              else
                let c = 0 :: List.init (n - 1) ~f:(fun _ -> small ())
                and d = 0 :: List.init (n - 1) ~f:(fun _ -> small ()) in
                pex ~n (0, 1 + Random.State.int st 4) (a, c) (b, d))
        in
        let tag = sprintf "trial %d (n %d, %d examples)" trial n m in
        (match candidate ~n examples with
        | PCSatCommon.WfLp.Candidate (lam, _, _) ->
            incr built;
            List.iteri examples ~f:(fun k e ->
                check (sprintf "%s: the candidate satisfies example %d" tag k) (satisfies lam e))
        | PCSatCommon.WfLp.No_ranking -> incr none
        | PCSatCommon.WfLp.Not_applicable r -> check (tag ^ ": applicable (" ^ r ^ ")") false);
        (* the mutant: rows read without the parameters' columns *)
        let xs = names "mx" n and ys = names "my" n in
        let p = ivar "$p" in
        let mutant_rows =
          List.filter_map examples ~f:(fun (cl : ExClause.t) ->
              let atom = Set.choose_exn cl.positive in
              let args = Option.value_exn (ExAtom.args_of atom) in
              let cond, params =
                match atom with
                | ExAtom.PPApp ((_, cond), _) -> (cond, [ p ])
                | _ -> (Formula.mk_true (), [])
              in
              let region =
                Formula.and_of
                  (cond :: List.map2_exn (xs @ ys) args ~f:(fun v t -> Formula.eq (var v) t))
              in
              Option.map (R.region_rows_over (xs @ ys @ params) region) ~f:(fun rows ->
                  List.map rows ~f:(fun (ks, b) -> (List.take ks (2 * n), b))))
        in
        match R.lex_ranking ~timeout_ms:5000 ~depth:3 ~n mutant_rows with
        | Some fs ->
            let phi = R.template_order (List.map xs ~f:var) (List.map ys ~f:var) fs in
            let lam =
              Logic.Term.mk_lambda (Logic.of_old_sort_env_list (xs @ ys))
                (Logic.ExtTerm.of_old_formula phi)
            in
            if not (List.for_all examples ~f:(satisfies lam)) then incr mutant_caught
        | None -> ()
      done;
      check "some trial builds a candidate" (!built > 0);
      check "the mutant that drops the parameters' columns is caught" (!mutant_caught > 0);
      printf "candidate: %d built, %d without a ranking; mutant caught in %d trial(s)\n" !built !none
        !mutant_caught;
      (* ---- a region fixing its parameter is the ground pair it fixes *)
      for trial = 1 to 20 do
        let n = 2 in
        let m = 2 + Random.State.int st 4 in
        let pairs =
          List.init m ~f:(fun _ ->
              (List.init n ~f:(fun _ -> Random.State.int st 9 - 4), List.init n ~f:(fun _ -> Random.State.int st 9 - 4)))
        in
        let as_ground = List.map pairs ~f:(ground ~n) in
        let as_regions =
          List.map pairs ~f:(fun (a, b) ->
              let k = Random.State.int st 5 in
              (* p = k, source a + 0 p, target b + 0 p, except one position
                 written as (a_1 - k) + p *)
              let c = 1 :: List.init (n - 1) ~f:(fun _ -> 0) in
              let a' = (List.hd_exn a - k) :: List.tl_exn a in
              pex ~n (k, k) (a', c) (b, List.init n ~f:(fun _ -> 0)))
        in
        let kind = function
          | PCSatCommon.WfLp.Candidate _ -> "candidate"
          | No_ranking -> "none"
          | Not_applicable r -> "n/a " ^ r
        in
        let g = candidate ~mixed:false ~n as_ground and r = candidate ~mixed:false ~n as_regions in
        check
          (sprintf "fixed region %d: the region and the point answer alike (%s, %s)" trial (kind g)
             (kind r))
          (String.equal (kind g) (kind r))
      done;
      (* ---- the move: the integer form is the frozen copy's *)
      let disagree = ref 0 and exact_differ = ref 0 and control_differ = ref 0 in
      let t_int = ref 0. and t_rat = ref 0. in
      let rat_more = ref 0 and int_more = ref 0 in
      for trial = 1 to 40 do
        let n = 2 + Random.State.int st 2 in
        let m = 3 + Random.State.int st 8 in
        let gx = names "qx" n and gy = names "qy" n in
        let state () = List.init n ~f:(fun _ -> Random.State.int st 9 - 4) in
        let pairs =
          if trial % 2 = 0 then
            List.init m ~f:(fun k ->
                let a = state () and b = state () in
                ((m - k) :: List.tl_exn a, (m - k - 1 - Random.State.int st 2) :: List.tl_exn b))
          else List.init m ~f:(fun _ -> (state (), state ()))
        in
        let rows = List.filter_map pairs ~f:(point_rows_new gx gy) in
        let rows_old = List.filter_map pairs ~f:(point_rows_old gx gy) in
        let tag = sprintf "move trial %d" trial in
        check (tag ^ ": the regions read to the same rows") (Stdlib.( = ) rows rows_old);
        (* a non-point region too: a strict comparison and a combination *)
        let region =
          Formula.and_of
            [
              Formula.lt (var (List.hd_exn gy)) (var (List.hd_exn gx));
              Formula.geq (T_int.mk_add (var (List.hd_exn gx)) (var (List.last_exn gy))) (i 0);
            ]
        in
        check (tag ^ ": a region reads to the same rows")
          (Stdlib.( = ) (R.region_rows gx gy region) (Old.region_rows gx gy region));
        (* the Farkas constraints, fresh names aside *)
        let a col = T_int.mk_int (Z.of_int (col - n)) in
        let str phis = normalise (String.concat ~sep:" & " (List.map phis ~f:Formula.str_of)) in
        List.iter rows ~f:(fun r ->
            check (tag ^ ": the same Farkas constraints")
              (String.equal
                 (str (R.farkas_rows ~n r a (i 3)))
                 (str (Old.farkas_rows ~n r a (i 3))));
            check (tag ^ ": the same direct constraint")
              (String.equal
                 (str (R.farkas_rows ~direct_points:true ~n r a (i 3)))
                 (str (Old.farkas_rows ~direct_points:true ~n r a (i 3)))));
        List.iter [ None; Some Z.one ] ~f:(fun coef_bound ->
            List.iter [ false; true ] ~f:(fun direct_points ->
                let nw = R.lex_ranking ~timeout_ms:5000 ?coef_bound ~direct_points ~depth:3 ~n rows in
                let od = Old.lex_ranking ~timeout_ms:5000 ?coef_bound ~direct_points ~depth:3 ~n rows in
                let od2 = Old.lex_ranking ~timeout_ms:5000 ?coef_bound ~direct_points ~depth:3 ~n rows in
                let len = Option.map ~f:List.length in
                (* the components are a model's, and Z3's model moves with
                   the fresh names the questions use (which differ between
                   any two calls); what the move must keep is the outcome *)
                if not (Stdlib.( = ) (len nw) (len od)) then incr disagree;
                if not (Stdlib.( = ) nw od) then incr exact_differ;
                if not (Stdlib.( = ) od2 od) then incr control_differ;
                Option.iter nw ~f:(fun fs ->
                    check (tag ^ ": the moved construction's components rank every pair")
                      (List.for_all pairs ~f:(holds gx gy fs)))));
        let is_int _ = true in
        if
          not
            (Stdlib.( = )
               (Option.is_some (R.piecewise_ranking ~timeout_ms:5000 ~n ~is_int rows))
               (Option.is_some (Old.piecewise_ranking ~timeout_ms:5000 ~n ~is_int rows)))
        then incr disagree;
        (* the rational form *)
        let ri = timed t_int (fun () -> R.lex_ranking ~timeout_ms:5000 ~depth:3 ~n rows) in
        let rr = timed t_rat (fun () -> R.lex_ranking ~timeout_ms:5000 ~rational:true ~depth:3 ~n rows) in
        (match (ri, rr) with
        | Some _, None -> incr int_more
        | None, Some _ -> incr rat_more
        | _ -> ());
        Option.iter rr ~f:(fun fs ->
            check (tag ^ ": the rational form's components rank every pair")
              (List.for_all pairs ~f:(holds gx gy fs)))
      done;
      check
        (sprintf "the moved constructions answer as the frozen copy (%d difference(s))" !disagree)
        (!disagree = 0);
      check
        (sprintf "the rational form answers wherever the integer form does (%d not)" !int_more)
        (!int_more = 0);
      printf
        "move: %d outcome difference(s) from the frozen copy (components differing %d times, and \
         %d times between two calls of the frozen copy itself); 40 point sets: integer %.2f s, \
         rational %.2f s (rational only %d, integer only %d)\n"
        !disagree !exact_differ !control_differ !t_int !t_rat !rat_more !int_more;
      printf "%d ok, %d violations\n" !oks !fails;
      if !fails > 0 then exit 1
