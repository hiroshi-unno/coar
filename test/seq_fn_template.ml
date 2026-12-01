(* Does the function template for a sequence result (the FN template's
   [seq_result], then [seq_result_function_template]) keep its contract, and is it off unless
   asked for?

   A functional unknown whose result sort is [Seq E] arises from a skolemised
   existential over a sequence (a loop history a contract says exists).  With
   the switch off the function templates have no form for it and refuse, which
   the solver answers [unknown]; with it on, the template chooses among
   candidate results built from the arguments under learned conditions.

   Checked:
     (a) off: [gen_fn_predicate] without [seq_result] raises
         [No_function_template] for a [Seq Int] result;
     (b) on: the candidates are well-sorted terms of sort [Seq Int] whose free
         variables are arguments, at most [seq_max_candidates] of them (and at
         least one, even for a bound of 0), with at most [seq_concat_depth]
         concatenations each; [seq.empty], the sequence argument and the unit
         of the element argument are offered, and [s ++ seq.unit x] is the
         first concatenation;
     (c) a sequence or an element stored in a single-constructor datatype
         argument is reached through selectors, one stored in a datatype with
         two constructors is not, and prefixes [seq.extract s 0 n] are offered
         only when asked for;
     (d) on: the template is built, and every free variable of the predicate
         is an argument, the result or a template parameter;
     (e) the solver, on benchmarks/pfwnCSP/simple/fn_seq_result_concat_sat.smt2,
         answers sat with the switch and neither sat nor unsat without, and on
         its unsat twin answers unsat with the switch.
   Run from the repository root (the configuration and the benchmarks are read
   by relative path):
     dune build test/seq_fn_template.exe && ./_build/default/test/seq_fn_template.exe *)
open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    print_endline ("VIOLATION " ^ name))

let int = T_int.SInt
let sseq = T_seq.SSeq int
let s = Ident.Tvar "s"
let x = Ident.Tvar "x"
let n = Ident.Tvar "n"
let y = Ident.Tvar "y"
let vs = Term.mk_var s sseq
let vx = Term.mk_var x int

(* Pair = pair (Seq Int, Int): one constructor *)
let pair_dt =
  let conses =
    [
      Datatype.mk_cons "pairS"
        ~sels:[ Datatype.mk_sel "pfst" sseq; Datatype.mk_sel "psnd" int ];
    ]
  in
  Datatype.make "PairS" [ { (Datatype.mk_dt "PairS" []) with conses } ] Datatype.FDt

(* Opt = none | some (Seq Int): two constructors *)
let opt_dt =
  let conses =
    [
      Datatype.mk_cons "noneS";
      Datatype.mk_cons "someS" ~sels:[ Datatype.mk_sel "theS" sseq ];
    ]
  in
  Datatype.make "OptS" [ { (Datatype.mk_dt "OptS" []) with conses } ] Datatype.FDt

let () =
  List.iter [ pair_dt; opt_dt ] ~f:(fun dt ->
      update_dtenv @@ DTEnv.update_dt (get_dtenv ()) dt)

let tf_params : Templ.fun_tfp =
  {
    consts = [];
    terms = [];
    quals = [];
    shp = [ 1; 1 ];
    depth = 1;
    ext = 0;
    ubec = None;
    ubed = None;
    es = Set.Poly.empty;
    ubcc = None;
    ubcd = None;
    cs = Set.Poly.empty;
  }

let tf_sub_params : Templ.fun_tfsp =
  { lbec = None; lbcc = None; beec = None; becc = None; bxec = false; bxcc = false;
    spec = false; spcc = false; spmec = Templ.l1_box_min; spmcc = Templ.l1_box_min }

let print _ = ()

let cfg ?(depth = 1) ?(cap = 24) ?(prefixes = false) ?(cuts = false) () :
    Templ.seq_fun_tfp =
  {
    seq_concat_depth = depth;
    seq_max_candidates = cap;
    seq_selector_depth = 2;
    seq_prefixes = prefixes;
    seq_length_cuts = cuts;
  }

let rec concats = function
  | Term.FunApp (T_seq.SqConcat _, args, _) ->
      1 + List.sum (module Int) args ~f:concats
  | Term.FunApp (_, args, _) -> List.sum (module Int) args ~f:concats
  | _ -> 0

let rec extracts = function
  | Term.FunApp (T_seq.SqExtract _, args, _) ->
      1 + List.sum (module Int) args ~f:extracts
  | Term.FunApp (_, args, _) -> List.sum (module Int) args ~f:extracts
  | _ -> 0

let mem t ts = List.mem ts t ~equal:Stdlib.( = )
let params = [ (s, sseq); (x, int); (n, int) ]

(* (a) *)
let () =
  check "(a) off: a sequence result is refused"
    (match
       Templ.gen_fn_predicate ~print ~ignore_bool:true tf_params tf_sub_params
         (params @ [ (y, sseq) ])
     with
    | _ -> false
    | exception Templ.No_function_template _ -> true)

(* (b) *)
let () =
  let ps = Set.Poly.of_list (List.map params ~f:fst) in
  List.iter [ 0; 1; 2; 3 ] ~f:(fun depth ->
      List.iter [ 0; 1; 3; 8; 24; 100 ] ~f:(fun cap ->
          let cands =
            Templ.seq_candidates (cfg ~depth ~cap ()) ~terms:[] int params
          in
          let tag = sprintf "depth %d cap %d" depth cap in
          check ("(b) non-empty, " ^ tag) (not (List.is_empty cands));
          check ("(b) bound respected (atoms, concatenations), " ^ tag)
            (List.length cands <= 2 * max 1 cap);
          check ("(b) no duplicates, " ^ tag)
            (not (List.contains_dup cands ~compare:Stdlib.compare));
          List.iter cands ~f:(fun t ->
              check ("(b) sort Seq Int, " ^ tag)
                (Stdlib.( = ) (Term.sort_of t) sseq);
              check ("(b) over the arguments, " ^ tag)
                (Set.is_subset (Term.tvs_of t) ~of_:ps);
              check ("(b) concatenation depth, " ^ tag) (concats t <= depth))));
  let cands = Templ.seq_candidates (cfg ()) ~terms:[] int params in
  check "(b) the sequence argument is offered" (mem vs cands);
  check "(b) seq.empty is offered" (mem (T_seq.mk_empty int) cands);
  check "(b) the unit of the element argument is offered"
    (mem (T_seq.mk_unit int vx) cands);
  check "(b) s ++ seq.unit x is the first concatenation"
    (match List.find cands ~f:(fun t -> concats t > 0) with
    | Some t -> Stdlib.( = ) t (T_seq.mk_concat int vs (T_seq.mk_unit int vx))
    | None -> false);
  check "(b) depth 0 offers no concatenation"
    (List.for_all ~f:(fun t -> concats t = 0)
       (Templ.seq_candidates (cfg ~depth:0 ()) ~terms:[] int params));
  check "(b) depth 2 offers a two-concatenation candidate"
    (List.exists ~f:(fun t -> concats t = 2)
       (Templ.seq_candidates (cfg ~depth:2 ~cap:200 ()) ~terms:[] int params))

(* (c) *)
let () =
  let p = Ident.Tvar "p" and o = Ident.Tvar "o" in
  let sp = T_dt.SDT pair_dt and so = T_dt.SDT opt_dt in
  let vp = Term.mk_var p sp in
  let cands =
    Templ.seq_candidates (cfg ()) ~terms:[] int [ (p, sp); (o, so) ]
  in
  let fst_p = T_dt.mk_sel pair_dt "pfst" vp in
  let snd_p = T_dt.mk_sel pair_dt "psnd" vp in
  check "(c) a sequence in a one-constructor datatype is reached"
    (mem fst_p cands);
  check "(c) an element in a one-constructor datatype is reached"
    (mem (T_seq.mk_unit int snd_p) cands);
  check "(c) a two-constructor datatype is not entered"
    (List.for_all cands ~f:(fun t ->
         not (Set.mem (Term.tvs_of t) o)));
  check "(c) no prefix unless asked for"
    (List.for_all ~f:(fun t -> extracts t = 0)
       (Templ.seq_candidates (cfg ()) ~terms:[] int params));
  let pre =
    Templ.seq_candidates (cfg ~depth:0 ~prefixes:true ()) ~terms:[] int params
  in
  check "(c) prefixes at each integer argument when asked for"
    (mem (T_seq.mk_extract int vs (T_int.zero ()) vx) pre
    && mem (T_seq.mk_extract int vs (T_int.zero ()) (Term.mk_var n int)) pre)

(* (c2) the concatenation budget and the length cuts *)
let () =
  let t = Ident.Tvar "t" and h = Ident.Tvar "h" in
  let vt = Term.mk_var t sseq and vh = Term.mk_var h sseq in
  let elems = List.init 30 ~f:(fun i -> (Ident.Tvar (sprintf "e%d" i), int)) in
  let ps = [ (s, sseq); (t, sseq) ] @ elems in
  let cands = Templ.seq_candidates (cfg ()) ~terms:[] int ps in
  check "(c2) s ++ t survives thirty units filling the atoms"
    (mem (T_seq.mk_concat int vs vt) cands);
  check "(c2) no length cut unless asked for"
    (List.for_all cands ~f:(fun t -> extracts t = 0));
  let ps = [ (s, sseq); (h, sseq); (t, sseq) ] @ elems in
  let cands = Templ.seq_candidates (cfg ~cuts:true ()) ~terms:[] int ps in
  let len u = T_seq.mk_len int u in
  let suffix u l = T_seq.mk_extract int u (T_int.mk_sub (len u) l) l in
  check "(c2) bound respected with cuts" (List.length cands <= 3 * 24);
  check "(c2) no duplicates with cuts"
    (not (List.contains_dup cands ~compare:Stdlib.compare));
  check "(c2) the prefix of h at |s| is offered"
    (mem (T_seq.mk_extract int vh (T_int.zero ()) (len vs)) cands);
  check "(c2) the suffix of h of length |t| is offered"
    (mem (suffix vh (len vt)) cands);
  check "(c2) s ++ (suffix of h of length |t|) is offered"
    (mem (T_seq.mk_concat int vs (suffix vh (len vt))) cands)

(* (d) *)
let () =
  let all = params @ [ (y, sseq) ] in
  match
    Templ.gen_fn_predicate ~print ~ignore_bool:true ~seq_result:(cfg ())
      tf_params tf_sub_params all
  with
  | t ->
      let allowed =
        Set.union
          (Set.Poly.of_list (List.map all ~f:fst))
          (Map.Poly.key_set t.templ_params)
      in
      check "(d) the template mentions only arguments, the result and parameters"
        (Set.is_subset (Formula.tvs_of t.pred) ~of_:allowed)
  | exception e ->
      check ("(d) the template is built: " ^ Exn.to_string e) false

(* (e) *)
let solver ~on =
  let path = "config/solver/pcsat.json" in
  (* every ["Filename", p] node inlined, so that the FN template's own
     configuration can be changed in place *)
  let rec inline = function
    | `List [ `String "Filename"; `String p ] ->
        `List [ `String "Instance"; inline (Yojson.Safe.from_file p) ]
    | `Assoc kvs -> `Assoc (List.map kvs ~f:(fun (k, v) -> (k, inline v)))
    | `List vs -> `List (List.map vs ~f:inline)
    | j -> j
  in
  let hits = ref 0 in
  (* the FN template's object is the first object below the key
     [fn_predicate_template] (its value is ["FN", ["Instance", {...}]]); it is
     found by position, not by a key it states, since a config file states only
     the fields that differ from their defaults and may state none *)
  let rec set ~under = function
    | `Assoc kvs when under ->
        incr hits;
        `Assoc
          (( "seq_result",
             if on then `List [ `String "Candidates"; `Assoc [] ]
             else `List [ `String "Off" ] )
          :: List.filter kvs ~f:(fun (k, _) -> not (String.equal k "seq_result")))
    | `Assoc kvs ->
        `Assoc
          (List.map kvs ~f:(fun (k, v) ->
               (k, set ~under:(String.equal k "fn_predicate_template") v)))
    | `List vs -> `List (List.map vs ~f:(set ~under))
    | j -> j
  in
  let json = set ~under:false (inline (Yojson.Safe.from_file path)) in
  check "(e) the FN template's configuration is found once" (!hits = 1);
  let cfg =
    match json with
    | `List [ `String _; obj ] -> (
        match PCSat.Config.of_yojson obj with
        | Ok cfg -> Or_error.ok_exn (PCSat.Config.instantiate_ext_files cfg)
        | Error msg -> failwith msg)
    | _ -> failwith (path ^ ": not a [name, config] pair")
  in
  PCSat.Solver.make cfg

let solve ~on file =
  let (module S : PCSat.Solver.SolverType) = solver ~on in
  let pcsp =
    PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true
      ~skolem_pred:true file
  in
  match S.solve ~filename:(Some file) pcsp with
  | Ok (PCSP.Problem.Sat _, _) -> `Sat
  | Ok (PCSP.Problem.Unsat _, _) -> `Unsat
  | Ok _ -> `Other
  | Error _ -> `Other
  | exception PCSP.Problem.NoTemplate _ -> `Other

let () =
  let sat_file = "benchmarks/pfwnCSP/simple/fn_seq_result_concat_sat.smt2" in
  let unsat_file =
    "benchmarks/pfwnCSP/simple/fn_seq_result_concat_unsat.smt2"
  in
  check "(e) off: the sat file is neither sat nor unsat"
    (match solve ~on:false sat_file with `Other -> true | _ -> false);
  check "(e) on: the sat file is sat"
    (match solve ~on:true sat_file with `Sat -> true | _ -> false);
  check "(e) on: the unsat twin is unsat"
    (match solve ~on:true unsat_file with `Unsat -> true | _ -> false)

let () =
  printf "seq_fn_template: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
