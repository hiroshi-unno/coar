(* Does [Z3interface.int_to_bv_twins_subst] (behind [set_int_to_bv_twins],
   with [set_int_to_bv_range]) keep its contract?

   The rewrite names each integer the top-level conjuncts bound to [[0, 2^n)]
   by a bit-vector (with the link [key = ubv_to_int kb]), adds a bit-vector
   twin of every top-level integer literal that reads such a key or a word,
   and replaces [int_to_bv m t] by the low [m] bits of [t]'s translation.
   Checked here:
   (a) the ground core of a bit set's final-word clear -- a bit index [i mod
       64] below a shift [r = d mod 64], read from a word masked by [m] with
       [m + 1 = 2^r] -- is answered [unsat] within 5 s with the switch on (it
       is left undecided at 5 s with it off, which is reported, not asserted);
       a satisfiable twin of it (the index NOT below the shift) is answered
       [sat] with a model satisfying the original;
   (b) on random formulas over two integers read through [int_to_bv 8] (bare,
       in sums and differences, under [div]/[mod] by 3 and 4 of a non-negative
       or a signed operand, Euclidean, and a truncated [mod]: the modes the
       conversion to Z3 accepts) and
       in linear
       atoms, with bounds present or not, the answer is the same with the
       switch off and on (the range rewrite on both times), and every model
       given with it on satisfies the formula with every switch off;
   (c) what is not translated: an unbounded variable, a bound above [2^n], a
       ceiling [div], a key mentioning a bound variable -- each keeps its
       [int_to_bv];
   (d) with SMT-LIB files on the command line (negations of validity
       questions, as the ladder's dump writes them), each is asked with the
       switch off and on and through its words ([check_valid_by_words]) at
       [TWINS_MS] (default 10000) milliseconds and the answers and times
       printed: an instrument, asserting only that the words never prove
       what a model refutes.

   Build and run with
     dune build test/int_to_bv_twins.exe && ./_build/default/test/int_to_bv_twins.exe [FILE...] *)
open Core
open Ast
open Ast.LogicOld
module Zi = Z3Smt.Z3interface

let ok = ref 0
let bad = ref 0

let check name b =
  if b then incr ok
  else (
    incr bad;
    printf "VIOLATION: %s\n" name)

let fenv () = get_fenv ()
let x = Ident.Tvar "x"
let y = Ident.Tvar "y"
let v t = Term.mk_var t T_int.SInt
let i n = T_int.mk_int (Z.of_int n)
let zi z = T_int.mk_int z
let bv n t = T_irb.mk_int_to_bv ~size:(Some n) t
let ubv n t = T_irb.mk_bv_to_int ~size:(Some n) ~signed:(Some false) t
let geq a b = Formula.mk_atom (T_int.mk_geq a b)
let lt a b = Formula.mk_atom (T_int.mk_lt a b)
let eq a b = Formula.eq a b

let answer ?(ms = 10000) phis =
  match Zi.check_sat ~timeout:(Some ms) ~id:None (fenv ()) phis with
  | `Sat m -> `Sat m
  | `Unsat -> `Unsat
  | _ -> `Other

let timed f =
  let t0 = Time_float.now () in
  let r = f () in
  (r, Time_float.Span.to_sec (Time_float.diff (Time_float.now ()) t0))

let with_switches ~twins f =
  Zi.set_int_to_bv_range true;
  Zi.set_int_to_bv_twins twins;
  Exn.protect ~f ~finally:(fun () ->
      Zi.set_int_to_bv_twins false;
      Zi.set_int_to_bv_range false)

(* [model] substituted into [phis] (only the names in [vars]), asked with every
   switch off *)
let satisfies vars phis model =
  let sub =
    Map.Poly.of_alist_reduce ~f:(fun a _ -> a)
    @@ List.filter_map model ~f:(fun ((z, _), t) ->
           match t with
           | Some t when List.mem vars z ~equal:Ident.tvar_equal -> Some (z, t)
           | _ -> None)
  in
  match answer (List.map phis ~f:(Formula.subst sub)) with
  | `Sat _ -> true
  | _ -> false

(* the ground core: [k = x4 mod 64], [r = d mod 64 > 0], [x4 div 64] the last
   word of [(d + 63) div 64] words, [m + 1 = 2^r] as a word; bit [k] of [w]
   and of [w & m] differ.  [below] false drops [x4 < d], which makes it
   satisfiable (the index may then lie at or above the shift). *)
let core ~below =
  let w = Ident.Tvar "w" and x4 = Ident.Tvar "x4" and d = Ident.Tvar "d" in
  let r = Ident.Tvar "r" and m = Ident.Tvar "m" and l = Ident.Tvar "l" in
  let two64 = Z.shift_left Z.one 64 in
  let rng z = [ geq (v z) (i 0); lt (v z) (zi two64) ] in
  let b64 = T_bv.mk_bvnum ~size:(Some 64) in
  let bitk t =
    T_bv.mk_bvand ~size:(Some 64)
      (T_bv.mk_bvlshr ~size:(Some 64) t
         (bv 64 (T_int.mk_rem Value.Euclidean (v x4) (i 64))))
      (b64 Z.one)
  in
  let mask_eq =
    eq
      (T_int.mk_add (v m) (i 1))
      (ubv 64
         (T_bv.mk_bvshl ~size:(Some 64) (b64 Z.one)
            (T_bv.mk_bvand ~size:(Some 64) (bv 64 (v r)) (b64 (Z.of_int 63)))))
  in
  let phis =
    List.concat_map [ w; x4; d; r; m; l ] ~f:rng
    @ (if below then [ lt (v x4) (v d) ] else [])
    @ [
        eq (v r) (T_int.mk_rem Value.Euclidean (v d) (i 64));
        Formula.mk_atom (T_int.mk_gt (v r) (i 0));
        eq (v l) (T_int.mk_div Value.Euclidean (T_int.mk_add (v d) (i 63)) (i 64));
        eq (T_int.mk_div Value.Euclidean (v x4) (i 64)) (T_int.mk_sub (v l) (i 1));
        mask_eq;
        Formula.mk_neg
          (eq (bitk (bv 64 (v w)))
             (bitk (T_bv.mk_bvand ~size:(Some 64) (bv 64 (v w)) (bv 64 (v m)))));
      ]
  in
  (phis, [ w; x4; d; r; m; l ])

let part_a () =
  let phis, _ = core ~below:true in
  if Option.is_some (Sys.getenv "TWINS_PRINT") then (
    Zi.set_int_to_bv_twins true;
    let phis', _ = Zi.int_to_bv_range_subst phis in
    Zi.set_int_to_bv_twins false;
    List.iter phis' ~f:(fun p -> printf "  %s\n" (Formula.str_of p)));
  let off, t_off =
    with_switches ~twins:false (fun () -> timed (fun () -> answer ~ms:5000 phis))
  in
  printf "(a) core, twins off: %s in %.2f s\n"
    (match off with `Unsat -> "unsat" | `Sat _ -> "sat" | `Other -> "undecided")
    t_off;
  check "(a) core not sat with twins off"
    (match off with `Sat _ -> false | _ -> true);
  let on, t_on =
    with_switches ~twins:true (fun () -> timed (fun () -> answer ~ms:5000 phis))
  in
  printf "(a) core, twins on: %s in %.2f s\n"
    (match on with `Unsat -> "unsat" | `Sat _ -> "sat" | `Other -> "undecided")
    t_on;
  check "(a) core unsat with twins on"
    (match on with `Unsat -> true | _ -> false);
  check "(a) core answered within 5 s" Float.(t_on < 5.);
  let phis, vars = core ~below:false in
  let on = with_switches ~twins:true (fun () -> answer ~ms:10000 phis) in
  check "(a) satisfiable twin of the core sat, its model satisfying it"
    (match on with `Sat m -> satisfies vars phis m | _ -> false)

let rnd = Random.State.make [| 20261008 |]
let pick a = a.(Random.State.int rnd (Array.length a))

let term () =
  match Random.State.int rnd 8 with
  | 0 -> v x
  | 1 -> v y
  | 2 -> T_int.mk_add (v x) (v y)
  | 3 -> T_int.mk_sub (v x) (v y)
  | 4 -> T_int.mk_div Value.Euclidean (v x) (i 4)
  | 5 -> T_int.mk_rem Value.Euclidean (T_int.mk_add (v x) (i 1)) (i 3)
  | 6 ->
      T_int.mk_div Value.Euclidean
        (T_int.mk_sub (v x) (v y)) (i (pick [| 3; 4 |]))
  | _ ->
      T_int.mk_rem (pick [| Value.Euclidean; Value.Truncated |])
        (T_int.mk_sub (v y) (v x)) (i (pick [| 3; 4 |]))

let atom () =
  match Random.State.int rnd 4 with
  | 0 ->
      eq
        (ubv 8 (T_bv.mk_bvand ~size:(Some 8) (bv 8 (term ())) (T_bv.mk_bvnum ~size:(Some 8) Z.one)))
        (i 0)
  | 1 ->
      eq
        (ubv 8
           (T_bv.mk_bvlshr ~size:(Some 8) (bv 8 (term ()))
              (T_bv.mk_bvnum ~size:(Some 8) (Z.of_int (Random.State.int rnd 8)))))
        (i (Random.State.int rnd 40))
  | 2 -> lt (term ()) (i (Random.State.int rnd 600 - 100))
  | _ -> geq (term ()) (term ())

let gen () =
  let bounds =
    List.concat_map [ x; y ] ~f:(fun z ->
        (if Random.State.int rnd 4 > 0 then [ geq (v z) (i 0) ] else [])
        @
        if Random.State.int rnd 4 > 0 then
          [ lt (v z) (i (pick [| 100; 256; 257 |])) ]
        else [])
  in
  bounds
  @ List.init (1 + Random.State.int rnd 4) ~f:(fun _ ->
        if Random.State.int rnd 4 = 0 then Formula.or_of [ atom (); atom () ]
        else if Random.State.int rnd 5 = 0 then Formula.mk_neg (atom ())
        else atom ())

let part_b () =
  let fired = ref 0 and asked = ref 0 in
  for _ = 1 to 300 do
    let phis = gen () in
    if not (List.is_empty (snd (Zi.int_to_bv_twins_subst phis))) then
      incr fired;
    let off = with_switches ~twins:false (fun () -> answer phis) in
    let on = with_switches ~twins:true (fun () -> answer phis) in
    let name = String.concat ~sep:" /\\ " (List.map phis ~f:Formula.str_of) in
    match (off, on) with
    | `Sat _, `Sat m ->
        incr asked;
        check ("(b) model satisfies " ^ name) (satisfies [ x; y ] phis m)
    | `Unsat, `Unsat ->
        incr asked;
        check "(b) unsat alike" true
    | `Other, _ | _, `Other -> ()
    | _ -> check ("(b) answers differ on " ^ name) false
  done;
  printf "(b) the twins fired on %d of 300 formulas, %d answered alike\n"
    !fired !asked;
  check "(b) the twins fired on some formulas" (!fired > 100)

(* the question rewritten keeps [int_to_bv] applied to [t] *)
let unchanged name t phis =
  let phis', _ = Zi.int_to_bv_twins_subst phis in
  check name
    (List.exists phis' ~f:(fun phi ->
         not
           (Set.is_empty
              (Formula.filtered_terms_of phi ~f:(function
                | Term.FunApp (T_irb.IntToBV _, [ t' ], _) -> Stdlib.(t = t')
                | _ -> false)))))

let part_c () =
  let bit t =
    eq
      (ubv 8 (T_bv.mk_bvand ~size:(Some 8) (bv 8 t) (T_bv.mk_bvnum ~size:(Some 8) Z.one)))
      (i 0)
  in
  unchanged "(c) unbounded variable" (v x) [ lt (v x) (i 10); bit (v x) ];
  unchanged "(c) bound above 2^n" (v x)
    [ geq (v x) (i 0); lt (v x) (i 257); bit (v x) ];
  let ceil = T_int.mk_div Value.Ceiling (v x) (i 2) in
  unchanged "(c) ceiling div" ceil [ geq (v x) (i 0); lt (v x) (i 256); bit ceil ];
  unchanged "(c) key mentioning a bound variable" (v x)
    [
      geq (v x) (i 0); lt (v x) (i 256);
      Formula.forall [ (x, T_int.SInt) ] (bit (v x));
    ];
  (* and the translated case changes it *)
  let phis = [ geq (v x) (i 0); lt (v x) (i 256); bit (v x) ] in
  check "(c) a bounded bare variable is named"
    (List.length (snd (Zi.int_to_bv_twins_subst phis)) = 1)

let part_d files =
  let ms =
    Option.value_map (Sys.getenv "TWINS_MS") ~default:10000 ~f:Int.of_string
  in
  List.iter files ~f:(fun file ->
      let phi =
        Formula.elim_let
        @@ SMT.Smtlib2.from_smt2_file ~print:(fun _ -> ()) ~inline:true file
      in
      (* [TWINS_DROP_QUANTIFIED]: the top-level conjuncts with a quantifier
         dropped (a weaker question), to see what they cost *)
      let phi =
        if Option.is_some (Sys.getenv "TWINS_DROP_QUANTIFIED") then
          Formula.and_of
          @@ List.filter (Formula.conjuncts_list_of phi) ~f:(fun c ->
                 Set.is_empty (Formula.quantified_sort_env_of c))
        else phi
      in
      if Option.is_some (Sys.getenv "TWINS_PRINT") then (
        Zi.set_int_to_bv_range true;
        Zi.set_int_to_bv_twins true;
        let phis', _ = Zi.int_to_bv_range_subst [ phi ] in
        List.iter phis' ~f:(fun p ->
            List.iter (Formula.conjuncts_list_of p) ~f:(fun c ->
                printf "  %s\n" (Formula.str_of c)));
        (* the text as the conversion writes it with the range switch on *)
        Option.iter (Sys.getenv "TWINS_OUT") ~f:(fun out ->
            Out_channel.write_all out
              ~data:
                (Zi.elimination_query_text ~id:None (fenv ()) phis'
                ^ "(check-sat)\n"));
        Zi.set_int_to_bv_twins false;
        Zi.set_int_to_bv_range false);
      let show = function
        | `Unsat -> "unsat"
        | `Sat _ -> "sat"
        | `Other -> "undecided"
      in
      let off, t_off =
        with_switches ~twins:false (fun () -> timed (fun () -> answer ~ms [ phi ]))
      in
      let on, t_on =
        with_switches ~twins:true (fun () -> timed (fun () -> answer ~ms [ phi ]))
      in
      if Option.is_some (Sys.getenv "TWINS_PRINT_WORDS") then
        Option.iter (Zi.int_to_bv_words_subst [ phi ]) ~f:(fun (phis', _) ->
            List.iter phis' ~f:(fun p ->
                List.iter (Formula.conjuncts_list_of p) ~f:(fun c ->
                    printf "  w %s\n" (Formula.str_of c))));
      (* the question whose negation the file is, through its words *)
      let words, t_words =
        timed (fun () ->
            Zi.check_valid_by_words ~timeout:(Some ms) ~id:None (fenv ())
              (Formula.negate phi))
      in
      printf "(d) %s: off %s %.2f s, on %s %.2f s, words %s %.2f s\n"
        (Filename.basename file) (show off) t_off (show on) t_on
        (match words with `Valid -> "unsat" | _ -> "undecided")
        t_words;
      check
        ("(d) words prove only what is not refuted on " ^ file)
        (match (words, off, on) with
        | `Valid, `Sat _, _ | `Valid, _, `Sat _ -> false
        | _ -> true);
      check
        ("(d) answers do not contradict on " ^ file)
        (match (off, on) with
        | `Sat _, `Unsat | `Unsat, `Sat _ -> false
        | _ -> true))

(* Result bounds do not establish that the divisor keeps its value/sign at
   the temporary width, or that a shift derivation supports its count. *)
let part_divisors () =
  let saved = Atomic.get Zi.int_to_bv_pow2_shifts in
  Exn.protect ~finally:(fun () -> Zi.set_int_to_bv_pow2_shifts saved) ~f:(fun () ->
    List.iter [Value.Euclidean;Value.Truncated] ~f:(fun mode ->
      let trunc = Poly.equal mode Value.Truncated in
      let mode_name = if trunc then "truncated" else "euclidean" in
      let cases = [
        "wrapped quotient",false,1,1,v x,Z.of_int 513,false,0;
        "wrapped remainder",false,1,1,v x,Z.of_int 513,true,1;
        "zero encoded divisor",false,1,1,v x,Z.of_int 512,false,0;
        "signed divisor boundary",false,2,0,T_int.mk_add (T_int.mk_mul (i 128) (v x)) (i (-512)),Z.of_int 512,false,(-1);
        "unsigned representable divisor",false,1,1,v x,Z.of_int 511,false,0;
        "signed representable quotient",false,2,0,T_int.mk_sub (v x) (i 1),Z.of_int 255,false,(if trunc then 0 else -1);
        "signed representable remainder",false,2,0,T_int.mk_sub (v x) (i 1),Z.of_int 255,true,(if trunc then -1 else 254);
        "oversized negative shift",true,1,1,T_int.mk_neg (v x),Z.of_int 1024,false,(if trunc then 0 else -1);
        "wrapped shift count",true,1,1,v x,Z.shift_left Z.one 512,false,0;
        "signed shift boundary",true,2,0,T_int.mk_add (T_int.mk_mul (i 128) (v x)) (i (-512)),Z.of_int 512,false,(-1)
      ] in
      List.iter cases ~f:(fun (label,shifts,n,value,t,c,rem,expected) ->
        Zi.set_int_to_bv_pow2_shifts shifts;
        let op = if rem then T_int.mk_rem mode t (zi c)
          else T_int.mk_div mode t (zi c) in
        let phi = Formula.and_of [geq (v x) (i 0);lt (v x) (i (1 lsl n));
          eq (v x) (i value);eq (bv n op)
            (T_bv.mk_bvnum ~size:(Some n) (Z.extract (Z.of_int expected) 0 n))] in
        let phis,_ = Zi.int_to_bv_twins_subst [phi] in
        let label = mode_name ^ ": " ^ label in
        let original = answer ~ms:2000 [phi] and image = answer ~ms:2000 phis in
        let status = function `Sat _ -> "sat" | `Unsat -> "unsat" | `Other -> "undecided" in
        printf "%s: original %s; twins %s\n%!" label (status original) (status image);
        check (label ^ " original") (match original with `Sat _ -> true | _ -> false);
        check (label ^ " model preservation") (match image with `Sat _ -> true | _ -> false);
        if String.is_substring label ~substring:"representable"
           || String.is_suffix label ~suffix:"signed shift boundary" then
          check (label ^ " still translates")
            (List.for_all phis ~f:(fun phi ->
              Set.is_empty (Formula.filtered_terms_of phi ~f:(function
                | Term.FunApp (T_irb.IntToBV _, _, _) -> true | _ -> false)))))))

let () =
  if Array.exists (Sys.get_argv ()) ~f:(String.equal "--divisor-only") then (
    part_divisors ();
    printf "int_to_bv_twins divisors: %d ok, %d violations\n" !ok !bad;
    exit (if !bad = 0 then 0 else 1));
  let files = List.tl_exn (Array.to_list (Sys.get_argv ())) in
  if List.is_empty files then (
    part_divisors ();
    part_a ();
    part_b ();
    part_c ())
  else part_d files;
  printf "int_to_bv_twins: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
