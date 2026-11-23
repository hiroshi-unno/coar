(* Does the reader's forced-true rule ([PCSP.Parser.forced_true_unknowns],
 * behind PCSat's [reader.define_forced_true]) name exactly the unknowns every
 * solution makes [true] everywhere?
 *
 * Checked on small SMT-LIB inputs written by the test:
 * - [p0], [p0 => p8], [p8 /\ v = 10 => (0 <= v /\ forall q. p2 q)] names p0,
 *   p8 and p2 (the shape of the Thrust inputs);
 * - a premise that cannot be falsified at once ([v < v]) names nothing for p2;
 * - a premise with an unforced unknown names nothing for p2;
 * - [forall q. p2 (q + 1)] (not the bare arguments) names nothing;
 * - a head [forall q. p2 q \/ r] (another disjunct with an unknown) names
 *   nothing;
 * and on each input the re-read problem, solved by PCSat... is not run here:
 * the equivalence is the argument at the rule, and the solver side is
 * measured.  Mutation: a [valid] oracle that proves everything names p2 on
 * the unfalsifiable premise, which the test reports.
 *
 * With file arguments, prints the names for each file instead.
 *
 * Build and run with
 *   dune build test/forced_true.exe && ./_build/default/test/forced_true.exe *)

open Core

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

let valid phi =
  (not (Z3Smt.Z3interface.may_not_return phi))
  &&
  match
    Z3Smt.Z3interface.check_valid ~id:None ~timeout:(Some 2000)
      (Ast.LogicOld.get_fenv ()) phi
  with
  | `Valid -> true
  | _ -> false

let last_info = ref ""

let names ?(valid = valid) file =
  let defined = ref [] in
  let p =
    PCSP.Parser.from_smt2_file
      ~print:(fun _ -> ())
      ~inline:true ~skolem_pred:true ~define_forced_true:valid
      ~defined_true:defined file
  in
  last_info := PCSP.Problem.str_of_info p;
  List.sort ~compare:String.compare
  @@ List.map !defined ~f:Ast.Ident.name_of_tvar

let input body =
  let file = Filename_unix.temp_file "forced_true" ".smt2" in
  Out_channel.write_all file
    ~data:
      ("(set-logic HORN)\n(declare-fun p0 () Bool)\n(declare-fun p8 () Bool)\n\
        (declare-fun r () Bool)\n(declare-fun p2 (Int) Bool)\n\
        (declare-fun g (Int) Bool)\n(assert p0)\n(assert (=> p0 p8))\n" ^ body
     ^ "\n(assert (forall ((x Int)) (=> (and (p2 x) (> x 5)) (g x))))\n(check-sat)\n");
  file

let () =
  match Sys.get_argv () |> Array.to_list |> List.tl_exn with
  | "wc" :: files ->
      List.iter files ~f:(fun f ->
          let defined = ref [] in
          ignore
            (PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true
               ~skolem_pred:true ~define_true_witness_causing:true
               ~defined_true:defined f);
          printf "%s witness-causing: %s\n" f
            (String.concat ~sep:","
               (List.map !defined ~f:Ast.Ident.name_of_tvar)))
  | "plain" :: files ->
      List.iter files ~f:(fun f ->
          let p =
            PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true
              ~skolem_pred:true f
          in
          printf "%s plain: %s\n" f (PCSP.Problem.str_of_info p))
  | _ :: _ as files ->
      List.iter files ~f:(fun f ->
          let n = names f in
          printf "%s: %s (%s)\n" f (String.concat ~sep:"," n) !last_info)
  | [] ->
      let thrust =
        input
          "(assert (forall ((v Int)) (=> (and p8 (= v 10) (not (and (<= 0 v) \
           (forall ((q Int)) (p2 q))))) false)))"
      in
      check "the Thrust shape names p0, p8, p2"
        (List.equal String.equal (names thrust) [ "p0"; "p2"; "p8" ]);
      let unfalsifiable =
        input
          "(assert (forall ((v Int)) (=> (and p8 (< v v)) (forall ((q Int)) \
           (p2 q)))))"
      in
      check "a premise that holds nowhere names nothing for p2"
        (not (List.mem (names unfalsifiable) "p2" ~equal:String.equal));
      check "mutation: a valid oracle that proves everything names p2 there"
        (List.mem
           (names ~valid:(fun _ -> true) unfalsifiable)
           "p2" ~equal:String.equal);
      check "a premise with an unforced unknown names nothing for p2"
        (not
           (List.mem
              (names
                 (input
                    "(assert (forall ((v Int)) (=> (and r (= v 10)) (forall \
                     ((q Int)) (p2 q)))))"))
              "p2" ~equal:String.equal));
      check "a universal over a non-variable argument names nothing"
        (not
           (List.mem
              (names
                 (input
                    "(assert (forall ((v Int)) (=> (= v 10) (forall ((q Int)) \
                     (p2 (+ q 1))))))"))
              "p2" ~equal:String.equal));
      check "another disjunct with an unknown names nothing for p2"
        (not
           (List.mem
              (names
                 (input
                    "(assert (forall ((v Int)) (=> (= v 10) (or r (forall ((q \
                     Int)) (p2 q))))))"))
              "p2" ~equal:String.equal));
      printf "%d ok, %d failed\n" !ok !bad;
      if !bad > 0 then exit 1
