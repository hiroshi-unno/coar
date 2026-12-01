open Core

let checks = ref 0
let failures = ref 0

let check name condition =
  incr checks;
  if not condition then (
    incr failures;
    eprintf "FAIL: %s\n%!" name)

(* [f] counts [n] up to 10, so it is total, but no measure the certificate
   finds by itself proves it ([n] increases, and [max(-n, 0)] does not
   decrease from a non-negative [n]): only the declared [10 - n] does.  So
   whether [f] is certified tells whether the declared measure was read. *)
let body measure =
  let definition = "(ite (>= n 10) 0 (+ 1 (f (+ n 1))))" in
  sprintf
    {|(set-logic HORN)
(define-fun-rec f ((n Int)) Int %s)
(declare-fun P (Int) Bool)
(assert (forall ((n Int)) (=> (= (f n) n) (P n))))
(check-sat)
|}
    (match measure with
    | None -> definition
    | Some m -> sprintf "(! %s :decreases %s)" definition m)

let read_text text =
  let file = Filename_unix.temp_file "declared_measure_scope" ".smt2" in
  Out_channel.write_all file ~data:text;
  Exn.protect
    ~f:(fun () ->
      PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:false file)
    ~finally:(fun () -> Sys_unix.remove file)

let read measure = read_text (body measure)

let total problem =
  let params = PCSP.Problem.params_of problem in
  Ast.LogicOld.with_declared_measures params.PCSP.Params.declared_measures
    ~f:(fun () ->
      Z3Smt.Z3interface.has_total_defining_context_uncached ~id:None
        (PCSP.Problem.fenv_of problem))

let () =
  let sentinel_name = Ast.Ident.Tvar "declared_measure_scope_sentinel" in
  let sentinel_term = Ast.LogicOld.T_int.zero () in
  Ast.LogicOld.set_declared_measures
    (Map.Poly.singleton sentinel_name sentinel_term);
  let good = read (Some "(- 10 n)") in
  let bad = read (Some "0") in
  let fallback = read None in
  check "declared decreasing measure is retained" (total good);
  check "non-decreasing declared measure is refused" (not (total bad));
  check "missing annotation is not certified" (not (total fallback));
  check "retained problem restores its own measure" (total good);
  check "successful reader restores caller scope"
    (match Map.Poly.to_alist (Ast.LogicOld.get_declared_measures ()) with
    | [ (name, term) ] -> Stdlib.(name = sentinel_name) && phys_equal term sentinel_term
    | _ -> false);
  let malformed_rejected =
    try
      ignore (read_text "(");
      false
    with exn when not (Common.Timer.is_async exn) -> true
  in
  check "malformed input is rejected" malformed_rejected;
  check "failing reader restores caller scope"
    (match Map.Poly.to_alist (Ast.LogicOld.get_declared_measures ()) with
    | [ (name, term) ] -> Stdlib.(name = sentinel_name) && phys_equal term sentinel_term
    | _ -> false);
  printf "Declared measure scope: %d checks, %d failures\n%!" !checks !failures;
  if !failures <> 0 then exit 1
