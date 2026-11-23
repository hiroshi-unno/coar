(* Does the C frontend read every spelling of the ignored __VERIFIER_assume declaration as it reads
   the program without that declaration?

   The LTL and CTL readers skip the declarations of the SV-COMP helper functions and recognise a
   call of __VERIFIER_assume by its name, so a declaration contributes nothing to the problem.  The
   readers took only the empty parameter list, while SV-COMP files (and the Ultimate repository's
   LTL examples, from 2025 on) write the prototype `extern void __VERIFIER_assume(int);`, which is
   valid C and was a syntax error here.  For each reader and each spelling -- none, `()`, `(int)`,
   `(int cond)`, each with and without `__attribute__ ((__noreturn__))` -- the program must parse and
   print as the muCLP problem the declaration-free program prints as.  As a control, a parameter of
   another type is still refused, so the rule did not become "any parameter list". *)

open Core

let ltl_program decl =
  String.concat ~sep:"\n"
    [ "//@ ltl invariant positive: <>[]AP(x==1);";
      "extern void __VERIFIER_error() __attribute__ ((__noreturn__));";
      decl;
      "extern int __VERIFIER_nondet_int();";
      "int x;";
      "void main()";
      "{";
      "  x = 1;";
      "  while (__VERIFIER_nondet_int()) { __VERIFIER_assume(x == 1); }";
      "  x = 0;";
      "  x = 1;";
      "  while (1) {}";
      "}";
      "" ]

let ctl_program decl =
  String.concat ~sep:"\n"
    [ "#include \"../ctl.h\"";
      decl;
      "int x, p, nd;";
      "unsigned int pc;";
      "int __phi() { return CAF( CAG( CAP(p > 0) ) ); }";
      "void init() { p = 0; }";
      "int body() {";
      "  while(1) {";
      "    if (!(x > 0)) break;";
      "    nd = nondet();";
      "    if (nd > 0) { x = x - 1; } else { x = x - 2; }";
      "  }";
      "  while(1) { nd = nondet(); if (nd > 0) p = 1; else p = 2; }";
      "  while(1) { if(dummy>0) break; } L_return: return 0;";
      "}";
      "int main() {}";
      "" ]

let spellings =
  List.concat_map
    [ "()"; "(int)"; "(int cond)" ]
    ~f:(fun params ->
      [ "extern void __VERIFIER_assume" ^ params ^ ";";
        "extern void __VERIFIER_assume" ^ params ^ " __attribute__ ((__noreturn__));" ])

let print = fun _ -> ()

let str_of = function
  | Ok p -> Ok (MuCLP.Problem.str_of p)
  | Error e -> Error (Error.to_string_hum e)

let parse parse_fn src = try str_of (parse_fn ~print src) with e -> Error (Exn.to_string e)

let () =
  let ok = ref 0 and failed = ref 0 in
  let check name b =
    if b then incr ok
    else (
      incr failed;
      printf "FAIL %s\n" name)
  in
  List.iter
    [ ("ltl", C.Parser.parse_cltl, ltl_program); ("ctl", C.Parser.parse_cctl, ctl_program) ]
    ~f:(fun (reader, parse_fn, program) ->
      match parse parse_fn (program "") with
      | Error e -> check (sprintf "%s: the declaration-free program parses (%s)" reader e) false
      | Ok expected ->
          check (sprintf "%s: the declaration-free program parses" reader) true;
          List.iter spellings ~f:(fun decl ->
              match parse parse_fn (program decl) with
              | Ok got ->
                  check (sprintf "%s: %s gives the declaration-free problem" reader decl)
                    (String.equal got expected)
              | Error e -> check (sprintf "%s: %s parses (%s)" reader decl e) false);
          let refused = "extern void __VERIFIER_assume(char);" in
          check
            (sprintf "%s: %s is still refused" reader refused)
            (Result.is_error (parse parse_fn (program refused))));
  let concurrent_pair () =
    let ctl_warned = Atomic.make false and ltl_warned = Atomic.make false in
    let run parse_fn program warned =
      Domain.spawn (fun () ->
          let print msg =
            if String.is_substring (Lazy.force msg) ~substring:"unsigned" then
              Atomic.set warned true
          in
          try Result.is_ok (parse_fn ~print (program "")) with _ -> false)
    in
    let ctl = run C.Parser.parse_cctl ctl_program ctl_warned in
    let ltl = run C.Parser.parse_cltl ltl_program ltl_warned in
    ( Domain.join ctl,
      Domain.join ltl,
      Atomic.get ctl_warned,
      Atomic.get ltl_warned )
  in
  let concurrent = List.init 4 ~f:(fun _ -> concurrent_pair ()) in
  check "concurrent CTL/LTL reads keep their own unsigned state"
    (List.for_all concurrent ~f:(fun (ctl, ltl, ctl_warned, ltl_warned) ->
         ctl && ltl && ctl_warned && not ltl_warned));
  printf "c_extern_decls: %d ok, %d failed\n" !ok !failed;
  if !failed > 0 then exit 1
