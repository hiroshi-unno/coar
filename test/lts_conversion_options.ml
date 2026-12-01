(* Sequential solver instances must select their own LTS conversion options.
   The public entry point's first trace callback observes the selected options
   and stops before analysis or a solver starts. Environment debugging
   overrides intentionally take precedence over every backend's defaults. *)
open Core
module L = LTS.Problem
module C = CoAR.Solver.Config

let passed = ref 0
let failed = ref 0

let expected on size =
  match Sys.getenv "COAR_WP_SHARE_CHOICE" with
  | None -> (on, size)
  | Some raw ->
      ( not (String.equal (String.strip raw) "0"),
        match Int.of_string_opt raw with Some n when n > 1 -> n | _ -> size )

let check label config on size =
  let module Solver = CoAR.Solver.Make (struct
    let config = config
  end) in
  ignore
    (Solver.muclp_of_lts ~print:(fun _ -> ())
       ((Some "start", [], None, None, [], None), L.Term));
  let observed =
    Some
      (let p = L.configured_wp_choice_policy () in
       (p.share, p.min_size))
  in
  let wanted = expected on size in
  if
    Option.equal
      (fun (a, b) (c, d) -> Bool.equal a c && Int.equal b d)
      observed (Some wanted)
  then incr passed
  else (
    incr failed;
    printf "FAIL %s: expected (%b,%d), got %s\n" label (fst wanted) (snd wanted)
      (match observed with
      | None -> "no conversion callback"
      | Some (on, size) -> sprintf "(%b,%d)" on size))

let check_term_equal () =
  let open Ast.LogicOld in
  let a = Ast.Ident.Svar "a" in
  let poly1 = Sort.SPoly (Set.Poly.singleton a, T_int.SInt) in
  let poly2 =
    Sort.SPoly (Set.add Set.Poly.empty a, T_int.SInt)
  in
  let x = Ast.Ident.Tvar "x"
  and y = Ast.Ident.Tvar "y"
  and z = Ast.Ident.Tvar "z" in
  let t1 = Term.mk_var y poly1 and t2 = Term.mk_var y poly2 in
  if L.equal_wp_choice_term t1 t2 then incr passed
  else (
    incr failed;
    printf "FAIL shared-choice equality: extensionally equal SPoly terms differ\n");
  if
    (not (L.equal_wp_choice_term t1 (Term.mk_var z poly2)))
    && L.equal_wp_choice_term (T_int.from_int 1) (T_int.from_int 1)
    && not (L.equal_wp_choice_term (T_int.from_int 1) (T_int.from_int 2))
  then incr passed
  else (
    incr failed;
    printf "FAIL shared-choice equality: ordinary term controls\n");
  let phi = Formula.eq (Term.mk_var x poly1) (Term.mk_var x poly1) in
  let shared =
    L.wp_choice_shared ~post_clean:false
      (L.Subst ((x, poly1), t1))
      (L.Subst ((x, poly2), t2)) phi
  in
  let differing =
    L.wp_choice_shared ~post_clean:false
      (L.Subst ((x, poly1), t1))
      (L.Subst ((x, poly2), Term.mk_var z poly2)) phi
  in
  if
    Set.is_empty (Formula.quantified_sort_env_of shared)
    && not (Set.is_empty (Formula.quantified_sort_env_of differing))
  then incr passed
  else (
    incr failed;
    printf "FAIL shared-choice equality: common term introduced a binder\n")

let () =
  check_term_equal ();
  let old_on = Atomic.get L.wp_share_choice in
  let old_size = Atomic.get L.wp_share_choice_min_size in
  Exn.protect
    ~finally:(fun () ->
      Atomic.set L.wp_share_choice old_on;
      Atomic.set L.wp_share_choice_min_size old_size)
    ~f:(fun () ->
      let base =
        match
          C.load_config "config/solver/muval.json" |> ok_exn
        with
        | C.MuVal cfg -> cfg
        | _ -> failwith "expected MuVal configuration"
      in
      let on =
        C.MuVal
          { base with wp_share_choice = true; wp_share_choice_min_size = 3 }
      in
      let off =
        C.MuVal
          { base with wp_share_choice = false; wp_share_choice_min_size = 5 }
      in
      (* MuStrat's own threshold is 1024, not 256: the shared form binds the
         next-state values the branches disagree on as universals, which
         MuStrat reads as opponent decisions, and three inputs whose shared
         postconditions are 256 to 1024 nodes lost their answers under it *)
      List.iter
        [ ("mustrat", true, 1024); ("mucyc", true, 256) ]
        ~f:(fun (backend, own_on, own_size) ->
          let other =
            C.load_config ("config/solver/" ^ backend ^ ".json") |> ok_exn
          in
          check (backend ^ ": MuVal on first") on true 3;
          check (backend ^ ": restores its own options") other own_on own_size;
          check (backend ^ ": MuVal off with custom threshold") off false 5;
          check (backend ^ ": restores threshold") other own_on own_size;
          check (backend ^ ": repeated conversion") other own_on own_size;
          check (backend ^ ": MuVal after another backend") on true 3);
      let ready = Atomic.make 0 and release = Atomic.make false in
      let worker share min_size =
        Domain.spawn (fun () ->
            L.set_wp_share_choice_policy share min_size;
            Atomic.incr ready;
            while not (Atomic.get release) do
              Domain.cpu_relax ()
            done;
            let p = L.configured_wp_choice_policy () in
            Bool.equal p.share share && Int.equal p.min_size min_size)
      in
      let on_worker = worker true 17 and off_worker = worker false 29 in
      while Atomic.get ready <> 2 do
        Domain.cpu_relax ()
      done;
      Atomic.set release true;
      if Domain.join on_worker && Domain.join off_worker then incr passed
      else (
        incr failed;
        printf "FAIL concurrent policies: a domain observed its sibling\n"));
  printf "LTS conversion options: %d passed, %d failed\n%!" !passed !failed;
  if !failed <> 0 then exit 1
