(* Property test of the Boolean equation system solver behind the ground
   query solve of muCLP: on random systems, the strongly-connected-component
   and Zielonka solver ([MuCLP.GroundSolve.Bes.solve]) must agree with the
   nested-fixpoint iteration ([Bes.solve_naive]), which computes the
   textbook semantics directly (every block iterated from false for a least
   and from true for a greatest fixpoint, inside every iteration of the
   blocks around it).  The systems mix both signs over up to five blocks,
   bodies over conjunctions, disjunctions and constants, and self-loops, so
   the sink removal, the priority compression and the alternation of
   Zielonka's recursion are all exercised.  Prints one line and exits 1 on
   the first disagreement, with the system.

   Then the step every muCLP engine selects ([MuCLP.GroundSolve.run]) on
   small closed muCLPs with known answers: off, it answers nothing and
   reports nothing; on, it gives the known answer; with too small a budget,
   it answers nothing; and its JSON form is the one the configuration files
   write ([["No_ground_solve"]], [["Ground_solve", {}]] with the default
   budget), and the shared default is on with that budget.  Last, the
   expansion of Boolean binders ([finite_binder_combos]): off it declines,
   on it gives the known answer, and its refusals stay refusals. *)
open Core
module G = MuCLP.GroundSolve

let rec gen_bf rand ~n ~depth : int G.bf =
  let r = Random.State.int rand 10 in
  if depth = 0 || r < 4 then
    if r = 0 then G.T else if r = 1 then G.F else G.A (Random.State.int rand n)
  else
    let k = 1 + Random.State.int rand 3 in
    let cs = List.init k ~f:(fun _ -> gen_bf rand ~n ~depth:(depth - 1)) in
    if Random.State.bool rand then G.And cs else G.Or cs

let rec str_bf = function
  | G.T -> "T"
  | G.F -> "F"
  | G.A i -> sprintf "x%d" i
  | G.And cs -> "(" ^ String.concat ~sep:" & " (List.map cs ~f:str_bf) ^ ")"
  | G.Or cs -> "(" ^ String.concat ~sep:" | " (List.map cs ~f:str_bf) ^ ")"

let () =
  let rand = Random.State.make [| 20261030 |] in
  let trials = 20000 in
  for t = 1 to trials do
    let n = 1 + Random.State.int rand 9 in
    let blocks = 1 + Random.State.int rand 5 in
    let signs = Array.init blocks ~f:(fun _ -> Random.State.bool rand) in
    let eqns =
      Array.init n ~f:(fun _ ->
          let rank = Random.State.int rand blocks in
          G.Bes.
            { rank; nu = signs.(rank); body = gen_bf rand ~n ~depth:3 })
    in
    let a = G.Bes.solve eqns and b = G.Bes.solve_naive eqns in
    if not (Array.equal Bool.equal a b) then (
      printf "ground_bes: DISAGREE at trial %d\n" t;
      Array.iteri eqns ~f:(fun i e ->
          printf "  x%d =%s[%d] %s   zielonka=%b naive=%b\n" i
            (if e.nu then "nu" else "mu")
            e.rank (str_bf e.body) a.(i) b.(i));
      exit 1)
  done;
  printf "ground_bes: %d random systems, solvers agree\n" trials

let () =
  let cases =
    [
      (* a countdown reaching 0: a least fixpoint that holds *)
      ("C 5 s.t. C (x: int): bool =mu x <= 0 \\/ C (x - 1);", Some "valid");
      (* an invariant a closed run leaves at x = 6 *)
      ("S 0 s.t. S (x: int): bool =nu x <= 5 /\\ S (x + 1);", Some "invalid");
      (* a cycle through a least fixpoint never reaches its exit *)
      ("L 0 s.t. L (x: int): bool =mu x = 7 \\/ L (1 - x);", Some "invalid");
      (* a free variable in the query: refused, not answered *)
      ("C x s.t. C (x: int): bool =mu x <= 0 \\/ C (x - 1);", None);
    ]
  in
  let fail fmt = ksprintf (fun s -> printf "ground_bes: %s\n" s; exit 1) fmt in
  let str = Option.value_map ~default:"none" ~f:MuCLP.Problem.str_of_solution in
  List.iter cases ~f:(fun (text, expected) ->
      let muclp =
        match MuCLP.Util.from_string ~print:(fun _ -> ()) text with
        | Ok p -> p
        | Error e -> fail "cannot read %s: %s" text (Error.to_string_hum e)
      in
      let reports = ref 0 in
      let run cfg =
        G.run ~phase:"test-ground-solve" ~report:(fun _ -> incr reports) cfg muclp
      in
      (match run G.Config.No_ground_solve with
      | None when !reports = 0 -> ()
      | r -> fail "off answered %s on %s" (str r) text);
      let on = run (G.Config.Ground_solve { atom_budget = 1000; finite_binder_combos = 0 }) in
      if not (String.equal (str on) (Option.value expected ~default:"none")) then
        fail "on %s: %s, expected %s" text (str on)
          (Option.value expected ~default:"none");
      if !reports <> 1 then fail "%d report lines on %s" !reports text;
      (match run (G.Config.Ground_solve { atom_budget = 1; finite_binder_combos = 0 }) with
      | None -> ()
      | r -> fail "budget 1 answered %s on %s" (str r) text));
  let json cfg = Yojson.Safe.to_string (G.Config.to_yojson cfg) in
  if not (String.equal (json G.Config.No_ground_solve) {|["No_ground_solve"]|})
  then fail "off serialises as %s" (json G.Config.No_ground_solve);
  (match G.Config.default with
  | G.Config.Ground_solve { atom_budget = 20000; finite_binder_combos = 0 } -> ()
  | _ -> fail "the shared default is not on with a budget of 20000");
  (match G.Config.of_yojson (Yojson.Safe.from_string {|["Ground_solve", {}]|}) with
  | Ok (G.Config.Ground_solve { atom_budget = 20000; finite_binder_combos = 0 })
    -> ()
  | _ -> fail "[\"Ground_solve\", {}] does not read as a budget of 20000");
  printf "ground_bes: %d closed muCLPs, the ground-query step as expected\n"
    (List.length cases)

(* Boolean binders ([finite_binder_combos]): off, a problem with a quantifier
   over Boolean variables is declined; on, it is decided exactly, both ways,
   at either polarity and for either binder; a binder with a non-Boolean
   variable stays declined, and so does one with more valuations than the
   bound allows. *)
let () =
  let fail fmt = ksprintf (fun s -> printf "ground_bes: %s\n" s; exit 1) fmt in
  let str = Option.value_map ~default:"none" ~f:MuCLP.Problem.str_of_solution in
  let cases =
    [
      (* the choice b advances x, so x reaches 4 *)
      ( "S 0 s.t. S (x: int): bool =nu x <= 3 /\\ (forall (b: bool). T x b);\n\
         T (x: int) (b: bool): bool =nu (b = tt => S (x + 1)) /\\ (b = ff => S x);",
        16, Some "invalid" );
      (* advanced only below 3: x stays within 0..3 *)
      ( "S 0 s.t. S (x: int): bool =nu x <= 3 /\\ (forall (b: bool). T x b);\n\
         T (x: int) (b: bool): bool =nu ((b = tt /\\ x < 3) => S (x + 1)) /\\ \
         ((b = ff \\/ x >= 3) => S x);",
        16, Some "valid" );
      (* an existential choice under a negation: !(exists b. b = tt /\ b = ff) *)
      ("P 0 s.t. P (x: int): bool =nu !(exists (b: bool). b = tt /\\ b = ff);", 2, Some "valid");
      (* an existential that a choice satisfies, in a least fixpoint *)
      ( "P 0 s.t. P (x: int): bool =mu exists (b: bool) (c: bool). (b = tt /\\ c = ff) /\\ x = 0;",
        4, Some "valid" );
      (* two Boolean variables need 4 valuations: a bound of 3 declines *)
      ( "P 0 s.t. P (x: int): bool =mu exists (b: bool) (c: bool). (b = tt /\\ c = ff) /\\ x = 0;",
        3, None );
      (* an integer binder stays declined *)
      ("P 0 s.t. P (x: int): bool =nu forall (y: int). x <= y \\/ y < 0 \\/ true;", 16, None);
    ]
  in
  List.iter cases ~f:(fun (text, combos, expected) ->
      let muclp =
        match MuCLP.Util.from_string ~print:(fun _ -> ()) text with
        | Ok p -> p
        | Error e -> fail "cannot read %s: %s" text (Error.to_string_hum e)
      in
      let run combos =
        G.run ~phase:"test-ground-solve" ~report:(fun _ -> ())
          (G.Config.Ground_solve
             { atom_budget = 1000; finite_binder_combos = combos })
          muclp
      in
      (match run 0 with
      | None -> ()
      | r -> fail "with the expansion off, %s answered %s" text (str r));
      let on = run combos in
      if not (String.equal (str on) (Option.value expected ~default:"none"))
      then
        fail "with the expansion on (%d), %s: %s, expected %s" combos text
          (str on)
          (Option.value expected ~default:"none"));
  printf "ground_bes: %d problems with Boolean binders as expected\n"
    (List.length cases)
