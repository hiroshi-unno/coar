open Core

exception Inject of string

let checks = ref 0
let failures = ref 0

let check name condition =
  incr checks;
  if not condition then (
    incr failures;
    eprintf "FAIL: %s\n%!" name)

let var = Minisat.Lit.to_int

let state c lit =
  let v = var lit in
  let marked = v < Array.length c.MuCyc.BitFrame.cpinmark && c.cpinmark.(v) in
  (marked, MuCyc.BitFrame.decision_var c.csv.s v)

let expect_state c name lit expected =
  let marked, native = state c lit in
  check (name ^ " logical") (Bool.equal marked expected);
  check (name ^ " native") (Bool.equal native expected);
  check (name ^ " layers agree") (Bool.equal marked native)

let solve ?pin ?(set_decision = MuCyc.BitFrame.set_decision_var)
    ?(run = fun _ _ -> true) c assumptions =
  MuCyc.BitFrame.solve_domain_using ?pin ~set_decision ~run c
    (Array.of_list assumptions)

let setter_raising_after target expected exn s v b =
  MuCyc.BitFrame.set_decision_var s v b;
  if v = target && Bool.equal b expected then raise exn

let expect_same_exception name exn f =
  try
    ignore (f ());
    check name false
  with got -> check name (phys_equal got exn)

let expect_pin c name lit =
  check name
    (Option.value_map c.MuCyc.BitFrame.cpinned ~default:false ~f:(fun (v, _) ->
         v = var lit))

let () =
  let c = MuCyc.BitFrame.checker ~domain:true () in
  let p = MuCyc.BitFrame.cfresh c in
  let a = MuCyc.BitFrame.cfresh c in
  MuCyc.BitFrame.cadd c p [ a ];
  check "initial pin solve" (solve ~pin:p c [ p ]);
  expect_pin c "p pinned initially" p;
  expect_state c "p initially" p true;
  expect_state c "a initially" a true;

  let late = MuCyc.BitFrame.cfresh c in
  MuCyc.BitFrame.cadd c p [ late ];
  let grow_exn = Inject "pin growth" in
  expect_same_exception "pin growth preserves exception" grow_exn (fun () ->
      solve ~pin:p
        ~set_decision:(setter_raising_after (var late) true grow_exn)
        c [ p ]);
  expect_pin c "p restored after growth failure" p;
  expect_state c "p after growth failure" p true;
  expect_state c "a after growth failure" a true;
  expect_state c "late after growth failure" late false;
  check "pin growth retry" (solve ~pin:p c [ p ]);
  expect_state c "late after growth retry" late true;

  let q = MuCyc.BitFrame.cfresh c in
  let b = MuCyc.BitFrame.cfresh c in
  MuCyc.BitFrame.cadd c q [ b ];
  let disable_exn = Inject "old pin disable" in
  expect_same_exception "old-pin disable preserves exception" disable_exn
    (fun () ->
      solve ~pin:q
        ~set_decision:(setter_raising_after (var a) false disable_exn)
        c [ q ]);
  expect_pin c "p restored after disable failure" p;
  List.iter [ p; a; late ] ~f:(fun lit ->
      expect_state c "old cone after disable failure" lit true);
  expect_state c "q after disable failure" q false;
  expect_state c "b after disable failure" b false;

  let enable_exn = Inject "new pin enable" in
  expect_same_exception "new-pin enable preserves exception" enable_exn
    (fun () ->
      solve ~pin:q
        ~set_decision:(setter_raising_after (var q) true enable_exn)
        c [ q ]);
  expect_pin c "p restored after enable failure" p;
  List.iter [ p; a; late ] ~f:(fun lit ->
      expect_state c "old cone after enable failure" lit true);
  expect_state c "q after enable failure" q false;
  expect_state c "b after enable failure" b false;

  let r = MuCyc.BitFrame.cfresh c in
  let run_exn = Inject "solve" in
  expect_same_exception "solve preserves exception" run_exn (fun () ->
      solve ~pin:p ~run:(fun _ _ -> raise run_exn) c [ p; r ]);
  expect_pin c "p retained after solve failure" p;
  List.iter [ p; a; late ] ~f:(fun lit ->
      expect_state c "p cone after solve failure" lit true);
  expect_state c "temporary root after solve failure" r false;

  check "normal pin switch" (solve ~pin:q c [ q ]);
  expect_pin c "q pinned after normal switch" q;
  List.iter [ p; a; late ] ~f:(fun lit ->
      expect_state c "old cone after normal switch" lit false);
  List.iter [ q; b ] ~f:(fun lit ->
      expect_state c "new cone after normal switch" lit true);
  printf "bitframe domain rollback: %d checks, %d failures\n%!" !checks
    !failures;
  if !failures <> 0 then exit 1
