(* omega-automata in the Hanoi Omega-Automata format (Babiak et al., CAV 2015)
   with any acceptance condition, and their reading as parity automata.

   Reading.  [of_string] reads the HOA subset that tools print one item per
   line: [States:], one or more [Start:] lines (a single state each), [AP:],
   [Acceptance:] (an Emerson-Lei condition: [t], [f], [Inf(i)], [Fin(i)], [&]
   binding tighter than [|], parentheses), an optional [acc-name:], explicit
   edge labels over proposition indices ([t], [f], [!], [&], [|],
   parentheses), state-based and transition-based acceptance sets, each in
   [{...}].  Refused: aliases, state labels, implicit labels, universal
   branching ([1&2] as a destination), [Inf(!i)]/[Fin(!i)].  A state's sets
   are moved onto each of its outgoing edges (HOA defines state-based
   acceptance as that), so an automaton is read as edges each carrying a set
   of acceptance sets.  Several initial states become one fresh initial state
   with the union of their outgoing edges, visited once.

   A run is accepting iff the set [S] of acceptance sets met infinitely often
   (by the edges it takes infinitely often) satisfies the condition: [Inf(i)]
   iff [i] in [S], [Fin(i)] iff not.

   Parity.  [to_parity] gives the automaton as a state-based parity automaton
   in the convention of [Dpa]: a run is accepting iff the least priority seen
   infinitely often is even.  It succeeds exactly when the condition is a
   parity condition over the sets under one of the four orders (sets as
   priorities [i + s] or [k - 1 - i + s], [s] in {0, 1}, [k] the number of
   sets, an edge in no set at [k + s]), and the order is CHECKED: for every
   subset [S] of the sets, the condition holds of [S] iff the least priority
   in [S] (or [k + s] for the empty [S]) is even.  This covers Buechi
   ([Inf(0)]), co-Buechi ([Fin(0)]), [t], [f] and every [parity min|max
   even|odd k] condition whatever the acc-name line says; any other
   condition (generalised Buechi, Rabin, Streett, Muller, a general one)
   returns [None], for Spot's [autfilt] to convert first.  The check is
   exact: an edge's priority is the least priority of its sets, and the
   least priority met infinitely often by a run is then the least priority
   over [S], which the check compares with the condition for every [S].
   When every edge leaving a state has one priority, the state takes it;
   otherwise each state is split by the priority of the edge it was entered
   by (the initial state by [k + s]), which shifts the sequence of
   priorities by one step and preserves determinism.

   [deterministic_complete] checks, over every valuation of the
   propositions, that each state has exactly one enabled edge; [complete]
   adds a rejecting sink for the valuations a state has no edge for. *)
open Core

type acc =
  | AT
  | AF
  | Inf of int
  | Fin of int
  | AAnd of acc * acc
  | AOr of acc * acc

type t = {
  states : int;
  initial : int;
  aps : string list;
  sets : int;
  acceptance : acc;
  acc_name : string option;
  edges : (Dpa.label * int * int list) list array;
      (* label, destination, the acceptance sets of the edge with its
         source state's *)
}

let refuse = Dpa.refuse

let rec holds s = function
  | AT -> true
  | AF -> false
  | Inf i -> Set.mem s i
  | Fin i -> not (Set.mem s i)
  | AAnd (a, b) -> holds s a && holds s b
  | AOr (a, b) -> holds s a || holds s b

(* [acc ::= conj ('|' conj)*; conj ::= atom ('&' atom)*;
   atom ::= 't' | 'f' | Inf(n) | Fin(n) | '(' acc ')'] *)
let acc_of_string s =
  let n = String.length s in
  let pos = ref 0 in
  let rec skip () =
    if !pos < n && Char.is_whitespace s.[!pos] then (
      incr pos;
      skip ())
  in
  let peek () =
    skip ();
    if !pos < n then Some s.[!pos] else None
  in
  let eat c =
    if Option.equal Char.equal (peek ()) (Some c) then incr pos
    else refuse "acceptance %S: expected %c at %d" s c !pos
  in
  let number () =
    skip ();
    let start = !pos in
    while !pos < n && Char.is_digit s.[!pos] do
      incr pos
    done;
    if !pos = start then refuse "acceptance %S: a set number expected at %d" s start;
    Int.of_string (String.sub s ~pos:start ~len:(!pos - start))
  in
  let keyword k =
    let l = String.length k in
    skip ();
    !pos + l <= n && String.equal (String.sub s ~pos:!pos ~len:l) k
  in
  let rec or_ () =
    let a = and_ () in
    if Option.equal Char.equal (peek ()) (Some '|') then (
      incr pos;
      AOr (a, or_ ()))
    else a
  and and_ () =
    let a = atom () in
    if Option.equal Char.equal (peek ()) (Some '&') then (
      incr pos;
      AAnd (a, and_ ()))
    else a
  and atom () =
    if keyword "Inf" || keyword "Fin" then (
      let inf = keyword "Inf" in
      pos := !pos + 3;
      eat '(';
      if Option.equal Char.equal (peek ()) (Some '!') then
        refuse "acceptance %S: a complemented set is not read" s;
      let i = number () in
      eat ')';
      if inf then Inf i else Fin i)
    else
      match peek () with
      | Some 't' ->
          incr pos;
          AT
      | Some 'f' ->
          incr pos;
          AF
      | Some '(' ->
          incr pos;
          let a = or_ () in
          eat ')';
          a
      | _ -> refuse "acceptance %S: unexpected input at %d" s !pos
  in
  let a = or_ () in
  if Option.is_some (peek ()) then refuse "acceptance %S: trailing input" s;
  a

(* the acceptance sets in [{...}] at the end of [s], if any, and [s] before
   them *)
let split_sets s =
  match String.rsplit2 s ~on:'{' with
  | Some (before, sets) when String.is_suffix (String.strip sets) ~suffix:"}" ->
      let inner = String.chop_suffix_exn (String.strip sets) ~suffix:"}" in
      ( String.strip before,
        String.split inner ~on:' '
        |> List.filter ~f:(Fn.non String.is_empty)
        |> List.map ~f:(fun c ->
            match Int.of_string_opt c with
            | Some i -> i
            | None -> refuse "unreadable acceptance set %S" c) )
  | _ -> (String.strip s, [])

let of_string text =
  let lines =
    String.split_lines text |> List.map ~f:String.strip
    |> List.filter ~f:(Fn.non String.is_empty)
  in
  let lines =
    (* anything a tool printed before the automaton *)
    match List.drop_while lines ~f:(Fn.non (String.is_prefix ~prefix:"HOA:")) with
    | [] -> refuse "no HOA: line"
    | ls -> ls
  in
  let header, body =
    match List.split_while lines ~f:(Fn.non (String.equal "--BODY--")) with
    | header, _ :: body -> (header, body)
    | _ -> refuse "no --BODY-- line"
  in
  let fields name =
    List.filter_map header ~f:(fun l ->
        String.chop_prefix l ~prefix:(name ^ ":") |> Option.map ~f:String.strip)
  in
  let field name = List.hd (fields name) in
  if List.exists header ~f:(String.is_prefix ~prefix:"Alias:") then
    refuse "aliases are not read";
  let states =
    match Option.bind (field "States") ~f:Int.of_string_opt with
    | Some n -> n
    | None -> refuse "no readable States: line"
  in
  let starts =
    List.map (fields "Start") ~f:(fun s ->
        match String.split s ~on:'&' with
        | [ s ] -> (
            match Int.of_string_opt (String.strip s) with
            | Some q when q >= 0 && q < states -> q
            | _ -> refuse "unreadable Start: %S" s)
        | _ -> refuse "a conjunction of initial states (universal branching)")
  in
  if List.is_empty starts then refuse "no Start: line";
  let aps =
    match field "AP" with
    | Some s ->
        let parts = String.split s ~on:'"' in
        List.filteri parts ~f:(fun i _ -> i % 2 = 1)
    | None -> []
  in
  let sets, acceptance =
    match field "Acceptance" with
    | None -> refuse "no Acceptance: line"
    | Some s -> (
        match String.lsplit2 (String.strip s) ~on:' ' with
        | Some (k, cond) -> (
            match Int.of_string_opt k with
            | Some k -> (k, acc_of_string cond)
            | None -> refuse "Acceptance: %S: no set count" s)
        | None -> (
            match Int.of_string_opt s with
            | Some k -> (k, acc_of_string "t")
            | None -> refuse "Acceptance: %S: no set count" s))
  in
  let edges = Array.create ~len:states [] in
  let state_sets = Array.create ~len:states [] in
  let declared = Array.create ~len:states false in
  let current = ref None in
  List.iter body ~f:(fun l ->
      if String.equal l "--END--" then ()
      else if String.is_prefix l ~prefix:"State:" then (
        let rest = String.strip (String.chop_prefix_exn l ~prefix:"State:") in
        if String.is_prefix rest ~prefix:"[" then refuse "state labels are not read";
        let rest, ss = split_sets rest in
        let q =
          match
            Int.of_string_opt
              (List.hd_exn
                 (String.split rest ~on:' ' |> List.filter ~f:(Fn.non String.is_empty)))
          with
          | Some q when q >= 0 && q < states -> q
          | _ -> refuse "unreadable state line %S" l
        in
        declared.(q) <- true;
        state_sets.(q) <- ss;
        current := Some q)
      else
        match (!current, String.lsplit2 l ~on:']') with
        | Some q, Some (lab, rest) when String.is_prefix lab ~prefix:"[" ->
            let lab = String.chop_prefix_exn (String.strip lab) ~prefix:"[" in
            let dst, ss = split_sets rest in
            let dst =
              match Int.of_string_opt dst with
              | Some d when d >= 0 && d < states -> d
              | _ ->
                  refuse
                    "unreadable destination %S (universal branching is not \
                     read)"
                    dst
            in
            edges.(q) <- edges.(q) @ [ (Dpa.label_of_string lab, dst, ss) ]
        | _ -> refuse "unreadable body line %S (implicit labels are not read)" l);
  Array.iteri declared ~f:(fun q d ->
      if not d then refuse "state %d is declared but has no State: line" q);
  let edges =
    Array.mapi edges ~f:(fun q es ->
        List.map es ~f:(fun (lab, d, ss) ->
            (lab, d, List.dedup_and_sort ~compare:Int.compare (state_sets.(q) @ ss))))
  in
  List.iter (Array.to_list edges) ~f:(fun es ->
      List.iter es ~f:(fun (_, _, ss) ->
          List.iter ss ~f:(fun i ->
              if i < 0 || i >= sets then
                refuse "acceptance set %d outside the %d declared" i sets)));
  let states, initial, edges =
    match List.dedup_and_sort ~compare:Int.compare starts with
    | [ q ] -> (states, q, edges)
    | qs ->
        (* a fresh initial state, visited once, with every initial state's
           edges *)
        ( states + 1,
          states,
          Array.append edges [| List.concat_map qs ~f:(fun q -> edges.(q)) |] )
  in
  { states; initial; aps; sets; acceptance; acc_name = field "acc-name"; edges }

(* [parity_order a]: [Some (prio, none)] when the condition is a parity
   condition under one of the four orders of the header, [prio i] the
   priority of set [i] and [none] that of an edge in no set; checked on every
   subset of the sets.  At most 16 sets are checked; more give [None]. *)
let parity_order a =
  let k = a.sets in
  if k > 16 then None
  else
    let candidates =
      List.concat_map [ 0; 1 ] ~f:(fun s ->
          [ ((fun i -> i + s), k + s); ((fun i -> k - 1 - i + s), k + s) ])
    in
    List.find candidates ~f:(fun (prio, none) ->
        List.for_all (List.init (1 lsl k) ~f:Fn.id) ~f:(fun bits ->
            let s =
              Int.Set.of_list
                (List.filter (List.init k ~f:Fn.id) ~f:(fun i -> bits land (1 lsl i) <> 0))
            in
            let least =
              Set.fold s ~init:none ~f:(fun m i -> Int.min m (prio i))
            in
            Bool.equal (holds s a.acceptance) (least % 2 = 0)))

let to_parity a : Dpa.t option =
  Option.map (parity_order a) ~f:(fun (prio, none) ->
      let eprio ss = List.fold ss ~init:none ~f:(fun m i -> Int.min m (prio i)) in
      let uniform q =
        match List.dedup_and_sort ~compare:Int.compare
                (List.map a.edges.(q) ~f:(fun (_, _, ss) -> eprio ss))
        with
        | [] -> Some none
        | [ p ] -> Some p
        | _ -> None
      in
      let uniforms = Array.init a.states ~f:uniform in
      if Array.for_all uniforms ~f:Option.is_some then
        {
          Dpa.states = a.states;
          initial = a.initial;
          aps = a.aps;
          priority = Array.map uniforms ~f:(fun p -> Option.value_exn p);
          edges = Array.map a.edges ~f:(List.map ~f:(fun (l, d, _) -> (l, d)));
        }
      else
        (* split each state by the priority of the edge it was entered by *)
        let index = Hashtbl.Poly.create () in
        let order = Queue.create () in
        let id qp =
          match Hashtbl.find index qp with
          | Some i -> i
          | None ->
              let i = Hashtbl.length index in
              Hashtbl.set index ~key:qp ~data:i;
              Queue.enqueue order qp;
              i
        in
        let init = id (a.initial, none) in
        let out = ref [] in
        let rec go () =
          match Queue.dequeue order with
          | None -> ()
          | Some (q, p) ->
              let i = Hashtbl.find_exn index (q, p) in
              let es =
                List.map a.edges.(q) ~f:(fun (l, d, ss) -> (l, id (d, eprio ss)))
              in
              out := (i, p, es) :: !out;
              go ()
        in
        go ();
        let n = Hashtbl.length index in
        let priority = Array.create ~len:n none in
        let edges = Array.create ~len:n [] in
        List.iter !out ~f:(fun (i, p, es) ->
            priority.(i) <- p;
            edges.(i) <- es);
        { Dpa.states = n; initial = init; aps = a.aps; priority; edges })

(* [deterministic_complete d]: [`Yes] when every state has exactly one
   enabled edge under every valuation of the propositions; otherwise the
   first defect found.  At most 12 propositions are enumerated. *)
let deterministic_complete (d : Dpa.t) =
  let n = List.length d.aps in
  if n > 12 then `Too_many_propositions n
  else
    let result = ref `Yes in
    (try
       for q = 0 to d.states - 1 do
         for bits = 0 to (1 lsl n) - 1 do
           let v i = bits land (1 lsl i) <> 0 in
           match
             List.count d.edges.(q) ~f:(fun (l, _) -> Dpa.eval v l)
           with
           | 1 -> ()
           | 0 -> (
               match !result with
               | `Yes -> result := `Incomplete q
               | _ -> ())
           | _ ->
               result := `Nondeterministic q;
               raise Exit
         done
       done
     with Exit -> ());
    !result

(* [complete d]: [d] with a sink of priority 1 (rejecting) that loops on
   every letter, entered from each state on the valuations none of its
   edges allows.  Determinism is preserved; a complete [d] is unchanged. *)
let complete (d : Dpa.t) : Dpa.t =
  let sink = d.states in
  let missing q =
    Dpa.Not (List.fold d.edges.(q) ~init:Dpa.False ~f:(fun acc (l, _) -> Dpa.Or (acc, l)))
  in
  {
    d with
    states = d.states + 1;
    priority = Array.append d.priority [| 1 |];
    edges =
      Array.append
        (Array.mapi d.edges ~f:(fun q es -> es @ [ (missing q, sink) ]))
        [| [ (Dpa.True, sink) ] |];
  }

(* [autfilt args file]: Spot's [autfilt] run on [file] with [args], read
   back.  The file name is passed inside a shell command line, so it may
   not contain a quote, a dollar sign, a backquote or a backslash. *)
let autfilt args file =
  if String.exists file ~f:(fun c -> String.mem "\"'$`\\ " c) then
    refuse "the automaton file name %S contains a quote, $, backquote, backslash or space" file;
  let out =
    try
      Common.Util.Command.sync_command
        (Common.Util.Command.resolve_tool "autfilt")
        (args @ [ file ])
        []
    with Common.Util.Command.Shell_error out ->
      refuse "autfilt failed on %s (install Spot or link ./autfilt): %s" file out
  in
  of_string (String.concat ~sep:"\n" out)
