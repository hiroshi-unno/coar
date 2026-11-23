(*
while ( * ) { if ( * ) { x++; } else { x--; } }; return (high + x);

Copy 1 is scheduled demonically
Copy 2 is scheduled angelically

TS-GNI with the low input x (x1 = x2 at the start) and the high input high.  Copy 1 may
diverge; when it returns, copy 2 must be able to terminate with the same result.  Copy 2 can
move x to any integer and stop, so the property holds.

The encoding follows the paper's TS-GNI constraints: prophecy variables prx, prh for copy 1's
final x and high (copy 1 counts as final only when they are correct), a bound b on the lag d
chosen by FN_DB, and copy 2's angelic choices (exit, increment or decrement) made by one
functional predicate FN_R_sel(prx, prh, x2, high2, c) (c = 0 exit, c > 0 increment, c < 0
decrement), which both the step clauses of Inv and the well-foundedness clause read, so the
choice that WF_R2 ranks is the one the run takes.  WF_R2 ranks copy 2's iterations once copy 1
has returned with correct prophecies; it reads the prophecies, which do not change along a run,
since copy 2 terminates by moving towards a target computed from them.  The exit step is not
ranked: it leads to the final state, which only stutters.

Changed 2026-11-15 from the CAV 2021 artifact's version, whose loop only incremented x, so that
its property was false, and whose encoding wrote copy 2's loop/exit choice as independent head
disjunctions over Inv and over WF_R2; that program, encoded soundly, is
SimpleTS_GNI1_inc_only_unsat.clp.
*)

Inv(prx, prh (* prophecy variables for copy 1's final x and high *),
    0, b, b1 : bool, x1, high1, b2 : bool, x2, high2) :-
  FN_DB(x1, high1, x2, high2, b),
  b1, b2, x1 = x2.
Inv(prx, prh, d', b, b1' : bool, x1', high1, b2 : bool, x2, high2) :-
  Inv(prx, prh, d, b, b1 : bool, x1, high1, b2 : bool, x2, high2),
  SchTF(prx, prh, d, b, b1 : bool, x1, high1, b2 : bool, x2, high2),
  b1 and (b1' and x1' = x1 + 1 or b1' and x1' = x1 - 1 or !b1' and x1' = x1) or
  !b1 and !b1' and x1' = x1,
  (!b1 and prx = x1 and prh = high1 or !b2 or d' = d + 1).
Inv(prx, prh, d', b, b1 : bool, x1, high1, b2' : bool, x2', high2) :-
  Inv(prx, prh, d, b, b1 : bool, x1, high1, b2 : bool, x2, high2),
  SchFT(prx, prh, d, b, b1 : bool, x1, high1, b2 : bool, x2, high2),
  FN_R_sel(prx, prh, x2, high2, c),
  b2 and (c > 0 and b2' and x2' = x2 + 1 or
          c < 0 and b2' and x2' = x2 - 1 or
          c = 0 and !b2' and x2' = x2) or
  !b2 and !b2' and x2' = x2,
  (!b1 and prx = x1 and prh = high1 or !b2 or d' = d - 1).
Inv(prx, prh, d, b, b1' : bool, x1', high1, b2' : bool, x2', high2) :-
  Inv(prx, prh, d, b, b1 : bool, x1, high1, b2 : bool, x2, high2),
  SchTT(prx, prh, d, b, b1 : bool, x1, high1, b2 : bool, x2, high2),
  b1 and (b1' and x1' = x1 + 1 or b1' and x1' = x1 - 1 or !b1' and x1' = x1) or
  !b1 and !b1' and x1' = x1,
  FN_R_sel(prx, prh, x2, high2, c),
  b2 and (c > 0 and b2' and x2' = x2 + 1 or
          c < 0 and b2' and x2' = x2 - 1 or
          c = 0 and !b2' and x2' = x2) or
  !b2 and !b2' and x2' = x2.

(b1 or prx <> x1 or prh <> high1) :-
  Inv(prx, prh, d, b, b1 : bool, x1, high1, b2 : bool, x2, high2),
  SchTF(prx, prh, d, b, b1 : bool, x1, high1, b2 : bool, x2, high2),
  b2.
b2 :-
  Inv(prx, prh, d, b, b1 : bool, x1, high1, b2 : bool, x2, high2),
  SchFT(prx, prh, d, b, b1 : bool, x1, high1, b2 : bool, x2, high2),
  (b1 or prx <> x1 or prh <> high1).
SchTF(prx, prh, d, b, b1 : bool, x1, high1, b2 : bool, x2, high2),
SchFT(prx, prh, d, b, b1 : bool, x1, high1, b2 : bool, x2, high2),
SchTT(prx, prh, d, b, b1 : bool, x1, high1, b2 : bool, x2, high2) :-
  Inv(prx, prh, d, b, b1 : bool, x1, high1, b2 : bool, x2, high2), (b1 or prx <> x1 or prh <> high1) or b2.
-b <= d and d <= b and b >= 0 :-
  Inv(prx, prh, d, b, b1 : bool, x1, high1, b2 : bool, x2, high2), (b1 or prx <> x1 or prh <> high1), b2.

high1 + x1 = high2 + x2 :-
  Inv(prx, prh, d, b, b1 : bool, x1, high1, b2 : bool, x2, high2),
  !b1 and prx = x1 and prh = high1 (* if the prophecies are correct *), !b2.

WF_R2(prx, prh, x2, high2, prx, prh, x2', high2) :-
  Inv(prx, prh, d, b, b1 : bool, x1, high1, b2 : bool, x2, high2),
  !b1 and prx = x1 and prh = high1 (* if the prophecies are correct *),
  b2, FN_R_sel(prx, prh, x2, high2, c),
  c > 0 and x2' = x2 + 1 or c < 0 and x2' = x2 - 1.
