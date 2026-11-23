(*
while ( * ) { x++; }; return (high + x);

Copy 1 is scheduled demonically
Copy 2 is scheduled angelically

TS-GNI for the program whose loop only increments x.  The property is false: with
high_1 = 0, high_2 = 1 and x_1 = x_2 = 0: copy 1 leaves the loop at once and returns 0, while
copy 2 returns 1 + x_2 >= 1 whatever it does.  So the constraints are unsatisfiable.

The encoding is the paper's TS-GNI constraints, as in SimpleTS_GNI1_sat.clp (whose loop also
decrements, so that its property holds): prophecy variables prx, prh for copy 1's final x and
high, a lag bound chosen by FN_DB, and copy 2's angelic choice (c = 0 exit, any other c one more
increment) made by one functional predicate FN_R_sel(prx, prh, x2, high2, c) that both the
step clauses of Inv and the well-foundedness clause WF_R2 read.

The file the CAV 2021 artifact ran under the name SimpleTS_GNI1 encoded this program
unsoundly and was answered sat: copy 2's loop/exit choice was written as two independent head
disjunctions, one over Inv and one over WF_R2, so a solution could keep copy 2 looping in Inv
while WF_R2 ranked only the exit step (and its final-state branch set x22 = x1).  Replaced by
this file on 2026-11-15.
*)

Inv(prx, prh (* prophecy variables for copy 1's final x and high *),
    0, b, b1 : bool, x1, high1, b2 : bool, x2, high2) :-
  FN_DB(x1, high1, x2, high2, b),
  b1, b2, x1 = x2.
Inv(prx, prh, d', b, b1' : bool, x1', high1, b2 : bool, x2, high2) :-
  Inv(prx, prh, d, b, b1 : bool, x1, high1, b2 : bool, x2, high2),
  SchTF(prx, prh, d, b, b1 : bool, x1, high1, b2 : bool, x2, high2),
  b1 and (b1' and x1' = x1 + 1 or !b1' and x1' = x1) or
  !b1 and !b1' and x1' = x1,
  (!b1 and prx = x1 and prh = high1 or !b2 or d' = d + 1).
Inv(prx, prh, d', b, b1 : bool, x1, high1, b2' : bool, x2', high2) :-
  Inv(prx, prh, d, b, b1 : bool, x1, high1, b2 : bool, x2, high2),
  SchFT(prx, prh, d, b, b1 : bool, x1, high1, b2 : bool, x2, high2),
  FN_R_sel(prx, prh, x2, high2, c),
  b2 and (c <> 0 and b2' and x2' = x2 + 1 or
          c = 0 and !b2' and x2' = x2) or
  !b2 and !b2' and x2' = x2,
  (!b1 and prx = x1 and prh = high1 or !b2 or d' = d - 1).
Inv(prx, prh, d, b, b1' : bool, x1', high1, b2' : bool, x2', high2) :-
  Inv(prx, prh, d, b, b1 : bool, x1, high1, b2 : bool, x2, high2),
  SchTT(prx, prh, d, b, b1 : bool, x1, high1, b2 : bool, x2, high2),
  b1 and (b1' and x1' = x1 + 1 or !b1' and x1' = x1) or
  !b1 and !b1' and x1' = x1,
  FN_R_sel(prx, prh, x2, high2, c),
  b2 and (c <> 0 and b2' and x2' = x2 + 1 or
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
  c <> 0 and x2' = x2 + 1.
