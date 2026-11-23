; INT_MIN / -1 and INT_MIN % -1 overflow (UB in C); an nsw shift and
; llvm.abs with its flag true do at INT_MIN too.  Written by hand: x / y,
; x % y, x << 1 and abs(x) on nondet ints.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

declare i32 @__VERIFIER_nondet_int()
declare i32 @llvm.abs.i32(i32, i1)

define i32 @main() {
entry:
  %x = call i32 @__VERIFIER_nondet_int()
  %y = call i32 @__VERIFIER_nondet_int()
  %nz = icmp ne i32 %y, 0
  br i1 %nz, label %div, label %done

div:
  %q = sdiv i32 %x, %y
  %r = srem i32 %x, %y
  %s = shl nsw i32 %x, 1
  %a = call i32 @llvm.abs.i32(i32 %x, i1 true)
  %t1 = add i32 %q, %r
  %t2 = add i32 %s, %a
  %t = add i32 %t1, %t2
  br label %done

done:
  %p = phi i32 [ %t, %div ], [ 0, %entry ]
  ret i32 %p
}

!llvm.module.flags = !{!0}
!0 = !{i32 2, !"Debug Info Version", i32 3}
