; The same phi with undef: still refused.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

declare i32 @__VERIFIER_nondet_int()

define i32 @main() {
entry:
  %x = call i32 @__VERIFIER_nondet_int()
  %c = icmp sgt i32 %x, 0
  br i1 %c, label %pos, label %join

dead:
  br label %join

pos:
  br label %join

join:
  %p = phi i32 [ 1, %pos ], [ 0, %entry ], [ undef, %dead ]
  ret i32 %p
}

!llvm.module.flags = !{!0}
!0 = !{i32 2, !"Debug Info Version", i32 3}
