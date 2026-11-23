; ModuleID = 'p1_verifier_error_safe_false.c'
source_filename = "p1_verifier_error_safe_false.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !10 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !15, !DIExpression(), !16)
  %3 = call i32 @__VERIFIER_nondet_int(), !dbg !17
  store i32 %3, ptr %2, align 4, !dbg !16
  %4 = load i32, ptr %2, align 4, !dbg !18
  %5 = icmp sgt i32 %4, 10, !dbg !20
  br i1 %5, label %6, label %10, !dbg !21

6:                                                ; preds = %0
  %7 = load i32, ptr %2, align 4, !dbg !22
  %8 = icmp slt i32 %7, 12, !dbg !23
  br i1 %8, label %9, label %10, !dbg !24

9:                                                ; preds = %6
  call void (...) @__VERIFIER_error() #3, !dbg !25
  unreachable, !dbg !25

10:                                               ; preds = %6, %0
  ret i32 0, !dbg !26
}

declare i32 @__VERIFIER_nondet_int() #1

; Function Attrs: noreturn
declare void @__VERIFIER_error(...) #2

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { noreturn "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { noreturn }

!llvm.dbg.cu = !{!0}
!llvm.module.flags = !{!2, !3, !4, !5, !6, !7, !8}
!llvm.ident = !{!9}

!0 = distinct !DICompileUnit(language: DW_LANG_C11, file: !1, producer: "Ubuntu clang version 19.1.7 (++20250804090312+cd708029e0b2-1~exp1~20250804210325.79)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, splitDebugInlining: false, nameTableKind: None)
!1 = !DIFile(filename: "p1_verifier_error_safe_false.c", directory: "/w", checksumkind: CSK_MD5, checksum: "bc57209f424f5ce09ef5af16e1612495")
!2 = !{i32 7, !"Dwarf Version", i32 5}
!3 = !{i32 2, !"Debug Info Version", i32 3}
!4 = !{i32 1, !"wchar_size", i32 4}
!5 = !{i32 8, !"PIC Level", i32 2}
!6 = !{i32 7, !"PIE Level", i32 2}
!7 = !{i32 7, !"uwtable", i32 2}
!8 = !{i32 7, !"frame-pointer", i32 2}
!9 = !{!"Ubuntu clang version 19.1.7 (++20250804090312+cd708029e0b2-1~exp1~20250804210325.79)"}
!10 = distinct !DISubprogram(name: "main", scope: !1, file: !1, line: 4, type: !11, scopeLine: 4, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !0, retainedNodes: !14)
!11 = !DISubroutineType(types: !12)
!12 = !{!13}
!13 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!14 = !{}
!15 = !DILocalVariable(name: "x", scope: !10, file: !1, line: 5, type: !13)
!16 = !DILocation(line: 5, column: 7, scope: !10)
!17 = !DILocation(line: 5, column: 11, scope: !10)
!18 = !DILocation(line: 6, column: 7, scope: !19)
!19 = distinct !DILexicalBlock(scope: !10, file: !1, line: 6, column: 7)
!20 = !DILocation(line: 6, column: 9, scope: !19)
!21 = !DILocation(line: 6, column: 14, scope: !19)
!22 = !DILocation(line: 6, column: 17, scope: !19)
!23 = !DILocation(line: 6, column: 19, scope: !19)
!24 = !DILocation(line: 6, column: 7, scope: !10)
!25 = !DILocation(line: 6, column: 25, scope: !19)
!26 = !DILocation(line: 7, column: 3, scope: !10)
