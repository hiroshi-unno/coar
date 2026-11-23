; ModuleID = 'p6_input_error_term_true.c'
source_filename = "p6_input_error_term_true.c"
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
  br label %4, !dbg !18

4:                                                ; preds = %0, %8
  %5 = load i32, ptr %2, align 4, !dbg !19
  %6 = icmp sgt i32 %5, 100, !dbg !22
  br i1 %6, label %7, label %8, !dbg !23

7:                                                ; preds = %4
  call void @__p2a_input_reach_error(), !dbg !24
  br label %8, !dbg !24

8:                                                ; preds = %7, %4
  %9 = load i32, ptr %2, align 4, !dbg !25
  %10 = add nsw i32 %9, 1, !dbg !25
  store i32 %10, ptr %2, align 4, !dbg !25
  br label %4, !dbg !18, !llvm.loop !26
}

declare i32 @__VERIFIER_nondet_int() #1

declare void @__p2a_input_reach_error() #1

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.dbg.cu = !{!0}
!llvm.module.flags = !{!2, !3, !4, !5, !6, !7, !8}
!llvm.ident = !{!9}

!0 = distinct !DICompileUnit(language: DW_LANG_C11, file: !1, producer: "Ubuntu clang version 19.1.7 (++20250804090312+cd708029e0b2-1~exp1~20250804210325.79)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, splitDebugInlining: false, nameTableKind: None)
!1 = !DIFile(filename: "p6_input_error_term_true.c", directory: "/w", checksumkind: CSK_MD5, checksum: "43ee213abc4edded51a9585c5ed59dcc")
!2 = !{i32 7, !"Dwarf Version", i32 5}
!3 = !{i32 2, !"Debug Info Version", i32 3}
!4 = !{i32 1, !"wchar_size", i32 4}
!5 = !{i32 8, !"PIC Level", i32 2}
!6 = !{i32 7, !"PIE Level", i32 2}
!7 = !{i32 7, !"uwtable", i32 2}
!8 = !{i32 7, !"frame-pointer", i32 2}
!9 = !{!"Ubuntu clang version 19.1.7 (++20250804090312+cd708029e0b2-1~exp1~20250804210325.79)"}
!10 = distinct !DISubprogram(name: "main", scope: !1, file: !1, line: 5, type: !11, scopeLine: 5, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !0, retainedNodes: !14)
!11 = !DISubroutineType(types: !12)
!12 = !{!13}
!13 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!14 = !{}
!15 = !DILocalVariable(name: "x", scope: !10, file: !1, line: 6, type: !13)
!16 = !DILocation(line: 6, column: 7, scope: !10)
!17 = !DILocation(line: 6, column: 11, scope: !10)
!18 = !DILocation(line: 7, column: 3, scope: !10)
!19 = !DILocation(line: 8, column: 9, scope: !20)
!20 = distinct !DILexicalBlock(scope: !21, file: !1, line: 8, column: 9)
!21 = distinct !DILexicalBlock(scope: !10, file: !1, line: 7, column: 13)
!22 = !DILocation(line: 8, column: 11, scope: !20)
!23 = !DILocation(line: 8, column: 9, scope: !21)
!24 = !DILocation(line: 8, column: 18, scope: !20)
!25 = !DILocation(line: 9, column: 6, scope: !21)
!26 = distinct !{!26, !18, !27}
!27 = !DILocation(line: 10, column: 3, scope: !10)
