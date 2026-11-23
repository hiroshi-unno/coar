; ModuleID = 'NonTermination2_false-termination_Ptr2Arr.c'
source_filename = "NonTermination2_false-termination_Ptr2Arr.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !10 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !15, !DIExpression(), !16)
    #dbg_declare(ptr %3, !17, !DIExpression(), !18)
  %4 = call i32 @__VERIFIER_nondet_int(), !dbg !19
  store i32 %4, ptr %2, align 4, !dbg !20
  br label %5, !dbg !21

5:                                                ; preds = %15, %0
  %6 = load i32, ptr %2, align 4, !dbg !22
  %7 = icmp sgt i32 %6, 1, !dbg !23
  br i1 %7, label %8, label %13, !dbg !24

8:                                                ; preds = %5
  %9 = load i32, ptr %2, align 4, !dbg !25
  %10 = load i32, ptr %3, align 4, !dbg !26
  %11 = mul nsw i32 2, %10, !dbg !27
  %12 = icmp sge i32 %9, %11, !dbg !28
  br label %13

13:                                               ; preds = %8, %5
  %14 = phi i1 [ false, %5 ], [ %12, %8 ], !dbg !29
  br i1 %14, label %15, label %18, !dbg !21

15:                                               ; preds = %13
  %16 = load i32, ptr %2, align 4, !dbg !30
  store i32 %16, ptr %3, align 4, !dbg !32
  %17 = call i32 @__VERIFIER_nondet_int(), !dbg !33
  store i32 %17, ptr %2, align 4, !dbg !34
  br label %5, !dbg !21, !llvm.loop !35

18:                                               ; preds = %13
  ret i32 0, !dbg !37
}

declare i32 @__VERIFIER_nondet_int() #1

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.dbg.cu = !{!0}
!llvm.module.flags = !{!2, !3, !4, !5, !6, !7, !8}
!llvm.ident = !{!9}

!0 = distinct !DICompileUnit(language: DW_LANG_C11, file: !1, producer: "clang version 19.1.7 (/home/runner/work/llvm-project/llvm-project/clang cd708029e0b2869e80abe31ddb175f7c35361f90)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, splitDebugInlining: false, nameTableKind: None)
!1 = !DIFile(filename: "NonTermination2_false-termination_Ptr2Arr.c", directory: "/runs/direct/C/tc0482", checksumkind: CSK_MD5, checksum: "8f4a58de188d7e8dc55d4551971a412f")
!2 = !{i32 7, !"Dwarf Version", i32 5}
!3 = !{i32 2, !"Debug Info Version", i32 3}
!4 = !{i32 1, !"wchar_size", i32 4}
!5 = !{i32 8, !"PIC Level", i32 2}
!6 = !{i32 7, !"PIE Level", i32 2}
!7 = !{i32 7, !"uwtable", i32 2}
!8 = !{i32 7, !"frame-pointer", i32 2}
!9 = !{!"clang version 19.1.7 (/home/runner/work/llvm-project/llvm-project/clang cd708029e0b2869e80abe31ddb175f7c35361f90)"}
!10 = distinct !DISubprogram(name: "main", scope: !1, file: !1, line: 11, type: !11, scopeLine: 11, spFlags: DISPFlagDefinition, unit: !0, retainedNodes: !14)
!11 = !DISubroutineType(types: !12)
!12 = !{!13}
!13 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!14 = !{}
!15 = !DILocalVariable(name: "x", scope: !10, file: !1, line: 12, type: !13)
!16 = !DILocation(line: 12, column: 6, scope: !10)
!17 = !DILocalVariable(name: "oldx", scope: !10, file: !1, line: 12, type: !13)
!18 = !DILocation(line: 12, column: 9, scope: !10)
!19 = !DILocation(line: 13, column: 9, scope: !10)
!20 = !DILocation(line: 13, column: 7, scope: !10)
!21 = !DILocation(line: 14, column: 2, scope: !10)
!22 = !DILocation(line: 14, column: 9, scope: !10)
!23 = !DILocation(line: 14, column: 11, scope: !10)
!24 = !DILocation(line: 14, column: 15, scope: !10)
!25 = !DILocation(line: 14, column: 18, scope: !10)
!26 = !DILocation(line: 14, column: 25, scope: !10)
!27 = !DILocation(line: 14, column: 24, scope: !10)
!28 = !DILocation(line: 14, column: 20, scope: !10)
!29 = !DILocation(line: 0, scope: !10)
!30 = !DILocation(line: 15, column: 10, scope: !31)
!31 = distinct !DILexicalBlock(scope: !10, file: !1, line: 14, column: 31)
!32 = !DILocation(line: 15, column: 8, scope: !31)
!33 = !DILocation(line: 16, column: 7, scope: !31)
!34 = !DILocation(line: 16, column: 5, scope: !31)
!35 = distinct !{!35, !21, !36}
!36 = !DILocation(line: 17, column: 2, scope: !10)
!37 = !DILocation(line: 18, column: 2, scope: !10)
