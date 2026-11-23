; ModuleID = 'p6_scalar_cell_false.c'
source_filename = "p6_scalar_cell_false.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

@p2a_cell3 = dso_local global i32 0, align 4, !dbg !0

; Function Attrs: noinline nounwind uwtable
define dso_local void @__p2a_arbitrary_p2a_cell3() #0 !dbg !14 {
  ret void, !dbg !17
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !18 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !22, !DIExpression(), !23)
  store i32 0, ptr %2, align 4, !dbg !23
  br label %3, !dbg !24

3:                                                ; preds = %13, %0
  %4 = load i32, ptr %2, align 4, !dbg !25
  %5 = icmp slt i32 %4, 2, !dbg !26
  br i1 %5, label %6, label %16, !dbg !24

6:                                                ; preds = %3
  call void @__p2a_arbitrary_p2a_cell3(), !dbg !27
  %7 = load i32, ptr %2, align 4, !dbg !29
  %8 = icmp eq i32 %7, 1, !dbg !31
  br i1 %8, label %9, label %13, !dbg !32

9:                                                ; preds = %6
  %10 = load i32, ptr @p2a_cell3, align 4, !dbg !33
  %11 = icmp eq i32 %10, 5, !dbg !34
  br i1 %11, label %12, label %13, !dbg !35

12:                                               ; preds = %9
  call void @reach_error(), !dbg !36
  br label %13, !dbg !36

13:                                               ; preds = %12, %9, %6
  store i32 0, ptr @p2a_cell3, align 4, !dbg !37
  %14 = load i32, ptr %2, align 4, !dbg !38
  %15 = add nsw i32 %14, 1, !dbg !38
  store i32 %15, ptr %2, align 4, !dbg !38
  br label %3, !dbg !24, !llvm.loop !39

16:                                               ; preds = %3
  ret i32 0, !dbg !41
}

declare void @reach_error() #1

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.dbg.cu = !{!2}
!llvm.module.flags = !{!6, !7, !8, !9, !10, !11, !12}
!llvm.ident = !{!13}

!0 = !DIGlobalVariableExpression(var: !1, expr: !DIExpression())
!1 = distinct !DIGlobalVariable(name: "p2a_cell3", scope: !2, file: !3, line: 5, type: !5, isLocal: false, isDefinition: true)
!2 = distinct !DICompileUnit(language: DW_LANG_C11, file: !3, producer: "Ubuntu clang version 19.1.7 (++20250804090312+cd708029e0b2-1~exp1~20250804210325.79)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, globals: !4, splitDebugInlining: false, nameTableKind: None)
!3 = !DIFile(filename: "p6_scalar_cell_false.c", directory: "/w", checksumkind: CSK_MD5, checksum: "0509f6d4be8862bb66e19b44753a30df")
!4 = !{!0}
!5 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!6 = !{i32 7, !"Dwarf Version", i32 5}
!7 = !{i32 2, !"Debug Info Version", i32 3}
!8 = !{i32 1, !"wchar_size", i32 4}
!9 = !{i32 8, !"PIC Level", i32 2}
!10 = !{i32 7, !"PIE Level", i32 2}
!11 = !{i32 7, !"uwtable", i32 2}
!12 = !{i32 7, !"frame-pointer", i32 2}
!13 = !{!"Ubuntu clang version 19.1.7 (++20250804090312+cd708029e0b2-1~exp1~20250804210325.79)"}
!14 = distinct !DISubprogram(name: "__p2a_arbitrary_p2a_cell3", scope: !3, file: !3, line: 6, type: !15, scopeLine: 6, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2)
!15 = !DISubroutineType(types: !16)
!16 = !{null}
!17 = !DILocation(line: 6, column: 40, scope: !14)
!18 = distinct !DISubprogram(name: "main", scope: !3, file: !3, line: 7, type: !19, scopeLine: 7, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !21)
!19 = !DISubroutineType(types: !20)
!20 = !{!5}
!21 = !{}
!22 = !DILocalVariable(name: "i", scope: !18, file: !3, line: 8, type: !5)
!23 = !DILocation(line: 8, column: 7, scope: !18)
!24 = !DILocation(line: 9, column: 3, scope: !18)
!25 = !DILocation(line: 9, column: 10, scope: !18)
!26 = !DILocation(line: 9, column: 12, scope: !18)
!27 = !DILocation(line: 10, column: 5, scope: !28)
!28 = distinct !DILexicalBlock(scope: !18, file: !3, line: 9, column: 17)
!29 = !DILocation(line: 11, column: 9, scope: !30)
!30 = distinct !DILexicalBlock(scope: !28, file: !3, line: 11, column: 9)
!31 = !DILocation(line: 11, column: 11, scope: !30)
!32 = !DILocation(line: 11, column: 16, scope: !30)
!33 = !DILocation(line: 11, column: 19, scope: !30)
!34 = !DILocation(line: 11, column: 29, scope: !30)
!35 = !DILocation(line: 11, column: 9, scope: !28)
!36 = !DILocation(line: 11, column: 35, scope: !30)
!37 = !DILocation(line: 12, column: 15, scope: !28)
!38 = !DILocation(line: 13, column: 6, scope: !28)
!39 = distinct !{!39, !24, !40}
!40 = !DILocation(line: 14, column: 3, scope: !18)
!41 = !DILocation(line: 15, column: 3, scope: !18)
