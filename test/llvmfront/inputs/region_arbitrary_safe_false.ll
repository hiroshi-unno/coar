; ModuleID = 'p6_arbitrary_safe_false.c'
source_filename = "p6_arbitrary_safe_false.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

@p2a_region0_free = dso_local global i32 0, align 4, !dbg !0
@p2a_region0 = dso_local global [100000 x i32] zeroinitializer, align 16, !dbg !5

; Function Attrs: noinline nounwind uwtable
define dso_local void @__p2a_arbitrary_p2a_region0() #0 !dbg !19 {
  ret void, !dbg !22
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !23 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  store i32 0, ptr %1, align 4
  call void @__p2a_arbitrary_p2a_region0(), !dbg !27
    #dbg_declare(ptr %2, !28, !DIExpression(), !29)
  %3 = load i32, ptr @p2a_region0_free, align 4, !dbg !30
  store i32 %3, ptr %2, align 4, !dbg !29
  %4 = load i32, ptr @p2a_region0_free, align 4, !dbg !31
  %5 = add nsw i32 %4, 1, !dbg !31
  store i32 %5, ptr @p2a_region0_free, align 4, !dbg !31
  %6 = load i32, ptr %2, align 4, !dbg !32
  %7 = sext i32 %6 to i64, !dbg !34
  %8 = getelementptr inbounds [100000 x i32], ptr @p2a_region0, i64 0, i64 %7, !dbg !34
  %9 = load i32, ptr %8, align 4, !dbg !34
  %10 = icmp eq i32 %9, 7, !dbg !35
  br i1 %10, label %11, label %12, !dbg !36

11:                                               ; preds = %0
  call void @reach_error(), !dbg !37
  br label %12, !dbg !37

12:                                               ; preds = %11, %0
  ret i32 0, !dbg !38
}

declare void @reach_error() #1

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.dbg.cu = !{!2}
!llvm.module.flags = !{!11, !12, !13, !14, !15, !16, !17}
!llvm.ident = !{!18}

!0 = !DIGlobalVariableExpression(var: !1, expr: !DIExpression())
!1 = distinct !DIGlobalVariable(name: "p2a_region0_free", scope: !2, file: !3, line: 4, type: !8, isLocal: false, isDefinition: true)
!2 = distinct !DICompileUnit(language: DW_LANG_C11, file: !3, producer: "Ubuntu clang version 19.1.7 (++20250804090312+cd708029e0b2-1~exp1~20250804210325.79)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, globals: !4, splitDebugInlining: false, nameTableKind: None)
!3 = !DIFile(filename: "p6_arbitrary_safe_false.c", directory: "/w", checksumkind: CSK_MD5, checksum: "c575b1ac397defb7b3512a4c64e9c9ba")
!4 = !{!0, !5}
!5 = !DIGlobalVariableExpression(var: !6, expr: !DIExpression())
!6 = distinct !DIGlobalVariable(name: "p2a_region0", scope: !2, file: !3, line: 3, type: !7, isLocal: false, isDefinition: true)
!7 = !DICompositeType(tag: DW_TAG_array_type, baseType: !8, size: 3200000, elements: !9)
!8 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!9 = !{!10}
!10 = !DISubrange(count: 100000)
!11 = !{i32 7, !"Dwarf Version", i32 5}
!12 = !{i32 2, !"Debug Info Version", i32 3}
!13 = !{i32 1, !"wchar_size", i32 4}
!14 = !{i32 8, !"PIC Level", i32 2}
!15 = !{i32 7, !"PIE Level", i32 2}
!16 = !{i32 7, !"uwtable", i32 2}
!17 = !{i32 7, !"frame-pointer", i32 2}
!18 = !{!"Ubuntu clang version 19.1.7 (++20250804090312+cd708029e0b2-1~exp1~20250804210325.79)"}
!19 = distinct !DISubprogram(name: "__p2a_arbitrary_p2a_region0", scope: !3, file: !3, line: 5, type: !20, scopeLine: 5, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2)
!20 = !DISubroutineType(types: !21)
!21 = !{null}
!22 = !DILocation(line: 5, column: 42, scope: !19)
!23 = distinct !DISubprogram(name: "main", scope: !3, file: !3, line: 6, type: !24, scopeLine: 6, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !26)
!24 = !DISubroutineType(types: !25)
!25 = !{!8}
!26 = !{}
!27 = !DILocation(line: 7, column: 3, scope: !23)
!28 = !DILocalVariable(name: "p", scope: !23, file: !3, line: 8, type: !8)
!29 = !DILocation(line: 8, column: 7, scope: !23)
!30 = !DILocation(line: 8, column: 11, scope: !23)
!31 = !DILocation(line: 8, column: 46, scope: !23)
!32 = !DILocation(line: 9, column: 19, scope: !33)
!33 = distinct !DILexicalBlock(scope: !23, file: !3, line: 9, column: 7)
!34 = !DILocation(line: 9, column: 7, scope: !33)
!35 = !DILocation(line: 9, column: 22, scope: !33)
!36 = !DILocation(line: 9, column: 7, scope: !23)
!37 = !DILocation(line: 9, column: 28, scope: !33)
!38 = !DILocation(line: 10, column: 3, scope: !23)
