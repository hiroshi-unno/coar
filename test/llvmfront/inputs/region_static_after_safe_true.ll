; ModuleID = 'p6_static_after_true.c'
source_filename = "p6_static_after_true.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

@p2a_region0 = dso_local global [100000 x i32] zeroinitializer, align 16, !dbg !0

; Function Attrs: noinline nounwind uwtable
define dso_local void @__p2a_arbitrary_p2a_region0() #0 !dbg !17 {
  ret void, !dbg !20
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !21 {
  %1 = alloca i32, align 4
  store i32 0, ptr %1, align 4
  call void @__p2a_arbitrary_p2a_region0(), !dbg !24
  store i32 0, ptr @p2a_region0, align 16, !dbg !25
  %2 = load i32, ptr @p2a_region0, align 16, !dbg !26
  %3 = icmp ne i32 %2, 0, !dbg !28
  br i1 %3, label %4, label %5, !dbg !29

4:                                                ; preds = %0
  call void @reach_error(), !dbg !30
  br label %5, !dbg !30

5:                                                ; preds = %4, %0
  ret i32 0, !dbg !31
}

declare void @reach_error() #1

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.dbg.cu = !{!2}
!llvm.module.flags = !{!9, !10, !11, !12, !13, !14, !15}
!llvm.ident = !{!16}

!0 = !DIGlobalVariableExpression(var: !1, expr: !DIExpression())
!1 = distinct !DIGlobalVariable(name: "p2a_region0", scope: !2, file: !3, line: 5, type: !5, isLocal: false, isDefinition: true)
!2 = distinct !DICompileUnit(language: DW_LANG_C11, file: !3, producer: "Ubuntu clang version 19.1.7 (++20250804090312+cd708029e0b2-1~exp1~20250804210325.79)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, globals: !4, splitDebugInlining: false, nameTableKind: None)
!3 = !DIFile(filename: "p6_static_after_true.c", directory: "/w", checksumkind: CSK_MD5, checksum: "491f73a000e1a76605a2c13b7ba87eae")
!4 = !{!0}
!5 = !DICompositeType(tag: DW_TAG_array_type, baseType: !6, size: 3200000, elements: !7)
!6 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!7 = !{!8}
!8 = !DISubrange(count: 100000)
!9 = !{i32 7, !"Dwarf Version", i32 5}
!10 = !{i32 2, !"Debug Info Version", i32 3}
!11 = !{i32 1, !"wchar_size", i32 4}
!12 = !{i32 8, !"PIC Level", i32 2}
!13 = !{i32 7, !"PIE Level", i32 2}
!14 = !{i32 7, !"uwtable", i32 2}
!15 = !{i32 7, !"frame-pointer", i32 2}
!16 = !{!"Ubuntu clang version 19.1.7 (++20250804090312+cd708029e0b2-1~exp1~20250804210325.79)"}
!17 = distinct !DISubprogram(name: "__p2a_arbitrary_p2a_region0", scope: !3, file: !3, line: 6, type: !18, scopeLine: 6, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2)
!18 = !DISubroutineType(types: !19)
!19 = !{null}
!20 = !DILocation(line: 6, column: 42, scope: !17)
!21 = distinct !DISubprogram(name: "main", scope: !3, file: !3, line: 7, type: !22, scopeLine: 7, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2)
!22 = !DISubroutineType(types: !23)
!23 = !{!6}
!24 = !DILocation(line: 8, column: 3, scope: !21)
!25 = !DILocation(line: 9, column: 18, scope: !21)
!26 = !DILocation(line: 10, column: 7, scope: !27)
!27 = distinct !DILexicalBlock(scope: !21, file: !3, line: 10, column: 7)
!28 = !DILocation(line: 10, column: 22, scope: !27)
!29 = !DILocation(line: 10, column: 7, scope: !21)
!30 = !DILocation(line: 10, column: 28, scope: !27)
!31 = !DILocation(line: 11, column: 3, scope: !21)
