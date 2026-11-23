; ModuleID = 'hoist/otherregion_term_fc.c'
source_filename = "hoist/otherregion_term_fc.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

@p2a_mem0_free = dso_local global i32 1, align 4, !dbg !0
@p2a_mem1_free = dso_local global i32 1, align 4, !dbg !7
@p2a_mem0 = dso_local global [100000 x i32] zeroinitializer, align 16, !dbg !10
@p2a_mem1 = dso_local global [100000 x i64] zeroinitializer, align 16, !dbg !15

; Function Attrs: noinline nounwind uwtable
define dso_local void @f(i32 noundef %0, i32 noundef %1) #0 !dbg !26 {
  %3 = alloca i32, align 4
  %4 = alloca i32, align 4
  %5 = alloca i32, align 4
  store i32 %0, ptr %3, align 4
    #dbg_declare(ptr %3, !30, !DIExpression(), !31)
  store i32 %1, ptr %4, align 4
    #dbg_declare(ptr %4, !32, !DIExpression(), !33)
    #dbg_declare(ptr %5, !34, !DIExpression(), !35)
  store i32 0, ptr %5, align 4, !dbg !35
  br label %6, !dbg !36

6:                                                ; preds = %13, %2
  %7 = load i32, ptr %5, align 4, !dbg !37
  %8 = load i32, ptr %3, align 4, !dbg !38
  %9 = sext i32 %8 to i64, !dbg !39
  %10 = getelementptr inbounds [100000 x i32], ptr @p2a_mem0, i64 0, i64 %9, !dbg !39
  %11 = load i32, ptr %10, align 4, !dbg !39
  %12 = icmp slt i32 %7, %11, !dbg !40
  br i1 %12, label %13, label %21, !dbg !36

13:                                               ; preds = %6
  %14 = load i32, ptr %4, align 4, !dbg !41
  %15 = sext i32 %14 to i64, !dbg !43
  %16 = getelementptr inbounds [100000 x i64], ptr @p2a_mem1, i64 0, i64 %15, !dbg !43
  %17 = load i64, ptr %16, align 8, !dbg !44
  %18 = add nsw i64 %17, 1, !dbg !44
  store i64 %18, ptr %16, align 8, !dbg !44
  %19 = load i32, ptr %5, align 4, !dbg !45
  %20 = add nsw i32 %19, 1, !dbg !45
  store i32 %20, ptr %5, align 4, !dbg !45
  br label %6, !dbg !36, !llvm.loop !46

21:                                               ; preds = %6
  ret void, !dbg !48
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !49 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  %4 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !52, !DIExpression(), !53)
    #dbg_declare(ptr %3, !54, !DIExpression(), !55)
    #dbg_declare(ptr %4, !56, !DIExpression(), !57)
  call void @__p2a_arbitrary_p2a_mem0(), !dbg !58
  call void @__p2a_arbitrary_p2a_mem1(), !dbg !59
  %5 = call i32 @p2a_alloc0(i32 noundef 1), !dbg !60
  store i32 %5, ptr %3, align 4, !dbg !61
  %6 = call i32 @p2a_alloc1(i32 noundef 1), !dbg !62
  store i32 %6, ptr %2, align 4, !dbg !63
  %7 = call i32 @__VERIFIER_nondet_int(), !dbg !64
  %8 = load i32, ptr %3, align 4, !dbg !65
  %9 = sext i32 %8 to i64, !dbg !66
  %10 = getelementptr inbounds [100000 x i32], ptr @p2a_mem0, i64 0, i64 %9, !dbg !66
  store i32 %7, ptr %10, align 4, !dbg !67
  %11 = load i32, ptr %2, align 4, !dbg !68
  %12 = sext i32 %11 to i64, !dbg !69
  %13 = getelementptr inbounds [100000 x i64], ptr @p2a_mem1, i64 0, i64 %12, !dbg !69
  store i64 0, ptr %13, align 8, !dbg !70
  %14 = load i32, ptr %3, align 4, !dbg !71
  %15 = load i32, ptr %2, align 4, !dbg !72
  call void @f(i32 noundef %14, i32 noundef %15), !dbg !73
  store i32 0, ptr %4, align 4, !dbg !74
  %16 = load i32, ptr %4, align 4, !dbg !75
  ret i32 %16, !dbg !76
}

; Function Attrs: noinline nounwind uwtable
define dso_local void @__p2a_arbitrary_p2a_mem0() #0 !dbg !77 {
  ret void, !dbg !80
}

; Function Attrs: noinline nounwind uwtable
define dso_local void @__p2a_arbitrary_p2a_mem1() #0 !dbg !81 {
  ret void, !dbg !82
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @p2a_alloc0(i32 noundef %0) #0 !dbg !83 {
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 %0, ptr %2, align 4
    #dbg_declare(ptr %2, !86, !DIExpression(), !87)
    #dbg_declare(ptr %3, !88, !DIExpression(), !89)
  %4 = load i32, ptr @p2a_mem0_free, align 4, !dbg !90
  store i32 %4, ptr %3, align 4, !dbg !91
  %5 = load i32, ptr %2, align 4, !dbg !92
  %6 = load i32, ptr @p2a_mem0_free, align 4, !dbg !93
  %7 = add nsw i32 %6, %5, !dbg !93
  store i32 %7, ptr @p2a_mem0_free, align 4, !dbg !93
  %8 = load i32, ptr %3, align 4, !dbg !94
  ret i32 %8, !dbg !95
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @p2a_alloc1(i32 noundef %0) #0 !dbg !96 {
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 %0, ptr %2, align 4
    #dbg_declare(ptr %2, !97, !DIExpression(), !98)
    #dbg_declare(ptr %3, !99, !DIExpression(), !100)
  %4 = load i32, ptr @p2a_mem1_free, align 4, !dbg !101
  store i32 %4, ptr %3, align 4, !dbg !102
  %5 = load i32, ptr %2, align 4, !dbg !103
  %6 = load i32, ptr @p2a_mem1_free, align 4, !dbg !104
  %7 = add nsw i32 %6, %5, !dbg !104
  store i32 %7, ptr @p2a_mem1_free, align 4, !dbg !104
  %8 = load i32, ptr %3, align 4, !dbg !105
  ret i32 %8, !dbg !106
}

declare i32 @__VERIFIER_nondet_int() #1

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.dbg.cu = !{!2}
!llvm.module.flags = !{!18, !19, !20, !21, !22, !23, !24}
!llvm.ident = !{!25}

!0 = !DIGlobalVariableExpression(var: !1, expr: !DIExpression())
!1 = distinct !DIGlobalVariable(name: "p2a_mem0_free", scope: !2, file: !3, line: 5, type: !9, isLocal: false, isDefinition: true)
!2 = distinct !DICompileUnit(language: DW_LANG_C11, file: !3, producer: "Ubuntu clang version 19.1.7 (++20250804090312+cd708029e0b2-1~exp1~20250804210325.79)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, retainedTypes: !4, globals: !6, splitDebugInlining: false, nameTableKind: None)
!3 = !DIFile(filename: "hoist/otherregion_term_fc.c", directory: "/s", checksumkind: CSK_MD5, checksum: "c0a48d36877fd41be2e041f72dde585c")
!4 = !{!5}
!5 = !DIBasicType(name: "long", size: 64, encoding: DW_ATE_signed)
!6 = !{!0, !7, !10, !15}
!7 = !DIGlobalVariableExpression(var: !8, expr: !DIExpression())
!8 = distinct !DIGlobalVariable(name: "p2a_mem1_free", scope: !2, file: !3, line: 7, type: !9, isLocal: false, isDefinition: true)
!9 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!10 = !DIGlobalVariableExpression(var: !11, expr: !DIExpression())
!11 = distinct !DIGlobalVariable(name: "p2a_mem0", scope: !2, file: !3, line: 4, type: !12, isLocal: false, isDefinition: true)
!12 = !DICompositeType(tag: DW_TAG_array_type, baseType: !9, size: 3200000, elements: !13)
!13 = !{!14}
!14 = !DISubrange(count: 100000)
!15 = !DIGlobalVariableExpression(var: !16, expr: !DIExpression())
!16 = distinct !DIGlobalVariable(name: "p2a_mem1", scope: !2, file: !3, line: 6, type: !17, isLocal: false, isDefinition: true)
!17 = !DICompositeType(tag: DW_TAG_array_type, baseType: !5, size: 6400000, elements: !13)
!18 = !{i32 7, !"Dwarf Version", i32 5}
!19 = !{i32 2, !"Debug Info Version", i32 3}
!20 = !{i32 1, !"wchar_size", i32 4}
!21 = !{i32 8, !"PIC Level", i32 2}
!22 = !{i32 7, !"PIE Level", i32 2}
!23 = !{i32 7, !"uwtable", i32 2}
!24 = !{i32 7, !"frame-pointer", i32 2}
!25 = !{!"Ubuntu clang version 19.1.7 (++20250804090312+cd708029e0b2-1~exp1~20250804210325.79)"}
!26 = distinct !DISubprogram(name: "f", scope: !3, file: !3, line: 16, type: !27, scopeLine: 17, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !29)
!27 = !DISubroutineType(types: !28)
!28 = !{null, !9, !9}
!29 = !{}
!30 = !DILocalVariable(name: "n", arg: 1, scope: !26, file: !3, line: 16, type: !9)
!31 = !DILocation(line: 16, column: 12, scope: !26)
!32 = !DILocalVariable(name: "w", arg: 2, scope: !26, file: !3, line: 16, type: !9)
!33 = !DILocation(line: 16, column: 19, scope: !26)
!34 = !DILocalVariable(name: "i", scope: !26, file: !3, line: 18, type: !9)
!35 = !DILocation(line: 18, column: 7, scope: !26)
!36 = !DILocation(line: 19, column: 3, scope: !26)
!37 = !DILocation(line: 19, column: 10, scope: !26)
!38 = !DILocation(line: 19, column: 23, scope: !26)
!39 = !DILocation(line: 19, column: 14, scope: !26)
!40 = !DILocation(line: 19, column: 12, scope: !26)
!41 = !DILocation(line: 20, column: 14, scope: !42)
!42 = distinct !DILexicalBlock(scope: !26, file: !3, line: 19, column: 27)
!43 = !DILocation(line: 20, column: 5, scope: !42)
!44 = !DILocation(line: 20, column: 17, scope: !42)
!45 = !DILocation(line: 21, column: 7, scope: !42)
!46 = distinct !{!46, !36, !47}
!47 = !DILocation(line: 22, column: 3, scope: !26)
!48 = !DILocation(line: 23, column: 3, scope: !26)
!49 = distinct !DISubprogram(name: "main", scope: !3, file: !3, line: 26, type: !50, scopeLine: 27, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !29)
!50 = !DISubroutineType(types: !51)
!51 = !{!9}
!52 = !DILocalVariable(name: "w_addr", scope: !49, file: !3, line: 28, type: !9)
!53 = !DILocation(line: 28, column: 7, scope: !49)
!54 = !DILocalVariable(name: "n_addr", scope: !49, file: !3, line: 29, type: !9)
!55 = !DILocation(line: 29, column: 7, scope: !49)
!56 = !DILocalVariable(name: "__retres", scope: !49, file: !3, line: 30, type: !9)
!57 = !DILocation(line: 30, column: 7, scope: !49)
!58 = !DILocation(line: 31, column: 3, scope: !49)
!59 = !DILocation(line: 32, column: 3, scope: !49)
!60 = !DILocation(line: 33, column: 12, scope: !49)
!61 = !DILocation(line: 33, column: 10, scope: !49)
!62 = !DILocation(line: 34, column: 12, scope: !49)
!63 = !DILocation(line: 34, column: 10, scope: !49)
!64 = !DILocation(line: 35, column: 22, scope: !49)
!65 = !DILocation(line: 35, column: 12, scope: !49)
!66 = !DILocation(line: 35, column: 3, scope: !49)
!67 = !DILocation(line: 35, column: 20, scope: !49)
!68 = !DILocation(line: 36, column: 12, scope: !49)
!69 = !DILocation(line: 36, column: 3, scope: !49)
!70 = !DILocation(line: 36, column: 20, scope: !49)
!71 = !DILocation(line: 37, column: 5, scope: !49)
!72 = !DILocation(line: 37, column: 12, scope: !49)
!73 = !DILocation(line: 37, column: 3, scope: !49)
!74 = !DILocation(line: 38, column: 12, scope: !49)
!75 = !DILocation(line: 39, column: 10, scope: !49)
!76 = !DILocation(line: 39, column: 3, scope: !49)
!77 = distinct !DISubprogram(name: "__p2a_arbitrary_p2a_mem0", scope: !3, file: !3, line: 58, type: !78, scopeLine: 59, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2)
!78 = !DISubroutineType(types: !79)
!79 = !{null}
!80 = !DILocation(line: 60, column: 3, scope: !77)
!81 = distinct !DISubprogram(name: "__p2a_arbitrary_p2a_mem1", scope: !3, file: !3, line: 63, type: !78, scopeLine: 64, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2)
!82 = !DILocation(line: 65, column: 3, scope: !81)
!83 = distinct !DISubprogram(name: "p2a_alloc0", scope: !3, file: !3, line: 42, type: !84, scopeLine: 43, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !29)
!84 = !DISubroutineType(types: !85)
!85 = !{!9, !9}
!86 = !DILocalVariable(name: "n", arg: 1, scope: !83, file: !3, line: 42, type: !9)
!87 = !DILocation(line: 42, column: 20, scope: !83)
!88 = !DILocalVariable(name: "r", scope: !83, file: !3, line: 44, type: !9)
!89 = !DILocation(line: 44, column: 7, scope: !83)
!90 = !DILocation(line: 45, column: 7, scope: !83)
!91 = !DILocation(line: 45, column: 5, scope: !83)
!92 = !DILocation(line: 46, column: 20, scope: !83)
!93 = !DILocation(line: 46, column: 17, scope: !83)
!94 = !DILocation(line: 47, column: 10, scope: !83)
!95 = !DILocation(line: 47, column: 3, scope: !83)
!96 = distinct !DISubprogram(name: "p2a_alloc1", scope: !3, file: !3, line: 50, type: !84, scopeLine: 51, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !29)
!97 = !DILocalVariable(name: "n", arg: 1, scope: !96, file: !3, line: 50, type: !9)
!98 = !DILocation(line: 50, column: 20, scope: !96)
!99 = !DILocalVariable(name: "r", scope: !96, file: !3, line: 52, type: !9)
!100 = !DILocation(line: 52, column: 7, scope: !96)
!101 = !DILocation(line: 53, column: 7, scope: !96)
!102 = !DILocation(line: 53, column: 5, scope: !96)
!103 = !DILocation(line: 54, column: 20, scope: !96)
!104 = !DILocation(line: 54, column: 17, scope: !96)
!105 = !DILocation(line: 55, column: 10, scope: !96)
!106 = !DILocation(line: 55, column: 3, scope: !96)
