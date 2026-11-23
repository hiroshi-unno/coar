; ModuleID = 'hoist/nested_term_fc.c'
source_filename = "hoist/nested_term_fc.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

@p2a_mem0_free = dso_local global i32 1, align 4, !dbg !0
@p2a_mem1_free = dso_local global i32 1, align 4, !dbg !5
@p2a_mem0 = dso_local global [100000 x i32] zeroinitializer, align 16, !dbg !8
@p2a_mem1 = dso_local global [100000 x i32] zeroinitializer, align 16, !dbg !13

; Function Attrs: noinline nounwind uwtable
define dso_local void @f(i32 noundef %0, i32 noundef %1) #0 !dbg !23 {
  %3 = alloca i32, align 4
  %4 = alloca i32, align 4
  %5 = alloca i32, align 4
  %6 = alloca i32, align 4
  store i32 %0, ptr %3, align 4
    #dbg_declare(ptr %3, !27, !DIExpression(), !28)
  store i32 %1, ptr %4, align 4
    #dbg_declare(ptr %4, !29, !DIExpression(), !30)
    #dbg_declare(ptr %5, !31, !DIExpression(), !32)
  store i32 0, ptr %5, align 4, !dbg !32
  br label %7, !dbg !33

7:                                                ; preds = %25, %2
  %8 = load i32, ptr %5, align 4, !dbg !34
  %9 = load i32, ptr %3, align 4, !dbg !35
  %10 = sext i32 %9 to i64, !dbg !36
  %11 = getelementptr inbounds [100000 x i32], ptr @p2a_mem0, i64 0, i64 %10, !dbg !36
  %12 = load i32, ptr %11, align 4, !dbg !36
  %13 = icmp slt i32 %8, %12, !dbg !37
  br i1 %13, label %14, label %28, !dbg !33

14:                                               ; preds = %7
    #dbg_declare(ptr %6, !38, !DIExpression(), !41)
  store i32 0, ptr %6, align 4, !dbg !41
  br label %15, !dbg !42

15:                                               ; preds = %22, %14
  %16 = load i32, ptr %6, align 4, !dbg !43
  %17 = load i32, ptr %4, align 4, !dbg !44
  %18 = sext i32 %17 to i64, !dbg !45
  %19 = getelementptr inbounds [100000 x i32], ptr @p2a_mem1, i64 0, i64 %18, !dbg !45
  %20 = load i32, ptr %19, align 4, !dbg !45
  %21 = icmp slt i32 %16, %20, !dbg !46
  br i1 %21, label %22, label %25, !dbg !42

22:                                               ; preds = %15
  %23 = load i32, ptr %6, align 4, !dbg !47
  %24 = add nsw i32 %23, 1, !dbg !47
  store i32 %24, ptr %6, align 4, !dbg !47
  br label %15, !dbg !42, !llvm.loop !48

25:                                               ; preds = %15
  %26 = load i32, ptr %5, align 4, !dbg !49
  %27 = add nsw i32 %26, 1, !dbg !49
  store i32 %27, ptr %5, align 4, !dbg !49
  br label %7, !dbg !33, !llvm.loop !50

28:                                               ; preds = %7
  ret void, !dbg !52
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !53 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  %4 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !56, !DIExpression(), !57)
    #dbg_declare(ptr %3, !58, !DIExpression(), !59)
    #dbg_declare(ptr %4, !60, !DIExpression(), !61)
  call void @__p2a_arbitrary_p2a_mem0(), !dbg !62
  call void @__p2a_arbitrary_p2a_mem1(), !dbg !63
  %5 = call i32 @p2a_alloc0(i32 noundef 1), !dbg !64
  store i32 %5, ptr %3, align 4, !dbg !65
  %6 = call i32 @p2a_alloc1(i32 noundef 1), !dbg !66
  store i32 %6, ptr %2, align 4, !dbg !67
  %7 = call i32 @__VERIFIER_nondet_int(), !dbg !68
  %8 = load i32, ptr %3, align 4, !dbg !69
  %9 = sext i32 %8 to i64, !dbg !70
  %10 = getelementptr inbounds [100000 x i32], ptr @p2a_mem0, i64 0, i64 %9, !dbg !70
  store i32 %7, ptr %10, align 4, !dbg !71
  %11 = call i32 @__VERIFIER_nondet_int(), !dbg !72
  %12 = load i32, ptr %2, align 4, !dbg !73
  %13 = sext i32 %12 to i64, !dbg !74
  %14 = getelementptr inbounds [100000 x i32], ptr @p2a_mem1, i64 0, i64 %13, !dbg !74
  store i32 %11, ptr %14, align 4, !dbg !75
  %15 = load i32, ptr %3, align 4, !dbg !76
  %16 = load i32, ptr %2, align 4, !dbg !77
  call void @f(i32 noundef %15, i32 noundef %16), !dbg !78
  store i32 0, ptr %4, align 4, !dbg !79
  %17 = load i32, ptr %4, align 4, !dbg !80
  ret i32 %17, !dbg !81
}

; Function Attrs: noinline nounwind uwtable
define dso_local void @__p2a_arbitrary_p2a_mem0() #0 !dbg !82 {
  ret void, !dbg !85
}

; Function Attrs: noinline nounwind uwtable
define dso_local void @__p2a_arbitrary_p2a_mem1() #0 !dbg !86 {
  ret void, !dbg !87
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @p2a_alloc0(i32 noundef %0) #0 !dbg !88 {
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 %0, ptr %2, align 4
    #dbg_declare(ptr %2, !91, !DIExpression(), !92)
    #dbg_declare(ptr %3, !93, !DIExpression(), !94)
  %4 = load i32, ptr @p2a_mem0_free, align 4, !dbg !95
  store i32 %4, ptr %3, align 4, !dbg !96
  %5 = load i32, ptr %2, align 4, !dbg !97
  %6 = load i32, ptr @p2a_mem0_free, align 4, !dbg !98
  %7 = add nsw i32 %6, %5, !dbg !98
  store i32 %7, ptr @p2a_mem0_free, align 4, !dbg !98
  %8 = load i32, ptr %3, align 4, !dbg !99
  ret i32 %8, !dbg !100
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @p2a_alloc1(i32 noundef %0) #0 !dbg !101 {
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 %0, ptr %2, align 4
    #dbg_declare(ptr %2, !102, !DIExpression(), !103)
    #dbg_declare(ptr %3, !104, !DIExpression(), !105)
  %4 = load i32, ptr @p2a_mem1_free, align 4, !dbg !106
  store i32 %4, ptr %3, align 4, !dbg !107
  %5 = load i32, ptr %2, align 4, !dbg !108
  %6 = load i32, ptr @p2a_mem1_free, align 4, !dbg !109
  %7 = add nsw i32 %6, %5, !dbg !109
  store i32 %7, ptr @p2a_mem1_free, align 4, !dbg !109
  %8 = load i32, ptr %3, align 4, !dbg !110
  ret i32 %8, !dbg !111
}

declare i32 @__VERIFIER_nondet_int() #1

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.dbg.cu = !{!2}
!llvm.module.flags = !{!15, !16, !17, !18, !19, !20, !21}
!llvm.ident = !{!22}

!0 = !DIGlobalVariableExpression(var: !1, expr: !DIExpression())
!1 = distinct !DIGlobalVariable(name: "p2a_mem0_free", scope: !2, file: !3, line: 5, type: !7, isLocal: false, isDefinition: true)
!2 = distinct !DICompileUnit(language: DW_LANG_C11, file: !3, producer: "Ubuntu clang version 19.1.7 (++20250804090312+cd708029e0b2-1~exp1~20250804210325.79)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, globals: !4, splitDebugInlining: false, nameTableKind: None)
!3 = !DIFile(filename: "hoist/nested_term_fc.c", directory: "/s", checksumkind: CSK_MD5, checksum: "01e9e55e04f311b3a2f4af3e37b0ccb1")
!4 = !{!0, !5, !8, !13}
!5 = !DIGlobalVariableExpression(var: !6, expr: !DIExpression())
!6 = distinct !DIGlobalVariable(name: "p2a_mem1_free", scope: !2, file: !3, line: 7, type: !7, isLocal: false, isDefinition: true)
!7 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!8 = !DIGlobalVariableExpression(var: !9, expr: !DIExpression())
!9 = distinct !DIGlobalVariable(name: "p2a_mem0", scope: !2, file: !3, line: 4, type: !10, isLocal: false, isDefinition: true)
!10 = !DICompositeType(tag: DW_TAG_array_type, baseType: !7, size: 3200000, elements: !11)
!11 = !{!12}
!12 = !DISubrange(count: 100000)
!13 = !DIGlobalVariableExpression(var: !14, expr: !DIExpression())
!14 = distinct !DIGlobalVariable(name: "p2a_mem1", scope: !2, file: !3, line: 6, type: !10, isLocal: false, isDefinition: true)
!15 = !{i32 7, !"Dwarf Version", i32 5}
!16 = !{i32 2, !"Debug Info Version", i32 3}
!17 = !{i32 1, !"wchar_size", i32 4}
!18 = !{i32 8, !"PIC Level", i32 2}
!19 = !{i32 7, !"PIE Level", i32 2}
!20 = !{i32 7, !"uwtable", i32 2}
!21 = !{i32 7, !"frame-pointer", i32 2}
!22 = !{!"Ubuntu clang version 19.1.7 (++20250804090312+cd708029e0b2-1~exp1~20250804210325.79)"}
!23 = distinct !DISubprogram(name: "f", scope: !3, file: !3, line: 16, type: !24, scopeLine: 17, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !26)
!24 = !DISubroutineType(types: !25)
!25 = !{null, !7, !7}
!26 = !{}
!27 = !DILocalVariable(name: "n", arg: 1, scope: !23, file: !3, line: 16, type: !7)
!28 = !DILocation(line: 16, column: 12, scope: !23)
!29 = !DILocalVariable(name: "m", arg: 2, scope: !23, file: !3, line: 16, type: !7)
!30 = !DILocation(line: 16, column: 19, scope: !23)
!31 = !DILocalVariable(name: "i", scope: !23, file: !3, line: 18, type: !7)
!32 = !DILocation(line: 18, column: 7, scope: !23)
!33 = !DILocation(line: 19, column: 3, scope: !23)
!34 = !DILocation(line: 19, column: 10, scope: !23)
!35 = !DILocation(line: 19, column: 23, scope: !23)
!36 = !DILocation(line: 19, column: 14, scope: !23)
!37 = !DILocation(line: 19, column: 12, scope: !23)
!38 = !DILocalVariable(name: "j", scope: !39, file: !3, line: 21, type: !7)
!39 = distinct !DILexicalBlock(scope: !40, file: !3, line: 20, column: 5)
!40 = distinct !DILexicalBlock(scope: !23, file: !3, line: 19, column: 27)
!41 = !DILocation(line: 21, column: 11, scope: !39)
!42 = !DILocation(line: 22, column: 7, scope: !39)
!43 = !DILocation(line: 22, column: 14, scope: !39)
!44 = !DILocation(line: 22, column: 27, scope: !39)
!45 = !DILocation(line: 22, column: 18, scope: !39)
!46 = !DILocation(line: 22, column: 16, scope: !39)
!47 = !DILocation(line: 22, column: 33, scope: !39)
!48 = distinct !{!48, !42, !47}
!49 = !DILocation(line: 24, column: 7, scope: !40)
!50 = distinct !{!50, !33, !51}
!51 = !DILocation(line: 25, column: 3, scope: !23)
!52 = !DILocation(line: 26, column: 3, scope: !23)
!53 = distinct !DISubprogram(name: "main", scope: !3, file: !3, line: 29, type: !54, scopeLine: 30, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !26)
!54 = !DISubroutineType(types: !55)
!55 = !{!7}
!56 = !DILocalVariable(name: "m_addr", scope: !53, file: !3, line: 31, type: !7)
!57 = !DILocation(line: 31, column: 7, scope: !53)
!58 = !DILocalVariable(name: "n_addr", scope: !53, file: !3, line: 32, type: !7)
!59 = !DILocation(line: 32, column: 7, scope: !53)
!60 = !DILocalVariable(name: "__retres", scope: !53, file: !3, line: 33, type: !7)
!61 = !DILocation(line: 33, column: 7, scope: !53)
!62 = !DILocation(line: 34, column: 3, scope: !53)
!63 = !DILocation(line: 35, column: 3, scope: !53)
!64 = !DILocation(line: 36, column: 12, scope: !53)
!65 = !DILocation(line: 36, column: 10, scope: !53)
!66 = !DILocation(line: 37, column: 12, scope: !53)
!67 = !DILocation(line: 37, column: 10, scope: !53)
!68 = !DILocation(line: 38, column: 22, scope: !53)
!69 = !DILocation(line: 38, column: 12, scope: !53)
!70 = !DILocation(line: 38, column: 3, scope: !53)
!71 = !DILocation(line: 38, column: 20, scope: !53)
!72 = !DILocation(line: 39, column: 22, scope: !53)
!73 = !DILocation(line: 39, column: 12, scope: !53)
!74 = !DILocation(line: 39, column: 3, scope: !53)
!75 = !DILocation(line: 39, column: 20, scope: !53)
!76 = !DILocation(line: 40, column: 5, scope: !53)
!77 = !DILocation(line: 40, column: 12, scope: !53)
!78 = !DILocation(line: 40, column: 3, scope: !53)
!79 = !DILocation(line: 41, column: 12, scope: !53)
!80 = !DILocation(line: 42, column: 10, scope: !53)
!81 = !DILocation(line: 42, column: 3, scope: !53)
!82 = distinct !DISubprogram(name: "__p2a_arbitrary_p2a_mem0", scope: !3, file: !3, line: 61, type: !83, scopeLine: 62, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2)
!83 = !DISubroutineType(types: !84)
!84 = !{null}
!85 = !DILocation(line: 63, column: 3, scope: !82)
!86 = distinct !DISubprogram(name: "__p2a_arbitrary_p2a_mem1", scope: !3, file: !3, line: 66, type: !83, scopeLine: 67, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2)
!87 = !DILocation(line: 68, column: 3, scope: !86)
!88 = distinct !DISubprogram(name: "p2a_alloc0", scope: !3, file: !3, line: 45, type: !89, scopeLine: 46, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !26)
!89 = !DISubroutineType(types: !90)
!90 = !{!7, !7}
!91 = !DILocalVariable(name: "n", arg: 1, scope: !88, file: !3, line: 45, type: !7)
!92 = !DILocation(line: 45, column: 20, scope: !88)
!93 = !DILocalVariable(name: "r", scope: !88, file: !3, line: 47, type: !7)
!94 = !DILocation(line: 47, column: 7, scope: !88)
!95 = !DILocation(line: 48, column: 7, scope: !88)
!96 = !DILocation(line: 48, column: 5, scope: !88)
!97 = !DILocation(line: 49, column: 20, scope: !88)
!98 = !DILocation(line: 49, column: 17, scope: !88)
!99 = !DILocation(line: 50, column: 10, scope: !88)
!100 = !DILocation(line: 50, column: 3, scope: !88)
!101 = distinct !DISubprogram(name: "p2a_alloc1", scope: !3, file: !3, line: 53, type: !89, scopeLine: 54, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !26)
!102 = !DILocalVariable(name: "n", arg: 1, scope: !101, file: !3, line: 53, type: !7)
!103 = !DILocation(line: 53, column: 20, scope: !101)
!104 = !DILocalVariable(name: "r", scope: !101, file: !3, line: 55, type: !7)
!105 = !DILocation(line: 55, column: 7, scope: !101)
!106 = !DILocation(line: 56, column: 7, scope: !101)
!107 = !DILocation(line: 56, column: 5, scope: !101)
!108 = !DILocation(line: 57, column: 20, scope: !101)
!109 = !DILocation(line: 57, column: 17, scope: !101)
!110 = !DILocation(line: 58, column: 10, scope: !101)
!111 = !DILocation(line: 58, column: 3, scope: !101)
