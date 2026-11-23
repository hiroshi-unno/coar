; ModuleID = 'witness_helper_param_name_true.c'
source_filename = "witness_helper_param_name_true.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@p2a_mem0_free = dso_local global i32 1, align 4, !dbg !0
@p2a_mem0 = dso_local global [100000 x i32] zeroinitializer, align 16, !dbg !7

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !20 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  %4 = alloca i32, align 4
  %5 = alloca i32, align 4
  %6 = alloca i32, align 4
  %7 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !23, !DIExpression(), !24)
    #dbg_declare(ptr %3, !25, !DIExpression(), !26)
    #dbg_declare(ptr %4, !27, !DIExpression(), !28)
    #dbg_declare(ptr %5, !29, !DIExpression(), !30)
  call void @__p2a_arbitrary_p2a_mem0(), !dbg !31
    #dbg_declare(ptr %6, !32, !DIExpression(), !33)
  %8 = call i32 @__VERIFIER_nondet_int(), !dbg !34
  store i32 %8, ptr %6, align 4, !dbg !33
  %9 = load i32, ptr %6, align 4, !dbg !35
  %10 = icmp sge i32 %9, 0, !dbg !37
  br i1 %10, label %11, label %12, !dbg !38

11:                                               ; preds = %0
  store i32 0, ptr %4, align 4, !dbg !39
  br label %43, !dbg !41

12:                                               ; preds = %0
  %13 = call i32 @__VERIFIER_nondet_int(), !dbg !42
  store i32 %13, ptr %3, align 4, !dbg !43
  %14 = load i32, ptr %3, align 4, !dbg !44
  %15 = icmp ne i32 %14, 0, !dbg !44
  br i1 %15, label %16, label %18, !dbg !46

16:                                               ; preds = %12
  %17 = call i32 @p2a_alloc0(i32 noundef 4), !dbg !47
  store i32 %17, ptr %5, align 4, !dbg !48
  br label %19, !dbg !49

18:                                               ; preds = %12
  store i32 0, ptr %5, align 4, !dbg !50
  br label %19

19:                                               ; preds = %18, %16
  %20 = load i32, ptr %5, align 4, !dbg !51
  %21 = icmp ne i32 %20, 0, !dbg !51
  br i1 %21, label %23, label %22, !dbg !53

22:                                               ; preds = %19
  store i32 0, ptr %4, align 4, !dbg !54
  br label %43, !dbg !56

23:                                               ; preds = %19
  %24 = load i32, ptr %5, align 4, !dbg !57
  store i32 %24, ptr %2, align 4, !dbg !58
  %25 = load i32, ptr %2, align 4, !dbg !59
  call void @p2a_memset0(i32 noundef %25, i32 noundef 4, i32 noundef 0), !dbg !60
    #dbg_declare(ptr %7, !61, !DIExpression(), !63)
  store i32 0, ptr %7, align 4, !dbg !63
  br label %26, !dbg !64

26:                                               ; preds = %29, %23
  %27 = load i32, ptr %7, align 4, !dbg !65
  %28 = icmp slt i32 %27, 4, !dbg !66
  br i1 %28, label %29, label %38, !dbg !64

29:                                               ; preds = %26
  %30 = load i32, ptr %7, align 4, !dbg !67
  %31 = load i32, ptr %5, align 4, !dbg !69
  %32 = load i32, ptr %7, align 4, !dbg !70
  %33 = add nsw i32 %31, %32, !dbg !71
  %34 = sext i32 %33 to i64, !dbg !72
  %35 = getelementptr inbounds [100000 x i32], ptr @p2a_mem0, i64 0, i64 %34, !dbg !72
  store i32 %30, ptr %35, align 4, !dbg !73
  %36 = load i32, ptr %7, align 4, !dbg !74
  %37 = add nsw i32 %36, 1, !dbg !74
  store i32 %37, ptr %7, align 4, !dbg !74
  br label %26, !dbg !64, !llvm.loop !75

38:                                               ; preds = %26
  %39 = load i32, ptr %6, align 4, !dbg !77
  %40 = icmp sge i32 %39, 0, !dbg !79
  br i1 %40, label %41, label %42, !dbg !80

41:                                               ; preds = %38
  call void @reach_error(), !dbg !81
  br label %42, !dbg !81

42:                                               ; preds = %41, %38
  store i32 0, ptr %4, align 4, !dbg !82
  br label %43, !dbg !83

43:                                               ; preds = %42, %22, %11
    #dbg_label(!84, !85)
  %44 = load i32, ptr %4, align 4, !dbg !86
  ret i32 %44, !dbg !87
}

; Function Attrs: noinline nounwind uwtable
define dso_local void @__p2a_arbitrary_p2a_mem0() #0 !dbg !88 {
  ret void, !dbg !91
}

declare i32 @__VERIFIER_nondet_int() #1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @p2a_alloc0(i32 noundef %0) #0 !dbg !92 {
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 %0, ptr %2, align 4
    #dbg_declare(ptr %2, !95, !DIExpression(), !96)
    #dbg_declare(ptr %3, !97, !DIExpression(), !98)
  %4 = load i32, ptr @p2a_mem0_free, align 4, !dbg !99
  store i32 %4, ptr %3, align 4, !dbg !100
  %5 = load i32, ptr %2, align 4, !dbg !101
  %6 = load i32, ptr @p2a_mem0_free, align 4, !dbg !102
  %7 = add nsw i32 %6, %5, !dbg !102
  store i32 %7, ptr @p2a_mem0_free, align 4, !dbg !102
  %8 = load i32, ptr %3, align 4, !dbg !103
  ret i32 %8, !dbg !104
}

; Function Attrs: noinline nounwind uwtable
define dso_local void @p2a_memset0(i32 noundef %0, i32 noundef %1, i32 noundef %2) #0 !dbg !105 {
  %4 = alloca i32, align 4
  %5 = alloca i32, align 4
  %6 = alloca i32, align 4
  %7 = alloca i32, align 4
  store i32 %0, ptr %4, align 4
    #dbg_declare(ptr %4, !108, !DIExpression(), !109)
  store i32 %1, ptr %5, align 4
    #dbg_declare(ptr %5, !110, !DIExpression(), !111)
  store i32 %2, ptr %6, align 4
    #dbg_declare(ptr %6, !112, !DIExpression(), !113)
    #dbg_declare(ptr %7, !114, !DIExpression(), !115)
  store i32 0, ptr %7, align 4, !dbg !116
  br label %8, !dbg !117

8:                                                ; preds = %12, %3
  %9 = load i32, ptr %7, align 4, !dbg !118
  %10 = load i32, ptr %5, align 4, !dbg !119
  %11 = icmp slt i32 %9, %10, !dbg !120
  br i1 %11, label %12, label %21, !dbg !117

12:                                               ; preds = %8
  %13 = load i32, ptr %6, align 4, !dbg !121
  %14 = load i32, ptr %4, align 4, !dbg !123
  %15 = load i32, ptr %7, align 4, !dbg !124
  %16 = add nsw i32 %14, %15, !dbg !125
  %17 = sext i32 %16 to i64, !dbg !126
  %18 = getelementptr inbounds [100000 x i32], ptr @p2a_mem0, i64 0, i64 %17, !dbg !126
  store i32 %13, ptr %18, align 4, !dbg !127
  %19 = load i32, ptr %7, align 4, !dbg !128
  %20 = add nsw i32 %19, 1, !dbg !128
  store i32 %20, ptr %7, align 4, !dbg !128
  br label %8, !dbg !117, !llvm.loop !129

21:                                               ; preds = %8
  ret void, !dbg !131
}

declare void @reach_error() #1

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.dbg.cu = !{!2}
!llvm.module.flags = !{!12, !13, !14, !15, !16, !17, !18}
!llvm.ident = !{!19}

!0 = !DIGlobalVariableExpression(var: !1, expr: !DIExpression())
!1 = distinct !DIGlobalVariable(name: "p2a_mem0_free", scope: !2, file: !3, line: 20, type: !5, isLocal: false, isDefinition: true)
!2 = distinct !DICompileUnit(language: DW_LANG_C11, file: !3, producer: "clang version 19.1.7 (/home/runner/work/llvm-project/llvm-project/clang cd708029e0b2869e80abe31ddb175f7c35361f90)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, retainedTypes: !4, globals: !6, splitDebugInlining: false, nameTableKind: None)
!3 = !DIFile(filename: "witness_helper_param_name_true.c", directory: "in", checksumkind: CSK_MD5, checksum: "230965f0eac8e36c964d597612642c33")
!4 = !{!5}
!5 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!6 = !{!0, !7}
!7 = !DIGlobalVariableExpression(var: !8, expr: !DIExpression())
!8 = distinct !DIGlobalVariable(name: "p2a_mem0", scope: !2, file: !3, line: 19, type: !9, isLocal: false, isDefinition: true)
!9 = !DICompositeType(tag: DW_TAG_array_type, baseType: !5, size: 3200000, elements: !10)
!10 = !{!11}
!11 = !DISubrange(count: 100000)
!12 = !{i32 7, !"Dwarf Version", i32 5}
!13 = !{i32 2, !"Debug Info Version", i32 3}
!14 = !{i32 1, !"wchar_size", i32 4}
!15 = !{i32 8, !"PIC Level", i32 2}
!16 = !{i32 7, !"PIE Level", i32 2}
!17 = !{i32 7, !"uwtable", i32 2}
!18 = !{i32 7, !"frame-pointer", i32 2}
!19 = !{!"clang version 19.1.7 (/home/runner/work/llvm-project/llvm-project/clang cd708029e0b2869e80abe31ddb175f7c35361f90)"}
!20 = distinct !DISubprogram(name: "main", scope: !3, file: !3, line: 27, type: !21, scopeLine: 28, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !22)
!21 = !DISubroutineType(types: !4)
!22 = !{}
!23 = !DILocalVariable(name: "p2a_t", scope: !20, file: !3, line: 29, type: !5)
!24 = !DILocation(line: 29, column: 7, scope: !20)
!25 = !DILocalVariable(name: "__p2a_alloc_ok", scope: !20, file: !3, line: 30, type: !5)
!26 = !DILocation(line: 30, column: 7, scope: !20)
!27 = !DILocalVariable(name: "__retres", scope: !20, file: !3, line: 31, type: !5)
!28 = !DILocation(line: 31, column: 7, scope: !20)
!29 = !DILocalVariable(name: "a", scope: !20, file: !3, line: 32, type: !5)
!30 = !DILocation(line: 32, column: 7, scope: !20)
!31 = !DILocation(line: 33, column: 3, scope: !20)
!32 = !DILocalVariable(name: "i", scope: !20, file: !3, line: 34, type: !5)
!33 = !DILocation(line: 34, column: 7, scope: !20)
!34 = !DILocation(line: 34, column: 11, scope: !20)
!35 = !DILocation(line: 35, column: 7, scope: !36)
!36 = distinct !DILexicalBlock(scope: !20, file: !3, line: 35, column: 7)
!37 = !DILocation(line: 35, column: 9, scope: !36)
!38 = !DILocation(line: 35, column: 7, scope: !20)
!39 = !DILocation(line: 36, column: 14, scope: !40)
!40 = distinct !DILexicalBlock(scope: !36, file: !3, line: 35, column: 15)
!41 = !DILocation(line: 37, column: 5, scope: !40)
!42 = !DILocation(line: 39, column: 20, scope: !20)
!43 = !DILocation(line: 39, column: 18, scope: !20)
!44 = !DILocation(line: 40, column: 7, scope: !45)
!45 = distinct !DILexicalBlock(scope: !20, file: !3, line: 40, column: 7)
!46 = !DILocation(line: 40, column: 7, scope: !20)
!47 = !DILocation(line: 40, column: 27, scope: !45)
!48 = !DILocation(line: 40, column: 25, scope: !45)
!49 = !DILocation(line: 40, column: 23, scope: !45)
!50 = !DILocation(line: 40, column: 56, scope: !45)
!51 = !DILocation(line: 41, column: 9, scope: !52)
!52 = distinct !DILexicalBlock(scope: !20, file: !3, line: 41, column: 7)
!53 = !DILocation(line: 41, column: 7, scope: !20)
!54 = !DILocation(line: 42, column: 14, scope: !55)
!55 = distinct !DILexicalBlock(scope: !52, file: !3, line: 41, column: 12)
!56 = !DILocation(line: 43, column: 5, scope: !55)
!57 = !DILocation(line: 45, column: 11, scope: !20)
!58 = !DILocation(line: 45, column: 9, scope: !20)
!59 = !DILocation(line: 46, column: 15, scope: !20)
!60 = !DILocation(line: 46, column: 3, scope: !20)
!61 = !DILocalVariable(name: "j", scope: !62, file: !3, line: 48, type: !5)
!62 = distinct !DILexicalBlock(scope: !20, file: !3, line: 47, column: 3)
!63 = !DILocation(line: 48, column: 9, scope: !62)
!64 = !DILocation(line: 49, column: 5, scope: !62)
!65 = !DILocation(line: 49, column: 12, scope: !62)
!66 = !DILocation(line: 49, column: 14, scope: !62)
!67 = !DILocation(line: 50, column: 25, scope: !68)
!68 = distinct !DILexicalBlock(scope: !62, file: !3, line: 49, column: 19)
!69 = !DILocation(line: 50, column: 16, scope: !68)
!70 = !DILocation(line: 50, column: 20, scope: !68)
!71 = !DILocation(line: 50, column: 18, scope: !68)
!72 = !DILocation(line: 50, column: 7, scope: !68)
!73 = !DILocation(line: 50, column: 23, scope: !68)
!74 = !DILocation(line: 51, column: 9, scope: !68)
!75 = distinct !{!75, !64, !76}
!76 = !DILocation(line: 52, column: 5, scope: !62)
!77 = !DILocation(line: 54, column: 7, scope: !78)
!78 = distinct !DILexicalBlock(scope: !20, file: !3, line: 54, column: 7)
!79 = !DILocation(line: 54, column: 9, scope: !78)
!80 = !DILocation(line: 54, column: 7, scope: !20)
!81 = !DILocation(line: 54, column: 15, scope: !78)
!82 = !DILocation(line: 55, column: 12, scope: !20)
!83 = !DILocation(line: 55, column: 3, scope: !20)
!84 = !DILabel(scope: !20, name: "return_label", file: !3, line: 56)
!85 = !DILocation(line: 56, column: 3, scope: !20)
!86 = !DILocation(line: 56, column: 24, scope: !20)
!87 = !DILocation(line: 56, column: 17, scope: !20)
!88 = distinct !DISubprogram(name: "__p2a_arbitrary_p2a_mem0", scope: !3, file: !3, line: 77, type: !89, scopeLine: 78, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2)
!89 = !DISubroutineType(types: !90)
!90 = !{null}
!91 = !DILocation(line: 79, column: 3, scope: !88)
!92 = distinct !DISubprogram(name: "p2a_alloc0", scope: !3, file: !3, line: 59, type: !93, scopeLine: 60, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !22)
!93 = !DISubroutineType(types: !94)
!94 = !{!5, !5}
!95 = !DILocalVariable(name: "n", arg: 1, scope: !92, file: !3, line: 59, type: !5)
!96 = !DILocation(line: 59, column: 20, scope: !92)
!97 = !DILocalVariable(name: "r", scope: !92, file: !3, line: 61, type: !5)
!98 = !DILocation(line: 61, column: 7, scope: !92)
!99 = !DILocation(line: 62, column: 7, scope: !92)
!100 = !DILocation(line: 62, column: 5, scope: !92)
!101 = !DILocation(line: 63, column: 20, scope: !92)
!102 = !DILocation(line: 63, column: 17, scope: !92)
!103 = !DILocation(line: 64, column: 10, scope: !92)
!104 = !DILocation(line: 64, column: 3, scope: !92)
!105 = distinct !DISubprogram(name: "p2a_memset0", scope: !3, file: !3, line: 67, type: !106, scopeLine: 68, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !22)
!106 = !DISubroutineType(types: !107)
!107 = !{null, !5, !5, !5}
!108 = !DILocalVariable(name: "i", arg: 1, scope: !105, file: !3, line: 67, type: !5)
!109 = !DILocation(line: 67, column: 22, scope: !105)
!110 = !DILocalVariable(name: "n", arg: 2, scope: !105, file: !3, line: 67, type: !5)
!111 = !DILocation(line: 67, column: 29, scope: !105)
!112 = !DILocalVariable(name: "v", arg: 3, scope: !105, file: !3, line: 67, type: !5)
!113 = !DILocation(line: 67, column: 36, scope: !105)
!114 = !DILocalVariable(name: "j", scope: !105, file: !3, line: 69, type: !5)
!115 = !DILocation(line: 69, column: 7, scope: !105)
!116 = !DILocation(line: 70, column: 5, scope: !105)
!117 = !DILocation(line: 71, column: 3, scope: !105)
!118 = !DILocation(line: 71, column: 10, scope: !105)
!119 = !DILocation(line: 71, column: 14, scope: !105)
!120 = !DILocation(line: 71, column: 12, scope: !105)
!121 = !DILocation(line: 72, column: 23, scope: !122)
!122 = distinct !DILexicalBlock(scope: !105, file: !3, line: 71, column: 17)
!123 = !DILocation(line: 72, column: 14, scope: !122)
!124 = !DILocation(line: 72, column: 18, scope: !122)
!125 = !DILocation(line: 72, column: 16, scope: !122)
!126 = !DILocation(line: 72, column: 5, scope: !122)
!127 = !DILocation(line: 72, column: 21, scope: !122)
!128 = !DILocation(line: 73, column: 7, scope: !122)
!129 = distinct !{!129, !117, !130}
!130 = !DILocation(line: 74, column: 3, scope: !105)
!131 = !DILocation(line: 75, column: 1, scope: !105)
