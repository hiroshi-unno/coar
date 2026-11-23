; ModuleID = 'promo/p4a_true_fc.c'
source_filename = "promo/p4a_true_fc.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

@p2a_mem0_free = dso_local global i32 1, align 4, !dbg !0
@p2a_mem0 = dso_local global [100000 x i32] zeroinitializer, align 16, !dbg !5

; Function Attrs: noinline nounwind uwtable
define dso_local void @reach_error() #0 !dbg !19 {
  call void @abort() #3, !dbg !22
  unreachable, !dbg !22
}

; Function Attrs: noreturn nounwind
declare void @abort() #1

; Function Attrs: noinline nounwind uwtable
define dso_local void @f(i32 noundef %0) #0 !dbg !23 {
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 %0, ptr %2, align 4
    #dbg_declare(ptr %2, !27, !DIExpression(), !28)
  br label %4, !dbg !29

4:                                                ; preds = %20, %1
  %5 = load i32, ptr %2, align 4, !dbg !30
  %6 = sext i32 %5 to i64, !dbg !31
  %7 = getelementptr inbounds [100000 x i32], ptr @p2a_mem0, i64 0, i64 %6, !dbg !31
  %8 = load i32, ptr %7, align 4, !dbg !31
  %9 = icmp sgt i32 %8, 0, !dbg !32
  br i1 %9, label %10, label %21, !dbg !29

10:                                               ; preds = %4
    #dbg_declare(ptr %3, !33, !DIExpression(), !35)
  %11 = load i32, ptr %2, align 4, !dbg !36
  %12 = sext i32 %11 to i64, !dbg !37
  %13 = getelementptr inbounds [100000 x i32], ptr @p2a_mem0, i64 0, i64 %12, !dbg !37
  %14 = load i32, ptr %13, align 4, !dbg !38
  %15 = add nsw i32 %14, -1, !dbg !38
  store i32 %15, ptr %13, align 4, !dbg !38
  %16 = call i32 @__VERIFIER_nondet_int(), !dbg !39
  store i32 %16, ptr %3, align 4, !dbg !40
  %17 = load i32, ptr %3, align 4, !dbg !41
  %18 = icmp ne i32 %17, 0, !dbg !41
  br i1 %18, label %19, label %20, !dbg !43

19:                                               ; preds = %10
  br label %21, !dbg !44

20:                                               ; preds = %10
  br label %4, !dbg !29, !llvm.loop !45

21:                                               ; preds = %19, %4
  ret void, !dbg !47
}

declare i32 @__VERIFIER_nondet_int() #2

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !48 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !51, !DIExpression(), !52)
    #dbg_declare(ptr %3, !53, !DIExpression(), !54)
  call void @__p2a_arbitrary_p2a_mem0(), !dbg !55
  %4 = call i32 @p2a_alloc0(i32 noundef 1), !dbg !56
  store i32 %4, ptr %2, align 4, !dbg !57
  %5 = call i32 @__VERIFIER_nondet_int(), !dbg !58
  %6 = load i32, ptr %2, align 4, !dbg !59
  %7 = sext i32 %6 to i64, !dbg !60
  %8 = getelementptr inbounds [100000 x i32], ptr @p2a_mem0, i64 0, i64 %7, !dbg !60
  store i32 %5, ptr %8, align 4, !dbg !61
  %9 = load i32, ptr %2, align 4, !dbg !62
  %10 = sext i32 %9 to i64, !dbg !64
  %11 = getelementptr inbounds [100000 x i32], ptr @p2a_mem0, i64 0, i64 %10, !dbg !64
  %12 = load i32, ptr %11, align 4, !dbg !64
  %13 = icmp slt i32 %12, 0, !dbg !65
  br i1 %13, label %14, label %15, !dbg !66

14:                                               ; preds = %0
  store i32 0, ptr %3, align 4, !dbg !67
  br label %24, !dbg !69

15:                                               ; preds = %0
  %16 = load i32, ptr %2, align 4, !dbg !70
  call void @f(i32 noundef %16), !dbg !71
  %17 = load i32, ptr %2, align 4, !dbg !72
  %18 = sext i32 %17 to i64, !dbg !74
  %19 = getelementptr inbounds [100000 x i32], ptr @p2a_mem0, i64 0, i64 %18, !dbg !74
  %20 = load i32, ptr %19, align 4, !dbg !74
  %21 = icmp slt i32 %20, 0, !dbg !75
  br i1 %21, label %22, label %23, !dbg !76

22:                                               ; preds = %15
  call void @reach_error(), !dbg !77
  br label %23, !dbg !77

23:                                               ; preds = %22, %15
  store i32 0, ptr %3, align 4, !dbg !78
  br label %24, !dbg !79

24:                                               ; preds = %23, %14
    #dbg_label(!80, !81)
  %25 = load i32, ptr %3, align 4, !dbg !82
  ret i32 %25, !dbg !83
}

; Function Attrs: noinline nounwind uwtable
define dso_local void @__p2a_arbitrary_p2a_mem0() #0 !dbg !84 {
  ret void, !dbg !85
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @p2a_alloc0(i32 noundef %0) #0 !dbg !86 {
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 %0, ptr %2, align 4
    #dbg_declare(ptr %2, !89, !DIExpression(), !90)
    #dbg_declare(ptr %3, !91, !DIExpression(), !92)
  %4 = load i32, ptr @p2a_mem0_free, align 4, !dbg !93
  store i32 %4, ptr %3, align 4, !dbg !94
  %5 = load i32, ptr %2, align 4, !dbg !95
  %6 = load i32, ptr @p2a_mem0_free, align 4, !dbg !96
  %7 = add nsw i32 %6, %5, !dbg !96
  store i32 %7, ptr @p2a_mem0_free, align 4, !dbg !96
  %8 = load i32, ptr %3, align 4, !dbg !97
  ret i32 %8, !dbg !98
}

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { noreturn nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { noreturn nounwind }

!llvm.dbg.cu = !{!2}
!llvm.module.flags = !{!11, !12, !13, !14, !15, !16, !17}
!llvm.ident = !{!18}

!0 = !DIGlobalVariableExpression(var: !1, expr: !DIExpression())
!1 = distinct !DIGlobalVariable(name: "p2a_mem0_free", scope: !2, file: !3, line: 7, type: !8, isLocal: false, isDefinition: true)
!2 = distinct !DICompileUnit(language: DW_LANG_C11, file: !3, producer: "Ubuntu clang version 19.1.7 (++20250804090312+cd708029e0b2-1~exp1~20250804210325.79)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, globals: !4, splitDebugInlining: false, nameTableKind: None)
!3 = !DIFile(filename: "promo/p4a_true_fc.c", directory: "/s", checksumkind: CSK_MD5, checksum: "1b2074013a33d032f4b7d50c071951e8")
!4 = !{!0, !5}
!5 = !DIGlobalVariableExpression(var: !6, expr: !DIExpression())
!6 = distinct !DIGlobalVariable(name: "p2a_mem0", scope: !2, file: !3, line: 6, type: !7, isLocal: false, isDefinition: true)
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
!19 = distinct !DISubprogram(name: "reach_error", scope: !3, file: !3, line: 12, type: !20, scopeLine: 13, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2)
!20 = !DISubroutineType(types: !21)
!21 = !{null}
!22 = !DILocation(line: 14, column: 3, scope: !19)
!23 = distinct !DISubprogram(name: "f", scope: !3, file: !3, line: 18, type: !24, scopeLine: 19, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !26)
!24 = !DISubroutineType(types: !25)
!25 = !{null, !8}
!26 = !{}
!27 = !DILocalVariable(name: "n", arg: 1, scope: !23, file: !3, line: 18, type: !8)
!28 = !DILocation(line: 18, column: 12, scope: !23)
!29 = !DILocation(line: 20, column: 3, scope: !23)
!30 = !DILocation(line: 20, column: 19, scope: !23)
!31 = !DILocation(line: 20, column: 10, scope: !23)
!32 = !DILocation(line: 20, column: 22, scope: !23)
!33 = !DILocalVariable(name: "tmp", scope: !34, file: !3, line: 21, type: !8)
!34 = distinct !DILexicalBlock(scope: !23, file: !3, line: 20, column: 27)
!35 = !DILocation(line: 21, column: 9, scope: !34)
!36 = !DILocation(line: 22, column: 15, scope: !34)
!37 = !DILocation(line: 22, column: 6, scope: !34)
!38 = !DILocation(line: 22, column: 19, scope: !34)
!39 = !DILocation(line: 23, column: 11, scope: !34)
!40 = !DILocation(line: 23, column: 9, scope: !34)
!41 = !DILocation(line: 24, column: 9, scope: !42)
!42 = distinct !DILexicalBlock(scope: !34, file: !3, line: 24, column: 9)
!43 = !DILocation(line: 24, column: 9, scope: !34)
!44 = !DILocation(line: 24, column: 14, scope: !42)
!45 = distinct !{!45, !29, !46}
!46 = !DILocation(line: 25, column: 3, scope: !23)
!47 = !DILocation(line: 26, column: 3, scope: !23)
!48 = distinct !DISubprogram(name: "main", scope: !3, file: !3, line: 29, type: !49, scopeLine: 30, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !26)
!49 = !DISubroutineType(types: !50)
!50 = !{!8}
!51 = !DILocalVariable(name: "n_addr", scope: !48, file: !3, line: 31, type: !8)
!52 = !DILocation(line: 31, column: 7, scope: !48)
!53 = !DILocalVariable(name: "__retres", scope: !48, file: !3, line: 32, type: !8)
!54 = !DILocation(line: 32, column: 7, scope: !48)
!55 = !DILocation(line: 33, column: 3, scope: !48)
!56 = !DILocation(line: 34, column: 12, scope: !48)
!57 = !DILocation(line: 34, column: 10, scope: !48)
!58 = !DILocation(line: 35, column: 22, scope: !48)
!59 = !DILocation(line: 35, column: 12, scope: !48)
!60 = !DILocation(line: 35, column: 3, scope: !48)
!61 = !DILocation(line: 35, column: 20, scope: !48)
!62 = !DILocation(line: 36, column: 16, scope: !63)
!63 = distinct !DILexicalBlock(scope: !48, file: !3, line: 36, column: 7)
!64 = !DILocation(line: 36, column: 7, scope: !63)
!65 = !DILocation(line: 36, column: 24, scope: !63)
!66 = !DILocation(line: 36, column: 7, scope: !48)
!67 = !DILocation(line: 37, column: 14, scope: !68)
!68 = distinct !DILexicalBlock(scope: !63, file: !3, line: 36, column: 29)
!69 = !DILocation(line: 38, column: 5, scope: !68)
!70 = !DILocation(line: 40, column: 5, scope: !48)
!71 = !DILocation(line: 40, column: 3, scope: !48)
!72 = !DILocation(line: 41, column: 16, scope: !73)
!73 = distinct !DILexicalBlock(scope: !48, file: !3, line: 41, column: 7)
!74 = !DILocation(line: 41, column: 7, scope: !73)
!75 = !DILocation(line: 41, column: 24, scope: !73)
!76 = !DILocation(line: 41, column: 7, scope: !48)
!77 = !DILocation(line: 41, column: 29, scope: !73)
!78 = !DILocation(line: 42, column: 12, scope: !48)
!79 = !DILocation(line: 42, column: 3, scope: !48)
!80 = !DILabel(scope: !48, name: "return_label", file: !3, line: 43)
!81 = !DILocation(line: 43, column: 3, scope: !48)
!82 = !DILocation(line: 43, column: 24, scope: !48)
!83 = !DILocation(line: 43, column: 17, scope: !48)
!84 = distinct !DISubprogram(name: "__p2a_arbitrary_p2a_mem0", scope: !3, file: !3, line: 54, type: !20, scopeLine: 55, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2)
!85 = !DILocation(line: 56, column: 3, scope: !84)
!86 = distinct !DISubprogram(name: "p2a_alloc0", scope: !3, file: !3, line: 46, type: !87, scopeLine: 47, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !26)
!87 = !DISubroutineType(types: !88)
!88 = !{!8, !8}
!89 = !DILocalVariable(name: "n", arg: 1, scope: !86, file: !3, line: 46, type: !8)
!90 = !DILocation(line: 46, column: 20, scope: !86)
!91 = !DILocalVariable(name: "r", scope: !86, file: !3, line: 48, type: !8)
!92 = !DILocation(line: 48, column: 7, scope: !86)
!93 = !DILocation(line: 49, column: 7, scope: !86)
!94 = !DILocation(line: 49, column: 5, scope: !86)
!95 = !DILocation(line: 50, column: 20, scope: !86)
!96 = !DILocation(line: 50, column: 17, scope: !86)
!97 = !DILocation(line: 51, column: 10, scope: !86)
!98 = !DILocation(line: 51, column: 3, scope: !86)
