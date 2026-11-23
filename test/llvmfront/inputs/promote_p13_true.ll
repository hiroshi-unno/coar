; ModuleID = 'promo/p13_true_fc.c'
source_filename = "promo/p13_true_fc.c"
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
  store i32 %0, ptr %2, align 4
    #dbg_declare(ptr %2, !27, !DIExpression(), !28)
  br label %3, !dbg !29

3:                                                ; preds = %21, %1
  %4 = load i32, ptr %2, align 4, !dbg !30
  %5 = sext i32 %4 to i64, !dbg !31
  %6 = getelementptr inbounds [100000 x i32], ptr @p2a_mem0, i64 0, i64 %5, !dbg !31
  %7 = load i32, ptr %6, align 4, !dbg !31
  %8 = icmp sgt i32 %7, 0, !dbg !32
  br i1 %8, label %9, label %22, !dbg !29

9:                                                ; preds = %3
  %10 = load i32, ptr %2, align 4, !dbg !33
  %11 = sext i32 %10 to i64, !dbg !35
  %12 = getelementptr inbounds [100000 x i32], ptr @p2a_mem0, i64 0, i64 %11, !dbg !35
  %13 = load i32, ptr %12, align 4, !dbg !36
  %14 = add nsw i32 %13, -1, !dbg !36
  store i32 %14, ptr %12, align 4, !dbg !36
  %15 = load i32, ptr %2, align 4, !dbg !37
  %16 = sext i32 %15 to i64, !dbg !39
  %17 = getelementptr inbounds [100000 x i32], ptr @p2a_mem0, i64 0, i64 %16, !dbg !39
  %18 = load i32, ptr %17, align 4, !dbg !39
  %19 = icmp eq i32 %18, 2, !dbg !40
  br i1 %19, label %20, label %21, !dbg !41

20:                                               ; preds = %9
  call void @abort() #3, !dbg !42
  unreachable, !dbg !42

21:                                               ; preds = %9
  br label %3, !dbg !29, !llvm.loop !43

22:                                               ; preds = %3
  ret void, !dbg !45
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !46 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !49, !DIExpression(), !50)
    #dbg_declare(ptr %3, !51, !DIExpression(), !52)
  call void @__p2a_arbitrary_p2a_mem0(), !dbg !53
  %4 = call i32 @p2a_alloc0(i32 noundef 1), !dbg !54
  store i32 %4, ptr %2, align 4, !dbg !55
  %5 = call i32 @__VERIFIER_nondet_int(), !dbg !56
  %6 = load i32, ptr %2, align 4, !dbg !57
  %7 = sext i32 %6 to i64, !dbg !58
  %8 = getelementptr inbounds [100000 x i32], ptr @p2a_mem0, i64 0, i64 %7, !dbg !58
  store i32 %5, ptr %8, align 4, !dbg !59
  %9 = load i32, ptr %2, align 4, !dbg !60
  %10 = sext i32 %9 to i64, !dbg !62
  %11 = getelementptr inbounds [100000 x i32], ptr @p2a_mem0, i64 0, i64 %10, !dbg !62
  %12 = load i32, ptr %11, align 4, !dbg !62
  %13 = icmp slt i32 %12, 0, !dbg !63
  br i1 %13, label %14, label %15, !dbg !64

14:                                               ; preds = %0
  store i32 0, ptr %3, align 4, !dbg !65
  br label %24, !dbg !67

15:                                               ; preds = %0
  %16 = load i32, ptr %2, align 4, !dbg !68
  call void @f(i32 noundef %16), !dbg !69
  %17 = load i32, ptr %2, align 4, !dbg !70
  %18 = sext i32 %17 to i64, !dbg !72
  %19 = getelementptr inbounds [100000 x i32], ptr @p2a_mem0, i64 0, i64 %18, !dbg !72
  %20 = load i32, ptr %19, align 4, !dbg !72
  %21 = icmp ne i32 %20, 0, !dbg !73
  br i1 %21, label %22, label %23, !dbg !74

22:                                               ; preds = %15
  call void @reach_error(), !dbg !75
  br label %23, !dbg !75

23:                                               ; preds = %22, %15
  store i32 0, ptr %3, align 4, !dbg !76
  br label %24, !dbg !77

24:                                               ; preds = %23, %14
    #dbg_label(!78, !79)
  %25 = load i32, ptr %3, align 4, !dbg !80
  ret i32 %25, !dbg !81
}

; Function Attrs: noinline nounwind uwtable
define dso_local void @__p2a_arbitrary_p2a_mem0() #0 !dbg !82 {
  ret void, !dbg !83
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @p2a_alloc0(i32 noundef %0) #0 !dbg !84 {
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 %0, ptr %2, align 4
    #dbg_declare(ptr %2, !87, !DIExpression(), !88)
    #dbg_declare(ptr %3, !89, !DIExpression(), !90)
  %4 = load i32, ptr @p2a_mem0_free, align 4, !dbg !91
  store i32 %4, ptr %3, align 4, !dbg !92
  %5 = load i32, ptr %2, align 4, !dbg !93
  %6 = load i32, ptr @p2a_mem0_free, align 4, !dbg !94
  %7 = add nsw i32 %6, %5, !dbg !94
  store i32 %7, ptr @p2a_mem0_free, align 4, !dbg !94
  %8 = load i32, ptr %3, align 4, !dbg !95
  ret i32 %8, !dbg !96
}

declare i32 @__VERIFIER_nondet_int() #2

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
!3 = !DIFile(filename: "promo/p13_true_fc.c", directory: "/s", checksumkind: CSK_MD5, checksum: "11659b8e31c156b805e2b7c6d1ad6fc4")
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
!33 = !DILocation(line: 21, column: 15, scope: !34)
!34 = distinct !DILexicalBlock(scope: !23, file: !3, line: 20, column: 27)
!35 = !DILocation(line: 21, column: 6, scope: !34)
!36 = !DILocation(line: 21, column: 19, scope: !34)
!37 = !DILocation(line: 22, column: 18, scope: !38)
!38 = distinct !DILexicalBlock(scope: !34, file: !3, line: 22, column: 9)
!39 = !DILocation(line: 22, column: 9, scope: !38)
!40 = !DILocation(line: 22, column: 21, scope: !38)
!41 = !DILocation(line: 22, column: 9, scope: !34)
!42 = !DILocation(line: 22, column: 27, scope: !38)
!43 = distinct !{!43, !29, !44}
!44 = !DILocation(line: 23, column: 3, scope: !23)
!45 = !DILocation(line: 24, column: 3, scope: !23)
!46 = distinct !DISubprogram(name: "main", scope: !3, file: !3, line: 27, type: !47, scopeLine: 28, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !26)
!47 = !DISubroutineType(types: !48)
!48 = !{!8}
!49 = !DILocalVariable(name: "n_addr", scope: !46, file: !3, line: 29, type: !8)
!50 = !DILocation(line: 29, column: 7, scope: !46)
!51 = !DILocalVariable(name: "__retres", scope: !46, file: !3, line: 30, type: !8)
!52 = !DILocation(line: 30, column: 7, scope: !46)
!53 = !DILocation(line: 31, column: 3, scope: !46)
!54 = !DILocation(line: 32, column: 12, scope: !46)
!55 = !DILocation(line: 32, column: 10, scope: !46)
!56 = !DILocation(line: 33, column: 22, scope: !46)
!57 = !DILocation(line: 33, column: 12, scope: !46)
!58 = !DILocation(line: 33, column: 3, scope: !46)
!59 = !DILocation(line: 33, column: 20, scope: !46)
!60 = !DILocation(line: 34, column: 16, scope: !61)
!61 = distinct !DILexicalBlock(scope: !46, file: !3, line: 34, column: 7)
!62 = !DILocation(line: 34, column: 7, scope: !61)
!63 = !DILocation(line: 34, column: 24, scope: !61)
!64 = !DILocation(line: 34, column: 7, scope: !46)
!65 = !DILocation(line: 35, column: 14, scope: !66)
!66 = distinct !DILexicalBlock(scope: !61, file: !3, line: 34, column: 29)
!67 = !DILocation(line: 36, column: 5, scope: !66)
!68 = !DILocation(line: 38, column: 5, scope: !46)
!69 = !DILocation(line: 38, column: 3, scope: !46)
!70 = !DILocation(line: 39, column: 16, scope: !71)
!71 = distinct !DILexicalBlock(scope: !46, file: !3, line: 39, column: 7)
!72 = !DILocation(line: 39, column: 7, scope: !71)
!73 = !DILocation(line: 39, column: 24, scope: !71)
!74 = !DILocation(line: 39, column: 7, scope: !46)
!75 = !DILocation(line: 39, column: 30, scope: !71)
!76 = !DILocation(line: 40, column: 12, scope: !46)
!77 = !DILocation(line: 40, column: 3, scope: !46)
!78 = !DILabel(scope: !46, name: "return_label", file: !3, line: 41)
!79 = !DILocation(line: 41, column: 3, scope: !46)
!80 = !DILocation(line: 41, column: 24, scope: !46)
!81 = !DILocation(line: 41, column: 17, scope: !46)
!82 = distinct !DISubprogram(name: "__p2a_arbitrary_p2a_mem0", scope: !3, file: !3, line: 52, type: !20, scopeLine: 53, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2)
!83 = !DILocation(line: 54, column: 3, scope: !82)
!84 = distinct !DISubprogram(name: "p2a_alloc0", scope: !3, file: !3, line: 44, type: !85, scopeLine: 45, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !26)
!85 = !DISubroutineType(types: !86)
!86 = !{!8, !8}
!87 = !DILocalVariable(name: "n", arg: 1, scope: !84, file: !3, line: 44, type: !8)
!88 = !DILocation(line: 44, column: 20, scope: !84)
!89 = !DILocalVariable(name: "r", scope: !84, file: !3, line: 46, type: !8)
!90 = !DILocation(line: 46, column: 7, scope: !84)
!91 = !DILocation(line: 47, column: 7, scope: !84)
!92 = !DILocation(line: 47, column: 5, scope: !84)
!93 = !DILocation(line: 48, column: 20, scope: !84)
!94 = !DILocation(line: 48, column: 17, scope: !84)
!95 = !DILocation(line: 49, column: 10, scope: !84)
!96 = !DILocation(line: 49, column: 3, scope: !84)
