; ModuleID = 'hoist/condbound_term_fc.c'
source_filename = "hoist/condbound_term_fc.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

@p2a_mem0_free = dso_local global i32 1, align 4, !dbg !0
@p2a_mem0 = dso_local global [100000 x i32] zeroinitializer, align 16, !dbg !5

; Function Attrs: noinline nounwind uwtable
define dso_local void @f(i32 noundef %0, i32 noundef %1) #0 !dbg !19 {
  %3 = alloca i32, align 4
  %4 = alloca i32, align 4
  %5 = alloca i32, align 4
  store i32 %0, ptr %3, align 4
    #dbg_declare(ptr %3, !23, !DIExpression(), !24)
  store i32 %1, ptr %4, align 4
    #dbg_declare(ptr %4, !25, !DIExpression(), !26)
    #dbg_declare(ptr %5, !27, !DIExpression(), !28)
  store i32 0, ptr %5, align 4, !dbg !28
  br label %6, !dbg !29

6:                                                ; preds = %2, %23
  %7 = load i32, ptr %4, align 4, !dbg !30
  %8 = icmp ne i32 %7, 0, !dbg !30
  br i1 %8, label %9, label %18, !dbg !33

9:                                                ; preds = %6
  %10 = load i32, ptr %5, align 4, !dbg !34
  %11 = load i32, ptr %3, align 4, !dbg !37
  %12 = sext i32 %11 to i64, !dbg !38
  %13 = getelementptr inbounds [100000 x i32], ptr @p2a_mem0, i64 0, i64 %12, !dbg !38
  %14 = load i32, ptr %13, align 4, !dbg !38
  %15 = icmp sge i32 %10, %14, !dbg !39
  br i1 %15, label %16, label %17, !dbg !40

16:                                               ; preds = %9
  br label %26, !dbg !41

17:                                               ; preds = %9
  br label %23, !dbg !42

18:                                               ; preds = %6
  %19 = load i32, ptr %5, align 4, !dbg !43
  %20 = icmp sge i32 %19, 10, !dbg !45
  br i1 %20, label %21, label %22, !dbg !46

21:                                               ; preds = %18
  br label %26, !dbg !47

22:                                               ; preds = %18
  br label %23

23:                                               ; preds = %22, %17
  %24 = load i32, ptr %5, align 4, !dbg !48
  %25 = add nsw i32 %24, 1, !dbg !48
  store i32 %25, ptr %5, align 4, !dbg !48
  br label %6, !dbg !29, !llvm.loop !49

26:                                               ; preds = %21, %16
  ret void, !dbg !51
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !52 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  %4 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !55, !DIExpression(), !56)
    #dbg_declare(ptr %3, !57, !DIExpression(), !58)
    #dbg_declare(ptr %4, !59, !DIExpression(), !60)
  call void @__p2a_arbitrary_p2a_mem0(), !dbg !61
  %5 = call i32 @p2a_alloc0(i32 noundef 1), !dbg !62
  store i32 %5, ptr %2, align 4, !dbg !63
  %6 = call i32 @__VERIFIER_nondet_int(), !dbg !64
  %7 = load i32, ptr %2, align 4, !dbg !65
  %8 = sext i32 %7 to i64, !dbg !66
  %9 = getelementptr inbounds [100000 x i32], ptr @p2a_mem0, i64 0, i64 %8, !dbg !66
  store i32 %6, ptr %9, align 4, !dbg !67
  %10 = call i32 @__VERIFIER_nondet_int(), !dbg !68
  store i32 %10, ptr %4, align 4, !dbg !69
  %11 = load i32, ptr %2, align 4, !dbg !70
  %12 = load i32, ptr %4, align 4, !dbg !71
  call void @f(i32 noundef %11, i32 noundef %12), !dbg !72
  store i32 0, ptr %3, align 4, !dbg !73
  %13 = load i32, ptr %3, align 4, !dbg !74
  ret i32 %13, !dbg !75
}

; Function Attrs: noinline nounwind uwtable
define dso_local void @__p2a_arbitrary_p2a_mem0() #0 !dbg !76 {
  ret void, !dbg !79
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @p2a_alloc0(i32 noundef %0) #0 !dbg !80 {
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 %0, ptr %2, align 4
    #dbg_declare(ptr %2, !83, !DIExpression(), !84)
    #dbg_declare(ptr %3, !85, !DIExpression(), !86)
  %4 = load i32, ptr @p2a_mem0_free, align 4, !dbg !87
  store i32 %4, ptr %3, align 4, !dbg !88
  %5 = load i32, ptr %2, align 4, !dbg !89
  %6 = load i32, ptr @p2a_mem0_free, align 4, !dbg !90
  %7 = add nsw i32 %6, %5, !dbg !90
  store i32 %7, ptr @p2a_mem0_free, align 4, !dbg !90
  %8 = load i32, ptr %3, align 4, !dbg !91
  ret i32 %8, !dbg !92
}

declare i32 @__VERIFIER_nondet_int() #1

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.dbg.cu = !{!2}
!llvm.module.flags = !{!11, !12, !13, !14, !15, !16, !17}
!llvm.ident = !{!18}

!0 = !DIGlobalVariableExpression(var: !1, expr: !DIExpression())
!1 = distinct !DIGlobalVariable(name: "p2a_mem0_free", scope: !2, file: !3, line: 5, type: !8, isLocal: false, isDefinition: true)
!2 = distinct !DICompileUnit(language: DW_LANG_C11, file: !3, producer: "Ubuntu clang version 19.1.7 (++20250804090312+cd708029e0b2-1~exp1~20250804210325.79)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, globals: !4, splitDebugInlining: false, nameTableKind: None)
!3 = !DIFile(filename: "hoist/condbound_term_fc.c", directory: "/s", checksumkind: CSK_MD5, checksum: "05de73214def972ac15b6bf0529eef43")
!4 = !{!0, !5}
!5 = !DIGlobalVariableExpression(var: !6, expr: !DIExpression())
!6 = distinct !DIGlobalVariable(name: "p2a_mem0", scope: !2, file: !3, line: 4, type: !7, isLocal: false, isDefinition: true)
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
!19 = distinct !DISubprogram(name: "f", scope: !3, file: !3, line: 10, type: !20, scopeLine: 11, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !22)
!20 = !DISubroutineType(types: !21)
!21 = !{null, !8, !8}
!22 = !{}
!23 = !DILocalVariable(name: "n", arg: 1, scope: !19, file: !3, line: 10, type: !8)
!24 = !DILocation(line: 10, column: 12, scope: !19)
!25 = !DILocalVariable(name: "c", arg: 2, scope: !19, file: !3, line: 10, type: !8)
!26 = !DILocation(line: 10, column: 19, scope: !19)
!27 = !DILocalVariable(name: "i", scope: !19, file: !3, line: 12, type: !8)
!28 = !DILocation(line: 12, column: 7, scope: !19)
!29 = !DILocation(line: 13, column: 3, scope: !19)
!30 = !DILocation(line: 14, column: 9, scope: !31)
!31 = distinct !DILexicalBlock(scope: !32, file: !3, line: 14, column: 9)
!32 = distinct !DILexicalBlock(scope: !19, file: !3, line: 13, column: 13)
!33 = !DILocation(line: 14, column: 9, scope: !32)
!34 = !DILocation(line: 15, column: 11, scope: !35)
!35 = distinct !DILexicalBlock(scope: !36, file: !3, line: 15, column: 11)
!36 = distinct !DILexicalBlock(scope: !31, file: !3, line: 14, column: 12)
!37 = !DILocation(line: 15, column: 25, scope: !35)
!38 = !DILocation(line: 15, column: 16, scope: !35)
!39 = !DILocation(line: 15, column: 13, scope: !35)
!40 = !DILocation(line: 15, column: 11, scope: !36)
!41 = !DILocation(line: 15, column: 29, scope: !35)
!42 = !DILocation(line: 16, column: 5, scope: !36)
!43 = !DILocation(line: 18, column: 11, scope: !44)
!44 = distinct !DILexicalBlock(scope: !31, file: !3, line: 18, column: 11)
!45 = !DILocation(line: 18, column: 13, scope: !44)
!46 = !DILocation(line: 18, column: 11, scope: !31)
!47 = !DILocation(line: 18, column: 20, scope: !44)
!48 = !DILocation(line: 19, column: 7, scope: !32)
!49 = distinct !{!49, !29, !50}
!50 = !DILocation(line: 20, column: 3, scope: !19)
!51 = !DILocation(line: 21, column: 3, scope: !19)
!52 = distinct !DISubprogram(name: "main", scope: !3, file: !3, line: 24, type: !53, scopeLine: 25, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !22)
!53 = !DISubroutineType(types: !54)
!54 = !{!8}
!55 = !DILocalVariable(name: "n_addr", scope: !52, file: !3, line: 26, type: !8)
!56 = !DILocation(line: 26, column: 7, scope: !52)
!57 = !DILocalVariable(name: "__retres", scope: !52, file: !3, line: 27, type: !8)
!58 = !DILocation(line: 27, column: 7, scope: !52)
!59 = !DILocalVariable(name: "tmp_0", scope: !52, file: !3, line: 28, type: !8)
!60 = !DILocation(line: 28, column: 7, scope: !52)
!61 = !DILocation(line: 29, column: 3, scope: !52)
!62 = !DILocation(line: 30, column: 12, scope: !52)
!63 = !DILocation(line: 30, column: 10, scope: !52)
!64 = !DILocation(line: 31, column: 22, scope: !52)
!65 = !DILocation(line: 31, column: 12, scope: !52)
!66 = !DILocation(line: 31, column: 3, scope: !52)
!67 = !DILocation(line: 31, column: 20, scope: !52)
!68 = !DILocation(line: 32, column: 11, scope: !52)
!69 = !DILocation(line: 32, column: 9, scope: !52)
!70 = !DILocation(line: 33, column: 5, scope: !52)
!71 = !DILocation(line: 33, column: 12, scope: !52)
!72 = !DILocation(line: 33, column: 3, scope: !52)
!73 = !DILocation(line: 34, column: 12, scope: !52)
!74 = !DILocation(line: 35, column: 10, scope: !52)
!75 = !DILocation(line: 35, column: 3, scope: !52)
!76 = distinct !DISubprogram(name: "__p2a_arbitrary_p2a_mem0", scope: !3, file: !3, line: 46, type: !77, scopeLine: 47, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2)
!77 = !DISubroutineType(types: !78)
!78 = !{null}
!79 = !DILocation(line: 48, column: 3, scope: !76)
!80 = distinct !DISubprogram(name: "p2a_alloc0", scope: !3, file: !3, line: 38, type: !81, scopeLine: 39, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !22)
!81 = !DISubroutineType(types: !82)
!82 = !{!8, !8}
!83 = !DILocalVariable(name: "n", arg: 1, scope: !80, file: !3, line: 38, type: !8)
!84 = !DILocation(line: 38, column: 20, scope: !80)
!85 = !DILocalVariable(name: "r", scope: !80, file: !3, line: 40, type: !8)
!86 = !DILocation(line: 40, column: 7, scope: !80)
!87 = !DILocation(line: 41, column: 7, scope: !80)
!88 = !DILocation(line: 41, column: 5, scope: !80)
!89 = !DILocation(line: 42, column: 20, scope: !80)
!90 = !DILocation(line: 42, column: 17, scope: !80)
!91 = !DILocation(line: 43, column: 10, scope: !80)
!92 = !DILocation(line: 43, column: 3, scope: !80)
