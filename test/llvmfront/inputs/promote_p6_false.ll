; ModuleID = 'promo/p6_false_fc.c'
source_filename = "promo/p6_false_fc.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

@p2a_mem0_free = dso_local global i32 1, align 4, !dbg !0
@p2a_mem0 = dso_local global [100000 x i32] zeroinitializer, align 16, !dbg !5

; Function Attrs: noinline nounwind uwtable
define dso_local void @f(i32 noundef %0) #0 !dbg !19 {
  %2 = alloca i32, align 4
  store i32 %0, ptr %2, align 4
    #dbg_declare(ptr %2, !23, !DIExpression(), !24)
  br label %3, !dbg !25

3:                                                ; preds = %21, %1
  %4 = load i32, ptr %2, align 4, !dbg !26
  %5 = sext i32 %4 to i64, !dbg !27
  %6 = getelementptr inbounds [100000 x i32], ptr @p2a_mem0, i64 0, i64 %5, !dbg !27
  %7 = load i32, ptr %6, align 4, !dbg !27
  %8 = icmp sgt i32 %7, 0, !dbg !28
  br i1 %8, label %9, label %22, !dbg !25

9:                                                ; preds = %3
  %10 = load i32, ptr %2, align 4, !dbg !29
  %11 = sext i32 %10 to i64, !dbg !31
  %12 = getelementptr inbounds [100000 x i32], ptr @p2a_mem0, i64 0, i64 %11, !dbg !31
  %13 = load i32, ptr %12, align 4, !dbg !32
  %14 = add nsw i32 %13, -1, !dbg !32
  store i32 %14, ptr %12, align 4, !dbg !32
  %15 = load i32, ptr %2, align 4, !dbg !33
  %16 = sext i32 %15 to i64, !dbg !35
  %17 = getelementptr inbounds [100000 x i32], ptr @p2a_mem0, i64 0, i64 %16, !dbg !35
  %18 = load i32, ptr %17, align 4, !dbg !35
  %19 = icmp eq i32 %18, 5, !dbg !36
  br i1 %19, label %20, label %21, !dbg !37

20:                                               ; preds = %9
  call void @reach_error(), !dbg !38
  br label %21, !dbg !38

21:                                               ; preds = %20, %9
  br label %3, !dbg !25, !llvm.loop !39

22:                                               ; preds = %3
  ret void, !dbg !41
}

declare void @reach_error() #1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !42 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !45, !DIExpression(), !46)
    #dbg_declare(ptr %3, !47, !DIExpression(), !48)
  call void @__p2a_arbitrary_p2a_mem0(), !dbg !49
  %4 = call i32 @p2a_alloc0(i32 noundef 1), !dbg !50
  store i32 %4, ptr %2, align 4, !dbg !51
  %5 = call i32 @__VERIFIER_nondet_int(), !dbg !52
  %6 = load i32, ptr %2, align 4, !dbg !53
  %7 = sext i32 %6 to i64, !dbg !54
  %8 = getelementptr inbounds [100000 x i32], ptr @p2a_mem0, i64 0, i64 %7, !dbg !54
  store i32 %5, ptr %8, align 4, !dbg !55
  %9 = load i32, ptr %2, align 4, !dbg !56
  call void @f(i32 noundef %9), !dbg !57
  store i32 0, ptr %3, align 4, !dbg !58
  %10 = load i32, ptr %3, align 4, !dbg !59
  ret i32 %10, !dbg !60
}

; Function Attrs: noinline nounwind uwtable
define dso_local void @__p2a_arbitrary_p2a_mem0() #0 !dbg !61 {
  ret void, !dbg !64
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @p2a_alloc0(i32 noundef %0) #0 !dbg !65 {
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 %0, ptr %2, align 4
    #dbg_declare(ptr %2, !68, !DIExpression(), !69)
    #dbg_declare(ptr %3, !70, !DIExpression(), !71)
  %4 = load i32, ptr @p2a_mem0_free, align 4, !dbg !72
  store i32 %4, ptr %3, align 4, !dbg !73
  %5 = load i32, ptr %2, align 4, !dbg !74
  %6 = load i32, ptr @p2a_mem0_free, align 4, !dbg !75
  %7 = add nsw i32 %6, %5, !dbg !75
  store i32 %7, ptr @p2a_mem0_free, align 4, !dbg !75
  %8 = load i32, ptr %3, align 4, !dbg !76
  ret i32 %8, !dbg !77
}

declare i32 @__VERIFIER_nondet_int() #1

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.dbg.cu = !{!2}
!llvm.module.flags = !{!11, !12, !13, !14, !15, !16, !17}
!llvm.ident = !{!18}

!0 = !DIGlobalVariableExpression(var: !1, expr: !DIExpression())
!1 = distinct !DIGlobalVariable(name: "p2a_mem0_free", scope: !2, file: !3, line: 7, type: !8, isLocal: false, isDefinition: true)
!2 = distinct !DICompileUnit(language: DW_LANG_C11, file: !3, producer: "Ubuntu clang version 19.1.7 (++20250804090312+cd708029e0b2-1~exp1~20250804210325.79)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, globals: !4, splitDebugInlining: false, nameTableKind: None)
!3 = !DIFile(filename: "promo/p6_false_fc.c", directory: "/s", checksumkind: CSK_MD5, checksum: "179320365d3c3143a8c2e1bbc9df2c4c")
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
!19 = distinct !DISubprogram(name: "f", scope: !3, file: !3, line: 12, type: !20, scopeLine: 13, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !22)
!20 = !DISubroutineType(types: !21)
!21 = !{null, !8}
!22 = !{}
!23 = !DILocalVariable(name: "n", arg: 1, scope: !19, file: !3, line: 12, type: !8)
!24 = !DILocation(line: 12, column: 12, scope: !19)
!25 = !DILocation(line: 14, column: 3, scope: !19)
!26 = !DILocation(line: 14, column: 19, scope: !19)
!27 = !DILocation(line: 14, column: 10, scope: !19)
!28 = !DILocation(line: 14, column: 22, scope: !19)
!29 = !DILocation(line: 15, column: 15, scope: !30)
!30 = distinct !DILexicalBlock(scope: !19, file: !3, line: 14, column: 27)
!31 = !DILocation(line: 15, column: 6, scope: !30)
!32 = !DILocation(line: 15, column: 19, scope: !30)
!33 = !DILocation(line: 16, column: 18, scope: !34)
!34 = distinct !DILexicalBlock(scope: !30, file: !3, line: 16, column: 9)
!35 = !DILocation(line: 16, column: 9, scope: !34)
!36 = !DILocation(line: 16, column: 21, scope: !34)
!37 = !DILocation(line: 16, column: 9, scope: !30)
!38 = !DILocation(line: 16, column: 27, scope: !34)
!39 = distinct !{!39, !25, !40}
!40 = !DILocation(line: 17, column: 3, scope: !19)
!41 = !DILocation(line: 18, column: 3, scope: !19)
!42 = distinct !DISubprogram(name: "main", scope: !3, file: !3, line: 21, type: !43, scopeLine: 22, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !22)
!43 = !DISubroutineType(types: !44)
!44 = !{!8}
!45 = !DILocalVariable(name: "n_addr", scope: !42, file: !3, line: 23, type: !8)
!46 = !DILocation(line: 23, column: 7, scope: !42)
!47 = !DILocalVariable(name: "__retres", scope: !42, file: !3, line: 24, type: !8)
!48 = !DILocation(line: 24, column: 7, scope: !42)
!49 = !DILocation(line: 25, column: 3, scope: !42)
!50 = !DILocation(line: 26, column: 12, scope: !42)
!51 = !DILocation(line: 26, column: 10, scope: !42)
!52 = !DILocation(line: 27, column: 22, scope: !42)
!53 = !DILocation(line: 27, column: 12, scope: !42)
!54 = !DILocation(line: 27, column: 3, scope: !42)
!55 = !DILocation(line: 27, column: 20, scope: !42)
!56 = !DILocation(line: 28, column: 5, scope: !42)
!57 = !DILocation(line: 28, column: 3, scope: !42)
!58 = !DILocation(line: 29, column: 12, scope: !42)
!59 = !DILocation(line: 30, column: 10, scope: !42)
!60 = !DILocation(line: 30, column: 3, scope: !42)
!61 = distinct !DISubprogram(name: "__p2a_arbitrary_p2a_mem0", scope: !3, file: !3, line: 41, type: !62, scopeLine: 42, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2)
!62 = !DISubroutineType(types: !63)
!63 = !{null}
!64 = !DILocation(line: 43, column: 3, scope: !61)
!65 = distinct !DISubprogram(name: "p2a_alloc0", scope: !3, file: !3, line: 33, type: !66, scopeLine: 34, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !22)
!66 = !DISubroutineType(types: !67)
!67 = !{!8, !8}
!68 = !DILocalVariable(name: "n", arg: 1, scope: !65, file: !3, line: 33, type: !8)
!69 = !DILocation(line: 33, column: 20, scope: !65)
!70 = !DILocalVariable(name: "r", scope: !65, file: !3, line: 35, type: !8)
!71 = !DILocation(line: 35, column: 7, scope: !65)
!72 = !DILocation(line: 36, column: 7, scope: !65)
!73 = !DILocation(line: 36, column: 5, scope: !65)
!74 = !DILocation(line: 37, column: 20, scope: !65)
!75 = !DILocation(line: 37, column: 17, scope: !65)
!76 = !DILocation(line: 38, column: 10, scope: !65)
!77 = !DILocation(line: 38, column: 3, scope: !65)
