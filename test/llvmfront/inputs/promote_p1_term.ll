; ModuleID = 'promo/p1_term_fc.c'
source_filename = "promo/p1_term_fc.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

@p2a_mem0_free = dso_local global i32 1, align 4, !dbg !0
@p2a_mem0 = dso_local global [100000 x i32] zeroinitializer, align 16, !dbg !5

; Function Attrs: noinline nounwind uwtable
define dso_local void @f(i32 noundef %0, i32 noundef %1) #0 !dbg !19 {
  %3 = alloca i32, align 4
  %4 = alloca i32, align 4
  store i32 %0, ptr %3, align 4
    #dbg_declare(ptr %3, !23, !DIExpression(), !24)
  store i32 %1, ptr %4, align 4
    #dbg_declare(ptr %4, !25, !DIExpression(), !26)
  br label %5, !dbg !27

5:                                                ; preds = %11, %2
  %6 = load i32, ptr %3, align 4, !dbg !28
  %7 = sext i32 %6 to i64, !dbg !29
  %8 = getelementptr inbounds [100000 x i32], ptr @p2a_mem0, i64 0, i64 %7, !dbg !29
  %9 = load i32, ptr %8, align 4, !dbg !29
  %10 = icmp sgt i32 %9, 0, !dbg !30
  br i1 %10, label %11, label %22, !dbg !27

11:                                               ; preds = %5
  %12 = load i32, ptr %3, align 4, !dbg !31
  %13 = sext i32 %12 to i64, !dbg !33
  %14 = getelementptr inbounds [100000 x i32], ptr @p2a_mem0, i64 0, i64 %13, !dbg !33
  %15 = load i32, ptr %14, align 4, !dbg !34
  %16 = add nsw i32 %15, -1, !dbg !34
  store i32 %16, ptr %14, align 4, !dbg !34
  %17 = load i32, ptr %4, align 4, !dbg !35
  %18 = sext i32 %17 to i64, !dbg !36
  %19 = getelementptr inbounds [100000 x i32], ptr @p2a_mem0, i64 0, i64 %18, !dbg !36
  %20 = load i32, ptr %19, align 4, !dbg !37
  %21 = add nsw i32 %20, 1, !dbg !37
  store i32 %21, ptr %19, align 4, !dbg !37
  br label %5, !dbg !27, !llvm.loop !38

22:                                               ; preds = %5
  ret void, !dbg !40
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !41 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !44, !DIExpression(), !45)
    #dbg_declare(ptr %3, !46, !DIExpression(), !47)
  call void @__p2a_arbitrary_p2a_mem0(), !dbg !48
  %4 = call i32 @p2a_alloc0(i32 noundef 1), !dbg !49
  store i32 %4, ptr %2, align 4, !dbg !50
  %5 = call i32 @__VERIFIER_nondet_int(), !dbg !51
  %6 = load i32, ptr %2, align 4, !dbg !52
  %7 = sext i32 %6 to i64, !dbg !53
  %8 = getelementptr inbounds [100000 x i32], ptr @p2a_mem0, i64 0, i64 %7, !dbg !53
  store i32 %5, ptr %8, align 4, !dbg !54
  %9 = load i32, ptr %2, align 4, !dbg !55
  %10 = load i32, ptr %2, align 4, !dbg !56
  call void @f(i32 noundef %9, i32 noundef %10), !dbg !57
  store i32 0, ptr %3, align 4, !dbg !58
  %11 = load i32, ptr %3, align 4, !dbg !59
  ret i32 %11, !dbg !60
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
!1 = distinct !DIGlobalVariable(name: "p2a_mem0_free", scope: !2, file: !3, line: 5, type: !8, isLocal: false, isDefinition: true)
!2 = distinct !DICompileUnit(language: DW_LANG_C11, file: !3, producer: "Ubuntu clang version 19.1.7 (++20250804090312+cd708029e0b2-1~exp1~20250804210325.79)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, globals: !4, splitDebugInlining: false, nameTableKind: None)
!3 = !DIFile(filename: "promo/p1_term_fc.c", directory: "/s", checksumkind: CSK_MD5, checksum: "8b9f51bdf8ae72b37e6fe5a92fa30e5a")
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
!23 = !DILocalVariable(name: "a", arg: 1, scope: !19, file: !3, line: 10, type: !8)
!24 = !DILocation(line: 10, column: 12, scope: !19)
!25 = !DILocalVariable(name: "b", arg: 2, scope: !19, file: !3, line: 10, type: !8)
!26 = !DILocation(line: 10, column: 19, scope: !19)
!27 = !DILocation(line: 12, column: 3, scope: !19)
!28 = !DILocation(line: 12, column: 19, scope: !19)
!29 = !DILocation(line: 12, column: 10, scope: !19)
!30 = !DILocation(line: 12, column: 22, scope: !19)
!31 = !DILocation(line: 13, column: 15, scope: !32)
!32 = distinct !DILexicalBlock(scope: !19, file: !3, line: 12, column: 27)
!33 = !DILocation(line: 13, column: 6, scope: !32)
!34 = !DILocation(line: 13, column: 19, scope: !32)
!35 = !DILocation(line: 14, column: 15, scope: !32)
!36 = !DILocation(line: 14, column: 6, scope: !32)
!37 = !DILocation(line: 14, column: 19, scope: !32)
!38 = distinct !{!38, !27, !39}
!39 = !DILocation(line: 15, column: 3, scope: !19)
!40 = !DILocation(line: 16, column: 3, scope: !19)
!41 = distinct !DISubprogram(name: "main", scope: !3, file: !3, line: 19, type: !42, scopeLine: 20, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !22)
!42 = !DISubroutineType(types: !43)
!43 = !{!8}
!44 = !DILocalVariable(name: "n_addr", scope: !41, file: !3, line: 21, type: !8)
!45 = !DILocation(line: 21, column: 7, scope: !41)
!46 = !DILocalVariable(name: "__retres", scope: !41, file: !3, line: 22, type: !8)
!47 = !DILocation(line: 22, column: 7, scope: !41)
!48 = !DILocation(line: 23, column: 3, scope: !41)
!49 = !DILocation(line: 24, column: 12, scope: !41)
!50 = !DILocation(line: 24, column: 10, scope: !41)
!51 = !DILocation(line: 25, column: 22, scope: !41)
!52 = !DILocation(line: 25, column: 12, scope: !41)
!53 = !DILocation(line: 25, column: 3, scope: !41)
!54 = !DILocation(line: 25, column: 20, scope: !41)
!55 = !DILocation(line: 26, column: 5, scope: !41)
!56 = !DILocation(line: 26, column: 12, scope: !41)
!57 = !DILocation(line: 26, column: 3, scope: !41)
!58 = !DILocation(line: 27, column: 12, scope: !41)
!59 = !DILocation(line: 28, column: 10, scope: !41)
!60 = !DILocation(line: 28, column: 3, scope: !41)
!61 = distinct !DISubprogram(name: "__p2a_arbitrary_p2a_mem0", scope: !3, file: !3, line: 39, type: !62, scopeLine: 40, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2)
!62 = !DISubroutineType(types: !63)
!63 = !{null}
!64 = !DILocation(line: 41, column: 3, scope: !61)
!65 = distinct !DISubprogram(name: "p2a_alloc0", scope: !3, file: !3, line: 31, type: !66, scopeLine: 32, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !22)
!66 = !DISubroutineType(types: !67)
!67 = !{!8, !8}
!68 = !DILocalVariable(name: "n", arg: 1, scope: !65, file: !3, line: 31, type: !8)
!69 = !DILocation(line: 31, column: 20, scope: !65)
!70 = !DILocalVariable(name: "r", scope: !65, file: !3, line: 33, type: !8)
!71 = !DILocation(line: 33, column: 7, scope: !65)
!72 = !DILocation(line: 34, column: 7, scope: !65)
!73 = !DILocation(line: 34, column: 5, scope: !65)
!74 = !DILocation(line: 35, column: 20, scope: !65)
!75 = !DILocation(line: 35, column: 17, scope: !65)
!76 = !DILocation(line: 36, column: 10, scope: !65)
!77 = !DILocation(line: 36, column: 3, scope: !65)
