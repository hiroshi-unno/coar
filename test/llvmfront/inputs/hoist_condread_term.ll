; ModuleID = 'hoist/condread_term_fc.c'
source_filename = "hoist/condread_term_fc.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

@p2a_mem0_free = dso_local global i32 1, align 4, !dbg !0
@p2a_mem0 = dso_local global [100000 x i32] zeroinitializer, align 16, !dbg !5

; Function Attrs: noinline nounwind uwtable
define dso_local void @f(i32 noundef %0) #0 !dbg !19 {
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  %4 = alloca i32, align 4
  store i32 %0, ptr %2, align 4
    #dbg_declare(ptr %2, !23, !DIExpression(), !24)
    #dbg_declare(ptr %3, !25, !DIExpression(), !26)
  store i32 0, ptr %3, align 4, !dbg !26
    #dbg_declare(ptr %4, !27, !DIExpression(), !28)
  store i32 0, ptr %4, align 4, !dbg !28
  br label %5, !dbg !29

5:                                                ; preds = %18, %1
  %6 = load i32, ptr %3, align 4, !dbg !30
  %7 = icmp slt i32 %6, 100, !dbg !31
  br i1 %7, label %8, label %21, !dbg !29

8:                                                ; preds = %5
  %9 = load i32, ptr %4, align 4, !dbg !32
  %10 = load i32, ptr %2, align 4, !dbg !35
  %11 = sext i32 %10 to i64, !dbg !36
  %12 = getelementptr inbounds [100000 x i32], ptr @p2a_mem0, i64 0, i64 %11, !dbg !36
  %13 = load i32, ptr %12, align 4, !dbg !36
  %14 = icmp slt i32 %9, %13, !dbg !37
  br i1 %14, label %15, label %18, !dbg !38

15:                                               ; preds = %8
  %16 = load i32, ptr %4, align 4, !dbg !39
  %17 = add nsw i32 %16, 1, !dbg !39
  store i32 %17, ptr %4, align 4, !dbg !39
  br label %18, !dbg !40

18:                                               ; preds = %15, %8
  %19 = load i32, ptr %3, align 4, !dbg !41
  %20 = add nsw i32 %19, 1, !dbg !41
  store i32 %20, ptr %3, align 4, !dbg !41
  br label %5, !dbg !29, !llvm.loop !42

21:                                               ; preds = %5
  ret void, !dbg !44
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !45 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !48, !DIExpression(), !49)
    #dbg_declare(ptr %3, !50, !DIExpression(), !51)
  call void @__p2a_arbitrary_p2a_mem0(), !dbg !52
  %4 = call i32 @p2a_alloc0(i32 noundef 1), !dbg !53
  store i32 %4, ptr %2, align 4, !dbg !54
  %5 = call i32 @__VERIFIER_nondet_int(), !dbg !55
  %6 = load i32, ptr %2, align 4, !dbg !56
  %7 = sext i32 %6 to i64, !dbg !57
  %8 = getelementptr inbounds [100000 x i32], ptr @p2a_mem0, i64 0, i64 %7, !dbg !57
  store i32 %5, ptr %8, align 4, !dbg !58
  %9 = load i32, ptr %2, align 4, !dbg !59
  call void @f(i32 noundef %9), !dbg !60
  store i32 0, ptr %3, align 4, !dbg !61
  %10 = load i32, ptr %3, align 4, !dbg !62
  ret i32 %10, !dbg !63
}

; Function Attrs: noinline nounwind uwtable
define dso_local void @__p2a_arbitrary_p2a_mem0() #0 !dbg !64 {
  ret void, !dbg !67
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @p2a_alloc0(i32 noundef %0) #0 !dbg !68 {
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 %0, ptr %2, align 4
    #dbg_declare(ptr %2, !71, !DIExpression(), !72)
    #dbg_declare(ptr %3, !73, !DIExpression(), !74)
  %4 = load i32, ptr @p2a_mem0_free, align 4, !dbg !75
  store i32 %4, ptr %3, align 4, !dbg !76
  %5 = load i32, ptr %2, align 4, !dbg !77
  %6 = load i32, ptr @p2a_mem0_free, align 4, !dbg !78
  %7 = add nsw i32 %6, %5, !dbg !78
  store i32 %7, ptr @p2a_mem0_free, align 4, !dbg !78
  %8 = load i32, ptr %3, align 4, !dbg !79
  ret i32 %8, !dbg !80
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
!3 = !DIFile(filename: "hoist/condread_term_fc.c", directory: "/s", checksumkind: CSK_MD5, checksum: "b67f037e8c7fc51e8e8a04d731167428")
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
!21 = !{null, !8}
!22 = !{}
!23 = !DILocalVariable(name: "n", arg: 1, scope: !19, file: !3, line: 10, type: !8)
!24 = !DILocation(line: 10, column: 12, scope: !19)
!25 = !DILocalVariable(name: "i", scope: !19, file: !3, line: 12, type: !8)
!26 = !DILocation(line: 12, column: 7, scope: !19)
!27 = !DILocalVariable(name: "x", scope: !19, file: !3, line: 13, type: !8)
!28 = !DILocation(line: 13, column: 7, scope: !19)
!29 = !DILocation(line: 14, column: 3, scope: !19)
!30 = !DILocation(line: 14, column: 10, scope: !19)
!31 = !DILocation(line: 14, column: 12, scope: !19)
!32 = !DILocation(line: 15, column: 9, scope: !33)
!33 = distinct !DILexicalBlock(scope: !34, file: !3, line: 15, column: 9)
!34 = distinct !DILexicalBlock(scope: !19, file: !3, line: 14, column: 19)
!35 = !DILocation(line: 15, column: 22, scope: !33)
!36 = !DILocation(line: 15, column: 13, scope: !33)
!37 = !DILocation(line: 15, column: 11, scope: !33)
!38 = !DILocation(line: 15, column: 9, scope: !34)
!39 = !DILocation(line: 15, column: 28, scope: !33)
!40 = !DILocation(line: 15, column: 26, scope: !33)
!41 = !DILocation(line: 16, column: 7, scope: !34)
!42 = distinct !{!42, !29, !43}
!43 = !DILocation(line: 17, column: 3, scope: !19)
!44 = !DILocation(line: 18, column: 3, scope: !19)
!45 = distinct !DISubprogram(name: "main", scope: !3, file: !3, line: 21, type: !46, scopeLine: 22, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !22)
!46 = !DISubroutineType(types: !47)
!47 = !{!8}
!48 = !DILocalVariable(name: "n_addr", scope: !45, file: !3, line: 23, type: !8)
!49 = !DILocation(line: 23, column: 7, scope: !45)
!50 = !DILocalVariable(name: "__retres", scope: !45, file: !3, line: 24, type: !8)
!51 = !DILocation(line: 24, column: 7, scope: !45)
!52 = !DILocation(line: 25, column: 3, scope: !45)
!53 = !DILocation(line: 26, column: 12, scope: !45)
!54 = !DILocation(line: 26, column: 10, scope: !45)
!55 = !DILocation(line: 27, column: 22, scope: !45)
!56 = !DILocation(line: 27, column: 12, scope: !45)
!57 = !DILocation(line: 27, column: 3, scope: !45)
!58 = !DILocation(line: 27, column: 20, scope: !45)
!59 = !DILocation(line: 28, column: 5, scope: !45)
!60 = !DILocation(line: 28, column: 3, scope: !45)
!61 = !DILocation(line: 29, column: 12, scope: !45)
!62 = !DILocation(line: 30, column: 10, scope: !45)
!63 = !DILocation(line: 30, column: 3, scope: !45)
!64 = distinct !DISubprogram(name: "__p2a_arbitrary_p2a_mem0", scope: !3, file: !3, line: 41, type: !65, scopeLine: 42, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2)
!65 = !DISubroutineType(types: !66)
!66 = !{null}
!67 = !DILocation(line: 43, column: 3, scope: !64)
!68 = distinct !DISubprogram(name: "p2a_alloc0", scope: !3, file: !3, line: 33, type: !69, scopeLine: 34, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !22)
!69 = !DISubroutineType(types: !70)
!70 = !{!8, !8}
!71 = !DILocalVariable(name: "n", arg: 1, scope: !68, file: !3, line: 33, type: !8)
!72 = !DILocation(line: 33, column: 20, scope: !68)
!73 = !DILocalVariable(name: "r", scope: !68, file: !3, line: 35, type: !8)
!74 = !DILocation(line: 35, column: 7, scope: !68)
!75 = !DILocation(line: 36, column: 7, scope: !68)
!76 = !DILocation(line: 36, column: 5, scope: !68)
!77 = !DILocation(line: 37, column: 20, scope: !68)
!78 = !DILocation(line: 37, column: 17, scope: !68)
!79 = !DILocation(line: 38, column: 10, scope: !68)
!80 = !DILocation(line: 38, column: 3, scope: !68)
