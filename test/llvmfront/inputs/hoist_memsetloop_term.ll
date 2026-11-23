; ModuleID = 'hoist/memsetloop_term_fc.c'
source_filename = "hoist/memsetloop_term_fc.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

@p2a_mem0_free = dso_local global i32 5, align 4, !dbg !0
@p2a_mem0 = dso_local global [100000 x i32] zeroinitializer, align 16, !dbg !8

; Function Attrs: noinline nounwind uwtable
define dso_local void @f(i32 noundef %0) #0 !dbg !21 {
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 %0, ptr %2, align 4
    #dbg_declare(ptr %2, !25, !DIExpression(), !26)
    #dbg_declare(ptr %3, !27, !DIExpression(), !28)
  br label %4, !dbg !29

4:                                                ; preds = %11, %1
  %5 = load i32, ptr %2, align 4, !dbg !30
  %6 = add nsw i32 %5, 0, !dbg !31
  %7 = sext i32 %6 to i64, !dbg !32
  %8 = getelementptr inbounds [100000 x i32], ptr @p2a_mem0, i64 0, i64 %7, !dbg !32
  %9 = load i32, ptr %8, align 4, !dbg !32
  %10 = icmp sgt i32 %9, 0, !dbg !33
  br i1 %10, label %11, label %14, !dbg !29

11:                                               ; preds = %4
  %12 = load i32, ptr %2, align 4, !dbg !34
  store i32 %12, ptr %3, align 4, !dbg !36
  %13 = load i32, ptr %3, align 4, !dbg !37
  call void @p2a_memset0(i32 noundef %13, i32 noundef 4, i32 noundef 0), !dbg !38
  br label %4, !dbg !29, !llvm.loop !39

14:                                               ; preds = %4
  ret void, !dbg !41
}

; Function Attrs: noinline nounwind uwtable
define dso_local void @p2a_memset0(i32 noundef %0, i32 noundef %1, i32 noundef %2) #0 !dbg !42 {
  %4 = alloca i32, align 4
  %5 = alloca i32, align 4
  %6 = alloca i32, align 4
  %7 = alloca i32, align 4
  store i32 %0, ptr %4, align 4
    #dbg_declare(ptr %4, !45, !DIExpression(), !46)
  store i32 %1, ptr %5, align 4
    #dbg_declare(ptr %5, !47, !DIExpression(), !48)
  store i32 %2, ptr %6, align 4
    #dbg_declare(ptr %6, !49, !DIExpression(), !50)
    #dbg_declare(ptr %7, !51, !DIExpression(), !52)
  store i32 0, ptr %7, align 4, !dbg !53
  br label %8, !dbg !54

8:                                                ; preds = %12, %3
  %9 = load i32, ptr %7, align 4, !dbg !55
  %10 = load i32, ptr %5, align 4, !dbg !56
  %11 = icmp slt i32 %9, %10, !dbg !57
  br i1 %11, label %12, label %21, !dbg !54

12:                                               ; preds = %8
  %13 = load i32, ptr %6, align 4, !dbg !58
  %14 = load i32, ptr %4, align 4, !dbg !60
  %15 = load i32, ptr %7, align 4, !dbg !61
  %16 = add nsw i32 %14, %15, !dbg !62
  %17 = sext i32 %16 to i64, !dbg !63
  %18 = getelementptr inbounds [100000 x i32], ptr @p2a_mem0, i64 0, i64 %17, !dbg !63
  store i32 %13, ptr %18, align 4, !dbg !64
  %19 = load i32, ptr %7, align 4, !dbg !65
  %20 = add nsw i32 %19, 1, !dbg !65
  store i32 %20, ptr %7, align 4, !dbg !65
  br label %8, !dbg !54, !llvm.loop !66

21:                                               ; preds = %8
  ret void, !dbg !68
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !69 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !72, !DIExpression(), !73)
  call void @__p2a_arbitrary_p2a_mem0(), !dbg !74
  store i32 0, ptr getelementptr inbounds ([100000 x i32], ptr @p2a_mem0, i64 0, i64 1), align 4, !dbg !75
  store i32 0, ptr getelementptr inbounds ([100000 x i32], ptr @p2a_mem0, i64 0, i64 2), align 8, !dbg !76
  store i32 0, ptr getelementptr inbounds ([100000 x i32], ptr @p2a_mem0, i64 0, i64 3), align 4, !dbg !77
  store i32 0, ptr getelementptr inbounds ([100000 x i32], ptr @p2a_mem0, i64 0, i64 4), align 16, !dbg !78
  %3 = call i32 @__VERIFIER_nondet_int(), !dbg !79
  store i32 %3, ptr getelementptr inbounds ([100000 x i32], ptr @p2a_mem0, i64 0, i64 1), align 4, !dbg !80
  call void @f(i32 noundef 1), !dbg !81
  store i32 0, ptr %2, align 4, !dbg !82
  %4 = load i32, ptr %2, align 4, !dbg !83
  ret i32 %4, !dbg !84
}

; Function Attrs: noinline nounwind uwtable
define dso_local void @__p2a_arbitrary_p2a_mem0() #0 !dbg !85 {
  ret void, !dbg !88
}

declare i32 @__VERIFIER_nondet_int() #1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @p2a_alloc0(i32 noundef %0) #0 !dbg !89 {
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 %0, ptr %2, align 4
    #dbg_declare(ptr %2, !92, !DIExpression(), !93)
    #dbg_declare(ptr %3, !94, !DIExpression(), !95)
  %4 = load i32, ptr @p2a_mem0_free, align 4, !dbg !96
  store i32 %4, ptr %3, align 4, !dbg !97
  %5 = load i32, ptr %2, align 4, !dbg !98
  %6 = load i32, ptr @p2a_mem0_free, align 4, !dbg !99
  %7 = add nsw i32 %6, %5, !dbg !99
  store i32 %7, ptr @p2a_mem0_free, align 4, !dbg !99
  %8 = load i32, ptr %3, align 4, !dbg !100
  ret i32 %8, !dbg !101
}

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.dbg.cu = !{!2}
!llvm.module.flags = !{!13, !14, !15, !16, !17, !18, !19}
!llvm.ident = !{!20}

!0 = !DIGlobalVariableExpression(var: !1, expr: !DIExpression())
!1 = distinct !DIGlobalVariable(name: "p2a_mem0_free", scope: !2, file: !3, line: 10, type: !5, isLocal: false, isDefinition: true)
!2 = distinct !DICompileUnit(language: DW_LANG_C11, file: !3, producer: "Ubuntu clang version 19.1.7 (++20250804090312+cd708029e0b2-1~exp1~20250804210325.79)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, retainedTypes: !4, globals: !7, splitDebugInlining: false, nameTableKind: None)
!3 = !DIFile(filename: "hoist/memsetloop_term_fc.c", directory: "/s", checksumkind: CSK_MD5, checksum: "e30f8d19b48351c6b7b536ea8199bc0e")
!4 = !{!5, !6}
!5 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!6 = !DIBasicType(name: "unsigned long", size: 64, encoding: DW_ATE_unsigned)
!7 = !{!0, !8}
!8 = !DIGlobalVariableExpression(var: !9, expr: !DIExpression())
!9 = distinct !DIGlobalVariable(name: "p2a_mem0", scope: !2, file: !3, line: 9, type: !10, isLocal: false, isDefinition: true)
!10 = !DICompositeType(tag: DW_TAG_array_type, baseType: !5, size: 3200000, elements: !11)
!11 = !{!12}
!12 = !DISubrange(count: 100000)
!13 = !{i32 7, !"Dwarf Version", i32 5}
!14 = !{i32 2, !"Debug Info Version", i32 3}
!15 = !{i32 1, !"wchar_size", i32 4}
!16 = !{i32 8, !"PIC Level", i32 2}
!17 = !{i32 7, !"PIE Level", i32 2}
!18 = !{i32 7, !"uwtable", i32 2}
!19 = !{i32 7, !"frame-pointer", i32 2}
!20 = !{!"Ubuntu clang version 19.1.7 (++20250804090312+cd708029e0b2-1~exp1~20250804210325.79)"}
!21 = distinct !DISubprogram(name: "f", scope: !3, file: !3, line: 17, type: !22, scopeLine: 18, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !24)
!22 = !DISubroutineType(types: !23)
!23 = !{null, !5}
!24 = !{}
!25 = !DILocalVariable(name: "p", arg: 1, scope: !21, file: !3, line: 17, type: !5)
!26 = !DILocation(line: 17, column: 12, scope: !21)
!27 = !DILocalVariable(name: "p2a_t", scope: !21, file: !3, line: 19, type: !5)
!28 = !DILocation(line: 19, column: 7, scope: !21)
!29 = !DILocation(line: 20, column: 3, scope: !21)
!30 = !DILocation(line: 20, column: 19, scope: !21)
!31 = !DILocation(line: 20, column: 21, scope: !21)
!32 = !DILocation(line: 20, column: 10, scope: !21)
!33 = !DILocation(line: 20, column: 26, scope: !21)
!34 = !DILocation(line: 21, column: 13, scope: !35)
!35 = distinct !DILexicalBlock(scope: !21, file: !3, line: 20, column: 31)
!36 = !DILocation(line: 21, column: 11, scope: !35)
!37 = !DILocation(line: 22, column: 17, scope: !35)
!38 = !DILocation(line: 22, column: 5, scope: !35)
!39 = distinct !{!39, !29, !40}
!40 = !DILocation(line: 23, column: 3, scope: !21)
!41 = !DILocation(line: 24, column: 3, scope: !21)
!42 = distinct !DISubprogram(name: "p2a_memset0", scope: !3, file: !3, line: 49, type: !43, scopeLine: 50, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !24)
!43 = !DISubroutineType(types: !44)
!44 = !{null, !5, !5, !5}
!45 = !DILocalVariable(name: "i", arg: 1, scope: !42, file: !3, line: 49, type: !5)
!46 = !DILocation(line: 49, column: 22, scope: !42)
!47 = !DILocalVariable(name: "n", arg: 2, scope: !42, file: !3, line: 49, type: !5)
!48 = !DILocation(line: 49, column: 29, scope: !42)
!49 = !DILocalVariable(name: "v", arg: 3, scope: !42, file: !3, line: 49, type: !5)
!50 = !DILocation(line: 49, column: 36, scope: !42)
!51 = !DILocalVariable(name: "j", scope: !42, file: !3, line: 51, type: !5)
!52 = !DILocation(line: 51, column: 7, scope: !42)
!53 = !DILocation(line: 52, column: 5, scope: !42)
!54 = !DILocation(line: 53, column: 3, scope: !42)
!55 = !DILocation(line: 53, column: 10, scope: !42)
!56 = !DILocation(line: 53, column: 14, scope: !42)
!57 = !DILocation(line: 53, column: 12, scope: !42)
!58 = !DILocation(line: 54, column: 23, scope: !59)
!59 = distinct !DILexicalBlock(scope: !42, file: !3, line: 53, column: 17)
!60 = !DILocation(line: 54, column: 14, scope: !59)
!61 = !DILocation(line: 54, column: 18, scope: !59)
!62 = !DILocation(line: 54, column: 16, scope: !59)
!63 = !DILocation(line: 54, column: 5, scope: !59)
!64 = !DILocation(line: 54, column: 21, scope: !59)
!65 = !DILocation(line: 55, column: 7, scope: !59)
!66 = distinct !{!66, !54, !67}
!67 = !DILocation(line: 56, column: 3, scope: !42)
!68 = !DILocation(line: 57, column: 1, scope: !42)
!69 = distinct !DISubprogram(name: "main", scope: !3, file: !3, line: 27, type: !70, scopeLine: 28, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !24)
!70 = !DISubroutineType(types: !71)
!71 = !{!5}
!72 = !DILocalVariable(name: "__retres", scope: !69, file: !3, line: 29, type: !5)
!73 = !DILocation(line: 29, column: 7, scope: !69)
!74 = !DILocation(line: 30, column: 3, scope: !69)
!75 = !DILocation(line: 31, column: 15, scope: !69)
!76 = !DILocation(line: 32, column: 15, scope: !69)
!77 = !DILocation(line: 33, column: 15, scope: !69)
!78 = !DILocation(line: 34, column: 15, scope: !69)
!79 = !DILocation(line: 35, column: 17, scope: !69)
!80 = !DILocation(line: 35, column: 15, scope: !69)
!81 = !DILocation(line: 36, column: 3, scope: !69)
!82 = !DILocation(line: 37, column: 12, scope: !69)
!83 = !DILocation(line: 38, column: 10, scope: !69)
!84 = !DILocation(line: 38, column: 3, scope: !69)
!85 = distinct !DISubprogram(name: "__p2a_arbitrary_p2a_mem0", scope: !3, file: !3, line: 59, type: !86, scopeLine: 60, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2)
!86 = !DISubroutineType(types: !87)
!87 = !{null}
!88 = !DILocation(line: 61, column: 3, scope: !85)
!89 = distinct !DISubprogram(name: "p2a_alloc0", scope: !3, file: !3, line: 41, type: !90, scopeLine: 42, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !24)
!90 = !DISubroutineType(types: !91)
!91 = !{!5, !5}
!92 = !DILocalVariable(name: "n", arg: 1, scope: !89, file: !3, line: 41, type: !5)
!93 = !DILocation(line: 41, column: 20, scope: !89)
!94 = !DILocalVariable(name: "r", scope: !89, file: !3, line: 43, type: !5)
!95 = !DILocation(line: 43, column: 7, scope: !89)
!96 = !DILocation(line: 44, column: 7, scope: !89)
!97 = !DILocation(line: 44, column: 5, scope: !89)
!98 = !DILocation(line: 45, column: 20, scope: !89)
!99 = !DILocation(line: 45, column: 17, scope: !89)
!100 = !DILocation(line: 46, column: 10, scope: !89)
!101 = !DILocation(line: 46, column: 3, scope: !89)
