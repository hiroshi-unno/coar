; ModuleID = 'promo/p5_true_fc.c'
source_filename = "promo/p5_true_fc.c"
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
define dso_local i32 @f(i32 noundef %0) #0 !dbg !23 {
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 %0, ptr %2, align 4
    #dbg_declare(ptr %2, !27, !DIExpression(), !28)
    #dbg_declare(ptr %3, !29, !DIExpression(), !30)
  br label %4, !dbg !31

4:                                                ; preds = %1, %11
  %5 = load i32, ptr %2, align 4, !dbg !32
  %6 = sext i32 %5 to i64, !dbg !35
  %7 = getelementptr inbounds [100000 x i32], ptr @p2a_mem0, i64 0, i64 %6, !dbg !35
  %8 = load i32, ptr %7, align 4, !dbg !35
  %9 = icmp sle i32 %8, 0, !dbg !36
  br i1 %9, label %10, label %11, !dbg !37

10:                                               ; preds = %4
  store i32 0, ptr %3, align 4, !dbg !38
  br label %17, !dbg !40

11:                                               ; preds = %4
  %12 = load i32, ptr %2, align 4, !dbg !41
  %13 = sext i32 %12 to i64, !dbg !42
  %14 = getelementptr inbounds [100000 x i32], ptr @p2a_mem0, i64 0, i64 %13, !dbg !42
  %15 = load i32, ptr %14, align 4, !dbg !43
  %16 = add nsw i32 %15, -1, !dbg !43
  store i32 %16, ptr %14, align 4, !dbg !43
  br label %4, !dbg !31, !llvm.loop !44

17:                                               ; preds = %10
    #dbg_label(!46, !47)
  %18 = load i32, ptr %3, align 4, !dbg !48
  ret i32 %18, !dbg !49
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !50 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !53, !DIExpression(), !54)
    #dbg_declare(ptr %3, !55, !DIExpression(), !56)
  call void @__p2a_arbitrary_p2a_mem0(), !dbg !57
  %4 = call i32 @p2a_alloc0(i32 noundef 1), !dbg !58
  store i32 %4, ptr %2, align 4, !dbg !59
  %5 = call i32 @__VERIFIER_nondet_int(), !dbg !60
  %6 = load i32, ptr %2, align 4, !dbg !61
  %7 = sext i32 %6 to i64, !dbg !62
  %8 = getelementptr inbounds [100000 x i32], ptr @p2a_mem0, i64 0, i64 %7, !dbg !62
  store i32 %5, ptr %8, align 4, !dbg !63
  %9 = load i32, ptr %2, align 4, !dbg !64
  %10 = call i32 @f(i32 noundef %9), !dbg !65
  %11 = load i32, ptr %2, align 4, !dbg !66
  %12 = sext i32 %11 to i64, !dbg !68
  %13 = getelementptr inbounds [100000 x i32], ptr @p2a_mem0, i64 0, i64 %12, !dbg !68
  %14 = load i32, ptr %13, align 4, !dbg !68
  %15 = icmp sgt i32 %14, 0, !dbg !69
  br i1 %15, label %16, label %17, !dbg !70

16:                                               ; preds = %0
  call void @reach_error(), !dbg !71
  br label %17, !dbg !71

17:                                               ; preds = %16, %0
  store i32 0, ptr %3, align 4, !dbg !72
  %18 = load i32, ptr %3, align 4, !dbg !73
  ret i32 %18, !dbg !74
}

; Function Attrs: noinline nounwind uwtable
define dso_local void @__p2a_arbitrary_p2a_mem0() #0 !dbg !75 {
  ret void, !dbg !76
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @p2a_alloc0(i32 noundef %0) #0 !dbg !77 {
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 %0, ptr %2, align 4
    #dbg_declare(ptr %2, !78, !DIExpression(), !79)
    #dbg_declare(ptr %3, !80, !DIExpression(), !81)
  %4 = load i32, ptr @p2a_mem0_free, align 4, !dbg !82
  store i32 %4, ptr %3, align 4, !dbg !83
  %5 = load i32, ptr %2, align 4, !dbg !84
  %6 = load i32, ptr @p2a_mem0_free, align 4, !dbg !85
  %7 = add nsw i32 %6, %5, !dbg !85
  store i32 %7, ptr @p2a_mem0_free, align 4, !dbg !85
  %8 = load i32, ptr %3, align 4, !dbg !86
  ret i32 %8, !dbg !87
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
!3 = !DIFile(filename: "promo/p5_true_fc.c", directory: "/s", checksumkind: CSK_MD5, checksum: "a84df4e696d41a42611b47398ecae03e")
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
!25 = !{!8, !8}
!26 = !{}
!27 = !DILocalVariable(name: "n", arg: 1, scope: !23, file: !3, line: 18, type: !8)
!28 = !DILocation(line: 18, column: 11, scope: !23)
!29 = !DILocalVariable(name: "__retres", scope: !23, file: !3, line: 20, type: !8)
!30 = !DILocation(line: 20, column: 7, scope: !23)
!31 = !DILocation(line: 21, column: 3, scope: !23)
!32 = !DILocation(line: 22, column: 18, scope: !33)
!33 = distinct !DILexicalBlock(scope: !34, file: !3, line: 22, column: 9)
!34 = distinct !DILexicalBlock(scope: !23, file: !3, line: 21, column: 13)
!35 = !DILocation(line: 22, column: 9, scope: !33)
!36 = !DILocation(line: 22, column: 21, scope: !33)
!37 = !DILocation(line: 22, column: 9, scope: !34)
!38 = !DILocation(line: 23, column: 16, scope: !39)
!39 = distinct !DILexicalBlock(scope: !33, file: !3, line: 22, column: 27)
!40 = !DILocation(line: 24, column: 7, scope: !39)
!41 = !DILocation(line: 26, column: 15, scope: !34)
!42 = !DILocation(line: 26, column: 6, scope: !34)
!43 = !DILocation(line: 26, column: 19, scope: !34)
!44 = distinct !{!44, !31, !45}
!45 = !DILocation(line: 27, column: 3, scope: !23)
!46 = !DILabel(scope: !23, name: "return_label", file: !3, line: 28)
!47 = !DILocation(line: 28, column: 3, scope: !23)
!48 = !DILocation(line: 28, column: 24, scope: !23)
!49 = !DILocation(line: 28, column: 17, scope: !23)
!50 = distinct !DISubprogram(name: "main", scope: !3, file: !3, line: 31, type: !51, scopeLine: 32, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !26)
!51 = !DISubroutineType(types: !52)
!52 = !{!8}
!53 = !DILocalVariable(name: "n_addr", scope: !50, file: !3, line: 33, type: !8)
!54 = !DILocation(line: 33, column: 7, scope: !50)
!55 = !DILocalVariable(name: "__retres", scope: !50, file: !3, line: 34, type: !8)
!56 = !DILocation(line: 34, column: 7, scope: !50)
!57 = !DILocation(line: 35, column: 3, scope: !50)
!58 = !DILocation(line: 36, column: 12, scope: !50)
!59 = !DILocation(line: 36, column: 10, scope: !50)
!60 = !DILocation(line: 37, column: 22, scope: !50)
!61 = !DILocation(line: 37, column: 12, scope: !50)
!62 = !DILocation(line: 37, column: 3, scope: !50)
!63 = !DILocation(line: 37, column: 20, scope: !50)
!64 = !DILocation(line: 38, column: 5, scope: !50)
!65 = !DILocation(line: 38, column: 3, scope: !50)
!66 = !DILocation(line: 39, column: 16, scope: !67)
!67 = distinct !DILexicalBlock(scope: !50, file: !3, line: 39, column: 7)
!68 = !DILocation(line: 39, column: 7, scope: !67)
!69 = !DILocation(line: 39, column: 24, scope: !67)
!70 = !DILocation(line: 39, column: 7, scope: !50)
!71 = !DILocation(line: 39, column: 29, scope: !67)
!72 = !DILocation(line: 40, column: 12, scope: !50)
!73 = !DILocation(line: 41, column: 10, scope: !50)
!74 = !DILocation(line: 41, column: 3, scope: !50)
!75 = distinct !DISubprogram(name: "__p2a_arbitrary_p2a_mem0", scope: !3, file: !3, line: 52, type: !20, scopeLine: 53, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2)
!76 = !DILocation(line: 54, column: 3, scope: !75)
!77 = distinct !DISubprogram(name: "p2a_alloc0", scope: !3, file: !3, line: 44, type: !24, scopeLine: 45, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !26)
!78 = !DILocalVariable(name: "n", arg: 1, scope: !77, file: !3, line: 44, type: !8)
!79 = !DILocation(line: 44, column: 20, scope: !77)
!80 = !DILocalVariable(name: "r", scope: !77, file: !3, line: 46, type: !8)
!81 = !DILocation(line: 46, column: 7, scope: !77)
!82 = !DILocation(line: 47, column: 7, scope: !77)
!83 = !DILocation(line: 47, column: 5, scope: !77)
!84 = !DILocation(line: 48, column: 20, scope: !77)
!85 = !DILocation(line: 48, column: 17, scope: !77)
!86 = !DILocation(line: 49, column: 10, scope: !77)
!87 = !DILocation(line: 49, column: 3, scope: !77)
