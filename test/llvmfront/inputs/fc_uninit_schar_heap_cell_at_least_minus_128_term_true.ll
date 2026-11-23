; ModuleID = 'uninitialized_signed_char_heap_cell_at_least_minus_128_true-termination_p2a.c'
source_filename = "uninitialized_signed_char_heap_cell_at_least_minus_128_true-termination_p2a.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-conda-linux-gnu"

@p2a_mem0_free = dso_local global i32 1, align 4, !dbg !0
@p2a_mem0 = dso_local global [100000 x i8] zeroinitializer, align 16, !dbg !8

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !22 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !26, !DIExpression(), !27)
  call void @__p2a_arbitrary_p2a_mem0(), !dbg !28
    #dbg_declare(ptr %3, !29, !DIExpression(), !30)
  %4 = call i32 @p2a_alloc0(i32 noundef 1), !dbg !31
  store i32 %4, ptr %3, align 4, !dbg !30
  %5 = load i32, ptr %3, align 4, !dbg !32
  %6 = sext i32 %5 to i64, !dbg !34
  %7 = getelementptr inbounds [100000 x i8], ptr @p2a_mem0, i64 0, i64 %6, !dbg !34
  %8 = load i8, ptr %7, align 1, !dbg !34
  %9 = sext i8 %8 to i32, !dbg !35
  %10 = icmp slt i32 %9, -128, !dbg !36
  br i1 %10, label %11, label %13, !dbg !37

11:                                               ; preds = %0
  br label %12, !dbg !38

12:                                               ; preds = %11, %12
  br label %12, !dbg !38, !llvm.loop !39

13:                                               ; preds = %0
  store i32 0, ptr %2, align 4, !dbg !41
  %14 = load i32, ptr %2, align 4, !dbg !42
  ret i32 %14, !dbg !43
}

; Function Attrs: noinline nounwind uwtable
define dso_local void @__p2a_arbitrary_p2a_mem0() #0 !dbg !44 {
  ret void, !dbg !47
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @p2a_alloc0(i32 noundef %0) #0 !dbg !48 {
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 %0, ptr %2, align 4
    #dbg_declare(ptr %2, !51, !DIExpression(), !52)
    #dbg_declare(ptr %3, !53, !DIExpression(), !54)
  %4 = load i32, ptr @p2a_mem0_free, align 4, !dbg !55
  store i32 %4, ptr %3, align 4, !dbg !56
  %5 = load i32, ptr %2, align 4, !dbg !57
  %6 = load i32, ptr @p2a_mem0_free, align 4, !dbg !58
  %7 = add nsw i32 %6, %5, !dbg !58
  store i32 %7, ptr @p2a_mem0_free, align 4, !dbg !58
  %8 = load i32, ptr %3, align 4, !dbg !59
  ret i32 %8, !dbg !60
}

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.dbg.cu = !{!2}
!llvm.module.flags = !{!14, !15, !16, !17, !18, !19, !20}
!llvm.ident = !{!21}

!0 = !DIGlobalVariableExpression(var: !1, expr: !DIExpression())
!1 = distinct !DIGlobalVariable(name: "p2a_mem0_free", scope: !2, file: !3, line: 5, type: !5, isLocal: false, isDefinition: true)
!2 = distinct !DICompileUnit(language: DW_LANG_C11, file: !3, producer: "clang version 19.1.7 (https://github.com/conda-forge/clangdev-feedstock 3c5e7de432e909e225d8040e72a44724afb0c446)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, retainedTypes: !4, globals: !7, splitDebugInlining: false, nameTableKind: None)
!3 = !DIFile(filename: "uninitialized_signed_char_heap_cell_at_least_minus_128_true-termination_p2a.c", directory: ".", checksumkind: CSK_MD5, checksum: "1dfea61cbd2693a54da719ec202fd7fc")
!4 = !{!5, !6}
!5 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!6 = !DIBasicType(name: "unsigned long", size: 64, encoding: DW_ATE_unsigned)
!7 = !{!0, !8}
!8 = !DIGlobalVariableExpression(var: !9, expr: !DIExpression())
!9 = distinct !DIGlobalVariable(name: "p2a_mem0", scope: !2, file: !3, line: 4, type: !10, isLocal: false, isDefinition: true)
!10 = !DICompositeType(tag: DW_TAG_array_type, baseType: !11, size: 800000, elements: !12)
!11 = !DIBasicType(name: "signed char", size: 8, encoding: DW_ATE_signed_char)
!12 = !{!13}
!13 = !DISubrange(count: 100000)
!14 = !{i32 7, !"Dwarf Version", i32 5}
!15 = !{i32 2, !"Debug Info Version", i32 3}
!16 = !{i32 1, !"wchar_size", i32 4}
!17 = !{i32 8, !"PIC Level", i32 2}
!18 = !{i32 7, !"PIE Level", i32 2}
!19 = !{i32 7, !"uwtable", i32 2}
!20 = !{i32 7, !"frame-pointer", i32 2}
!21 = !{!"clang version 19.1.7 (https://github.com/conda-forge/clangdev-feedstock 3c5e7de432e909e225d8040e72a44724afb0c446)"}
!22 = distinct !DISubprogram(name: "main", scope: !3, file: !3, line: 10, type: !23, scopeLine: 11, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !25)
!23 = !DISubroutineType(types: !24)
!24 = !{!5}
!25 = !{}
!26 = !DILocalVariable(name: "__retres", scope: !22, file: !3, line: 12, type: !5)
!27 = !DILocation(line: 12, column: 7, scope: !22)
!28 = !DILocation(line: 13, column: 3, scope: !22)
!29 = !DILocalVariable(name: "p", scope: !22, file: !3, line: 14, type: !5)
!30 = !DILocation(line: 14, column: 7, scope: !22)
!31 = !DILocation(line: 15, column: 5, scope: !22)
!32 = !DILocation(line: 17, column: 21, scope: !33)
!33 = distinct !DILexicalBlock(scope: !22, file: !3, line: 17, column: 7)
!34 = !DILocation(line: 17, column: 12, scope: !33)
!35 = !DILocation(line: 17, column: 7, scope: !33)
!36 = !DILocation(line: 17, column: 24, scope: !33)
!37 = !DILocation(line: 17, column: 7, scope: !22)
!38 = !DILocation(line: 18, column: 5, scope: !33)
!39 = distinct !{!39, !38, !40}
!40 = !DILocation(line: 18, column: 15, scope: !33)
!41 = !DILocation(line: 19, column: 12, scope: !22)
!42 = !DILocation(line: 20, column: 10, scope: !22)
!43 = !DILocation(line: 20, column: 3, scope: !22)
!44 = distinct !DISubprogram(name: "__p2a_arbitrary_p2a_mem0", scope: !3, file: !3, line: 31, type: !45, scopeLine: 32, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2)
!45 = !DISubroutineType(types: !46)
!46 = !{null}
!47 = !DILocation(line: 33, column: 3, scope: !44)
!48 = distinct !DISubprogram(name: "p2a_alloc0", scope: !3, file: !3, line: 23, type: !49, scopeLine: 24, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !25)
!49 = !DISubroutineType(types: !50)
!50 = !{!5, !5}
!51 = !DILocalVariable(name: "n", arg: 1, scope: !48, file: !3, line: 23, type: !5)
!52 = !DILocation(line: 23, column: 20, scope: !48)
!53 = !DILocalVariable(name: "r", scope: !48, file: !3, line: 25, type: !5)
!54 = !DILocation(line: 25, column: 7, scope: !48)
!55 = !DILocation(line: 26, column: 7, scope: !48)
!56 = !DILocation(line: 26, column: 5, scope: !48)
!57 = !DILocation(line: 27, column: 20, scope: !48)
!58 = !DILocation(line: 27, column: 17, scope: !48)
!59 = !DILocation(line: 28, column: 10, scope: !48)
!60 = !DILocation(line: 28, column: 3, scope: !48)
