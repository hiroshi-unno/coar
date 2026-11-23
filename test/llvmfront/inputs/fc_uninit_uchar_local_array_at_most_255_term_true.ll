; ModuleID = 'uninitialized_unsigned_char_local_array_at_most_255_true-termination_p2a.c'
source_filename = "uninitialized_unsigned_char_local_array_at_most_255_true-termination_p2a.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-conda-linux-gnu"

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !12 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  %3 = alloca [4 x i8], align 1
  %4 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !15, !DIExpression(), !16)
    #dbg_declare(ptr %3, !17, !DIExpression(), !22)
    #dbg_declare(ptr %4, !23, !DIExpression(), !24)
  %5 = call i32 @__VERIFIER_nondet_int(), !dbg !25
  store i32 %5, ptr %4, align 4, !dbg !24
  %6 = load i32, ptr %4, align 4, !dbg !26
  %7 = icmp sge i32 %6, 0, !dbg !28
  br i1 %7, label %8, label %22, !dbg !29

8:                                                ; preds = %0
  %9 = load i32, ptr %4, align 4, !dbg !30
  %10 = icmp slt i32 %9, 4, !dbg !32
  br i1 %10, label %11, label %21, !dbg !33

11:                                               ; preds = %8
  %12 = load i32, ptr %4, align 4, !dbg !34
  %13 = sext i32 %12 to i64, !dbg !36
  %14 = getelementptr inbounds [4 x i8], ptr %3, i64 0, i64 %13, !dbg !36
  %15 = load i8, ptr %14, align 1, !dbg !36
  %16 = zext i8 %15 to i32, !dbg !37
  %17 = icmp sgt i32 %16, 255, !dbg !38
  br i1 %17, label %18, label %20, !dbg !39

18:                                               ; preds = %11
  br label %19, !dbg !40

19:                                               ; preds = %18, %19
  br label %19, !dbg !40, !llvm.loop !41

20:                                               ; preds = %11
  br label %21, !dbg !43

21:                                               ; preds = %20, %8
  br label %22, !dbg !44

22:                                               ; preds = %21, %0
  store i32 0, ptr %2, align 4, !dbg !45
  %23 = load i32, ptr %2, align 4, !dbg !46
  ret i32 %23, !dbg !47
}

declare i32 @__VERIFIER_nondet_int() #1

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.dbg.cu = !{!0}
!llvm.module.flags = !{!4, !5, !6, !7, !8, !9, !10}
!llvm.ident = !{!11}

!0 = distinct !DICompileUnit(language: DW_LANG_C11, file: !1, producer: "clang version 19.1.7 (https://github.com/conda-forge/clangdev-feedstock 3c5e7de432e909e225d8040e72a44724afb0c446)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, retainedTypes: !2, splitDebugInlining: false, nameTableKind: None)
!1 = !DIFile(filename: "uninitialized_unsigned_char_local_array_at_most_255_true-termination_p2a.c", directory: ".", checksumkind: CSK_MD5, checksum: "df7bdd5b42f76521abb01eae98c58776")
!2 = !{!3}
!3 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!4 = !{i32 7, !"Dwarf Version", i32 5}
!5 = !{i32 2, !"Debug Info Version", i32 3}
!6 = !{i32 1, !"wchar_size", i32 4}
!7 = !{i32 8, !"PIC Level", i32 2}
!8 = !{i32 7, !"PIE Level", i32 2}
!9 = !{i32 7, !"uwtable", i32 2}
!10 = !{i32 7, !"frame-pointer", i32 2}
!11 = !{!"clang version 19.1.7 (https://github.com/conda-forge/clangdev-feedstock 3c5e7de432e909e225d8040e72a44724afb0c446)"}
!12 = distinct !DISubprogram(name: "main", scope: !1, file: !1, line: 4, type: !13, scopeLine: 5, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !0, retainedNodes: !14)
!13 = !DISubroutineType(types: !2)
!14 = !{}
!15 = !DILocalVariable(name: "__retres", scope: !12, file: !1, line: 6, type: !3)
!16 = !DILocation(line: 6, column: 7, scope: !12)
!17 = !DILocalVariable(name: "a", scope: !12, file: !1, line: 7, type: !18)
!18 = !DICompositeType(tag: DW_TAG_array_type, baseType: !19, size: 32, elements: !20)
!19 = !DIBasicType(name: "unsigned char", size: 8, encoding: DW_ATE_unsigned_char)
!20 = !{!21}
!21 = !DISubrange(count: 4)
!22 = !DILocation(line: 7, column: 17, scope: !12)
!23 = !DILocalVariable(name: "i", scope: !12, file: !1, line: 8, type: !3)
!24 = !DILocation(line: 8, column: 7, scope: !12)
!25 = !DILocation(line: 8, column: 11, scope: !12)
!26 = !DILocation(line: 9, column: 7, scope: !27)
!27 = distinct !DILexicalBlock(scope: !12, file: !1, line: 9, column: 7)
!28 = !DILocation(line: 9, column: 9, scope: !27)
!29 = !DILocation(line: 9, column: 7, scope: !12)
!30 = !DILocation(line: 10, column: 9, scope: !31)
!31 = distinct !DILexicalBlock(scope: !27, file: !1, line: 10, column: 9)
!32 = !DILocation(line: 10, column: 11, scope: !31)
!33 = !DILocation(line: 10, column: 9, scope: !27)
!34 = !DILocation(line: 11, column: 18, scope: !35)
!35 = distinct !DILexicalBlock(scope: !31, file: !1, line: 11, column: 11)
!36 = !DILocation(line: 11, column: 16, scope: !35)
!37 = !DILocation(line: 11, column: 11, scope: !35)
!38 = !DILocation(line: 11, column: 21, scope: !35)
!39 = !DILocation(line: 11, column: 11, scope: !31)
!40 = !DILocation(line: 12, column: 9, scope: !35)
!41 = distinct !{!41, !40, !42}
!42 = !DILocation(line: 12, column: 19, scope: !35)
!43 = !DILocation(line: 11, column: 23, scope: !35)
!44 = !DILocation(line: 10, column: 13, scope: !31)
!45 = !DILocation(line: 13, column: 12, scope: !12)
!46 = !DILocation(line: 14, column: 10, scope: !12)
!47 = !DILocation(line: 14, column: 3, scope: !12)
