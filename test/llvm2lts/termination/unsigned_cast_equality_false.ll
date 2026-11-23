; ModuleID = 'termination/unsigned_cast_equality_false.c'
source_filename = "termination/unsigned_cast_equality_false.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-conda-linux-gnu"

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !12 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  %3 = alloca i64, align 8
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !17, !DIExpression(), !18)
  %4 = call i32 @__VERIFIER_nondet_int(), !dbg !19
  store i32 %4, ptr %2, align 4, !dbg !18
    #dbg_declare(ptr %3, !20, !DIExpression(), !21)
  %5 = load i32, ptr %2, align 4, !dbg !22
  %6 = sext i32 %5 to i64, !dbg !23
  store i64 %6, ptr %3, align 8, !dbg !21
  %7 = load i64, ptr %3, align 8, !dbg !24
  %8 = icmp eq i64 %7, -5, !dbg !26
  br i1 %8, label %9, label %11, !dbg !27

9:                                                ; preds = %0
  br label %10, !dbg !28

10:                                               ; preds = %9, %10
  br label %10, !dbg !28, !llvm.loop !29

11:                                               ; preds = %0
  %12 = load i64, ptr %3, align 8, !dbg !31
  switch i64 %12, label %15 [
    i64 -7, label %13
  ], !dbg !32

13:                                               ; preds = %11
  br label %14, !dbg !33

14:                                               ; preds = %13, %14
  br label %14, !dbg !33, !llvm.loop !35

15:                                               ; preds = %11
  br label %16, !dbg !37

16:                                               ; preds = %15
  ret i32 0, !dbg !38
}

declare i32 @__VERIFIER_nondet_int() #1

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.dbg.cu = !{!0}
!llvm.module.flags = !{!4, !5, !6, !7, !8, !9, !10}
!llvm.ident = !{!11}

!0 = distinct !DICompileUnit(language: DW_LANG_C11, file: !1, producer: "clang version 19.1.7 (https://github.com/conda-forge/clangdev-feedstock 3c5e7de432e909e225d8040e72a44724afb0c446)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, retainedTypes: !2, splitDebugInlining: false, nameTableKind: None)
!1 = !DIFile(filename: "termination/unsigned_cast_equality_false.c", directory: "/w", checksumkind: CSK_MD5, checksum: "30bb0001fd00d462908f2902f30f49e8")
!2 = !{!3}
!3 = !DIBasicType(name: "unsigned long", size: 64, encoding: DW_ATE_unsigned)
!4 = !{i32 7, !"Dwarf Version", i32 5}
!5 = !{i32 2, !"Debug Info Version", i32 3}
!6 = !{i32 1, !"wchar_size", i32 4}
!7 = !{i32 8, !"PIC Level", i32 2}
!8 = !{i32 7, !"PIE Level", i32 2}
!9 = !{i32 7, !"uwtable", i32 2}
!10 = !{i32 7, !"frame-pointer", i32 2}
!11 = !{!"clang version 19.1.7 (https://github.com/conda-forge/clangdev-feedstock 3c5e7de432e909e225d8040e72a44724afb0c446)"}
!12 = distinct !DISubprogram(name: "main", scope: !1, file: !1, line: 8, type: !13, scopeLine: 8, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !0, retainedNodes: !16)
!13 = !DISubroutineType(types: !14)
!14 = !{!15}
!15 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!16 = !{}
!17 = !DILocalVariable(name: "i", scope: !12, file: !1, line: 9, type: !15)
!18 = !DILocation(line: 9, column: 7, scope: !12)
!19 = !DILocation(line: 9, column: 11, scope: !12)
!20 = !DILocalVariable(name: "t", scope: !12, file: !1, line: 10, type: !3)
!21 = !DILocation(line: 10, column: 17, scope: !12)
!22 = !DILocation(line: 10, column: 36, scope: !12)
!23 = !DILocation(line: 10, column: 21, scope: !12)
!24 = !DILocation(line: 11, column: 7, scope: !25)
!25 = distinct !DILexicalBlock(scope: !12, file: !1, line: 11, column: 7)
!26 = !DILocation(line: 11, column: 9, scope: !25)
!27 = !DILocation(line: 11, column: 7, scope: !12)
!28 = !DILocation(line: 12, column: 5, scope: !25)
!29 = distinct !{!29, !28, !30}
!30 = !DILocation(line: 12, column: 16, scope: !25)
!31 = !DILocation(line: 13, column: 11, scope: !12)
!32 = !DILocation(line: 13, column: 3, scope: !12)
!33 = !DILocation(line: 15, column: 5, scope: !34)
!34 = distinct !DILexicalBlock(scope: !12, file: !1, line: 13, column: 14)
!35 = distinct !{!35, !33, !36}
!36 = !DILocation(line: 15, column: 16, scope: !34)
!37 = !DILocation(line: 17, column: 5, scope: !34)
!38 = !DILocation(line: 19, column: 3, scope: !12)
