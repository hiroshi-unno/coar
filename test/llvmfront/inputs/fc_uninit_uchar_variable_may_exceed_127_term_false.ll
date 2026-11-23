; ModuleID = 'uninitialized_unsigned_char_variable_may_exceed_127_false-termination_p2a.c'
source_filename = "uninitialized_unsigned_char_variable_may_exceed_127_false-termination_p2a.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-conda-linux-gnu"

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !12 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  %3 = alloca i8, align 1
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !15, !DIExpression(), !16)
    #dbg_declare(ptr %3, !17, !DIExpression(), !19)
  %4 = load i8, ptr %3, align 1, !dbg !20
  %5 = zext i8 %4 to i32, !dbg !22
  %6 = icmp sgt i32 %5, 200, !dbg !23
  br i1 %6, label %7, label %9, !dbg !24

7:                                                ; preds = %0
  br label %8, !dbg !25

8:                                                ; preds = %7, %8
  br label %8, !dbg !25, !llvm.loop !26

9:                                                ; preds = %0
  store i32 0, ptr %2, align 4, !dbg !28
  %10 = load i32, ptr %2, align 4, !dbg !29
  ret i32 %10, !dbg !30
}

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.dbg.cu = !{!0}
!llvm.module.flags = !{!4, !5, !6, !7, !8, !9, !10}
!llvm.ident = !{!11}

!0 = distinct !DICompileUnit(language: DW_LANG_C11, file: !1, producer: "clang version 19.1.7 (https://github.com/conda-forge/clangdev-feedstock 3c5e7de432e909e225d8040e72a44724afb0c446)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, retainedTypes: !2, splitDebugInlining: false, nameTableKind: None)
!1 = !DIFile(filename: "uninitialized_unsigned_char_variable_may_exceed_127_false-termination_p2a.c", directory: ".", checksumkind: CSK_MD5, checksum: "243562054f330d384b5a990750643664")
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
!12 = distinct !DISubprogram(name: "main", scope: !1, file: !1, line: 2, type: !13, scopeLine: 3, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !0, retainedNodes: !14)
!13 = !DISubroutineType(types: !2)
!14 = !{}
!15 = !DILocalVariable(name: "__retres", scope: !12, file: !1, line: 4, type: !3)
!16 = !DILocation(line: 4, column: 7, scope: !12)
!17 = !DILocalVariable(name: "c", scope: !12, file: !1, line: 5, type: !18)
!18 = !DIBasicType(name: "unsigned char", size: 8, encoding: DW_ATE_unsigned_char)
!19 = !DILocation(line: 5, column: 17, scope: !12)
!20 = !DILocation(line: 6, column: 12, scope: !21)
!21 = distinct !DILexicalBlock(scope: !12, file: !1, line: 6, column: 7)
!22 = !DILocation(line: 6, column: 7, scope: !21)
!23 = !DILocation(line: 6, column: 14, scope: !21)
!24 = !DILocation(line: 6, column: 7, scope: !12)
!25 = !DILocation(line: 7, column: 5, scope: !21)
!26 = distinct !{!26, !25, !27}
!27 = !DILocation(line: 7, column: 15, scope: !21)
!28 = !DILocation(line: 8, column: 12, scope: !12)
!29 = !DILocation(line: 9, column: 10, scope: !12)
!30 = !DILocation(line: 9, column: 3, scope: !12)
