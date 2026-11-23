; ModuleID = 'passes/constret_differ.c'
source_filename = "passes/constret_differ.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @A(i32 noundef %0) #0 !dbg !10 {
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 %0, ptr %3, align 4
    #dbg_declare(ptr %3, !15, !DIExpression(), !16)
  %4 = load i32, ptr %3, align 4, !dbg !17
  %5 = icmp sgt i32 %4, 0, !dbg !19
  br i1 %5, label %6, label %10, !dbg !20

6:                                                ; preds = %1
  %7 = load i32, ptr %3, align 4, !dbg !21
  %8 = sub nsw i32 %7, 1, !dbg !23
  %9 = call i32 @A(i32 noundef %8), !dbg !24
  store i32 0, ptr %2, align 4, !dbg !25
  br label %11, !dbg !25

10:                                               ; preds = %1
  store i32 1, ptr %2, align 4, !dbg !26
  br label %11, !dbg !26

11:                                               ; preds = %10, %6
  %12 = load i32, ptr %2, align 4, !dbg !27
  ret i32 %12, !dbg !27
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !28 {
  %1 = alloca i32, align 4
  store i32 0, ptr %1, align 4
  %2 = call i32 @__VERIFIER_nondet_int(), !dbg !31
  %3 = call i32 @A(i32 noundef %2), !dbg !32
  ret i32 %3, !dbg !33
}

declare i32 @__VERIFIER_nondet_int() #1

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.dbg.cu = !{!0}
!llvm.module.flags = !{!2, !3, !4, !5, !6, !7, !8}
!llvm.ident = !{!9}

!0 = distinct !DICompileUnit(language: DW_LANG_C11, file: !1, producer: "Ubuntu clang version 19.1.1 (1ubuntu1~24.04.2)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, splitDebugInlining: false, nameTableKind: None)
!1 = !DIFile(filename: "passes/constret_differ.c", directory: ".", checksumkind: CSK_MD5, checksum: "2e227353b76f5199d1feab5ee0ed5224")
!2 = !{i32 7, !"Dwarf Version", i32 5}
!3 = !{i32 2, !"Debug Info Version", i32 3}
!4 = !{i32 1, !"wchar_size", i32 4}
!5 = !{i32 8, !"PIC Level", i32 2}
!6 = !{i32 7, !"PIE Level", i32 2}
!7 = !{i32 7, !"uwtable", i32 2}
!8 = !{i32 7, !"frame-pointer", i32 2}
!9 = !{!"Ubuntu clang version 19.1.1 (1ubuntu1~24.04.2)"}
!10 = distinct !DISubprogram(name: "A", scope: !1, file: !1, line: 2, type: !11, scopeLine: 2, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !0, retainedNodes: !14)
!11 = !DISubroutineType(types: !12)
!12 = !{!13, !13}
!13 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!14 = !{}
!15 = !DILocalVariable(name: "a", arg: 1, scope: !10, file: !1, line: 2, type: !13)
!16 = !DILocation(line: 2, column: 11, scope: !10)
!17 = !DILocation(line: 3, column: 7, scope: !18)
!18 = distinct !DILexicalBlock(scope: !10, file: !1, line: 3, column: 7)
!19 = !DILocation(line: 3, column: 9, scope: !18)
!20 = !DILocation(line: 3, column: 7, scope: !10)
!21 = !DILocation(line: 3, column: 18, scope: !22)
!22 = distinct !DILexicalBlock(scope: !18, file: !1, line: 3, column: 14)
!23 = !DILocation(line: 3, column: 20, scope: !22)
!24 = !DILocation(line: 3, column: 16, scope: !22)
!25 = !DILocation(line: 3, column: 26, scope: !22)
!26 = !DILocation(line: 4, column: 3, scope: !10)
!27 = !DILocation(line: 5, column: 1, scope: !10)
!28 = distinct !DISubprogram(name: "main", scope: !1, file: !1, line: 6, type: !29, scopeLine: 6, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !0)
!29 = !DISubroutineType(types: !30)
!30 = !{!13}
!31 = !DILocation(line: 6, column: 27, scope: !28)
!32 = !DILocation(line: 6, column: 25, scope: !28)
!33 = !DILocation(line: 6, column: 18, scope: !28)
