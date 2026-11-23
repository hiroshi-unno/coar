; ModuleID = 'extern_global_scalar_true.c'
source_filename = "extern_global_scalar_true.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

@outside = external global i32, align 4

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !10 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !15, !DIExpression(), !16)
  %4 = load i32, ptr @outside, align 4, !dbg !17
  store i32 %4, ptr %2, align 4, !dbg !16
    #dbg_declare(ptr %3, !18, !DIExpression(), !19)
  %5 = load i32, ptr @outside, align 4, !dbg !20
  store i32 %5, ptr %3, align 4, !dbg !19
  %6 = load i32, ptr %2, align 4, !dbg !21
  %7 = load i32, ptr %3, align 4, !dbg !23
  %8 = icmp ne i32 %6, %7, !dbg !24
  br i1 %8, label %9, label %10, !dbg !25

9:                                                ; preds = %0
  call void @reach_error(), !dbg !26
  br label %10, !dbg !26

10:                                               ; preds = %9, %0
  store i32 7, ptr @outside, align 4, !dbg !27
  %11 = load i32, ptr @outside, align 4, !dbg !28
  %12 = icmp ne i32 %11, 7, !dbg !30
  br i1 %12, label %13, label %14, !dbg !31

13:                                               ; preds = %10
  call void @reach_error(), !dbg !32
  br label %14, !dbg !32

14:                                               ; preds = %13, %10
  ret i32 0, !dbg !33
}

declare void @reach_error() #1

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.dbg.cu = !{!0}
!llvm.module.flags = !{!2, !3, !4, !5, !6, !7, !8}
!llvm.ident = !{!9}

!0 = distinct !DICompileUnit(language: DW_LANG_C11, file: !1, producer: "Ubuntu clang version 19.1.1 (1ubuntu1~24.04.2)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, splitDebugInlining: false, nameTableKind: None)
!1 = !DIFile(filename: "extern_global_scalar_true.c", directory: ".")
!2 = !{i32 7, !"Dwarf Version", i32 5}
!3 = !{i32 2, !"Debug Info Version", i32 3}
!4 = !{i32 1, !"wchar_size", i32 4}
!5 = !{i32 8, !"PIC Level", i32 2}
!6 = !{i32 7, !"PIE Level", i32 2}
!7 = !{i32 7, !"uwtable", i32 2}
!8 = !{i32 7, !"frame-pointer", i32 2}
!9 = !{!"Ubuntu clang version 19.1.1 (1ubuntu1~24.04.2)"}
!10 = distinct !DISubprogram(name: "main", scope: !1, file: !1, line: 3, type: !11, scopeLine: 3, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !0, retainedNodes: !14)
!11 = !DISubroutineType(types: !12)
!12 = !{!13}
!13 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!14 = !{}
!15 = !DILocalVariable(name: "a", scope: !10, file: !1, line: 4, type: !13)
!16 = !DILocation(line: 4, column: 7, scope: !10)
!17 = !DILocation(line: 4, column: 11, scope: !10)
!18 = !DILocalVariable(name: "b", scope: !10, file: !1, line: 5, type: !13)
!19 = !DILocation(line: 5, column: 7, scope: !10)
!20 = !DILocation(line: 5, column: 11, scope: !10)
!21 = !DILocation(line: 6, column: 7, scope: !22)
!22 = distinct !DILexicalBlock(scope: !10, file: !1, line: 6, column: 7)
!23 = !DILocation(line: 6, column: 12, scope: !22)
!24 = !DILocation(line: 6, column: 9, scope: !22)
!25 = !DILocation(line: 6, column: 7, scope: !10)
!26 = !DILocation(line: 6, column: 15, scope: !22)
!27 = !DILocation(line: 7, column: 11, scope: !10)
!28 = !DILocation(line: 8, column: 7, scope: !29)
!29 = distinct !DILexicalBlock(scope: !10, file: !1, line: 8, column: 7)
!30 = !DILocation(line: 8, column: 15, scope: !29)
!31 = !DILocation(line: 8, column: 7, scope: !10)
!32 = !DILocation(line: 8, column: 21, scope: !29)
!33 = !DILocation(line: 9, column: 3, scope: !10)
