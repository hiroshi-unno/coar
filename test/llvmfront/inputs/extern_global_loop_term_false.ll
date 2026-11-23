; ModuleID = 'extern_global_loop_term_false.c'
source_filename = "extern_global_loop_term_false.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

@outside = external global i32, align 4

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !10 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !15, !DIExpression(), !16)
  store i32 0, ptr %2, align 4, !dbg !16
  br label %3, !dbg !17

3:                                                ; preds = %6, %0
  %4 = load i32, ptr @outside, align 4, !dbg !18
  %5 = icmp sgt i32 %4, 0, !dbg !19
  br i1 %5, label %6, label %9, !dbg !17

6:                                                ; preds = %3
  %7 = load i32, ptr %2, align 4, !dbg !20
  %8 = sub nsw i32 1, %7, !dbg !21
  store i32 %8, ptr %2, align 4, !dbg !22
  br label %3, !dbg !17, !llvm.loop !23

9:                                                ; preds = %3
  %10 = load i32, ptr %2, align 4, !dbg !24
  ret i32 %10, !dbg !25
}

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.dbg.cu = !{!0}
!llvm.module.flags = !{!2, !3, !4, !5, !6, !7, !8}
!llvm.ident = !{!9}

!0 = distinct !DICompileUnit(language: DW_LANG_C99, file: !1, producer: "Ubuntu clang version 19.1.1 (1ubuntu1~24.04.2)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, splitDebugInlining: false, nameTableKind: None)
!1 = !DIFile(filename: "extern_global_loop_term_false.c", directory: ".")
!2 = !{i32 7, !"Dwarf Version", i32 5}
!3 = !{i32 2, !"Debug Info Version", i32 3}
!4 = !{i32 1, !"wchar_size", i32 4}
!5 = !{i32 8, !"PIC Level", i32 2}
!6 = !{i32 7, !"PIE Level", i32 2}
!7 = !{i32 7, !"uwtable", i32 2}
!8 = !{i32 7, !"frame-pointer", i32 2}
!9 = !{!"Ubuntu clang version 19.1.1 (1ubuntu1~24.04.2)"}
!10 = distinct !DISubprogram(name: "main", scope: !1, file: !1, line: 2, type: !11, scopeLine: 2, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !0, retainedNodes: !14)
!11 = !DISubroutineType(types: !12)
!12 = !{!13}
!13 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!14 = !{}
!15 = !DILocalVariable(name: "i", scope: !10, file: !1, line: 3, type: !13)
!16 = !DILocation(line: 3, column: 7, scope: !10)
!17 = !DILocation(line: 4, column: 3, scope: !10)
!18 = !DILocation(line: 4, column: 10, scope: !10)
!19 = !DILocation(line: 4, column: 18, scope: !10)
!20 = !DILocation(line: 4, column: 31, scope: !10)
!21 = !DILocation(line: 4, column: 29, scope: !10)
!22 = !DILocation(line: 4, column: 25, scope: !10)
!23 = distinct !{!23, !17, !20}
!24 = !DILocation(line: 5, column: 10, scope: !10)
!25 = !DILocation(line: 5, column: 3, scope: !10)
