; ModuleID = 'extern_global_struct_true.c'
source_filename = "extern_global_struct_true.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

%struct.pair = type { i32, i64 }

@outside = external global %struct.pair, align 8

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !10 {
  %1 = alloca i32, align 4
  %2 = alloca i64, align 8
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !15, !DIExpression(), !17)
  %3 = load i64, ptr getelementptr inbounds (%struct.pair, ptr @outside, i32 0, i32 1), align 8, !dbg !18
  store i64 %3, ptr %2, align 8, !dbg !17
  store i32 1, ptr @outside, align 8, !dbg !19
  %4 = load i64, ptr getelementptr inbounds (%struct.pair, ptr @outside, i32 0, i32 1), align 8, !dbg !20
  %5 = load i64, ptr %2, align 8, !dbg !22
  %6 = icmp ne i64 %4, %5, !dbg !23
  br i1 %6, label %7, label %8, !dbg !24

7:                                                ; preds = %0
  call void @reach_error(), !dbg !25
  br label %8, !dbg !25

8:                                                ; preds = %7, %0
  ret i32 0, !dbg !26
}

declare void @reach_error() #1

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.dbg.cu = !{!0}
!llvm.module.flags = !{!2, !3, !4, !5, !6, !7, !8}
!llvm.ident = !{!9}

!0 = distinct !DICompileUnit(language: DW_LANG_C11, file: !1, producer: "Ubuntu clang version 19.1.1 (1ubuntu1~24.04.2)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, splitDebugInlining: false, nameTableKind: None)
!1 = !DIFile(filename: "extern_global_struct_true.c", directory: ".")
!2 = !{i32 7, !"Dwarf Version", i32 5}
!3 = !{i32 2, !"Debug Info Version", i32 3}
!4 = !{i32 1, !"wchar_size", i32 4}
!5 = !{i32 8, !"PIC Level", i32 2}
!6 = !{i32 7, !"PIE Level", i32 2}
!7 = !{i32 7, !"uwtable", i32 2}
!8 = !{i32 7, !"frame-pointer", i32 2}
!9 = !{!"Ubuntu clang version 19.1.1 (1ubuntu1~24.04.2)"}
!10 = distinct !DISubprogram(name: "main", scope: !1, file: !1, line: 4, type: !11, scopeLine: 4, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !0, retainedNodes: !14)
!11 = !DISubroutineType(types: !12)
!12 = !{!13}
!13 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!14 = !{}
!15 = !DILocalVariable(name: "s", scope: !10, file: !1, line: 5, type: !16)
!16 = !DIBasicType(name: "long", size: 64, encoding: DW_ATE_signed)
!17 = !DILocation(line: 5, column: 8, scope: !10)
!18 = !DILocation(line: 5, column: 20, scope: !10)
!19 = !DILocation(line: 6, column: 17, scope: !10)
!20 = !DILocation(line: 7, column: 15, scope: !21)
!21 = distinct !DILexicalBlock(scope: !10, file: !1, line: 7, column: 7)
!22 = !DILocation(line: 7, column: 25, scope: !21)
!23 = !DILocation(line: 7, column: 22, scope: !21)
!24 = !DILocation(line: 7, column: 7, scope: !10)
!25 = !DILocation(line: 7, column: 28, scope: !21)
!26 = !DILocation(line: 8, column: 3, scope: !10)
