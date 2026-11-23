; ModuleID = 'scope/float_havoc.c'
source_filename = "scope/float_havoc.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !13 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  %3 = alloca float, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !17, !DIExpression(), !18)
  %4 = call i32 @__VERIFIER_nondet_int(), !dbg !19
  store i32 %4, ptr %2, align 4, !dbg !18
    #dbg_declare(ptr %3, !20, !DIExpression(), !21)
  store float 0.000000e+00, ptr %3, align 4, !dbg !21
  br label %5, !dbg !22

5:                                                ; preds = %16, %0
  %6 = load i32, ptr %2, align 4, !dbg !23
  %7 = icmp sgt i32 %6, 0, !dbg !24
  br i1 %7, label %8, label %19, !dbg !22

8:                                                ; preds = %5
  %9 = load i32, ptr %2, align 4, !dbg !25
  %10 = sitofp i32 %9 to float, !dbg !28
  %11 = load float, ptr %3, align 4, !dbg !29
  %12 = fcmp ogt float %10, %11, !dbg !30
  br i1 %12, label %13, label %16, !dbg !31

13:                                               ; preds = %8
  %14 = load i32, ptr %2, align 4, !dbg !32
  %15 = sitofp i32 %14 to float, !dbg !32
  store float %15, ptr %3, align 4, !dbg !33
  br label %16, !dbg !34

16:                                               ; preds = %13, %8
  %17 = load i32, ptr %2, align 4, !dbg !35
  %18 = add nsw i32 %17, -1, !dbg !35
  store i32 %18, ptr %2, align 4, !dbg !35
  br label %5, !dbg !22, !llvm.loop !36

19:                                               ; preds = %5
  %20 = load float, ptr %3, align 4, !dbg !38
  %21 = fptosi float %20 to i32, !dbg !39
  ret i32 %21, !dbg !40
}

declare i32 @__VERIFIER_nondet_int() #1

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.dbg.cu = !{!0}
!llvm.module.flags = !{!5, !6, !7, !8, !9, !10, !11}
!llvm.ident = !{!12}

!0 = distinct !DICompileUnit(language: DW_LANG_C11, file: !1, producer: "Ubuntu clang version 19.1.1 (1ubuntu1~24.04.2)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, retainedTypes: !2, splitDebugInlining: false, nameTableKind: None)
!1 = !DIFile(filename: "scope/float_havoc.c", directory: ".", checksumkind: CSK_MD5, checksum: "7c336430772844d223cce4837b03c1c3")
!2 = !{!3, !4}
!3 = !DIBasicType(name: "float", size: 32, encoding: DW_ATE_float)
!4 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!5 = !{i32 7, !"Dwarf Version", i32 5}
!6 = !{i32 2, !"Debug Info Version", i32 3}
!7 = !{i32 1, !"wchar_size", i32 4}
!8 = !{i32 8, !"PIC Level", i32 2}
!9 = !{i32 7, !"PIE Level", i32 2}
!10 = !{i32 7, !"uwtable", i32 2}
!11 = !{i32 7, !"frame-pointer", i32 2}
!12 = !{!"Ubuntu clang version 19.1.1 (1ubuntu1~24.04.2)"}
!13 = distinct !DISubprogram(name: "main", scope: !1, file: !1, line: 2, type: !14, scopeLine: 2, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !0, retainedNodes: !16)
!14 = !DISubroutineType(types: !15)
!15 = !{!4}
!16 = !{}
!17 = !DILocalVariable(name: "n", scope: !13, file: !1, line: 3, type: !4)
!18 = !DILocation(line: 3, column: 7, scope: !13)
!19 = !DILocation(line: 3, column: 11, scope: !13)
!20 = !DILocalVariable(name: "h", scope: !13, file: !1, line: 4, type: !3)
!21 = !DILocation(line: 4, column: 9, scope: !13)
!22 = !DILocation(line: 5, column: 3, scope: !13)
!23 = !DILocation(line: 5, column: 10, scope: !13)
!24 = !DILocation(line: 5, column: 12, scope: !13)
!25 = !DILocation(line: 6, column: 16, scope: !26)
!26 = distinct !DILexicalBlock(scope: !27, file: !1, line: 6, column: 9)
!27 = distinct !DILexicalBlock(scope: !13, file: !1, line: 5, column: 17)
!28 = !DILocation(line: 6, column: 9, scope: !26)
!29 = !DILocation(line: 6, column: 20, scope: !26)
!30 = !DILocation(line: 6, column: 18, scope: !26)
!31 = !DILocation(line: 6, column: 9, scope: !27)
!32 = !DILocation(line: 6, column: 27, scope: !26)
!33 = !DILocation(line: 6, column: 25, scope: !26)
!34 = !DILocation(line: 6, column: 23, scope: !26)
!35 = !DILocation(line: 7, column: 6, scope: !27)
!36 = distinct !{!36, !22, !37}
!37 = !DILocation(line: 8, column: 3, scope: !13)
!38 = !DILocation(line: 9, column: 15, scope: !13)
!39 = !DILocation(line: 9, column: 10, scope: !13)
!40 = !DILocation(line: 9, column: 3, scope: !13)
