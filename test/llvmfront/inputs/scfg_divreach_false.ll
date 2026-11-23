; ModuleID = 'scfg/divreach_false.c'
source_filename = "scfg/divreach_false.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !10 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !15, !DIExpression(), !16)
  %3 = call i32 @__VERIFIER_nondet_int(), !dbg !17
  store i32 %3, ptr %2, align 4, !dbg !16
  %4 = load i32, ptr %2, align 4, !dbg !18
  %5 = sdiv i32 100, %4, !dbg !20
  %6 = icmp sgt i32 %5, 3, !dbg !21
  br i1 %6, label %7, label %8, !dbg !22

7:                                                ; preds = %0
  br label %9, !dbg !23

8:                                                ; preds = %0
  br label %9

9:                                                ; preds = %8, %7
  %10 = load i32, ptr %2, align 4, !dbg !25
  %11 = icmp eq i32 %10, 1, !dbg !27
  br i1 %11, label %12, label %13, !dbg !28

12:                                               ; preds = %9
  call void @reach_error(), !dbg !29
  br label %13, !dbg !29

13:                                               ; preds = %12, %9
  ret i32 0, !dbg !30
}

declare i32 @__VERIFIER_nondet_int() #1

declare void @reach_error() #1

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.dbg.cu = !{!0}
!llvm.module.flags = !{!2, !3, !4, !5, !6, !7, !8}
!llvm.ident = !{!9}

!0 = distinct !DICompileUnit(language: DW_LANG_C11, file: !1, producer: "Ubuntu clang version 19.1.7 (++20250804090312+cd708029e0b2-1~exp1~20250804210325.79)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, splitDebugInlining: false, nameTableKind: None)
!1 = !DIFile(filename: "scfg/divreach_false.c", directory: "/s", checksumkind: CSK_MD5, checksum: "d8c60c7701dff38daa9d2d1d5f0a94d6")
!2 = !{i32 7, !"Dwarf Version", i32 5}
!3 = !{i32 2, !"Debug Info Version", i32 3}
!4 = !{i32 1, !"wchar_size", i32 4}
!5 = !{i32 8, !"PIC Level", i32 2}
!6 = !{i32 7, !"PIE Level", i32 2}
!7 = !{i32 7, !"uwtable", i32 2}
!8 = !{i32 7, !"frame-pointer", i32 2}
!9 = !{!"Ubuntu clang version 19.1.7 (++20250804090312+cd708029e0b2-1~exp1~20250804210325.79)"}
!10 = distinct !DISubprogram(name: "main", scope: !1, file: !1, line: 3, type: !11, scopeLine: 3, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !0, retainedNodes: !14)
!11 = !DISubroutineType(types: !12)
!12 = !{!13}
!13 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!14 = !{}
!15 = !DILocalVariable(name: "d", scope: !10, file: !1, line: 3, type: !13)
!16 = !DILocation(line: 3, column: 22, scope: !10)
!17 = !DILocation(line: 3, column: 26, scope: !10)
!18 = !DILocation(line: 3, column: 61, scope: !19)
!19 = distinct !DILexicalBlock(scope: !10, file: !1, line: 3, column: 55)
!20 = !DILocation(line: 3, column: 59, scope: !19)
!21 = !DILocation(line: 3, column: 63, scope: !19)
!22 = !DILocation(line: 3, column: 55, scope: !10)
!23 = !DILocation(line: 3, column: 70, scope: !24)
!24 = distinct !DILexicalBlock(scope: !19, file: !1, line: 3, column: 68)
!25 = !DILocation(line: 3, column: 85, scope: !26)
!26 = distinct !DILexicalBlock(scope: !10, file: !1, line: 3, column: 85)
!27 = !DILocation(line: 3, column: 87, scope: !26)
!28 = !DILocation(line: 3, column: 85, scope: !10)
!29 = !DILocation(line: 3, column: 93, scope: !26)
!30 = !DILocation(line: 3, column: 108, scope: !10)
