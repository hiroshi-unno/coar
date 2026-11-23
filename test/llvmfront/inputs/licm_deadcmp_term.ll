; ModuleID = 'licm/deadcmp_term.c'
source_filename = "licm/deadcmp_term.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !10 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  %4 = alloca i32, align 4
  %5 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !15, !DIExpression(), !16)
  %6 = call i32 @__VERIFIER_nondet_int(), !dbg !17
  store i32 %6, ptr %2, align 4, !dbg !16
    #dbg_declare(ptr %3, !18, !DIExpression(), !19)
  %7 = call i32 @__VERIFIER_nondet_int(), !dbg !20
  store i32 %7, ptr %3, align 4, !dbg !19
    #dbg_declare(ptr %4, !21, !DIExpression(), !23)
  store i32 0, ptr %4, align 4, !dbg !23
  br label %8, !dbg !24

8:                                                ; preds = %17, %0
  %9 = load i32, ptr %4, align 4, !dbg !25
  %10 = load i32, ptr %3, align 4, !dbg !27
  %11 = icmp slt i32 %9, %10, !dbg !28
  br i1 %11, label %12, label %20, !dbg !29

12:                                               ; preds = %8
    #dbg_declare(ptr %5, !30, !DIExpression(), !32)
  %13 = load i32, ptr %2, align 4, !dbg !33
  %14 = load i32, ptr %4, align 4, !dbg !34
  %15 = icmp sgt i32 %13, %14, !dbg !35
  %16 = zext i1 %15 to i32, !dbg !35
  store i32 %16, ptr %5, align 4, !dbg !32
  br label %17, !dbg !36

17:                                               ; preds = %12
  %18 = load i32, ptr %4, align 4, !dbg !37
  %19 = add nsw i32 %18, 1, !dbg !37
  store i32 %19, ptr %4, align 4, !dbg !37
  br label %8, !dbg !38, !llvm.loop !39

20:                                               ; preds = %8
  ret i32 0, !dbg !41
}

declare i32 @__VERIFIER_nondet_int() #1

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.dbg.cu = !{!0}
!llvm.module.flags = !{!2, !3, !4, !5, !6, !7, !8}
!llvm.ident = !{!9}

!0 = distinct !DICompileUnit(language: DW_LANG_C11, file: !1, producer: "Ubuntu clang version 19.1.7 (++20250804090312+cd708029e0b2-1~exp1~20250804210325.79)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, splitDebugInlining: false, nameTableKind: None)
!1 = !DIFile(filename: "licm/deadcmp_term.c", directory: "/s", checksumkind: CSK_MD5, checksum: "c8d73b7333fd86c6b804ba037fad5776")
!2 = !{i32 7, !"Dwarf Version", i32 5}
!3 = !{i32 2, !"Debug Info Version", i32 3}
!4 = !{i32 1, !"wchar_size", i32 4}
!5 = !{i32 8, !"PIC Level", i32 2}
!6 = !{i32 7, !"PIE Level", i32 2}
!7 = !{i32 7, !"uwtable", i32 2}
!8 = !{i32 7, !"frame-pointer", i32 2}
!9 = !{!"Ubuntu clang version 19.1.7 (++20250804090312+cd708029e0b2-1~exp1~20250804210325.79)"}
!10 = distinct !DISubprogram(name: "main", scope: !1, file: !1, line: 2, type: !11, scopeLine: 2, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !0, retainedNodes: !14)
!11 = !DISubroutineType(types: !12)
!12 = !{!13}
!13 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!14 = !{}
!15 = !DILocalVariable(name: "d", scope: !10, file: !1, line: 2, type: !13)
!16 = !DILocation(line: 2, column: 22, scope: !10)
!17 = !DILocation(line: 2, column: 26, scope: !10)
!18 = !DILocalVariable(name: "n", scope: !10, file: !1, line: 2, type: !13)
!19 = !DILocation(line: 2, column: 51, scope: !10)
!20 = !DILocation(line: 2, column: 55, scope: !10)
!21 = !DILocalVariable(name: "i", scope: !22, file: !1, line: 2, type: !13)
!22 = distinct !DILexicalBlock(scope: !10, file: !1, line: 2, column: 80)
!23 = !DILocation(line: 2, column: 89, scope: !22)
!24 = !DILocation(line: 2, column: 85, scope: !22)
!25 = !DILocation(line: 2, column: 96, scope: !26)
!26 = distinct !DILexicalBlock(scope: !22, file: !1, line: 2, column: 80)
!27 = !DILocation(line: 2, column: 100, scope: !26)
!28 = !DILocation(line: 2, column: 98, scope: !26)
!29 = !DILocation(line: 2, column: 80, scope: !22)
!30 = !DILocalVariable(name: "u", scope: !31, file: !1, line: 2, type: !13)
!31 = distinct !DILexicalBlock(scope: !26, file: !1, line: 2, column: 108)
!32 = !DILocation(line: 2, column: 114, scope: !31)
!33 = !DILocation(line: 2, column: 118, scope: !31)
!34 = !DILocation(line: 2, column: 122, scope: !31)
!35 = !DILocation(line: 2, column: 120, scope: !31)
!36 = !DILocation(line: 2, column: 125, scope: !31)
!37 = !DILocation(line: 2, column: 104, scope: !26)
!38 = !DILocation(line: 2, column: 80, scope: !26)
!39 = distinct !{!39, !29, !40}
!40 = !DILocation(line: 2, column: 125, scope: !22)
!41 = !DILocation(line: 2, column: 127, scope: !10)
