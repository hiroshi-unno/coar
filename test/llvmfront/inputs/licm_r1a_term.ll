; ModuleID = 'adv/r1a_term.c'
source_filename = "adv/r1a_term.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !10 {
  %1 = alloca i32, align 4
  %2 = alloca [4 x i32], align 16
  %3 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !15, !DIExpression(), !19)
    #dbg_declare(ptr %3, !20, !DIExpression(), !21)
  %4 = call i32 @__VERIFIER_nondet_int(), !dbg !22
  store i32 %4, ptr %3, align 4, !dbg !21
  %5 = load i32, ptr %3, align 4, !dbg !23
  %6 = icmp sge i32 %5, 0, !dbg !25
  br i1 %6, label %7, label %11, !dbg !26

7:                                                ; preds = %0
  %8 = load i32, ptr %3, align 4, !dbg !27
  %9 = icmp slt i32 %8, 4, !dbg !28
  br i1 %9, label %10, label %11, !dbg !29

10:                                               ; preds = %7
  ret i32 0, !dbg !30

11:                                               ; preds = %7, %0
  br label %12, !dbg !31

12:                                               ; preds = %11, %12
  %13 = load i32, ptr %3, align 4, !dbg !32
  %14 = sext i32 %13 to i64, !dbg !33
  %15 = getelementptr inbounds [4 x i32], ptr %2, i64 0, i64 %14, !dbg !33
  store i32 1, ptr %15, align 4, !dbg !34
  br label %12, !dbg !31, !llvm.loop !35
}

declare i32 @__VERIFIER_nondet_int() #1

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.dbg.cu = !{!0}
!llvm.module.flags = !{!2, !3, !4, !5, !6, !7, !8}
!llvm.ident = !{!9}

!0 = distinct !DICompileUnit(language: DW_LANG_C11, file: !1, producer: "Ubuntu clang version 19.1.7 (++20250804090312+cd708029e0b2-1~exp1~20250804210325.79)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, splitDebugInlining: false, nameTableKind: None)
!1 = !DIFile(filename: "adv/r1a_term.c", directory: "/s", checksumkind: CSK_MD5, checksum: "870a17af8ecc4275b1e6f32064005ad0")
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
!15 = !DILocalVariable(name: "a", scope: !10, file: !1, line: 3, type: !16)
!16 = !DICompositeType(tag: DW_TAG_array_type, baseType: !13, size: 128, elements: !17)
!17 = !{!18}
!18 = !DISubrange(count: 4)
!19 = !DILocation(line: 3, column: 22, scope: !10)
!20 = !DILocalVariable(name: "k", scope: !10, file: !1, line: 3, type: !13)
!21 = !DILocation(line: 3, column: 32, scope: !10)
!22 = !DILocation(line: 3, column: 36, scope: !10)
!23 = !DILocation(line: 3, column: 65, scope: !24)
!24 = distinct !DILexicalBlock(scope: !10, file: !1, line: 3, column: 65)
!25 = !DILocation(line: 3, column: 67, scope: !24)
!26 = !DILocation(line: 3, column: 72, scope: !24)
!27 = !DILocation(line: 3, column: 75, scope: !24)
!28 = !DILocation(line: 3, column: 77, scope: !24)
!29 = !DILocation(line: 3, column: 65, scope: !10)
!30 = !DILocation(line: 3, column: 82, scope: !24)
!31 = !DILocation(line: 3, column: 92, scope: !10)
!32 = !DILocation(line: 3, column: 104, scope: !10)
!33 = !DILocation(line: 3, column: 102, scope: !10)
!34 = !DILocation(line: 3, column: 107, scope: !10)
!35 = distinct !{!35, !31, !36}
!36 = !DILocation(line: 3, column: 109, scope: !10)
