; ModuleID = 'adv/r19_term.c'
source_filename = "adv/r19_term.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !10 {
  %1 = alloca i32, align 4
  %2 = alloca [4 x i32], align 16
  %3 = alloca i32, align 4
  %4 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !15, !DIExpression(), !19)
    #dbg_declare(ptr %3, !20, !DIExpression(), !21)
  %5 = call i32 @__VERIFIER_nondet_int(), !dbg !22
  store i32 %5, ptr %3, align 4, !dbg !21
    #dbg_declare(ptr %4, !23, !DIExpression(), !24)
  store i32 0, ptr %4, align 4, !dbg !24
  %6 = load i32, ptr %3, align 4, !dbg !25
  %7 = icmp sge i32 %6, 0, !dbg !27
  br i1 %7, label %8, label %12, !dbg !28

8:                                                ; preds = %0
  %9 = load i32, ptr %3, align 4, !dbg !29
  %10 = icmp slt i32 %9, 4, !dbg !30
  br i1 %10, label %11, label %12, !dbg !31

11:                                               ; preds = %8
  ret i32 0, !dbg !32

12:                                               ; preds = %8, %0
  br label %13, !dbg !33

13:                                               ; preds = %12, %13
  %14 = load i32, ptr %4, align 4, !dbg !34
  %15 = load i32, ptr %3, align 4, !dbg !36
  %16 = sext i32 %15 to i64, !dbg !37
  %17 = getelementptr inbounds [4 x i32], ptr %2, i64 0, i64 %16, !dbg !37
  store i32 %14, ptr %17, align 4, !dbg !38
  %18 = load i32, ptr %4, align 4, !dbg !39
  %19 = icmp ne i32 %18, 0, !dbg !40
  %20 = xor i1 %19, true, !dbg !40
  %21 = zext i1 %20 to i32, !dbg !40
  store i32 %21, ptr %4, align 4, !dbg !41
  br label %13, !dbg !33, !llvm.loop !42
}

declare i32 @__VERIFIER_nondet_int() #1

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.dbg.cu = !{!0}
!llvm.module.flags = !{!2, !3, !4, !5, !6, !7, !8}
!llvm.ident = !{!9}

!0 = distinct !DICompileUnit(language: DW_LANG_C11, file: !1, producer: "Ubuntu clang version 19.1.7 (++20250804090312+cd708029e0b2-1~exp1~20250804210325.79)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, splitDebugInlining: false, nameTableKind: None)
!1 = !DIFile(filename: "adv/r19_term.c", directory: "/s", checksumkind: CSK_MD5, checksum: "ae6df6740ded2637c7bb7d4ef43df63f")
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
!23 = !DILocalVariable(name: "v", scope: !10, file: !1, line: 3, type: !13)
!24 = !DILocation(line: 3, column: 65, scope: !10)
!25 = !DILocation(line: 3, column: 76, scope: !26)
!26 = distinct !DILexicalBlock(scope: !10, file: !1, line: 3, column: 76)
!27 = !DILocation(line: 3, column: 78, scope: !26)
!28 = !DILocation(line: 3, column: 83, scope: !26)
!29 = !DILocation(line: 3, column: 86, scope: !26)
!30 = !DILocation(line: 3, column: 88, scope: !26)
!31 = !DILocation(line: 3, column: 76, scope: !10)
!32 = !DILocation(line: 3, column: 93, scope: !26)
!33 = !DILocation(line: 3, column: 103, scope: !10)
!34 = !DILocation(line: 3, column: 122, scope: !35)
!35 = distinct !DILexicalBlock(scope: !10, file: !1, line: 3, column: 113)
!36 = !DILocation(line: 3, column: 117, scope: !35)
!37 = !DILocation(line: 3, column: 115, scope: !35)
!38 = !DILocation(line: 3, column: 120, scope: !35)
!39 = !DILocation(line: 3, column: 130, scope: !35)
!40 = !DILocation(line: 3, column: 129, scope: !35)
!41 = !DILocation(line: 3, column: 127, scope: !35)
!42 = distinct !{!42, !33, !43}
!43 = !DILocation(line: 3, column: 133, scope: !10)
