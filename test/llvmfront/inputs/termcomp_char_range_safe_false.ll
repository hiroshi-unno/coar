; ModuleID = 'p2_char_range_safe_true.c'
source_filename = "p2_char_range_safe_true.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !10 {
  %1 = alloca i32, align 4
  %2 = alloca i8, align 1
  %3 = alloca i16, align 2
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !15, !DIExpression(), !17)
  %4 = call signext i8 @__VERIFIER_nondet_char(), !dbg !18
  store i8 %4, ptr %2, align 1, !dbg !17
    #dbg_declare(ptr %3, !19, !DIExpression(), !21)
  %5 = call zeroext i16 @__VERIFIER_nondet_ushort(), !dbg !22
  store i16 %5, ptr %3, align 2, !dbg !21
  %6 = load i8, ptr %2, align 1, !dbg !23
  %7 = sext i8 %6 to i32, !dbg !23
  %8 = icmp sgt i32 %7, 127, !dbg !25
  br i1 %8, label %13, label %9, !dbg !26

9:                                                ; preds = %0
  %10 = load i16, ptr %3, align 2, !dbg !27
  %11 = zext i16 %10 to i32, !dbg !27
  %12 = icmp sgt i32 %11, 65535, !dbg !28
  br i1 %12, label %13, label %14, !dbg !29

13:                                               ; preds = %9, %0
  call void @reach_error(), !dbg !30
  br label %14, !dbg !30

14:                                               ; preds = %13, %9
  ret i32 0, !dbg !31
}

declare signext i8 @__VERIFIER_nondet_char() #1

declare zeroext i16 @__VERIFIER_nondet_ushort() #1

declare void @reach_error() #1

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.dbg.cu = !{!0}
!llvm.module.flags = !{!2, !3, !4, !5, !6, !7, !8}
!llvm.ident = !{!9}

!0 = distinct !DICompileUnit(language: DW_LANG_C11, file: !1, producer: "Ubuntu clang version 19.1.7 (++20250804090312+cd708029e0b2-1~exp1~20250804210325.79)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, splitDebugInlining: false, nameTableKind: None)
!1 = !DIFile(filename: "p2_char_range_safe_true.c", directory: "/w", checksumkind: CSK_MD5, checksum: "a43175c435ba0d3ee0607d44e32d413c")
!2 = !{i32 7, !"Dwarf Version", i32 5}
!3 = !{i32 2, !"Debug Info Version", i32 3}
!4 = !{i32 1, !"wchar_size", i32 4}
!5 = !{i32 8, !"PIC Level", i32 2}
!6 = !{i32 7, !"PIE Level", i32 2}
!7 = !{i32 7, !"uwtable", i32 2}
!8 = !{i32 7, !"frame-pointer", i32 2}
!9 = !{!"Ubuntu clang version 19.1.7 (++20250804090312+cd708029e0b2-1~exp1~20250804210325.79)"}
!10 = distinct !DISubprogram(name: "main", scope: !1, file: !1, line: 6, type: !11, scopeLine: 6, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !0, retainedNodes: !14)
!11 = !DISubroutineType(types: !12)
!12 = !{!13}
!13 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!14 = !{}
!15 = !DILocalVariable(name: "c", scope: !10, file: !1, line: 7, type: !16)
!16 = !DIBasicType(name: "char", size: 8, encoding: DW_ATE_signed_char)
!17 = !DILocation(line: 7, column: 8, scope: !10)
!18 = !DILocation(line: 7, column: 12, scope: !10)
!19 = !DILocalVariable(name: "s", scope: !10, file: !1, line: 8, type: !20)
!20 = !DIBasicType(name: "unsigned short", size: 16, encoding: DW_ATE_unsigned)
!21 = !DILocation(line: 8, column: 18, scope: !10)
!22 = !DILocation(line: 8, column: 22, scope: !10)
!23 = !DILocation(line: 9, column: 7, scope: !24)
!24 = distinct !DILexicalBlock(scope: !10, file: !1, line: 9, column: 7)
!25 = !DILocation(line: 9, column: 9, scope: !24)
!26 = !DILocation(line: 9, column: 15, scope: !24)
!27 = !DILocation(line: 9, column: 18, scope: !24)
!28 = !DILocation(line: 9, column: 20, scope: !24)
!29 = !DILocation(line: 9, column: 7, scope: !10)
!30 = !DILocation(line: 9, column: 29, scope: !24)
!31 = !DILocation(line: 10, column: 3, scope: !10)
