; ModuleID = 'p2_uint_max_safe_true.c'
source_filename = "p2_uint_max_safe_true.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !10 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !15, !DIExpression(), !17)
  store i32 -1, ptr %2, align 4, !dbg !17
  %4 = load i32, ptr %2, align 4, !dbg !18
  %5 = icmp ne i32 %4, -1, !dbg !20
  br i1 %5, label %6, label %7, !dbg !21

6:                                                ; preds = %0
  call void @reach_error(), !dbg !22
  br label %7, !dbg !22

7:                                                ; preds = %6, %0
    #dbg_declare(ptr %3, !23, !DIExpression(), !24)
  %8 = call i32 @__VERIFIER_nondet_uint(), !dbg !25
  store i32 %8, ptr %3, align 4, !dbg !24
  %9 = load i32, ptr %3, align 4, !dbg !26
  %10 = icmp eq i32 %9, -1, !dbg !28
  br i1 %10, label %11, label %15, !dbg !29

11:                                               ; preds = %7
  %12 = load i32, ptr %3, align 4, !dbg !30
  %13 = icmp ult i32 %12, 10, !dbg !31
  br i1 %13, label %14, label %15, !dbg !32

14:                                               ; preds = %11
  call void @reach_error(), !dbg !33
  br label %15, !dbg !33

15:                                               ; preds = %14, %11, %7
  ret i32 0, !dbg !34
}

declare void @reach_error() #1

declare i32 @__VERIFIER_nondet_uint() #1

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.dbg.cu = !{!0}
!llvm.module.flags = !{!2, !3, !4, !5, !6, !7, !8}
!llvm.ident = !{!9}

!0 = distinct !DICompileUnit(language: DW_LANG_C11, file: !1, producer: "Ubuntu clang version 19.1.7 (++20250804090312+cd708029e0b2-1~exp1~20250804210325.79)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, splitDebugInlining: false, nameTableKind: None)
!1 = !DIFile(filename: "p2_uint_max_safe_true.c", directory: "/w", checksumkind: CSK_MD5, checksum: "bcd44fcf38b8087ccf0d4742742eb70a")
!2 = !{i32 7, !"Dwarf Version", i32 5}
!3 = !{i32 2, !"Debug Info Version", i32 3}
!4 = !{i32 1, !"wchar_size", i32 4}
!5 = !{i32 8, !"PIC Level", i32 2}
!6 = !{i32 7, !"PIE Level", i32 2}
!7 = !{i32 7, !"uwtable", i32 2}
!8 = !{i32 7, !"frame-pointer", i32 2}
!9 = !{!"Ubuntu clang version 19.1.7 (++20250804090312+cd708029e0b2-1~exp1~20250804210325.79)"}
!10 = distinct !DISubprogram(name: "main", scope: !1, file: !1, line: 5, type: !11, scopeLine: 5, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !0, retainedNodes: !14)
!11 = !DISubroutineType(types: !12)
!12 = !{!13}
!13 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!14 = !{}
!15 = !DILocalVariable(name: "u", scope: !10, file: !1, line: 6, type: !16)
!16 = !DIBasicType(name: "unsigned int", size: 32, encoding: DW_ATE_unsigned)
!17 = !DILocation(line: 6, column: 12, scope: !10)
!18 = !DILocation(line: 7, column: 7, scope: !19)
!19 = distinct !DILexicalBlock(scope: !10, file: !1, line: 7, column: 7)
!20 = !DILocation(line: 7, column: 9, scope: !19)
!21 = !DILocation(line: 7, column: 7, scope: !10)
!22 = !DILocation(line: 7, column: 25, scope: !19)
!23 = !DILocalVariable(name: "v", scope: !10, file: !1, line: 8, type: !16)
!24 = !DILocation(line: 8, column: 12, scope: !10)
!25 = !DILocation(line: 8, column: 16, scope: !10)
!26 = !DILocation(line: 9, column: 7, scope: !27)
!27 = distinct !DILexicalBlock(scope: !10, file: !1, line: 9, column: 7)
!28 = !DILocation(line: 9, column: 9, scope: !27)
!29 = !DILocation(line: 9, column: 24, scope: !27)
!30 = !DILocation(line: 9, column: 27, scope: !27)
!31 = !DILocation(line: 9, column: 29, scope: !27)
!32 = !DILocation(line: 9, column: 7, scope: !10)
!33 = !DILocation(line: 9, column: 35, scope: !27)
!34 = !DILocation(line: 10, column: 3, scope: !10)
