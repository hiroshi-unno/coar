; ModuleID = 'p2_negmin_term_true.c'
source_filename = "p2_negmin_term_true.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @f(i32 noundef %0) #0 !dbg !10 {
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 %0, ptr %3, align 4
    #dbg_declare(ptr %3, !15, !DIExpression(), !16)
  %4 = load i32, ptr %3, align 4, !dbg !17
  %5 = icmp slt i32 %4, 0, !dbg !19
  br i1 %5, label %6, label %10, !dbg !20

6:                                                ; preds = %1
  %7 = load i32, ptr %3, align 4, !dbg !21
  %8 = sub nsw i32 0, %7, !dbg !22
  %9 = call i32 @f(i32 noundef %8), !dbg !23
  store i32 %9, ptr %2, align 4, !dbg !24
  br label %18, !dbg !24

10:                                               ; preds = %1
  %11 = load i32, ptr %3, align 4, !dbg !25
  %12 = icmp eq i32 %11, 0, !dbg !27
  br i1 %12, label %13, label %14, !dbg !28

13:                                               ; preds = %10
  store i32 0, ptr %2, align 4, !dbg !29
  br label %18, !dbg !29

14:                                               ; preds = %10
  %15 = load i32, ptr %3, align 4, !dbg !30
  %16 = sub nsw i32 %15, 1, !dbg !31
  %17 = call i32 @f(i32 noundef %16), !dbg !32
  store i32 %17, ptr %2, align 4, !dbg !33
  br label %18, !dbg !33

18:                                               ; preds = %14, %13, %6
  %19 = load i32, ptr %2, align 4, !dbg !34
  ret i32 %19, !dbg !34
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !35 {
  %1 = alloca i32, align 4
  store i32 0, ptr %1, align 4
  %2 = call i32 @__VERIFIER_nondet_int(), !dbg !38
  %3 = call i32 @f(i32 noundef %2), !dbg !39
  ret i32 %3, !dbg !40
}

declare i32 @__VERIFIER_nondet_int() #1

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.dbg.cu = !{!0}
!llvm.module.flags = !{!2, !3, !4, !5, !6, !7, !8}
!llvm.ident = !{!9}

!0 = distinct !DICompileUnit(language: DW_LANG_C11, file: !1, producer: "Ubuntu clang version 19.1.7 (++20250804090312+cd708029e0b2-1~exp1~20250804210325.79)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, splitDebugInlining: false, nameTableKind: None)
!1 = !DIFile(filename: "p2_negmin_term_true.c", directory: "/w", checksumkind: CSK_MD5, checksum: "f532c8bf9c90a50d448644d97561c0c2")
!2 = !{i32 7, !"Dwarf Version", i32 5}
!3 = !{i32 2, !"Debug Info Version", i32 3}
!4 = !{i32 1, !"wchar_size", i32 4}
!5 = !{i32 8, !"PIC Level", i32 2}
!6 = !{i32 7, !"PIE Level", i32 2}
!7 = !{i32 7, !"uwtable", i32 2}
!8 = !{i32 7, !"frame-pointer", i32 2}
!9 = !{!"Ubuntu clang version 19.1.7 (++20250804090312+cd708029e0b2-1~exp1~20250804210325.79)"}
!10 = distinct !DISubprogram(name: "f", scope: !1, file: !1, line: 5, type: !11, scopeLine: 5, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !0, retainedNodes: !14)
!11 = !DISubroutineType(types: !12)
!12 = !{!13, !13}
!13 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!14 = !{}
!15 = !DILocalVariable(name: "m", arg: 1, scope: !10, file: !1, line: 5, type: !13)
!16 = !DILocation(line: 5, column: 11, scope: !10)
!17 = !DILocation(line: 6, column: 7, scope: !18)
!18 = distinct !DILexicalBlock(scope: !10, file: !1, line: 6, column: 7)
!19 = !DILocation(line: 6, column: 9, scope: !18)
!20 = !DILocation(line: 6, column: 7, scope: !10)
!21 = !DILocation(line: 6, column: 24, scope: !18)
!22 = !DILocation(line: 6, column: 23, scope: !18)
!23 = !DILocation(line: 6, column: 21, scope: !18)
!24 = !DILocation(line: 6, column: 14, scope: !18)
!25 = !DILocation(line: 7, column: 7, scope: !26)
!26 = distinct !DILexicalBlock(scope: !10, file: !1, line: 7, column: 7)
!27 = !DILocation(line: 7, column: 9, scope: !26)
!28 = !DILocation(line: 7, column: 7, scope: !10)
!29 = !DILocation(line: 7, column: 15, scope: !26)
!30 = !DILocation(line: 8, column: 12, scope: !10)
!31 = !DILocation(line: 8, column: 14, scope: !10)
!32 = !DILocation(line: 8, column: 10, scope: !10)
!33 = !DILocation(line: 8, column: 3, scope: !10)
!34 = !DILocation(line: 9, column: 1, scope: !10)
!35 = distinct !DISubprogram(name: "main", scope: !1, file: !1, line: 10, type: !36, scopeLine: 10, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !0)
!36 = !DISubroutineType(types: !37)
!37 = !{!13}
!38 = !DILocation(line: 10, column: 27, scope: !35)
!39 = !DILocation(line: 10, column: 25, scope: !35)
!40 = !DILocation(line: 10, column: 18, scope: !35)
