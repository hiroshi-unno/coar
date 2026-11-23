; ModuleID = 'p1_defined_assume_term_false.c'
source_filename = "p1_defined_assume_term_false.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

; Function Attrs: noinline nounwind uwtable
define dso_local void @__VERIFIER_assume(i32 noundef %0) #0 !dbg !10 {
  %2 = alloca i32, align 4
  store i32 %0, ptr %2, align 4
    #dbg_declare(ptr %2, !15, !DIExpression(), !16)
  %3 = load i32, ptr %2, align 4, !dbg !17
  %4 = icmp ne i32 %3, 0, !dbg !17
  br i1 %4, label %6, label %5, !dbg !19

5:                                                ; preds = %1
  call void @exit(i32 noundef 0) #3, !dbg !20
  unreachable, !dbg !20

6:                                                ; preds = %1
  ret void, !dbg !21
}

; Function Attrs: noreturn nounwind
declare void @exit(i32 noundef) #1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !22 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !25, !DIExpression(), !26)
  %4 = call i32 @__VERIFIER_nondet_int(), !dbg !27
  store i32 %4, ptr %2, align 4, !dbg !26
    #dbg_declare(ptr %3, !28, !DIExpression(), !29)
  %5 = call i32 @__VERIFIER_nondet_int(), !dbg !30
  store i32 %5, ptr %3, align 4, !dbg !29
  %6 = load i32, ptr %3, align 4, !dbg !31
  %7 = icmp sge i32 %6, 0, !dbg !32
  %8 = zext i1 %7 to i32, !dbg !32
  call void @__VERIFIER_assume(i32 noundef %8), !dbg !33
  br label %9, !dbg !34

9:                                                ; preds = %12, %0
  %10 = load i32, ptr %2, align 4, !dbg !35
  %11 = icmp sgt i32 %10, 0, !dbg !36
  br i1 %11, label %12, label %16, !dbg !34

12:                                               ; preds = %9
  %13 = load i32, ptr %3, align 4, !dbg !37
  %14 = load i32, ptr %2, align 4, !dbg !38
  %15 = sub nsw i32 %14, %13, !dbg !38
  store i32 %15, ptr %2, align 4, !dbg !38
  br label %9, !dbg !34, !llvm.loop !39

16:                                               ; preds = %9
  ret i32 0, !dbg !40
}

declare i32 @__VERIFIER_nondet_int() #2

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { noreturn nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { noreturn nounwind }

!llvm.dbg.cu = !{!0}
!llvm.module.flags = !{!2, !3, !4, !5, !6, !7, !8}
!llvm.ident = !{!9}

!0 = distinct !DICompileUnit(language: DW_LANG_C11, file: !1, producer: "Ubuntu clang version 19.1.7 (++20250804090312+cd708029e0b2-1~exp1~20250804210325.79)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, splitDebugInlining: false, nameTableKind: None)
!1 = !DIFile(filename: "p1_defined_assume_term_false.c", directory: "/w", checksumkind: CSK_MD5, checksum: "746c17e6f2a4c42275197a07eec588e3")
!2 = !{i32 7, !"Dwarf Version", i32 5}
!3 = !{i32 2, !"Debug Info Version", i32 3}
!4 = !{i32 1, !"wchar_size", i32 4}
!5 = !{i32 8, !"PIC Level", i32 2}
!6 = !{i32 7, !"PIE Level", i32 2}
!7 = !{i32 7, !"uwtable", i32 2}
!8 = !{i32 7, !"frame-pointer", i32 2}
!9 = !{!"Ubuntu clang version 19.1.7 (++20250804090312+cd708029e0b2-1~exp1~20250804210325.79)"}
!10 = distinct !DISubprogram(name: "__VERIFIER_assume", scope: !1, file: !1, line: 5, type: !11, scopeLine: 5, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !0, retainedNodes: !14)
!11 = !DISubroutineType(types: !12)
!12 = !{null, !13}
!13 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!14 = !{}
!15 = !DILocalVariable(name: "cond", arg: 1, scope: !10, file: !1, line: 5, type: !13)
!16 = !DILocation(line: 5, column: 28, scope: !10)
!17 = !DILocation(line: 5, column: 41, scope: !18)
!18 = distinct !DILexicalBlock(scope: !10, file: !1, line: 5, column: 40)
!19 = !DILocation(line: 5, column: 40, scope: !10)
!20 = !DILocation(line: 5, column: 47, scope: !18)
!21 = !DILocation(line: 5, column: 56, scope: !10)
!22 = distinct !DISubprogram(name: "main", scope: !1, file: !1, line: 6, type: !23, scopeLine: 6, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !0, retainedNodes: !14)
!23 = !DISubroutineType(types: !24)
!24 = !{!13}
!25 = !DILocalVariable(name: "x", scope: !22, file: !1, line: 7, type: !13)
!26 = !DILocation(line: 7, column: 7, scope: !22)
!27 = !DILocation(line: 7, column: 11, scope: !22)
!28 = !DILocalVariable(name: "y", scope: !22, file: !1, line: 8, type: !13)
!29 = !DILocation(line: 8, column: 7, scope: !22)
!30 = !DILocation(line: 8, column: 11, scope: !22)
!31 = !DILocation(line: 9, column: 21, scope: !22)
!32 = !DILocation(line: 9, column: 23, scope: !22)
!33 = !DILocation(line: 9, column: 3, scope: !22)
!34 = !DILocation(line: 10, column: 3, scope: !22)
!35 = !DILocation(line: 10, column: 10, scope: !22)
!36 = !DILocation(line: 10, column: 12, scope: !22)
!37 = !DILocation(line: 10, column: 22, scope: !22)
!38 = !DILocation(line: 10, column: 19, scope: !22)
!39 = distinct !{!39, !34, !37}
!40 = !DILocation(line: 11, column: 3, scope: !22)
