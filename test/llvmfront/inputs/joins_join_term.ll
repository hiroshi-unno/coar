; ModuleID = 'join/join_term.c'
source_filename = "join/join_term.c"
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
    #dbg_declare(ptr %4, !21, !DIExpression(), !22)
  %8 = load i32, ptr %2, align 4, !dbg !23
  %9 = icmp sgt i32 %8, 0, !dbg !25
  br i1 %9, label %10, label %11, !dbg !26

10:                                               ; preds = %0
  store i32 1, ptr %4, align 4, !dbg !27
  br label %12, !dbg !28

11:                                               ; preds = %0
  store i32 2, ptr %4, align 4, !dbg !29
  br label %12

12:                                               ; preds = %11, %10
    #dbg_declare(ptr %5, !30, !DIExpression(), !31)
  store i32 0, ptr %5, align 4, !dbg !31
  br label %13, !dbg !32

13:                                               ; preds = %27, %12
  %14 = load i32, ptr %5, align 4, !dbg !33
  %15 = load i32, ptr %3, align 4, !dbg !34
  %16 = icmp slt i32 %14, %15, !dbg !35
  br i1 %16, label %17, label %28, !dbg !32

17:                                               ; preds = %13
  %18 = load i32, ptr %2, align 4, !dbg !36
  %19 = icmp sgt i32 %18, 0, !dbg !39
  br i1 %19, label %20, label %24, !dbg !40

20:                                               ; preds = %17
  %21 = load i32, ptr %5, align 4, !dbg !41
  %22 = load i32, ptr %4, align 4, !dbg !42
  %23 = add nsw i32 %21, %22, !dbg !43
  store i32 %23, ptr %5, align 4, !dbg !44
  br label %27, !dbg !45

24:                                               ; preds = %17
  %25 = load i32, ptr %5, align 4, !dbg !46
  %26 = add nsw i32 %25, 1, !dbg !47
  store i32 %26, ptr %5, align 4, !dbg !48
  br label %27

27:                                               ; preds = %24, %20
  br label %13, !dbg !32, !llvm.loop !49

28:                                               ; preds = %13
  ret i32 0, !dbg !51
}

declare i32 @__VERIFIER_nondet_int() #1

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.dbg.cu = !{!0}
!llvm.module.flags = !{!2, !3, !4, !5, !6, !7, !8}
!llvm.ident = !{!9}

!0 = distinct !DICompileUnit(language: DW_LANG_C11, file: !1, producer: "Ubuntu clang version 19.1.7 (++20250804090312+cd708029e0b2-1~exp1~20250804210325.79)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, splitDebugInlining: false, nameTableKind: None)
!1 = !DIFile(filename: "join/join_term.c", directory: "/s", checksumkind: CSK_MD5, checksum: "0eb9bf5b2e914486575322ba5f0fb96c")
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
!15 = !DILocalVariable(name: "x", scope: !10, file: !1, line: 3, type: !13)
!16 = !DILocation(line: 3, column: 7, scope: !10)
!17 = !DILocation(line: 3, column: 11, scope: !10)
!18 = !DILocalVariable(name: "n", scope: !10, file: !1, line: 4, type: !13)
!19 = !DILocation(line: 4, column: 7, scope: !10)
!20 = !DILocation(line: 4, column: 11, scope: !10)
!21 = !DILocalVariable(name: "s", scope: !10, file: !1, line: 5, type: !13)
!22 = !DILocation(line: 5, column: 7, scope: !10)
!23 = !DILocation(line: 6, column: 7, scope: !24)
!24 = distinct !DILexicalBlock(scope: !10, file: !1, line: 6, column: 7)
!25 = !DILocation(line: 6, column: 9, scope: !24)
!26 = !DILocation(line: 6, column: 7, scope: !10)
!27 = !DILocation(line: 6, column: 16, scope: !24)
!28 = !DILocation(line: 6, column: 14, scope: !24)
!29 = !DILocation(line: 6, column: 28, scope: !24)
!30 = !DILocalVariable(name: "i", scope: !10, file: !1, line: 7, type: !13)
!31 = !DILocation(line: 7, column: 7, scope: !10)
!32 = !DILocation(line: 8, column: 3, scope: !10)
!33 = !DILocation(line: 8, column: 10, scope: !10)
!34 = !DILocation(line: 8, column: 14, scope: !10)
!35 = !DILocation(line: 8, column: 12, scope: !10)
!36 = !DILocation(line: 9, column: 9, scope: !37)
!37 = distinct !DILexicalBlock(scope: !38, file: !1, line: 9, column: 9)
!38 = distinct !DILexicalBlock(scope: !10, file: !1, line: 8, column: 17)
!39 = !DILocation(line: 9, column: 11, scope: !37)
!40 = !DILocation(line: 9, column: 9, scope: !38)
!41 = !DILocation(line: 9, column: 20, scope: !37)
!42 = !DILocation(line: 9, column: 24, scope: !37)
!43 = !DILocation(line: 9, column: 22, scope: !37)
!44 = !DILocation(line: 9, column: 18, scope: !37)
!45 = !DILocation(line: 9, column: 16, scope: !37)
!46 = !DILocation(line: 9, column: 36, scope: !37)
!47 = !DILocation(line: 9, column: 38, scope: !37)
!48 = !DILocation(line: 9, column: 34, scope: !37)
!49 = distinct !{!49, !32, !50}
!50 = !DILocation(line: 10, column: 3, scope: !10)
!51 = !DILocation(line: 11, column: 3, scope: !10)
