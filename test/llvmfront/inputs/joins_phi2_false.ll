; ModuleID = 'join/phi2_false.c'
source_filename = "join/phi2_false.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !10 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !15, !DIExpression(), !16)
  %4 = call i32 @__VERIFIER_nondet_int(), !dbg !17
  store i32 %4, ptr %2, align 4, !dbg !16
    #dbg_declare(ptr %3, !18, !DIExpression(), !19)
  %5 = load i32, ptr %2, align 4, !dbg !20
  %6 = icmp sgt i32 %5, 0, !dbg !22
  br i1 %6, label %7, label %8, !dbg !23

7:                                                ; preds = %0
  store i32 1, ptr %3, align 4, !dbg !24
  br label %9, !dbg !25

8:                                                ; preds = %0
  store i32 2, ptr %3, align 4, !dbg !26
  br label %9

9:                                                ; preds = %8, %7
  %10 = load i32, ptr %2, align 4, !dbg !27
  %11 = icmp sgt i32 %10, 3, !dbg !29
  br i1 %11, label %12, label %15, !dbg !30

12:                                               ; preds = %9
  %13 = load i32, ptr %3, align 4, !dbg !31
  %14 = add nsw i32 %13, 10, !dbg !32
  store i32 %14, ptr %3, align 4, !dbg !33
  br label %15, !dbg !34

15:                                               ; preds = %12, %9
  %16 = load i32, ptr %3, align 4, !dbg !35
  %17 = icmp eq i32 %16, 11, !dbg !37
  br i1 %17, label %18, label %19, !dbg !38

18:                                               ; preds = %15
  call void @reach_error(), !dbg !39
  br label %19, !dbg !39

19:                                               ; preds = %18, %15
  ret i32 0, !dbg !40
}

declare i32 @__VERIFIER_nondet_int() #1

declare void @reach_error() #1

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.dbg.cu = !{!0}
!llvm.module.flags = !{!2, !3, !4, !5, !6, !7, !8}
!llvm.ident = !{!9}

!0 = distinct !DICompileUnit(language: DW_LANG_C11, file: !1, producer: "Ubuntu clang version 19.1.7 (++20250804090312+cd708029e0b2-1~exp1~20250804210325.79)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, splitDebugInlining: false, nameTableKind: None)
!1 = !DIFile(filename: "join/phi2_false.c", directory: "/s", checksumkind: CSK_MD5, checksum: "7cb06fe5259df8a396db2ea22727a3c6")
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
!15 = !DILocalVariable(name: "x", scope: !10, file: !1, line: 3, type: !13)
!16 = !DILocation(line: 3, column: 22, scope: !10)
!17 = !DILocation(line: 3, column: 26, scope: !10)
!18 = !DILocalVariable(name: "s", scope: !10, file: !1, line: 3, type: !13)
!19 = !DILocation(line: 3, column: 55, scope: !10)
!20 = !DILocation(line: 3, column: 62, scope: !21)
!21 = distinct !DILexicalBlock(scope: !10, file: !1, line: 3, column: 62)
!22 = !DILocation(line: 3, column: 64, scope: !21)
!23 = !DILocation(line: 3, column: 62, scope: !10)
!24 = !DILocation(line: 3, column: 71, scope: !21)
!25 = !DILocation(line: 3, column: 69, scope: !21)
!26 = !DILocation(line: 3, column: 83, scope: !21)
!27 = !DILocation(line: 3, column: 92, scope: !28)
!28 = distinct !DILexicalBlock(scope: !10, file: !1, line: 3, column: 92)
!29 = !DILocation(line: 3, column: 94, scope: !28)
!30 = !DILocation(line: 3, column: 92, scope: !10)
!31 = !DILocation(line: 3, column: 103, scope: !28)
!32 = !DILocation(line: 3, column: 105, scope: !28)
!33 = !DILocation(line: 3, column: 101, scope: !28)
!34 = !DILocation(line: 3, column: 99, scope: !28)
!35 = !DILocation(line: 3, column: 115, scope: !36)
!36 = distinct !DILexicalBlock(scope: !10, file: !1, line: 3, column: 115)
!37 = !DILocation(line: 3, column: 117, scope: !36)
!38 = !DILocation(line: 3, column: 115, scope: !10)
!39 = !DILocation(line: 3, column: 124, scope: !36)
!40 = !DILocation(line: 3, column: 139, scope: !10)
