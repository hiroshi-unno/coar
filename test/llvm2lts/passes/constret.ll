; ModuleID = 'passes/constret.c'
source_filename = "passes/constret.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

@g = dso_local global i32 0, align 4, !dbg !0

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @A(i32 noundef %0, i32 noundef %1) #0 !dbg !14 {
  %3 = alloca i32, align 4
  %4 = alloca i32, align 4
  store i32 %0, ptr %3, align 4
    #dbg_declare(ptr %3, !18, !DIExpression(), !19)
  store i32 %1, ptr %4, align 4
    #dbg_declare(ptr %4, !20, !DIExpression(), !21)
  %5 = load i32, ptr %3, align 4, !dbg !22
  %6 = icmp ne i32 %5, 0, !dbg !22
  br i1 %6, label %7, label %11, !dbg !24

7:                                                ; preds = %2
  %8 = load i32, ptr %4, align 4, !dbg !25
  %9 = load i32, ptr %3, align 4, !dbg !26
  %10 = call i32 @A(i32 noundef %8, i32 noundef %9), !dbg !27
  br label %13, !dbg !27

11:                                               ; preds = %2
  %12 = load i32, ptr %4, align 4, !dbg !28
  store i32 %12, ptr @g, align 4, !dbg !29
  br label %13

13:                                               ; preds = %11, %7
  ret i32 0, !dbg !30
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !31 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !34, !DIExpression(), !35)
  %3 = call i32 @__VERIFIER_nondet_int(), !dbg !36
  store i32 %3, ptr %2, align 4, !dbg !35
  %4 = load i32, ptr %2, align 4, !dbg !37
  %5 = load i32, ptr %2, align 4, !dbg !38
  %6 = icmp eq i32 %5, 0, !dbg !39
  %7 = zext i1 %6 to i32, !dbg !39
  %8 = call i32 @A(i32 noundef %4, i32 noundef %7), !dbg !40
  ret i32 0, !dbg !41
}

declare i32 @__VERIFIER_nondet_int() #1

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.dbg.cu = !{!2}
!llvm.module.flags = !{!6, !7, !8, !9, !10, !11, !12}
!llvm.ident = !{!13}

!0 = !DIGlobalVariableExpression(var: !1, expr: !DIExpression())
!1 = distinct !DIGlobalVariable(name: "g", scope: !2, file: !3, line: 2, type: !5, isLocal: false, isDefinition: true)
!2 = distinct !DICompileUnit(language: DW_LANG_C11, file: !3, producer: "Ubuntu clang version 19.1.1 (1ubuntu1~24.04.2)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, globals: !4, splitDebugInlining: false, nameTableKind: None)
!3 = !DIFile(filename: "passes/constret.c", directory: ".", checksumkind: CSK_MD5, checksum: "287edd7f611236210c1541ded46fd151")
!4 = !{!0}
!5 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!6 = !{i32 7, !"Dwarf Version", i32 5}
!7 = !{i32 2, !"Debug Info Version", i32 3}
!8 = !{i32 1, !"wchar_size", i32 4}
!9 = !{i32 8, !"PIC Level", i32 2}
!10 = !{i32 7, !"PIE Level", i32 2}
!11 = !{i32 7, !"uwtable", i32 2}
!12 = !{i32 7, !"frame-pointer", i32 2}
!13 = !{!"Ubuntu clang version 19.1.1 (1ubuntu1~24.04.2)"}
!14 = distinct !DISubprogram(name: "A", scope: !3, file: !3, line: 3, type: !15, scopeLine: 3, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !17)
!15 = !DISubroutineType(types: !16)
!16 = !{!5, !5, !5}
!17 = !{}
!18 = !DILocalVariable(name: "a1", arg: 1, scope: !14, file: !3, line: 3, type: !5)
!19 = !DILocation(line: 3, column: 11, scope: !14)
!20 = !DILocalVariable(name: "a2", arg: 2, scope: !14, file: !3, line: 3, type: !5)
!21 = !DILocation(line: 3, column: 19, scope: !14)
!22 = !DILocation(line: 4, column: 7, scope: !23)
!23 = distinct !DILexicalBlock(scope: !14, file: !3, line: 4, column: 7)
!24 = !DILocation(line: 4, column: 7, scope: !14)
!25 = !DILocation(line: 4, column: 13, scope: !23)
!26 = !DILocation(line: 4, column: 17, scope: !23)
!27 = !DILocation(line: 4, column: 11, scope: !23)
!28 = !DILocation(line: 4, column: 31, scope: !23)
!29 = !DILocation(line: 4, column: 29, scope: !23)
!30 = !DILocation(line: 5, column: 3, scope: !14)
!31 = distinct !DISubprogram(name: "main", scope: !3, file: !3, line: 7, type: !32, scopeLine: 7, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !17)
!32 = !DISubroutineType(types: !33)
!33 = !{!5}
!34 = !DILocalVariable(name: "x", scope: !31, file: !3, line: 8, type: !5)
!35 = !DILocation(line: 8, column: 7, scope: !31)
!36 = !DILocation(line: 8, column: 11, scope: !31)
!37 = !DILocation(line: 9, column: 5, scope: !31)
!38 = !DILocation(line: 9, column: 8, scope: !31)
!39 = !DILocation(line: 9, column: 10, scope: !31)
!40 = !DILocation(line: 9, column: 3, scope: !31)
!41 = !DILocation(line: 10, column: 3, scope: !31)
