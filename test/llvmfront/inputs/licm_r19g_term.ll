; ModuleID = 'adv/r19g_term.c'
source_filename = "adv/r19g_term.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

@g = dso_local global [4 x i32] zeroinitializer, align 16, !dbg !0

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !17 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !21, !DIExpression(), !22)
  %4 = call i32 @__VERIFIER_nondet_int(), !dbg !23
  store i32 %4, ptr %2, align 4, !dbg !22
    #dbg_declare(ptr %3, !24, !DIExpression(), !25)
  store i32 0, ptr %3, align 4, !dbg !25
  %5 = load i32, ptr %2, align 4, !dbg !26
  %6 = icmp sge i32 %5, 0, !dbg !28
  br i1 %6, label %7, label %11, !dbg !29

7:                                                ; preds = %0
  %8 = load i32, ptr %2, align 4, !dbg !30
  %9 = icmp slt i32 %8, 4, !dbg !31
  br i1 %9, label %10, label %11, !dbg !32

10:                                               ; preds = %7
  ret i32 0, !dbg !33

11:                                               ; preds = %7, %0
  br label %12, !dbg !34

12:                                               ; preds = %11, %12
  %13 = load i32, ptr %3, align 4, !dbg !35
  %14 = load i32, ptr %2, align 4, !dbg !37
  %15 = sext i32 %14 to i64, !dbg !38
  %16 = getelementptr inbounds [4 x i32], ptr @g, i64 0, i64 %15, !dbg !38
  store i32 %13, ptr %16, align 4, !dbg !39
  %17 = load i32, ptr %3, align 4, !dbg !40
  %18 = icmp ne i32 %17, 0, !dbg !41
  %19 = xor i1 %18, true, !dbg !41
  %20 = zext i1 %19 to i32, !dbg !41
  store i32 %20, ptr %3, align 4, !dbg !42
  br label %12, !dbg !34, !llvm.loop !43
}

declare i32 @__VERIFIER_nondet_int() #1

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.dbg.cu = !{!2}
!llvm.module.flags = !{!9, !10, !11, !12, !13, !14, !15}
!llvm.ident = !{!16}

!0 = !DIGlobalVariableExpression(var: !1, expr: !DIExpression())
!1 = distinct !DIGlobalVariable(name: "g", scope: !2, file: !3, line: 3, type: !5, isLocal: false, isDefinition: true)
!2 = distinct !DICompileUnit(language: DW_LANG_C11, file: !3, producer: "Ubuntu clang version 19.1.7 (++20250804090312+cd708029e0b2-1~exp1~20250804210325.79)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, globals: !4, splitDebugInlining: false, nameTableKind: None)
!3 = !DIFile(filename: "adv/r19g_term.c", directory: "/s", checksumkind: CSK_MD5, checksum: "a64f36838caa77e14e1b28bb4f6d42e5")
!4 = !{!0}
!5 = !DICompositeType(tag: DW_TAG_array_type, baseType: !6, size: 128, elements: !7)
!6 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!7 = !{!8}
!8 = !DISubrange(count: 4)
!9 = !{i32 7, !"Dwarf Version", i32 5}
!10 = !{i32 2, !"Debug Info Version", i32 3}
!11 = !{i32 1, !"wchar_size", i32 4}
!12 = !{i32 8, !"PIC Level", i32 2}
!13 = !{i32 7, !"PIE Level", i32 2}
!14 = !{i32 7, !"uwtable", i32 2}
!15 = !{i32 7, !"frame-pointer", i32 2}
!16 = !{!"Ubuntu clang version 19.1.7 (++20250804090312+cd708029e0b2-1~exp1~20250804210325.79)"}
!17 = distinct !DISubprogram(name: "main", scope: !3, file: !3, line: 3, type: !18, scopeLine: 3, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !20)
!18 = !DISubroutineType(types: !19)
!19 = !{!6}
!20 = !{}
!21 = !DILocalVariable(name: "k", scope: !17, file: !3, line: 3, type: !6)
!22 = !DILocation(line: 3, column: 32, scope: !17)
!23 = !DILocation(line: 3, column: 36, scope: !17)
!24 = !DILocalVariable(name: "v", scope: !17, file: !3, line: 3, type: !6)
!25 = !DILocation(line: 3, column: 65, scope: !17)
!26 = !DILocation(line: 3, column: 76, scope: !27)
!27 = distinct !DILexicalBlock(scope: !17, file: !3, line: 3, column: 76)
!28 = !DILocation(line: 3, column: 78, scope: !27)
!29 = !DILocation(line: 3, column: 83, scope: !27)
!30 = !DILocation(line: 3, column: 86, scope: !27)
!31 = !DILocation(line: 3, column: 88, scope: !27)
!32 = !DILocation(line: 3, column: 76, scope: !17)
!33 = !DILocation(line: 3, column: 93, scope: !27)
!34 = !DILocation(line: 3, column: 103, scope: !17)
!35 = !DILocation(line: 3, column: 122, scope: !36)
!36 = distinct !DILexicalBlock(scope: !17, file: !3, line: 3, column: 113)
!37 = !DILocation(line: 3, column: 117, scope: !36)
!38 = !DILocation(line: 3, column: 115, scope: !36)
!39 = !DILocation(line: 3, column: 120, scope: !36)
!40 = !DILocation(line: 3, column: 130, scope: !36)
!41 = !DILocation(line: 3, column: 129, scope: !36)
!42 = !DILocation(line: 3, column: 127, scope: !36)
!43 = distinct !{!43, !34, !44}
!44 = !DILocation(line: 3, column: 133, scope: !17)
