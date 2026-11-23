; ModuleID = 'hoist/globalbound_term_fc.c'
source_filename = "hoist/globalbound_term_fc.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

@g = dso_local global i32 0, align 4, !dbg !0

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !14 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !18, !DIExpression(), !19)
  %4 = call i32 @__VERIFIER_nondet_int(), !dbg !20
  store i32 %4, ptr @g, align 4, !dbg !21
    #dbg_declare(ptr %3, !22, !DIExpression(), !23)
  store i32 0, ptr %3, align 4, !dbg !23
  br label %5, !dbg !24

5:                                                ; preds = %9, %0
  %6 = load i32, ptr %3, align 4, !dbg !25
  %7 = load i32, ptr @g, align 4, !dbg !26
  %8 = icmp slt i32 %6, %7, !dbg !27
  br i1 %8, label %9, label %12, !dbg !24

9:                                                ; preds = %5
  %10 = load i32, ptr %3, align 4, !dbg !28
  %11 = add nsw i32 %10, 1, !dbg !28
  store i32 %11, ptr %3, align 4, !dbg !28
  br label %5, !dbg !24, !llvm.loop !29

12:                                               ; preds = %5
  store i32 0, ptr %2, align 4, !dbg !30
  %13 = load i32, ptr %2, align 4, !dbg !31
  ret i32 %13, !dbg !32
}

declare i32 @__VERIFIER_nondet_int() #1

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.dbg.cu = !{!2}
!llvm.module.flags = !{!6, !7, !8, !9, !10, !11, !12}
!llvm.ident = !{!13}

!0 = !DIGlobalVariableExpression(var: !1, expr: !DIExpression())
!1 = distinct !DIGlobalVariable(name: "g", scope: !2, file: !3, line: 4, type: !5, isLocal: false, isDefinition: true)
!2 = distinct !DICompileUnit(language: DW_LANG_C11, file: !3, producer: "Ubuntu clang version 19.1.7 (++20250804090312+cd708029e0b2-1~exp1~20250804210325.79)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, globals: !4, splitDebugInlining: false, nameTableKind: None)
!3 = !DIFile(filename: "hoist/globalbound_term_fc.c", directory: "/s", checksumkind: CSK_MD5, checksum: "04da39cf5aae44e3f17903eff6cc3d9c")
!4 = !{!0}
!5 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!6 = !{i32 7, !"Dwarf Version", i32 5}
!7 = !{i32 2, !"Debug Info Version", i32 3}
!8 = !{i32 1, !"wchar_size", i32 4}
!9 = !{i32 8, !"PIC Level", i32 2}
!10 = !{i32 7, !"PIE Level", i32 2}
!11 = !{i32 7, !"uwtable", i32 2}
!12 = !{i32 7, !"frame-pointer", i32 2}
!13 = !{!"Ubuntu clang version 19.1.7 (++20250804090312+cd708029e0b2-1~exp1~20250804210325.79)"}
!14 = distinct !DISubprogram(name: "main", scope: !3, file: !3, line: 5, type: !15, scopeLine: 6, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !17)
!15 = !DISubroutineType(types: !16)
!16 = !{!5}
!17 = !{}
!18 = !DILocalVariable(name: "__retres", scope: !14, file: !3, line: 7, type: !5)
!19 = !DILocation(line: 7, column: 7, scope: !14)
!20 = !DILocation(line: 8, column: 7, scope: !14)
!21 = !DILocation(line: 8, column: 5, scope: !14)
!22 = !DILocalVariable(name: "i", scope: !14, file: !3, line: 9, type: !5)
!23 = !DILocation(line: 9, column: 7, scope: !14)
!24 = !DILocation(line: 10, column: 3, scope: !14)
!25 = !DILocation(line: 10, column: 10, scope: !14)
!26 = !DILocation(line: 10, column: 14, scope: !14)
!27 = !DILocation(line: 10, column: 12, scope: !14)
!28 = !DILocation(line: 10, column: 19, scope: !14)
!29 = distinct !{!29, !24, !28}
!30 = !DILocation(line: 11, column: 12, scope: !14)
!31 = !DILocation(line: 12, column: 10, scope: !14)
!32 = !DILocation(line: 12, column: 3, scope: !14)
