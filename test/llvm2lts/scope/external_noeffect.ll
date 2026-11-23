; ModuleID = 'scope/external_noeffect.c'
source_filename = "scope/external_noeffect.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

@K = external global i32, align 4

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !12 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !17, !DIExpression(), !18)
  %3 = call i32 @__VERIFIER_nondet_int(), !dbg !19
  store i32 %3, ptr %2, align 4, !dbg !18
  %4 = load i32, ptr %2, align 4, !dbg !20
  %5 = trunc i32 %4 to i8, !dbg !21
  call void @logger(i8 noundef signext 1, i8 noundef signext %5), !dbg !22
  %6 = call i32 @sensor(i8 noundef zeroext 3), !dbg !23
  %7 = load i32, ptr @K, align 4, !dbg !25
  %8 = icmp ugt i32 %6, %7, !dbg !26
  br i1 %8, label %9, label %10, !dbg !27

9:                                                ; preds = %0
  store i32 0, ptr %2, align 4, !dbg !28
  br label %10, !dbg !29

10:                                               ; preds = %9, %0
  %11 = load i32, ptr %2, align 4, !dbg !30
  ret i32 %11, !dbg !31
}

declare i32 @__VERIFIER_nondet_int() #1

declare void @logger(i8 noundef signext, i8 noundef signext) #1

declare i32 @sensor(i8 noundef zeroext) #1

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.dbg.cu = !{!0}
!llvm.module.flags = !{!4, !5, !6, !7, !8, !9, !10}
!llvm.ident = !{!11}

!0 = distinct !DICompileUnit(language: DW_LANG_C11, file: !1, producer: "Ubuntu clang version 19.1.1 (1ubuntu1~24.04.2)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, retainedTypes: !2, splitDebugInlining: false, nameTableKind: None)
!1 = !DIFile(filename: "scope/external_noeffect.c", directory: ".", checksumkind: CSK_MD5, checksum: "5f99a67669eff520b665b11960c61bc3")
!2 = !{!3}
!3 = !DIBasicType(name: "char", size: 8, encoding: DW_ATE_signed_char)
!4 = !{i32 7, !"Dwarf Version", i32 5}
!5 = !{i32 2, !"Debug Info Version", i32 3}
!6 = !{i32 1, !"wchar_size", i32 4}
!7 = !{i32 8, !"PIC Level", i32 2}
!8 = !{i32 7, !"PIE Level", i32 2}
!9 = !{i32 7, !"uwtable", i32 2}
!10 = !{i32 7, !"frame-pointer", i32 2}
!11 = !{!"Ubuntu clang version 19.1.1 (1ubuntu1~24.04.2)"}
!12 = distinct !DISubprogram(name: "main", scope: !1, file: !1, line: 5, type: !13, scopeLine: 5, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !0, retainedNodes: !16)
!13 = !DISubroutineType(types: !14)
!14 = !{!15}
!15 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!16 = !{}
!17 = !DILocalVariable(name: "x", scope: !12, file: !1, line: 6, type: !15)
!18 = !DILocation(line: 6, column: 7, scope: !12)
!19 = !DILocation(line: 6, column: 11, scope: !12)
!20 = !DILocation(line: 7, column: 19, scope: !12)
!21 = !DILocation(line: 7, column: 13, scope: !12)
!22 = !DILocation(line: 7, column: 3, scope: !12)
!23 = !DILocation(line: 8, column: 7, scope: !24)
!24 = distinct !DILexicalBlock(scope: !12, file: !1, line: 8, column: 7)
!25 = !DILocation(line: 8, column: 19, scope: !24)
!26 = !DILocation(line: 8, column: 17, scope: !24)
!27 = !DILocation(line: 8, column: 7, scope: !12)
!28 = !DILocation(line: 8, column: 24, scope: !24)
!29 = !DILocation(line: 8, column: 22, scope: !24)
!30 = !DILocation(line: 9, column: 10, scope: !12)
!31 = !DILocation(line: 9, column: 3, scope: !12)
