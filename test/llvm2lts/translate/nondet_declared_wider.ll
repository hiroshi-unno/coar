; ModuleID = 'nondet_declared_wider.c'
source_filename = "nondet_declared_wider.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !10 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !15, !DIExpression(), !16)
  %4 = call i32 @__VERIFIER_nondet_char(), !dbg !17
  store i32 %4, ptr %2, align 4, !dbg !16
    #dbg_declare(ptr %3, !18, !DIExpression(), !19)
  %5 = call i32 @__VERIFIER_nondet_ushort(), !dbg !20
  store i32 %5, ptr %3, align 4, !dbg !19
  %6 = load i32, ptr %2, align 4, !dbg !21
  %7 = load i32, ptr %3, align 4, !dbg !22
  %8 = add nsw i32 %6, %7, !dbg !23
  ret i32 %8, !dbg !24
}

declare i32 @__VERIFIER_nondet_char() #1

declare i32 @__VERIFIER_nondet_ushort() #1

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.dbg.cu = !{!0}
!llvm.module.flags = !{!2, !3, !4, !5, !6, !7, !8}
!llvm.ident = !{!9}

!0 = distinct !DICompileUnit(language: DW_LANG_C11, file: !1, producer: "clang version 19.1.7 (https://github.com/conda-forge/clangdev-feedstock 3c5e7de432e909e225d8040e72a44724afb0c446)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, splitDebugInlining: false, nameTableKind: None)
!1 = !DIFile(filename: "nondet_declared_wider.c", directory: "/s", checksumkind: CSK_MD5, checksum: "bf52d55331f4d5f36713f20c50328016")
!2 = !{i32 7, !"Dwarf Version", i32 5}
!3 = !{i32 2, !"Debug Info Version", i32 3}
!4 = !{i32 1, !"wchar_size", i32 4}
!5 = !{i32 8, !"PIC Level", i32 2}
!6 = !{i32 7, !"PIE Level", i32 2}
!7 = !{i32 7, !"uwtable", i32 2}
!8 = !{i32 7, !"frame-pointer", i32 2}
!9 = !{!"clang version 19.1.7 (https://github.com/conda-forge/clangdev-feedstock 3c5e7de432e909e225d8040e72a44724afb0c446)"}
!10 = distinct !DISubprogram(name: "main", scope: !1, file: !1, line: 4, type: !11, scopeLine: 4, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !0, retainedNodes: !14)
!11 = !DISubroutineType(types: !12)
!12 = !{!13}
!13 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!14 = !{}
!15 = !DILocalVariable(name: "c", scope: !10, file: !1, line: 4, type: !13)
!16 = !DILocation(line: 4, column: 22, scope: !10)
!17 = !DILocation(line: 4, column: 26, scope: !10)
!18 = !DILocalVariable(name: "u", scope: !10, file: !1, line: 4, type: !13)
!19 = !DILocation(line: 4, column: 56, scope: !10)
!20 = !DILocation(line: 4, column: 60, scope: !10)
!21 = !DILocation(line: 4, column: 95, scope: !10)
!22 = !DILocation(line: 4, column: 99, scope: !10)
!23 = !DILocation(line: 4, column: 97, scope: !10)
!24 = !DILocation(line: 4, column: 88, scope: !10)
