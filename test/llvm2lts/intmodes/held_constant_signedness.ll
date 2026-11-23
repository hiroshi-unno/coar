; ModuleID = 'intmodes/held_constant_signedness.c'
source_filename = "intmodes/held_constant_signedness.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-conda-linux-gnu"

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !10 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !15, !DIExpression(), !16)
  %4 = call i32 @__VERIFIER_nondet_int(), !dbg !17
  store i32 %4, ptr %2, align 4, !dbg !16
    #dbg_declare(ptr %3, !18, !DIExpression(), !20)
  %5 = call i32 @__VERIFIER_nondet_uint(), !dbg !21
  store i32 %5, ptr %3, align 4, !dbg !20
  %6 = load i32, ptr %2, align 4, !dbg !22
  %7 = icmp sgt i32 %6, 0, !dbg !24
  br i1 %7, label %8, label %9, !dbg !25

8:                                                ; preds = %0
  store i32 -1, ptr %2, align 4, !dbg !26
  br label %9, !dbg !27

9:                                                ; preds = %8, %0
  %10 = load i32, ptr %3, align 4, !dbg !28
  %11 = icmp ugt i32 %10, 0, !dbg !30
  br i1 %11, label %12, label %13, !dbg !31

12:                                               ; preds = %9
  store i32 -1, ptr %3, align 4, !dbg !32
  br label %13, !dbg !33

13:                                               ; preds = %12, %9
  %14 = load i32, ptr %3, align 4, !dbg !34
  %15 = icmp eq i32 %14, -2, !dbg !36
  br i1 %15, label %16, label %17, !dbg !37

16:                                               ; preds = %13
  store i32 1, ptr %1, align 4, !dbg !38
  br label %30, !dbg !38

17:                                               ; preds = %13
  br label %18, !dbg !39

18:                                               ; preds = %26, %17
  %19 = load i32, ptr %2, align 4, !dbg !40
  %20 = icmp slt i32 %19, 0, !dbg !41
  br i1 %20, label %21, label %24, !dbg !42

21:                                               ; preds = %18
  %22 = load i32, ptr %3, align 4, !dbg !43
  %23 = icmp ugt i32 %22, 2, !dbg !44
  br label %24

24:                                               ; preds = %21, %18
  %25 = phi i1 [ false, %18 ], [ %23, %21 ], !dbg !45
  br i1 %25, label %26, label %29, !dbg !39

26:                                               ; preds = %24
  %27 = load i32, ptr %3, align 4, !dbg !46
  %28 = sub i32 %27, 1, !dbg !47
  store i32 %28, ptr %3, align 4, !dbg !48
  br label %18, !dbg !39, !llvm.loop !49

29:                                               ; preds = %24
  store i32 0, ptr %1, align 4, !dbg !51
  br label %30, !dbg !51

30:                                               ; preds = %29, %16
  %31 = load i32, ptr %1, align 4, !dbg !52
  ret i32 %31, !dbg !52
}

declare i32 @__VERIFIER_nondet_int() #1

declare i32 @__VERIFIER_nondet_uint() #1

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.dbg.cu = !{!0}
!llvm.module.flags = !{!2, !3, !4, !5, !6, !7, !8}
!llvm.ident = !{!9}

!0 = distinct !DICompileUnit(language: DW_LANG_C11, file: !1, producer: "clang version 19.1.7 (https://github.com/conda-forge/clangdev-feedstock 3c5e7de432e909e225d8040e72a44724afb0c446)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, splitDebugInlining: false, nameTableKind: None)
!1 = !DIFile(filename: "intmodes/held_constant_signedness.c", directory: "/d", checksumkind: CSK_MD5, checksum: "d68152c83e01173a624177ba935196a7")
!2 = !{i32 7, !"Dwarf Version", i32 5}
!3 = !{i32 2, !"Debug Info Version", i32 3}
!4 = !{i32 1, !"wchar_size", i32 4}
!5 = !{i32 8, !"PIC Level", i32 2}
!6 = !{i32 7, !"PIE Level", i32 2}
!7 = !{i32 7, !"uwtable", i32 2}
!8 = !{i32 7, !"frame-pointer", i32 2}
!9 = !{!"clang version 19.1.7 (https://github.com/conda-forge/clangdev-feedstock 3c5e7de432e909e225d8040e72a44724afb0c446)"}
!10 = distinct !DISubprogram(name: "main", scope: !1, file: !1, line: 8, type: !11, scopeLine: 8, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !0, retainedNodes: !14)
!11 = !DISubroutineType(types: !12)
!12 = !{!13}
!13 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!14 = !{}
!15 = !DILocalVariable(name: "s", scope: !10, file: !1, line: 9, type: !13)
!16 = !DILocation(line: 9, column: 7, scope: !10)
!17 = !DILocation(line: 9, column: 11, scope: !10)
!18 = !DILocalVariable(name: "u", scope: !10, file: !1, line: 10, type: !19)
!19 = !DIBasicType(name: "unsigned int", size: 32, encoding: DW_ATE_unsigned)
!20 = !DILocation(line: 10, column: 16, scope: !10)
!21 = !DILocation(line: 10, column: 20, scope: !10)
!22 = !DILocation(line: 11, column: 7, scope: !23)
!23 = distinct !DILexicalBlock(scope: !10, file: !1, line: 11, column: 7)
!24 = !DILocation(line: 11, column: 9, scope: !23)
!25 = !DILocation(line: 11, column: 7, scope: !10)
!26 = !DILocation(line: 12, column: 7, scope: !23)
!27 = !DILocation(line: 12, column: 5, scope: !23)
!28 = !DILocation(line: 13, column: 7, scope: !29)
!29 = distinct !DILexicalBlock(scope: !10, file: !1, line: 13, column: 7)
!30 = !DILocation(line: 13, column: 9, scope: !29)
!31 = !DILocation(line: 13, column: 7, scope: !10)
!32 = !DILocation(line: 14, column: 7, scope: !29)
!33 = !DILocation(line: 14, column: 5, scope: !29)
!34 = !DILocation(line: 15, column: 7, scope: !35)
!35 = distinct !DILexicalBlock(scope: !10, file: !1, line: 15, column: 7)
!36 = !DILocation(line: 15, column: 9, scope: !35)
!37 = !DILocation(line: 15, column: 7, scope: !10)
!38 = !DILocation(line: 16, column: 5, scope: !35)
!39 = !DILocation(line: 17, column: 3, scope: !10)
!40 = !DILocation(line: 17, column: 10, scope: !10)
!41 = !DILocation(line: 17, column: 12, scope: !10)
!42 = !DILocation(line: 17, column: 16, scope: !10)
!43 = !DILocation(line: 17, column: 19, scope: !10)
!44 = !DILocation(line: 17, column: 21, scope: !10)
!45 = !DILocation(line: 0, scope: !10)
!46 = !DILocation(line: 18, column: 9, scope: !10)
!47 = !DILocation(line: 18, column: 11, scope: !10)
!48 = !DILocation(line: 18, column: 7, scope: !10)
!49 = distinct !{!49, !39, !50}
!50 = !DILocation(line: 18, column: 13, scope: !10)
!51 = !DILocation(line: 19, column: 3, scope: !10)
!52 = !DILocation(line: 20, column: 1, scope: !10)
