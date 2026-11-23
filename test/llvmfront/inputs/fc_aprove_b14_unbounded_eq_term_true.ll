; ModuleID = 'svcomp_b.14_Ptr2ArrFC.c'
source_filename = "svcomp_b.14_Ptr2ArrFC.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @test_fun(i32 noundef %0, i32 noundef %1) #0 !dbg !10 {
  %3 = alloca i32, align 4
  %4 = alloca i32, align 4
  %5 = alloca i32, align 4
  store i32 %0, ptr %3, align 4
    #dbg_declare(ptr %3, !15, !DIExpression(), !16)
  store i32 %1, ptr %4, align 4
    #dbg_declare(ptr %4, !17, !DIExpression(), !18)
    #dbg_declare(ptr %5, !19, !DIExpression(), !20)
  store i32 0, ptr %5, align 4, !dbg !20
  br label %6, !dbg !21

6:                                                ; preds = %2, %27
  %7 = load i32, ptr %3, align 4, !dbg !22
  %8 = load i32, ptr %4, align 4, !dbg !25
  %9 = icmp eq i32 %7, %8, !dbg !26
  br i1 %9, label %10, label %15, !dbg !27

10:                                               ; preds = %6
  %11 = load i32, ptr %3, align 4, !dbg !28
  %12 = icmp sgt i32 %11, 0, !dbg !31
  br i1 %12, label %14, label %13, !dbg !32

13:                                               ; preds = %10
  br label %28, !dbg !33

14:                                               ; preds = %10
  br label %16, !dbg !34

15:                                               ; preds = %6
  br label %28, !dbg !35

16:                                               ; preds = %14
  br label %17, !dbg !36

17:                                               ; preds = %20, %16
  %18 = load i32, ptr %4, align 4, !dbg !37
  %19 = icmp sgt i32 %18, 0, !dbg !38
  br i1 %19, label %20, label %27, !dbg !36

20:                                               ; preds = %17
  %21 = load i32, ptr %3, align 4, !dbg !39
  %22 = add nsw i32 %21, -1, !dbg !39
  store i32 %22, ptr %3, align 4, !dbg !39
  %23 = load i32, ptr %4, align 4, !dbg !41
  %24 = add nsw i32 %23, -1, !dbg !41
  store i32 %24, ptr %4, align 4, !dbg !41
  %25 = load i32, ptr %5, align 4, !dbg !42
  %26 = add nsw i32 %25, 1, !dbg !42
  store i32 %26, ptr %5, align 4, !dbg !42
  br label %17, !dbg !36, !llvm.loop !43

27:                                               ; preds = %17
  br label %6, !dbg !21, !llvm.loop !45

28:                                               ; preds = %15, %13
  %29 = load i32, ptr %5, align 4, !dbg !47
  ret i32 %29, !dbg !48
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !49 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  %4 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !52, !DIExpression(), !53)
    #dbg_declare(ptr %3, !54, !DIExpression(), !55)
    #dbg_declare(ptr %4, !56, !DIExpression(), !57)
  %5 = call i32 @__VERIFIER_nondet_int(), !dbg !58
  store i32 %5, ptr %3, align 4, !dbg !59
  %6 = call i32 @__VERIFIER_nondet_int(), !dbg !60
  store i32 %6, ptr %4, align 4, !dbg !61
  %7 = load i32, ptr %4, align 4, !dbg !62
  %8 = load i32, ptr %3, align 4, !dbg !63
  %9 = call i32 @test_fun(i32 noundef %7, i32 noundef %8), !dbg !64
  store i32 %9, ptr %2, align 4, !dbg !65
  %10 = load i32, ptr %2, align 4, !dbg !66
  ret i32 %10, !dbg !67
}

declare i32 @__VERIFIER_nondet_int() #1

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.dbg.cu = !{!0}
!llvm.module.flags = !{!2, !3, !4, !5, !6, !7, !8}
!llvm.ident = !{!9}

!0 = distinct !DICompileUnit(language: DW_LANG_C11, file: !1, producer: "clang version 19.1.7 (/home/runner/work/llvm-project/llvm-project/clang cd708029e0b2869e80abe31ddb175f7c35361f90)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, splitDebugInlining: false, nameTableKind: None)
!1 = !DIFile(filename: "svcomp_b.14_Ptr2ArrFC.c", directory: "/runs/direct/C/tc0154", checksumkind: CSK_MD5, checksum: "0357011a2863b6c806b0ca5a1164b09f")
!2 = !{i32 7, !"Dwarf Version", i32 5}
!3 = !{i32 2, !"Debug Info Version", i32 3}
!4 = !{i32 1, !"wchar_size", i32 4}
!5 = !{i32 8, !"PIC Level", i32 2}
!6 = !{i32 7, !"PIE Level", i32 2}
!7 = !{i32 7, !"uwtable", i32 2}
!8 = !{i32 7, !"frame-pointer", i32 2}
!9 = !{!"clang version 19.1.7 (/home/runner/work/llvm-project/llvm-project/clang cd708029e0b2869e80abe31ddb175f7c35361f90)"}
!10 = distinct !DISubprogram(name: "test_fun", scope: !1, file: !1, line: 4, type: !11, scopeLine: 5, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !0, retainedNodes: !14)
!11 = !DISubroutineType(types: !12)
!12 = !{!13, !13, !13}
!13 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!14 = !{}
!15 = !DILocalVariable(name: "x", arg: 1, scope: !10, file: !1, line: 4, type: !13)
!16 = !DILocation(line: 4, column: 18, scope: !10)
!17 = !DILocalVariable(name: "y", arg: 2, scope: !10, file: !1, line: 4, type: !13)
!18 = !DILocation(line: 4, column: 25, scope: !10)
!19 = !DILocalVariable(name: "c", scope: !10, file: !1, line: 6, type: !13)
!20 = !DILocation(line: 6, column: 7, scope: !10)
!21 = !DILocation(line: 7, column: 3, scope: !10)
!22 = !DILocation(line: 8, column: 9, scope: !23)
!23 = distinct !DILexicalBlock(scope: !24, file: !1, line: 8, column: 9)
!24 = distinct !DILexicalBlock(scope: !10, file: !1, line: 7, column: 13)
!25 = !DILocation(line: 8, column: 14, scope: !23)
!26 = !DILocation(line: 8, column: 11, scope: !23)
!27 = !DILocation(line: 8, column: 9, scope: !24)
!28 = !DILocation(line: 9, column: 14, scope: !29)
!29 = distinct !DILexicalBlock(scope: !30, file: !1, line: 9, column: 11)
!30 = distinct !DILexicalBlock(scope: !23, file: !1, line: 8, column: 17)
!31 = !DILocation(line: 9, column: 16, scope: !29)
!32 = !DILocation(line: 9, column: 11, scope: !30)
!33 = !DILocation(line: 9, column: 22, scope: !29)
!34 = !DILocation(line: 10, column: 5, scope: !30)
!35 = !DILocation(line: 11, column: 10, scope: !23)
!36 = !DILocation(line: 12, column: 5, scope: !24)
!37 = !DILocation(line: 12, column: 12, scope: !24)
!38 = !DILocation(line: 12, column: 14, scope: !24)
!39 = !DILocation(line: 13, column: 9, scope: !40)
!40 = distinct !DILexicalBlock(scope: !24, file: !1, line: 12, column: 19)
!41 = !DILocation(line: 14, column: 9, scope: !40)
!42 = !DILocation(line: 15, column: 9, scope: !40)
!43 = distinct !{!43, !36, !44}
!44 = !DILocation(line: 16, column: 5, scope: !24)
!45 = distinct !{!45, !21, !46}
!46 = !DILocation(line: 17, column: 3, scope: !10)
!47 = !DILocation(line: 18, column: 10, scope: !10)
!48 = !DILocation(line: 18, column: 3, scope: !10)
!49 = distinct !DISubprogram(name: "main", scope: !1, file: !1, line: 21, type: !50, scopeLine: 22, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !0, retainedNodes: !14)
!50 = !DISubroutineType(types: !51)
!51 = !{!13}
!52 = !DILocalVariable(name: "tmp_1", scope: !49, file: !1, line: 23, type: !13)
!53 = !DILocation(line: 23, column: 7, scope: !49)
!54 = !DILocalVariable(name: "tmp", scope: !49, file: !1, line: 24, type: !13)
!55 = !DILocation(line: 24, column: 7, scope: !49)
!56 = !DILocalVariable(name: "tmp_0", scope: !49, file: !1, line: 25, type: !13)
!57 = !DILocation(line: 25, column: 7, scope: !49)
!58 = !DILocation(line: 26, column: 9, scope: !49)
!59 = !DILocation(line: 26, column: 7, scope: !49)
!60 = !DILocation(line: 27, column: 11, scope: !49)
!61 = !DILocation(line: 27, column: 9, scope: !49)
!62 = !DILocation(line: 28, column: 20, scope: !49)
!63 = !DILocation(line: 28, column: 26, scope: !49)
!64 = !DILocation(line: 28, column: 11, scope: !49)
!65 = !DILocation(line: 28, column: 9, scope: !49)
!66 = !DILocation(line: 29, column: 10, scope: !49)
!67 = !DILocation(line: 29, column: 3, scope: !49)
