; ModuleID = 'svcomp_b.15_Ptr2ArrFC.c'
source_filename = "svcomp_b.15_Ptr2ArrFC.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @test_fun(i32 noundef %0, i32 noundef %1, i32 noundef %2) #0 !dbg !10 {
  %4 = alloca i32, align 4
  %5 = alloca i32, align 4
  %6 = alloca i32, align 4
  %7 = alloca i32, align 4
  store i32 %0, ptr %4, align 4
    #dbg_declare(ptr %4, !15, !DIExpression(), !16)
  store i32 %1, ptr %5, align 4
    #dbg_declare(ptr %5, !17, !DIExpression(), !18)
  store i32 %2, ptr %6, align 4
    #dbg_declare(ptr %6, !19, !DIExpression(), !20)
    #dbg_declare(ptr %7, !21, !DIExpression(), !22)
  store i32 0, ptr %7, align 4, !dbg !22
  br label %8, !dbg !23

8:                                                ; preds = %3, %31
  %9 = load i32, ptr %4, align 4, !dbg !24
  %10 = load i32, ptr %5, align 4, !dbg !27
  %11 = icmp eq i32 %9, %10, !dbg !28
  br i1 %11, label %12, label %18, !dbg !29

12:                                               ; preds = %8
  %13 = load i32, ptr %4, align 4, !dbg !30
  %14 = load i32, ptr %6, align 4, !dbg !33
  %15 = icmp sgt i32 %13, %14, !dbg !34
  br i1 %15, label %17, label %16, !dbg !35

16:                                               ; preds = %12
  br label %32, !dbg !36

17:                                               ; preds = %12
  br label %19, !dbg !37

18:                                               ; preds = %8
  br label %32, !dbg !38

19:                                               ; preds = %17
  br label %20, !dbg !39

20:                                               ; preds = %24, %19
  %21 = load i32, ptr %5, align 4, !dbg !40
  %22 = load i32, ptr %6, align 4, !dbg !41
  %23 = icmp sgt i32 %21, %22, !dbg !42
  br i1 %23, label %24, label %31, !dbg !39

24:                                               ; preds = %20
  %25 = load i32, ptr %4, align 4, !dbg !43
  %26 = add nsw i32 %25, -1, !dbg !43
  store i32 %26, ptr %4, align 4, !dbg !43
  %27 = load i32, ptr %5, align 4, !dbg !45
  %28 = add nsw i32 %27, -1, !dbg !45
  store i32 %28, ptr %5, align 4, !dbg !45
  %29 = load i32, ptr %7, align 4, !dbg !46
  %30 = add nsw i32 %29, 1, !dbg !46
  store i32 %30, ptr %7, align 4, !dbg !46
  br label %20, !dbg !39, !llvm.loop !47

31:                                               ; preds = %20
  br label %8, !dbg !23, !llvm.loop !49

32:                                               ; preds = %18, %16
  %33 = load i32, ptr %7, align 4, !dbg !51
  ret i32 %33, !dbg !52
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !53 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  %4 = alloca i32, align 4
  %5 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !56, !DIExpression(), !57)
    #dbg_declare(ptr %3, !58, !DIExpression(), !59)
    #dbg_declare(ptr %4, !60, !DIExpression(), !61)
    #dbg_declare(ptr %5, !62, !DIExpression(), !63)
  %6 = call i32 @__VERIFIER_nondet_int(), !dbg !64
  store i32 %6, ptr %3, align 4, !dbg !65
  %7 = call i32 @__VERIFIER_nondet_int(), !dbg !66
  store i32 %7, ptr %4, align 4, !dbg !67
  %8 = call i32 @__VERIFIER_nondet_int(), !dbg !68
  store i32 %8, ptr %5, align 4, !dbg !69
  %9 = load i32, ptr %5, align 4, !dbg !70
  %10 = load i32, ptr %4, align 4, !dbg !71
  %11 = load i32, ptr %3, align 4, !dbg !72
  %12 = call i32 @test_fun(i32 noundef %9, i32 noundef %10, i32 noundef %11), !dbg !73
  store i32 %12, ptr %2, align 4, !dbg !74
  %13 = load i32, ptr %2, align 4, !dbg !75
  ret i32 %13, !dbg !76
}

declare i32 @__VERIFIER_nondet_int() #1

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.dbg.cu = !{!0}
!llvm.module.flags = !{!2, !3, !4, !5, !6, !7, !8}
!llvm.ident = !{!9}

!0 = distinct !DICompileUnit(language: DW_LANG_C11, file: !1, producer: "clang version 19.1.7 (/home/runner/work/llvm-project/llvm-project/clang cd708029e0b2869e80abe31ddb175f7c35361f90)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, splitDebugInlining: false, nameTableKind: None)
!1 = !DIFile(filename: "svcomp_b.15_Ptr2ArrFC.c", directory: "/runs/direct/C/tc0155", checksumkind: CSK_MD5, checksum: "aafe6d9b1ba75b8be8ec1a574e4155af")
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
!12 = !{!13, !13, !13, !13}
!13 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!14 = !{}
!15 = !DILocalVariable(name: "x", arg: 1, scope: !10, file: !1, line: 4, type: !13)
!16 = !DILocation(line: 4, column: 18, scope: !10)
!17 = !DILocalVariable(name: "y", arg: 2, scope: !10, file: !1, line: 4, type: !13)
!18 = !DILocation(line: 4, column: 25, scope: !10)
!19 = !DILocalVariable(name: "z", arg: 3, scope: !10, file: !1, line: 4, type: !13)
!20 = !DILocation(line: 4, column: 32, scope: !10)
!21 = !DILocalVariable(name: "c", scope: !10, file: !1, line: 6, type: !13)
!22 = !DILocation(line: 6, column: 7, scope: !10)
!23 = !DILocation(line: 7, column: 3, scope: !10)
!24 = !DILocation(line: 8, column: 9, scope: !25)
!25 = distinct !DILexicalBlock(scope: !26, file: !1, line: 8, column: 9)
!26 = distinct !DILexicalBlock(scope: !10, file: !1, line: 7, column: 13)
!27 = !DILocation(line: 8, column: 14, scope: !25)
!28 = !DILocation(line: 8, column: 11, scope: !25)
!29 = !DILocation(line: 8, column: 9, scope: !26)
!30 = !DILocation(line: 9, column: 14, scope: !31)
!31 = distinct !DILexicalBlock(scope: !32, file: !1, line: 9, column: 11)
!32 = distinct !DILexicalBlock(scope: !25, file: !1, line: 8, column: 17)
!33 = !DILocation(line: 9, column: 18, scope: !31)
!34 = !DILocation(line: 9, column: 16, scope: !31)
!35 = !DILocation(line: 9, column: 11, scope: !32)
!36 = !DILocation(line: 9, column: 22, scope: !31)
!37 = !DILocation(line: 10, column: 5, scope: !32)
!38 = !DILocation(line: 11, column: 10, scope: !25)
!39 = !DILocation(line: 12, column: 5, scope: !26)
!40 = !DILocation(line: 12, column: 12, scope: !26)
!41 = !DILocation(line: 12, column: 16, scope: !26)
!42 = !DILocation(line: 12, column: 14, scope: !26)
!43 = !DILocation(line: 13, column: 9, scope: !44)
!44 = distinct !DILexicalBlock(scope: !26, file: !1, line: 12, column: 19)
!45 = !DILocation(line: 14, column: 9, scope: !44)
!46 = !DILocation(line: 15, column: 9, scope: !44)
!47 = distinct !{!47, !39, !48}
!48 = !DILocation(line: 16, column: 5, scope: !26)
!49 = distinct !{!49, !23, !50}
!50 = !DILocation(line: 17, column: 3, scope: !10)
!51 = !DILocation(line: 18, column: 10, scope: !10)
!52 = !DILocation(line: 18, column: 3, scope: !10)
!53 = distinct !DISubprogram(name: "main", scope: !1, file: !1, line: 21, type: !54, scopeLine: 22, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !0, retainedNodes: !14)
!54 = !DISubroutineType(types: !55)
!55 = !{!13}
!56 = !DILocalVariable(name: "tmp_2", scope: !53, file: !1, line: 23, type: !13)
!57 = !DILocation(line: 23, column: 7, scope: !53)
!58 = !DILocalVariable(name: "tmp", scope: !53, file: !1, line: 24, type: !13)
!59 = !DILocation(line: 24, column: 7, scope: !53)
!60 = !DILocalVariable(name: "tmp_0", scope: !53, file: !1, line: 25, type: !13)
!61 = !DILocation(line: 25, column: 7, scope: !53)
!62 = !DILocalVariable(name: "tmp_1", scope: !53, file: !1, line: 26, type: !13)
!63 = !DILocation(line: 26, column: 7, scope: !53)
!64 = !DILocation(line: 27, column: 9, scope: !53)
!65 = !DILocation(line: 27, column: 7, scope: !53)
!66 = !DILocation(line: 28, column: 11, scope: !53)
!67 = !DILocation(line: 28, column: 9, scope: !53)
!68 = !DILocation(line: 29, column: 11, scope: !53)
!69 = !DILocation(line: 29, column: 9, scope: !53)
!70 = !DILocation(line: 30, column: 20, scope: !53)
!71 = !DILocation(line: 30, column: 26, scope: !53)
!72 = !DILocation(line: 30, column: 32, scope: !53)
!73 = !DILocation(line: 30, column: 11, scope: !53)
!74 = !DILocation(line: 30, column: 9, scope: !53)
!75 = !DILocation(line: 31, column: 10, scope: !53)
!76 = !DILocation(line: 31, column: 3, scope: !53)
