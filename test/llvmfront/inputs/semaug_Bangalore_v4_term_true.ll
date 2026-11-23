; ModuleID = 'Bangalore_v4_Ptr2Arr_SemanticAugmentor.c'
source_filename = "Bangalore_v4_Ptr2Arr_SemanticAugmentor.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

; Function Attrs: noinline nounwind uwtable
define dso_local i64 @wrap_around(i64 noundef %0, i64 noundef %1, i64 noundef %2) #0 !dbg !10 {
  %4 = alloca i64, align 8
  %5 = alloca i64, align 8
  %6 = alloca i64, align 8
  %7 = alloca i64, align 8
  %8 = alloca i64, align 8
  store i64 %0, ptr %5, align 8
    #dbg_declare(ptr %5, !15, !DIExpression(), !16)
  store i64 %1, ptr %6, align 8
    #dbg_declare(ptr %6, !17, !DIExpression(), !18)
  store i64 %2, ptr %7, align 8
    #dbg_declare(ptr %7, !19, !DIExpression(), !20)
    #dbg_declare(ptr %8, !21, !DIExpression(), !22)
  %9 = load i64, ptr %7, align 8, !dbg !23
  %10 = load i64, ptr %6, align 8, !dbg !24
  %11 = sub nsw i64 %9, %10, !dbg !25
  %12 = add nsw i64 %11, 1, !dbg !26
  store i64 %12, ptr %8, align 8, !dbg !22
  %13 = load i64, ptr %5, align 8, !dbg !27
  %14 = load i64, ptr %7, align 8, !dbg !29
  %15 = icmp sgt i64 %13, %14, !dbg !30
  br i1 %15, label %16, label %25, !dbg !31

16:                                               ; preds = %3
  %17 = load i64, ptr %6, align 8, !dbg !32
  %18 = load i64, ptr %5, align 8, !dbg !34
  %19 = load i64, ptr %7, align 8, !dbg !35
  %20 = sub nsw i64 %18, %19, !dbg !36
  %21 = sub nsw i64 %20, 1, !dbg !37
  %22 = load i64, ptr %8, align 8, !dbg !38
  %23 = srem i64 %21, %22, !dbg !39
  %24 = add nsw i64 %17, %23, !dbg !40
  store i64 %24, ptr %4, align 8, !dbg !41
  br label %41, !dbg !41

25:                                               ; preds = %3
  %26 = load i64, ptr %5, align 8, !dbg !42
  %27 = load i64, ptr %6, align 8, !dbg !44
  %28 = icmp slt i64 %26, %27, !dbg !45
  br i1 %28, label %29, label %38, !dbg !46

29:                                               ; preds = %25
  %30 = load i64, ptr %7, align 8, !dbg !47
  %31 = load i64, ptr %6, align 8, !dbg !49
  %32 = load i64, ptr %5, align 8, !dbg !50
  %33 = sub nsw i64 %31, %32, !dbg !51
  %34 = sub nsw i64 %33, 1, !dbg !52
  %35 = load i64, ptr %8, align 8, !dbg !53
  %36 = srem i64 %34, %35, !dbg !54
  %37 = sub nsw i64 %30, %36, !dbg !55
  store i64 %37, ptr %4, align 8, !dbg !56
  br label %41, !dbg !56

38:                                               ; preds = %25
  br label %39

39:                                               ; preds = %38
  %40 = load i64, ptr %5, align 8, !dbg !57
  store i64 %40, ptr %4, align 8, !dbg !58
  br label %41, !dbg !58

41:                                               ; preds = %39, %29, %16
  %42 = load i64, ptr %4, align 8, !dbg !59
  ret i64 %42, !dbg !59
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !60 {
  %1 = alloca i32, align 4
  %2 = alloca i64, align 8
  %3 = alloca i64, align 8
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !64, !DIExpression(), !65)
    #dbg_declare(ptr %3, !66, !DIExpression(), !67)
  %4 = call i64 @__VERIFIER_nondet_int(), !dbg !68
  store i64 %4, ptr %2, align 8, !dbg !69
  %5 = call i64 @__VERIFIER_nondet_int(), !dbg !70
  store i64 %5, ptr %3, align 8, !dbg !71
  %6 = load i64, ptr %3, align 8, !dbg !72
  %7 = load i64, ptr %2, align 8, !dbg !74
  %8 = icmp sgt i64 %6, %7, !dbg !75
  br i1 %8, label %9, label %19, !dbg !76

9:                                                ; preds = %0
  br label %10, !dbg !77

10:                                               ; preds = %13, %9
  %11 = load i64, ptr %2, align 8, !dbg !79
  %12 = icmp sge i64 %11, 0, !dbg !80
  br i1 %12, label %13, label %18, !dbg !77

13:                                               ; preds = %10
  %14 = load i64, ptr %2, align 8, !dbg !81
  %15 = load i64, ptr %3, align 8, !dbg !83
  %16 = sub nsw i64 %14, %15, !dbg !84
  %17 = call i64 @wrap_around(i64 noundef %16, i64 noundef -2147483648, i64 noundef 2147483647), !dbg !85
  store i64 %17, ptr %2, align 8, !dbg !86
  br label %10, !dbg !77, !llvm.loop !87

18:                                               ; preds = %10
  br label %19, !dbg !89

19:                                               ; preds = %18, %0
  ret i32 0, !dbg !90
}

declare i64 @__VERIFIER_nondet_int() #1

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.dbg.cu = !{!0}
!llvm.module.flags = !{!2, !3, !4, !5, !6, !7, !8}
!llvm.ident = !{!9}

!0 = distinct !DICompileUnit(language: DW_LANG_C11, file: !1, producer: "clang version 19.1.7 (/home/runner/work/llvm-project/llvm-project/clang cd708029e0b2869e80abe31ddb175f7c35361f90)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, splitDebugInlining: false, nameTableKind: None)
!1 = !DIFile(filename: "Bangalore_v4_Ptr2Arr_SemanticAugmentor.c", directory: "/runs/direct/C_Mod/st0497", checksumkind: CSK_MD5, checksum: "176751fa39ecfd25eaf57f2f9953569a")
!2 = !{i32 7, !"Dwarf Version", i32 5}
!3 = !{i32 2, !"Debug Info Version", i32 3}
!4 = !{i32 1, !"wchar_size", i32 4}
!5 = !{i32 8, !"PIC Level", i32 2}
!6 = !{i32 7, !"PIE Level", i32 2}
!7 = !{i32 7, !"uwtable", i32 2}
!8 = !{i32 7, !"frame-pointer", i32 2}
!9 = !{!"clang version 19.1.7 (/home/runner/work/llvm-project/llvm-project/clang cd708029e0b2869e80abe31ddb175f7c35361f90)"}
!10 = distinct !DISubprogram(name: "wrap_around", scope: !1, file: !1, line: 12, type: !11, scopeLine: 12, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !0, retainedNodes: !14)
!11 = !DISubroutineType(types: !12)
!12 = !{!13, !13, !13, !13}
!13 = !DIBasicType(name: "long long", size: 64, encoding: DW_ATE_signed)
!14 = !{}
!15 = !DILocalVariable(name: "value", arg: 1, scope: !10, file: !1, line: 12, type: !13)
!16 = !DILocation(line: 12, column: 33, scope: !10)
!17 = !DILocalVariable(name: "lower_bound", arg: 2, scope: !10, file: !1, line: 12, type: !13)
!18 = !DILocation(line: 12, column: 50, scope: !10)
!19 = !DILocalVariable(name: "upper_bound", arg: 3, scope: !10, file: !1, line: 12, type: !13)
!20 = !DILocation(line: 12, column: 73, scope: !10)
!21 = !DILocalVariable(name: "range", scope: !10, file: !1, line: 13, type: !13)
!22 = !DILocation(line: 13, column: 15, scope: !10)
!23 = !DILocation(line: 13, column: 23, scope: !10)
!24 = !DILocation(line: 13, column: 37, scope: !10)
!25 = !DILocation(line: 13, column: 35, scope: !10)
!26 = !DILocation(line: 13, column: 49, scope: !10)
!27 = !DILocation(line: 14, column: 9, scope: !28)
!28 = distinct !DILexicalBlock(scope: !10, file: !1, line: 14, column: 9)
!29 = !DILocation(line: 14, column: 17, scope: !28)
!30 = !DILocation(line: 14, column: 15, scope: !28)
!31 = !DILocation(line: 14, column: 9, scope: !10)
!32 = !DILocation(line: 15, column: 16, scope: !33)
!33 = distinct !DILexicalBlock(scope: !28, file: !1, line: 14, column: 30)
!34 = !DILocation(line: 15, column: 31, scope: !33)
!35 = !DILocation(line: 15, column: 39, scope: !33)
!36 = !DILocation(line: 15, column: 37, scope: !33)
!37 = !DILocation(line: 15, column: 51, scope: !33)
!38 = !DILocation(line: 15, column: 58, scope: !33)
!39 = !DILocation(line: 15, column: 56, scope: !33)
!40 = !DILocation(line: 15, column: 28, scope: !33)
!41 = !DILocation(line: 15, column: 9, scope: !33)
!42 = !DILocation(line: 17, column: 14, scope: !43)
!43 = distinct !DILexicalBlock(scope: !28, file: !1, line: 17, column: 14)
!44 = !DILocation(line: 17, column: 22, scope: !43)
!45 = !DILocation(line: 17, column: 20, scope: !43)
!46 = !DILocation(line: 17, column: 14, scope: !28)
!47 = !DILocation(line: 18, column: 16, scope: !48)
!48 = distinct !DILexicalBlock(scope: !43, file: !1, line: 17, column: 35)
!49 = !DILocation(line: 18, column: 31, scope: !48)
!50 = !DILocation(line: 18, column: 45, scope: !48)
!51 = !DILocation(line: 18, column: 43, scope: !48)
!52 = !DILocation(line: 18, column: 51, scope: !48)
!53 = !DILocation(line: 18, column: 58, scope: !48)
!54 = !DILocation(line: 18, column: 56, scope: !48)
!55 = !DILocation(line: 18, column: 28, scope: !48)
!56 = !DILocation(line: 18, column: 9, scope: !48)
!57 = !DILocation(line: 20, column: 12, scope: !10)
!58 = !DILocation(line: 20, column: 5, scope: !10)
!59 = !DILocation(line: 21, column: 1, scope: !10)
!60 = distinct !DISubprogram(name: "main", scope: !1, file: !1, line: 22, type: !61, scopeLine: 23, spFlags: DISPFlagDefinition, unit: !0, retainedNodes: !14)
!61 = !DISubroutineType(types: !62)
!62 = !{!63}
!63 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!64 = !DILocalVariable(name: "x", scope: !60, file: !1, line: 24, type: !13)
!65 = !DILocation(line: 24, column: 15, scope: !60)
!66 = !DILocalVariable(name: "y", scope: !60, file: !1, line: 25, type: !13)
!67 = !DILocation(line: 25, column: 15, scope: !60)
!68 = !DILocation(line: 26, column: 9, scope: !60)
!69 = !DILocation(line: 26, column: 7, scope: !60)
!70 = !DILocation(line: 27, column: 9, scope: !60)
!71 = !DILocation(line: 27, column: 7, scope: !60)
!72 = !DILocation(line: 28, column: 6, scope: !73)
!73 = distinct !DILexicalBlock(scope: !60, file: !1, line: 28, column: 6)
!74 = !DILocation(line: 28, column: 10, scope: !73)
!75 = !DILocation(line: 28, column: 8, scope: !73)
!76 = !DILocation(line: 28, column: 6, scope: !60)
!77 = !DILocation(line: 29, column: 6, scope: !78)
!78 = distinct !DILexicalBlock(scope: !73, file: !1, line: 28, column: 13)
!79 = !DILocation(line: 29, column: 13, scope: !78)
!80 = !DILocation(line: 29, column: 15, scope: !78)
!81 = !DILocation(line: 30, column: 23, scope: !82)
!82 = distinct !DILexicalBlock(scope: !78, file: !1, line: 29, column: 21)
!83 = !DILocation(line: 30, column: 27, scope: !82)
!84 = !DILocation(line: 30, column: 25, scope: !82)
!85 = !DILocation(line: 30, column: 11, scope: !82)
!86 = !DILocation(line: 30, column: 9, scope: !82)
!87 = distinct !{!87, !77, !88}
!88 = !DILocation(line: 31, column: 6, scope: !78)
!89 = !DILocation(line: 32, column: 2, scope: !78)
!90 = !DILocation(line: 33, column: 2, scope: !60)
