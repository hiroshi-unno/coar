; ModuleID = 'RecursiveMultiplication_true-termination_Ptr2Arr.c'
source_filename = "RecursiveMultiplication_true-termination_Ptr2Arr.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @mult(i32 noundef %0, i32 noundef %1) #0 !dbg !10 {
  %3 = alloca i32, align 4
  %4 = alloca i32, align 4
  %5 = alloca i32, align 4
  store i32 %0, ptr %4, align 4
    #dbg_declare(ptr %4, !15, !DIExpression(), !16)
  store i32 %1, ptr %5, align 4
    #dbg_declare(ptr %5, !17, !DIExpression(), !18)
  %6 = load i32, ptr %5, align 4, !dbg !19
  %7 = icmp slt i32 %6, 0, !dbg !21
  br i1 %7, label %8, label %14, !dbg !22

8:                                                ; preds = %2
  %9 = load i32, ptr %4, align 4, !dbg !23
  %10 = load i32, ptr %5, align 4, !dbg !25
  %11 = sub nsw i32 0, %10, !dbg !26
  %12 = call i32 @mult(i32 noundef %9, i32 noundef %11), !dbg !27
  %13 = mul nsw i32 -1, %12, !dbg !28
  store i32 %13, ptr %3, align 4, !dbg !29
  br label %25, !dbg !29

14:                                               ; preds = %2
  %15 = load i32, ptr %5, align 4, !dbg !30
  %16 = icmp eq i32 %15, 0, !dbg !32
  br i1 %16, label %17, label %18, !dbg !33

17:                                               ; preds = %14
  store i32 0, ptr %3, align 4, !dbg !34
  br label %25, !dbg !34

18:                                               ; preds = %14
  %19 = load i32, ptr %4, align 4, !dbg !36
  %20 = load i32, ptr %4, align 4, !dbg !37
  %21 = load i32, ptr %5, align 4, !dbg !38
  %22 = sub nsw i32 %21, 1, !dbg !39
  %23 = call i32 @mult(i32 noundef %20, i32 noundef %22), !dbg !40
  %24 = add nsw i32 %19, %23, !dbg !41
  store i32 %24, ptr %3, align 4, !dbg !42
  br label %25, !dbg !42

25:                                               ; preds = %18, %17, %8
  %26 = load i32, ptr %3, align 4, !dbg !43
  ret i32 %26, !dbg !43
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !44 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  %4 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !47, !DIExpression(), !48)
  %5 = call i32 @__VERIFIER_nondet_int(), !dbg !49
  store i32 %5, ptr %2, align 4, !dbg !48
    #dbg_declare(ptr %3, !50, !DIExpression(), !51)
  %6 = call i32 @__VERIFIER_nondet_int(), !dbg !52
  store i32 %6, ptr %3, align 4, !dbg !51
    #dbg_declare(ptr %4, !53, !DIExpression(), !54)
  %7 = load i32, ptr %2, align 4, !dbg !55
  %8 = load i32, ptr %3, align 4, !dbg !56
  %9 = call i32 @mult(i32 noundef %7, i32 noundef %8), !dbg !57
  store i32 %9, ptr %4, align 4, !dbg !54
  ret i32 0, !dbg !58
}

declare i32 @__VERIFIER_nondet_int() #1

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.dbg.cu = !{!0}
!llvm.module.flags = !{!2, !3, !4, !5, !6, !7, !8}
!llvm.ident = !{!9}

!0 = distinct !DICompileUnit(language: DW_LANG_C11, file: !1, producer: "clang version 19.1.7 (/home/runner/work/llvm-project/llvm-project/clang cd708029e0b2869e80abe31ddb175f7c35361f90)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, splitDebugInlining: false, nameTableKind: None)
!1 = !DIFile(filename: "RecursiveMultiplication_true-termination_Ptr2Arr.c", directory: "/runs/direct/C/tc0668", checksumkind: CSK_MD5, checksum: "5ccc405a482d9bbde7fd876d3a186e28")
!2 = !{i32 7, !"Dwarf Version", i32 5}
!3 = !{i32 2, !"Debug Info Version", i32 3}
!4 = !{i32 1, !"wchar_size", i32 4}
!5 = !{i32 8, !"PIC Level", i32 2}
!6 = !{i32 7, !"PIE Level", i32 2}
!7 = !{i32 7, !"uwtable", i32 2}
!8 = !{i32 7, !"frame-pointer", i32 2}
!9 = !{!"clang version 19.1.7 (/home/runner/work/llvm-project/llvm-project/clang cd708029e0b2869e80abe31ddb175f7c35361f90)"}
!10 = distinct !DISubprogram(name: "mult", scope: !1, file: !1, line: 12, type: !11, scopeLine: 12, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !0, retainedNodes: !14)
!11 = !DISubroutineType(types: !12)
!12 = !{!13, !13, !13}
!13 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!14 = !{}
!15 = !DILocalVariable(name: "n", arg: 1, scope: !10, file: !1, line: 12, type: !13)
!16 = !DILocation(line: 12, column: 14, scope: !10)
!17 = !DILocalVariable(name: "m", arg: 2, scope: !10, file: !1, line: 12, type: !13)
!18 = !DILocation(line: 12, column: 21, scope: !10)
!19 = !DILocation(line: 13, column: 9, scope: !20)
!20 = distinct !DILexicalBlock(scope: !10, file: !1, line: 13, column: 9)
!21 = !DILocation(line: 13, column: 11, scope: !20)
!22 = !DILocation(line: 13, column: 9, scope: !10)
!23 = !DILocation(line: 14, column: 26, scope: !24)
!24 = distinct !DILexicalBlock(scope: !20, file: !1, line: 13, column: 16)
!25 = !DILocation(line: 14, column: 30, scope: !24)
!26 = !DILocation(line: 14, column: 29, scope: !24)
!27 = !DILocation(line: 14, column: 21, scope: !24)
!28 = !DILocation(line: 14, column: 19, scope: !24)
!29 = !DILocation(line: 14, column: 9, scope: !24)
!30 = !DILocation(line: 16, column: 9, scope: !31)
!31 = distinct !DILexicalBlock(scope: !10, file: !1, line: 16, column: 9)
!32 = !DILocation(line: 16, column: 11, scope: !31)
!33 = !DILocation(line: 16, column: 9, scope: !10)
!34 = !DILocation(line: 17, column: 9, scope: !35)
!35 = distinct !DILexicalBlock(scope: !31, file: !1, line: 16, column: 17)
!36 = !DILocation(line: 19, column: 12, scope: !10)
!37 = !DILocation(line: 19, column: 21, scope: !10)
!38 = !DILocation(line: 19, column: 24, scope: !10)
!39 = !DILocation(line: 19, column: 26, scope: !10)
!40 = !DILocation(line: 19, column: 16, scope: !10)
!41 = !DILocation(line: 19, column: 14, scope: !10)
!42 = !DILocation(line: 19, column: 5, scope: !10)
!43 = !DILocation(line: 20, column: 1, scope: !10)
!44 = distinct !DISubprogram(name: "main", scope: !1, file: !1, line: 22, type: !45, scopeLine: 22, spFlags: DISPFlagDefinition, unit: !0, retainedNodes: !14)
!45 = !DISubroutineType(types: !46)
!46 = !{!13}
!47 = !DILocalVariable(name: "m", scope: !44, file: !1, line: 23, type: !13)
!48 = !DILocation(line: 23, column: 9, scope: !44)
!49 = !DILocation(line: 23, column: 13, scope: !44)
!50 = !DILocalVariable(name: "n", scope: !44, file: !1, line: 24, type: !13)
!51 = !DILocation(line: 24, column: 9, scope: !44)
!52 = !DILocation(line: 24, column: 13, scope: !44)
!53 = !DILocalVariable(name: "res", scope: !44, file: !1, line: 25, type: !13)
!54 = !DILocation(line: 25, column: 9, scope: !44)
!55 = !DILocation(line: 25, column: 20, scope: !44)
!56 = !DILocation(line: 25, column: 23, scope: !44)
!57 = !DILocation(line: 25, column: 15, scope: !44)
!58 = !DILocation(line: 26, column: 5, scope: !44)
