; ModuleID = 'float_havoc_call_safe_true.c'
source_filename = "float_havoc_call_safe_true.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

@.str = private unnamed_addr constant [2 x i8] c"0\00", align 1, !dbg !0
@.str.1 = private unnamed_addr constant [4 x i8] c"t.c\00", align 1, !dbg !7
@.str.2 = private unnamed_addr constant [12 x i8] c"reach_error\00", align 1, !dbg !12

; Function Attrs: noinline nounwind uwtable
define dso_local void @reach_error() #0 !dbg !27 {
  call void @__assert_fail(ptr noundef @.str, ptr noundef @.str.1, i32 noundef 3, ptr noundef @.str.2) #3, !dbg !30
  unreachable, !dbg !30
}

; Function Attrs: nocallback noreturn nounwind
declare void @__assert_fail(ptr noundef, ptr noundef, i32 noundef, ptr noundef) #1

; Function Attrs: noinline nounwind uwtable
define dso_local double @half(double noundef %0) #0 !dbg !31 {
  %2 = alloca double, align 8
  store double %0, ptr %2, align 8
    #dbg_declare(ptr %2, !36, !DIExpression(), !37)
  %3 = load double, ptr %2, align 8, !dbg !38
  %4 = fdiv double %3, 2.000000e+00, !dbg !39
  ret double %4, !dbg !40
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !41 {
  %1 = alloca i32, align 4
  %2 = alloca double, align 8
  %3 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !45, !DIExpression(), !46)
  %4 = call double @__VERIFIER_nondet_double(), !dbg !47
  store double %4, ptr %2, align 8, !dbg !46
    #dbg_declare(ptr %3, !48, !DIExpression(), !49)
  store i32 0, ptr %3, align 4, !dbg !49
  br label %5, !dbg !50

5:                                                ; preds = %8, %0
  %6 = load i32, ptr %3, align 4, !dbg !51
  %7 = icmp slt i32 %6, 5, !dbg !52
  br i1 %7, label %8, label %13, !dbg !50

8:                                                ; preds = %5
  %9 = load double, ptr %2, align 8, !dbg !53
  %10 = call double @half(double noundef %9), !dbg !55
  store double %10, ptr %2, align 8, !dbg !56
  %11 = load i32, ptr %3, align 4, !dbg !57
  %12 = add nsw i32 %11, 1, !dbg !57
  store i32 %12, ptr %3, align 4, !dbg !57
  br label %5, !dbg !50, !llvm.loop !58

13:                                               ; preds = %5
  %14 = load i32, ptr %3, align 4, !dbg !60
  %15 = icmp ne i32 %14, 5, !dbg !62
  br i1 %15, label %16, label %17, !dbg !63

16:                                               ; preds = %13
  call void @reach_error(), !dbg !64
  br label %17, !dbg !64

17:                                               ; preds = %16, %13
  ret i32 0, !dbg !65
}

declare double @__VERIFIER_nondet_double() #2

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nocallback noreturn nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { nocallback noreturn nounwind }

!llvm.dbg.cu = !{!17}
!llvm.module.flags = !{!19, !20, !21, !22, !23, !24, !25}
!llvm.ident = !{!26}

!0 = !DIGlobalVariableExpression(var: !1, expr: !DIExpression())
!1 = distinct !DIGlobalVariable(scope: null, file: !2, line: 3, type: !3, isLocal: true, isDefinition: true)
!2 = !DIFile(filename: "float_havoc_call_safe_true.c", directory: ".", checksumkind: CSK_MD5, checksum: "2c94018a85ff6f0741f6cae56f53c978")
!3 = !DICompositeType(tag: DW_TAG_array_type, baseType: !4, size: 16, elements: !5)
!4 = !DIBasicType(name: "char", size: 8, encoding: DW_ATE_signed_char)
!5 = !{!6}
!6 = !DISubrange(count: 2)
!7 = !DIGlobalVariableExpression(var: !8, expr: !DIExpression())
!8 = distinct !DIGlobalVariable(scope: null, file: !2, line: 3, type: !9, isLocal: true, isDefinition: true)
!9 = !DICompositeType(tag: DW_TAG_array_type, baseType: !4, size: 32, elements: !10)
!10 = !{!11}
!11 = !DISubrange(count: 4)
!12 = !DIGlobalVariableExpression(var: !13, expr: !DIExpression())
!13 = distinct !DIGlobalVariable(scope: null, file: !2, line: 3, type: !14, isLocal: true, isDefinition: true)
!14 = !DICompositeType(tag: DW_TAG_array_type, baseType: !4, size: 96, elements: !15)
!15 = !{!16}
!16 = !DISubrange(count: 12)
!17 = distinct !DICompileUnit(language: DW_LANG_C11, file: !2, producer: "Ubuntu clang version 19.1.1 (1ubuntu1~24.04.2)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, globals: !18, splitDebugInlining: false, nameTableKind: None)
!18 = !{!0, !7, !12}
!19 = !{i32 7, !"Dwarf Version", i32 5}
!20 = !{i32 2, !"Debug Info Version", i32 3}
!21 = !{i32 1, !"wchar_size", i32 4}
!22 = !{i32 8, !"PIC Level", i32 2}
!23 = !{i32 7, !"PIE Level", i32 2}
!24 = !{i32 7, !"uwtable", i32 2}
!25 = !{i32 7, !"frame-pointer", i32 2}
!26 = !{!"Ubuntu clang version 19.1.1 (1ubuntu1~24.04.2)"}
!27 = distinct !DISubprogram(name: "reach_error", scope: !2, file: !2, line: 3, type: !28, scopeLine: 3, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !17)
!28 = !DISubroutineType(types: !29)
!29 = !{null}
!30 = !DILocation(line: 3, column: 26, scope: !27)
!31 = distinct !DISubprogram(name: "half", scope: !2, file: !2, line: 8, type: !32, scopeLine: 8, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !17, retainedNodes: !35)
!32 = !DISubroutineType(types: !33)
!33 = !{!34, !34}
!34 = !DIBasicType(name: "double", size: 64, encoding: DW_ATE_float)
!35 = !{}
!36 = !DILocalVariable(name: "x", arg: 1, scope: !31, file: !2, line: 8, type: !34)
!37 = !DILocation(line: 8, column: 20, scope: !31)
!38 = !DILocation(line: 8, column: 32, scope: !31)
!39 = !DILocation(line: 8, column: 34, scope: !31)
!40 = !DILocation(line: 8, column: 25, scope: !31)
!41 = distinct !DISubprogram(name: "main", scope: !2, file: !2, line: 9, type: !42, scopeLine: 9, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !17, retainedNodes: !35)
!42 = !DISubroutineType(types: !43)
!43 = !{!44}
!44 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!45 = !DILocalVariable(name: "s", scope: !41, file: !2, line: 9, type: !34)
!46 = !DILocation(line: 9, column: 25, scope: !41)
!47 = !DILocation(line: 9, column: 29, scope: !41)
!48 = !DILocalVariable(name: "n", scope: !41, file: !2, line: 9, type: !44)
!49 = !DILocation(line: 9, column: 61, scope: !41)
!50 = !DILocation(line: 9, column: 68, scope: !41)
!51 = !DILocation(line: 9, column: 75, scope: !41)
!52 = !DILocation(line: 9, column: 77, scope: !41)
!53 = !DILocation(line: 9, column: 93, scope: !54)
!54 = distinct !DILexicalBlock(scope: !41, file: !2, line: 9, column: 82)
!55 = !DILocation(line: 9, column: 88, scope: !54)
!56 = !DILocation(line: 9, column: 86, scope: !54)
!57 = !DILocation(line: 9, column: 98, scope: !54)
!58 = distinct !{!58, !50, !59}
!59 = !DILocation(line: 9, column: 102, scope: !41)
!60 = !DILocation(line: 9, column: 108, scope: !61)
!61 = distinct !DILexicalBlock(scope: !41, file: !2, line: 9, column: 108)
!62 = !DILocation(line: 9, column: 110, scope: !61)
!63 = !DILocation(line: 9, column: 108, scope: !41)
!64 = !DILocation(line: 9, column: 116, scope: !61)
!65 = !DILocation(line: 9, column: 131, scope: !41)
