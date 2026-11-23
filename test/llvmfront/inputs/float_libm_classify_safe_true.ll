; ModuleID = 'float_libm_classify_safe_true.c'
source_filename = "float_libm_classify_safe_true.c"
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
define dso_local i32 @main() #0 !dbg !31 {
  %1 = alloca i32, align 4
  %2 = alloca double, align 8
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !36, !DIExpression(), !38)
  %3 = call double @__VERIFIER_nondet_double(), !dbg !39
  store double %3, ptr %2, align 8, !dbg !38
  %4 = load double, ptr %2, align 8, !dbg !40
  %5 = load double, ptr %2, align 8, !dbg !42
  %6 = fcmp une double %4, %5, !dbg !43
  %7 = zext i1 %6 to i32, !dbg !43
  %8 = load double, ptr %2, align 8, !dbg !44
  %9 = call i32 @__isnan(double noundef %8), !dbg !45
  %10 = icmp eq i32 %9, 1, !dbg !46
  %11 = zext i1 %10 to i32, !dbg !46
  %12 = icmp ne i32 %7, %11, !dbg !47
  br i1 %12, label %13, label %14, !dbg !48

13:                                               ; preds = %0
  call void @reach_error(), !dbg !49
  br label %14, !dbg !49

14:                                               ; preds = %13, %0
  %15 = load double, ptr %2, align 8, !dbg !50
  %16 = fcmp olt double %15, 0.000000e+00, !dbg !52
  br i1 %16, label %17, label %26, !dbg !53

17:                                               ; preds = %14
  %18 = load double, ptr %2, align 8, !dbg !54
  %19 = call i32 @__isinf(double noundef %18), !dbg !55
  %20 = icmp ne i32 %19, 0, !dbg !55
  br i1 %20, label %21, label %26, !dbg !56

21:                                               ; preds = %17
  %22 = load double, ptr %2, align 8, !dbg !57
  %23 = call i32 @__isinf(double noundef %22), !dbg !58
  %24 = icmp ne i32 %23, -1, !dbg !59
  br i1 %24, label %25, label %26, !dbg !60

25:                                               ; preds = %21
  call void @reach_error(), !dbg !61
  br label %26, !dbg !61

26:                                               ; preds = %25, %21, %17, %14
  %27 = load double, ptr %2, align 8, !dbg !62
  %28 = fcmp oeq double %27, 0.000000e+00, !dbg !64
  br i1 %28, label %29, label %34, !dbg !65

29:                                               ; preds = %26
  %30 = load double, ptr %2, align 8, !dbg !66
  %31 = call i32 @__fpclassify(double noundef %30), !dbg !67
  %32 = icmp ne i32 %31, 2, !dbg !68
  br i1 %32, label %33, label %34, !dbg !69

33:                                               ; preds = %29
  call void @reach_error(), !dbg !70
  br label %34, !dbg !70

34:                                               ; preds = %33, %29, %26
  ret i32 0, !dbg !71
}

declare double @__VERIFIER_nondet_double() #2

declare i32 @__isnan(double noundef) #2

declare i32 @__isinf(double noundef) #2

declare i32 @__fpclassify(double noundef) #2

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nocallback noreturn nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { nocallback noreturn nounwind }

!llvm.dbg.cu = !{!17}
!llvm.module.flags = !{!19, !20, !21, !22, !23, !24, !25}
!llvm.ident = !{!26}

!0 = !DIGlobalVariableExpression(var: !1, expr: !DIExpression())
!1 = distinct !DIGlobalVariable(scope: null, file: !2, line: 3, type: !3, isLocal: true, isDefinition: true)
!2 = !DIFile(filename: "float_libm_classify_safe_true.c", directory: ".", checksumkind: CSK_MD5, checksum: "ba2e3649c724e376321d5ed9a30347a7")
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
!31 = distinct !DISubprogram(name: "main", scope: !2, file: !2, line: 8, type: !32, scopeLine: 8, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !17, retainedNodes: !35)
!32 = !DISubroutineType(types: !33)
!33 = !{!34}
!34 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!35 = !{}
!36 = !DILocalVariable(name: "x", scope: !31, file: !2, line: 9, type: !37)
!37 = !DIBasicType(name: "double", size: 64, encoding: DW_ATE_float)
!38 = !DILocation(line: 9, column: 10, scope: !31)
!39 = !DILocation(line: 9, column: 14, scope: !31)
!40 = !DILocation(line: 10, column: 8, scope: !41)
!41 = distinct !DILexicalBlock(scope: !31, file: !2, line: 10, column: 7)
!42 = !DILocation(line: 10, column: 13, scope: !41)
!43 = !DILocation(line: 10, column: 10, scope: !41)
!44 = !DILocation(line: 10, column: 28, scope: !41)
!45 = !DILocation(line: 10, column: 20, scope: !41)
!46 = !DILocation(line: 10, column: 31, scope: !41)
!47 = !DILocation(line: 10, column: 16, scope: !41)
!48 = !DILocation(line: 10, column: 7, scope: !31)
!49 = !DILocation(line: 10, column: 38, scope: !41)
!50 = !DILocation(line: 11, column: 7, scope: !51)
!51 = distinct !DILexicalBlock(scope: !31, file: !2, line: 11, column: 7)
!52 = !DILocation(line: 11, column: 9, scope: !51)
!53 = !DILocation(line: 11, column: 15, scope: !51)
!54 = !DILocation(line: 11, column: 26, scope: !51)
!55 = !DILocation(line: 11, column: 18, scope: !51)
!56 = !DILocation(line: 11, column: 29, scope: !51)
!57 = !DILocation(line: 11, column: 40, scope: !51)
!58 = !DILocation(line: 11, column: 32, scope: !51)
!59 = !DILocation(line: 11, column: 43, scope: !51)
!60 = !DILocation(line: 11, column: 7, scope: !31)
!61 = !DILocation(line: 11, column: 50, scope: !51)
!62 = !DILocation(line: 12, column: 7, scope: !63)
!63 = distinct !DILexicalBlock(scope: !31, file: !2, line: 12, column: 7)
!64 = !DILocation(line: 12, column: 9, scope: !63)
!65 = !DILocation(line: 12, column: 16, scope: !63)
!66 = !DILocation(line: 12, column: 32, scope: !63)
!67 = !DILocation(line: 12, column: 19, scope: !63)
!68 = !DILocation(line: 12, column: 35, scope: !63)
!69 = !DILocation(line: 12, column: 7, scope: !31)
!70 = !DILocation(line: 12, column: 41, scope: !63)
!71 = !DILocation(line: 13, column: 3, scope: !31)
