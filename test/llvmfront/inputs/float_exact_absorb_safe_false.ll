; ModuleID = 'float_exact_absorb_safe_false.c'
source_filename = "float_exact_absorb_safe_false.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

@.str = private unnamed_addr constant [2 x i8] c"0\00", align 1, !dbg !0
@.str.1 = private unnamed_addr constant [4 x i8] c"t.c\00", align 1, !dbg !7
@.str.2 = private unnamed_addr constant [12 x i8] c"reach_error\00", align 1, !dbg !12

; Function Attrs: noinline nounwind uwtable
define dso_local void @reach_error() #0 !dbg !27 {
  call void @__assert_fail(ptr noundef @.str, ptr noundef @.str.1, i32 noundef 3, ptr noundef @.str.2) #2, !dbg !30
  unreachable, !dbg !30
}

; Function Attrs: nocallback noreturn nounwind
declare void @__assert_fail(ptr noundef, ptr noundef, i32 noundef, ptr noundef) #1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !31 {
  %1 = alloca i32, align 4
  %2 = alloca double, align 8
  %3 = alloca double, align 8
  %4 = alloca double, align 8
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !36, !DIExpression(), !38)
  store double 1.000000e+08, ptr %2, align 8, !dbg !38
    #dbg_declare(ptr %3, !39, !DIExpression(), !40)
  %5 = load double, ptr %2, align 8, !dbg !41
  %6 = fadd double %5, 1.000000e+00, !dbg !42
  store double %6, ptr %3, align 8, !dbg !40
    #dbg_declare(ptr %4, !43, !DIExpression(), !44)
  %7 = load double, ptr %3, align 8, !dbg !45
  %8 = load double, ptr %2, align 8, !dbg !46
  %9 = fsub double %7, %8, !dbg !47
  store double %9, ptr %4, align 8, !dbg !44
  %10 = load double, ptr %4, align 8, !dbg !48
  %11 = fcmp une double %10, 0.000000e+00, !dbg !50
  br i1 %11, label %12, label %13, !dbg !51

12:                                               ; preds = %0
  call void @reach_error(), !dbg !52
  br label %13, !dbg !52

13:                                               ; preds = %12, %0
  ret i32 0, !dbg !53
}

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nocallback noreturn nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { nocallback noreturn nounwind }

!llvm.dbg.cu = !{!17}
!llvm.module.flags = !{!19, !20, !21, !22, !23, !24, !25}
!llvm.ident = !{!26}

!0 = !DIGlobalVariableExpression(var: !1, expr: !DIExpression())
!1 = distinct !DIGlobalVariable(scope: null, file: !2, line: 3, type: !3, isLocal: true, isDefinition: true)
!2 = !DIFile(filename: "float_exact_absorb_safe_false.c", directory: ".", checksumkind: CSK_MD5, checksum: "a36ca4cbd667f2253b8a9b066ee1d4f8")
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
!36 = !DILocalVariable(name: "x", scope: !31, file: !2, line: 8, type: !37)
!37 = !DIBasicType(name: "double", size: 64, encoding: DW_ATE_float)
!38 = !DILocation(line: 8, column: 25, scope: !31)
!39 = !DILocalVariable(name: "y", scope: !31, file: !2, line: 8, type: !37)
!40 = !DILocation(line: 8, column: 41, scope: !31)
!41 = !DILocation(line: 8, column: 45, scope: !31)
!42 = !DILocation(line: 8, column: 47, scope: !31)
!43 = !DILocalVariable(name: "r", scope: !31, file: !2, line: 8, type: !37)
!44 = !DILocation(line: 8, column: 61, scope: !31)
!45 = !DILocation(line: 8, column: 65, scope: !31)
!46 = !DILocation(line: 8, column: 69, scope: !31)
!47 = !DILocation(line: 8, column: 67, scope: !31)
!48 = !DILocation(line: 8, column: 76, scope: !49)
!49 = distinct !DILexicalBlock(scope: !31, file: !2, line: 8, column: 76)
!50 = !DILocation(line: 8, column: 78, scope: !49)
!51 = !DILocation(line: 8, column: 76, scope: !31)
!52 = !DILocation(line: 8, column: 86, scope: !49)
!53 = !DILocation(line: 8, column: 101, scope: !31)
