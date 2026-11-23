; ModuleID = 'float_libm_tanhf_safe_true.c'
source_filename = "float_libm_tanhf_safe_true.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

@.str = private unnamed_addr constant [2 x i8] c"0\00", align 1, !dbg !0
@.str.1 = private unnamed_addr constant [4 x i8] c"t.c\00", align 1, !dbg !7
@.str.2 = private unnamed_addr constant [12 x i8] c"reach_error\00", align 1, !dbg !12

; Function Attrs: noinline nounwind uwtable
define dso_local void @reach_error() #0 !dbg !27 {
  call void @__assert_fail(ptr noundef @.str, ptr noundef @.str.1, i32 noundef 3, ptr noundef @.str.2) #4, !dbg !30
  unreachable, !dbg !30
}

; Function Attrs: nocallback noreturn nounwind
declare void @__assert_fail(ptr noundef, ptr noundef, i32 noundef, ptr noundef) #1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !31 {
  %1 = alloca i32, align 4
  %2 = alloca float, align 4
  %3 = alloca float, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !36, !DIExpression(), !38)
  %4 = call float @__VERIFIER_nondet_float(), !dbg !39
  store float %4, ptr %2, align 4, !dbg !38
  %5 = load float, ptr %2, align 4, !dbg !40
  %6 = load float, ptr %2, align 4, !dbg !42
  %7 = fcmp une float %5, %6, !dbg !43
  br i1 %7, label %8, label %9, !dbg !44

8:                                                ; preds = %0
  store i32 0, ptr %1, align 4, !dbg !45
  br label %19, !dbg !45

9:                                                ; preds = %0
    #dbg_declare(ptr %3, !46, !DIExpression(), !47)
  %10 = load float, ptr %2, align 4, !dbg !48
  %11 = call float @tanhf(float noundef %10) #5, !dbg !49
  store float %11, ptr %3, align 4, !dbg !47
  %12 = load float, ptr %3, align 4, !dbg !50
  %13 = fcmp oge float %12, -1.000000e+00, !dbg !52
  br i1 %13, label %14, label %17, !dbg !53

14:                                               ; preds = %9
  %15 = load float, ptr %3, align 4, !dbg !54
  %16 = fcmp ole float %15, 1.000000e+00, !dbg !55
  br i1 %16, label %18, label %17, !dbg !56

17:                                               ; preds = %14, %9
  call void @reach_error(), !dbg !57
  br label %18, !dbg !57

18:                                               ; preds = %17, %14
  store i32 0, ptr %1, align 4, !dbg !58
  br label %19, !dbg !58

19:                                               ; preds = %18, %8
  %20 = load i32, ptr %1, align 4, !dbg !59
  ret i32 %20, !dbg !59
}

declare float @__VERIFIER_nondet_float() #2

; Function Attrs: nounwind
declare float @tanhf(float noundef) #3

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nocallback noreturn nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #4 = { nocallback noreturn nounwind }
attributes #5 = { nounwind }

!llvm.dbg.cu = !{!17}
!llvm.module.flags = !{!19, !20, !21, !22, !23, !24, !25}
!llvm.ident = !{!26}

!0 = !DIGlobalVariableExpression(var: !1, expr: !DIExpression())
!1 = distinct !DIGlobalVariable(scope: null, file: !2, line: 3, type: !3, isLocal: true, isDefinition: true)
!2 = !DIFile(filename: "float_libm_tanhf_safe_true.c", directory: ".", checksumkind: CSK_MD5, checksum: "054c283342e80c47322bda7189a29c11")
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
!37 = !DIBasicType(name: "float", size: 32, encoding: DW_ATE_float)
!38 = !DILocation(line: 9, column: 9, scope: !31)
!39 = !DILocation(line: 9, column: 13, scope: !31)
!40 = !DILocation(line: 10, column: 7, scope: !41)
!41 = distinct !DILexicalBlock(scope: !31, file: !2, line: 10, column: 7)
!42 = !DILocation(line: 10, column: 12, scope: !41)
!43 = !DILocation(line: 10, column: 9, scope: !41)
!44 = !DILocation(line: 10, column: 7, scope: !31)
!45 = !DILocation(line: 10, column: 15, scope: !41)
!46 = !DILocalVariable(name: "y", scope: !31, file: !2, line: 11, type: !37)
!47 = !DILocation(line: 11, column: 9, scope: !31)
!48 = !DILocation(line: 11, column: 19, scope: !31)
!49 = !DILocation(line: 11, column: 13, scope: !31)
!50 = !DILocation(line: 12, column: 9, scope: !51)
!51 = distinct !DILexicalBlock(scope: !31, file: !2, line: 12, column: 7)
!52 = !DILocation(line: 12, column: 11, scope: !51)
!53 = !DILocation(line: 12, column: 20, scope: !51)
!54 = !DILocation(line: 12, column: 23, scope: !51)
!55 = !DILocation(line: 12, column: 25, scope: !51)
!56 = !DILocation(line: 12, column: 7, scope: !31)
!57 = !DILocation(line: 12, column: 35, scope: !51)
!58 = !DILocation(line: 13, column: 3, scope: !31)
!59 = !DILocation(line: 14, column: 1, scope: !31)
