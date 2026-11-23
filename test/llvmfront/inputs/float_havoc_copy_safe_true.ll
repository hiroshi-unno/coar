; ModuleID = 'float_havoc_copy_safe_true.c'
source_filename = "float_havoc_copy_safe_true.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

@.str = private unnamed_addr constant [2 x i8] c"0\00", align 1, !dbg !0
@.str.1 = private unnamed_addr constant [4 x i8] c"t.c\00", align 1, !dbg !7
@.str.2 = private unnamed_addr constant [12 x i8] c"reach_error\00", align 1, !dbg !12
@a = dso_local global [2 x float] zeroinitializer, align 4, !dbg !17

; Function Attrs: noinline nounwind uwtable
define dso_local void @reach_error() #0 !dbg !31 {
  call void @__assert_fail(ptr noundef @.str, ptr noundef @.str.1, i32 noundef 3, ptr noundef @.str.2) #3, !dbg !34
  unreachable, !dbg !34
}

; Function Attrs: nocallback noreturn nounwind
declare void @__assert_fail(ptr noundef, ptr noundef, i32 noundef, ptr noundef) #1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !35 {
  %1 = alloca i32, align 4
  %2 = alloca float, align 4
  %3 = alloca double, align 8
  %4 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !40, !DIExpression(), !41)
  %5 = call float @__VERIFIER_nondet_float(), !dbg !42
  store float %5, ptr %2, align 4, !dbg !41
    #dbg_declare(ptr %3, !43, !DIExpression(), !45)
  store double 5.000000e-01, ptr %3, align 8, !dbg !45
  %6 = load float, ptr %2, align 4, !dbg !46
  store float %6, ptr @a, align 4, !dbg !47
    #dbg_declare(ptr %4, !48, !DIExpression(), !49)
  store i32 0, ptr %4, align 4, !dbg !49
  br label %7, !dbg !50

7:                                                ; preds = %10, %0
  %8 = load i32, ptr %4, align 4, !dbg !51
  %9 = icmp slt i32 %8, 10, !dbg !52
  br i1 %9, label %10, label %20, !dbg !50

10:                                               ; preds = %7
  %11 = load float, ptr %2, align 4, !dbg !53
  %12 = fmul float %11, 2.000000e+00, !dbg !55
  store float %12, ptr %2, align 4, !dbg !56
  %13 = load double, ptr %3, align 8, !dbg !57
  %14 = load float, ptr %2, align 4, !dbg !58
  %15 = fpext float %14 to double, !dbg !58
  %16 = fadd double %13, %15, !dbg !59
  store double %16, ptr %3, align 8, !dbg !60
  %17 = load float, ptr @a, align 4, !dbg !61
  store float %17, ptr getelementptr inbounds ([2 x float], ptr @a, i64 0, i64 1), align 4, !dbg !62
  %18 = load i32, ptr %4, align 4, !dbg !63
  %19 = add nsw i32 %18, 1, !dbg !63
  store i32 %19, ptr %4, align 4, !dbg !63
  br label %7, !dbg !50, !llvm.loop !64

20:                                               ; preds = %7
  %21 = load i32, ptr %4, align 4, !dbg !66
  %22 = icmp ne i32 %21, 10, !dbg !68
  br i1 %22, label %23, label %24, !dbg !69

23:                                               ; preds = %20
  call void @reach_error(), !dbg !70
  br label %24, !dbg !70

24:                                               ; preds = %23, %20
  ret i32 0, !dbg !71
}

declare float @__VERIFIER_nondet_float() #2

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nocallback noreturn nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { nocallback noreturn nounwind }

!llvm.dbg.cu = !{!19}
!llvm.module.flags = !{!23, !24, !25, !26, !27, !28, !29}
!llvm.ident = !{!30}

!0 = !DIGlobalVariableExpression(var: !1, expr: !DIExpression())
!1 = distinct !DIGlobalVariable(scope: null, file: !2, line: 3, type: !3, isLocal: true, isDefinition: true)
!2 = !DIFile(filename: "float_havoc_copy_safe_true.c", directory: ".", checksumkind: CSK_MD5, checksum: "50ea8a39746708ba7186472083fb6dc2")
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
!17 = !DIGlobalVariableExpression(var: !18, expr: !DIExpression())
!18 = distinct !DIGlobalVariable(name: "a", scope: !19, file: !2, line: 8, type: !21, isLocal: false, isDefinition: true)
!19 = distinct !DICompileUnit(language: DW_LANG_C11, file: !2, producer: "Ubuntu clang version 19.1.1 (1ubuntu1~24.04.2)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, globals: !20, splitDebugInlining: false, nameTableKind: None)
!20 = !{!0, !7, !12, !17}
!21 = !DICompositeType(tag: DW_TAG_array_type, baseType: !22, size: 64, elements: !5)
!22 = !DIBasicType(name: "float", size: 32, encoding: DW_ATE_float)
!23 = !{i32 7, !"Dwarf Version", i32 5}
!24 = !{i32 2, !"Debug Info Version", i32 3}
!25 = !{i32 1, !"wchar_size", i32 4}
!26 = !{i32 8, !"PIC Level", i32 2}
!27 = !{i32 7, !"PIE Level", i32 2}
!28 = !{i32 7, !"uwtable", i32 2}
!29 = !{i32 7, !"frame-pointer", i32 2}
!30 = !{!"Ubuntu clang version 19.1.1 (1ubuntu1~24.04.2)"}
!31 = distinct !DISubprogram(name: "reach_error", scope: !2, file: !2, line: 3, type: !32, scopeLine: 3, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !19)
!32 = !DISubroutineType(types: !33)
!33 = !{null}
!34 = !DILocation(line: 3, column: 26, scope: !31)
!35 = distinct !DISubprogram(name: "main", scope: !2, file: !2, line: 9, type: !36, scopeLine: 9, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !19, retainedNodes: !39)
!36 = !DISubroutineType(types: !37)
!37 = !{!38}
!38 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!39 = !{}
!40 = !DILocalVariable(name: "f", scope: !35, file: !2, line: 9, type: !22)
!41 = !DILocation(line: 9, column: 24, scope: !35)
!42 = !DILocation(line: 9, column: 28, scope: !35)
!43 = !DILocalVariable(name: "d", scope: !35, file: !2, line: 9, type: !44)
!44 = !DIBasicType(name: "double", size: 64, encoding: DW_ATE_float)
!45 = !DILocation(line: 9, column: 62, scope: !35)
!46 = !DILocation(line: 9, column: 78, scope: !35)
!47 = !DILocation(line: 9, column: 76, scope: !35)
!48 = !DILocalVariable(name: "i", scope: !35, file: !2, line: 9, type: !38)
!49 = !DILocation(line: 9, column: 85, scope: !35)
!50 = !DILocation(line: 10, column: 3, scope: !35)
!51 = !DILocation(line: 10, column: 10, scope: !35)
!52 = !DILocation(line: 10, column: 12, scope: !35)
!53 = !DILocation(line: 10, column: 24, scope: !54)
!54 = distinct !DILexicalBlock(scope: !35, file: !2, line: 10, column: 18)
!55 = !DILocation(line: 10, column: 26, scope: !54)
!56 = !DILocation(line: 10, column: 22, scope: !54)
!57 = !DILocation(line: 10, column: 38, scope: !54)
!58 = !DILocation(line: 10, column: 42, scope: !54)
!59 = !DILocation(line: 10, column: 40, scope: !54)
!60 = !DILocation(line: 10, column: 36, scope: !54)
!61 = !DILocation(line: 10, column: 52, scope: !54)
!62 = !DILocation(line: 10, column: 50, scope: !54)
!63 = !DILocation(line: 10, column: 59, scope: !54)
!64 = distinct !{!64, !50, !65}
!65 = !DILocation(line: 10, column: 63, scope: !35)
!66 = !DILocation(line: 11, column: 7, scope: !67)
!67 = distinct !DILexicalBlock(scope: !35, file: !2, line: 11, column: 7)
!68 = !DILocation(line: 11, column: 9, scope: !67)
!69 = !DILocation(line: 11, column: 7, scope: !35)
!70 = !DILocation(line: 11, column: 16, scope: !67)
!71 = !DILocation(line: 11, column: 31, scope: !35)
