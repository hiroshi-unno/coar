; ModuleID = 'float_inexact_copy_safe_true.c'
source_filename = "float_inexact_copy_safe_true.c"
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
  %3 = alloca double, align 8
  %4 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !36, !DIExpression(), !38)
  %5 = call double @__p2a_inexact_double(), !dbg !39
  store double %5, ptr %2, align 8, !dbg !38
    #dbg_declare(ptr %3, !40, !DIExpression(), !41)
  %6 = load double, ptr %2, align 8, !dbg !42
  store double %6, ptr %3, align 8, !dbg !41
    #dbg_declare(ptr %4, !43, !DIExpression(), !44)
  %7 = call i32 @__VERIFIER_nondet_int(), !dbg !45
  store i32 %7, ptr %4, align 4, !dbg !44
  %8 = load i32, ptr %4, align 4, !dbg !46
  %9 = icmp sgt i32 %8, 0, !dbg !48
  br i1 %9, label %10, label %15, !dbg !49

10:                                               ; preds = %0
  %11 = load i32, ptr %4, align 4, !dbg !50
  %12 = icmp slt i32 %11, 0, !dbg !53
  br i1 %12, label %13, label %14, !dbg !54

13:                                               ; preds = %10
  call void @reach_error(), !dbg !55
  br label %14, !dbg !55

14:                                               ; preds = %13, %10
  br label %15, !dbg !56

15:                                               ; preds = %14, %0
  ret i32 0, !dbg !57
}

declare double @__p2a_inexact_double() #2

declare i32 @__VERIFIER_nondet_int() #2

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nocallback noreturn nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { nocallback noreturn nounwind }

!llvm.dbg.cu = !{!17}
!llvm.module.flags = !{!19, !20, !21, !22, !23, !24, !25}
!llvm.ident = !{!26}

!0 = !DIGlobalVariableExpression(var: !1, expr: !DIExpression())
!1 = distinct !DIGlobalVariable(scope: null, file: !2, line: 3, type: !3, isLocal: true, isDefinition: true)
!2 = !DIFile(filename: "float_inexact_copy_safe_true.c", directory: ".", checksumkind: CSK_MD5, checksum: "e5f20b72c102c28081f99c7ed2574316")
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
!31 = distinct !DISubprogram(name: "main", scope: !2, file: !2, line: 15, type: !32, scopeLine: 15, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !17, retainedNodes: !35)
!32 = !DISubroutineType(types: !33)
!33 = !{!34}
!34 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!35 = !{}
!36 = !DILocalVariable(name: "v", scope: !31, file: !2, line: 15, type: !37)
!37 = !DIBasicType(name: "double", size: 64, encoding: DW_ATE_float)
!38 = !DILocation(line: 15, column: 25, scope: !31)
!39 = !DILocation(line: 15, column: 29, scope: !31)
!40 = !DILocalVariable(name: "w", scope: !31, file: !2, line: 15, type: !37)
!41 = !DILocation(line: 15, column: 60, scope: !31)
!42 = !DILocation(line: 15, column: 64, scope: !31)
!43 = !DILocalVariable(name: "n", scope: !31, file: !2, line: 15, type: !34)
!44 = !DILocation(line: 15, column: 71, scope: !31)
!45 = !DILocation(line: 15, column: 75, scope: !31)
!46 = !DILocation(line: 15, column: 104, scope: !47)
!47 = distinct !DILexicalBlock(scope: !31, file: !2, line: 15, column: 104)
!48 = !DILocation(line: 15, column: 106, scope: !47)
!49 = !DILocation(line: 15, column: 104, scope: !31)
!50 = !DILocation(line: 15, column: 117, scope: !51)
!51 = distinct !DILexicalBlock(scope: !52, file: !2, line: 15, column: 117)
!52 = distinct !DILexicalBlock(scope: !47, file: !2, line: 15, column: 111)
!53 = !DILocation(line: 15, column: 119, scope: !51)
!54 = !DILocation(line: 15, column: 117, scope: !52)
!55 = !DILocation(line: 15, column: 124, scope: !51)
!56 = !DILocation(line: 15, column: 139, scope: !52)
!57 = !DILocation(line: 15, column: 141, scope: !31)
