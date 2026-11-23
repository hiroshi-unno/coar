; ModuleID = 'float_exact_fptosi_safe_true.c'
source_filename = "float_exact_fptosi_safe_true.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

@.str = private unnamed_addr constant [2 x i8] c"0\00", align 1, !dbg !0
@.str.1 = private unnamed_addr constant [4 x i8] c"t.c\00", align 1, !dbg !7
@.str.2 = private unnamed_addr constant [12 x i8] c"reach_error\00", align 1, !dbg !12

; Function Attrs: noinline nounwind uwtable
define dso_local void @reach_error() #0 !dbg !30 {
  call void @__assert_fail(ptr noundef @.str, ptr noundef @.str.1, i32 noundef 3, ptr noundef @.str.2) #2, !dbg !33
  unreachable, !dbg !33
}

; Function Attrs: nocallback noreturn nounwind
declare void @__assert_fail(ptr noundef, ptr noundef, i32 noundef, ptr noundef) #1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !34 {
  %1 = alloca i32, align 4
  %2 = alloca double, align 8
  %3 = alloca i32, align 4
  %4 = alloca float, align 4
  %5 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !38, !DIExpression(), !40)
  store double -2.750000e+00, ptr %2, align 8, !dbg !40
    #dbg_declare(ptr %3, !41, !DIExpression(), !42)
  %6 = load double, ptr %2, align 8, !dbg !43
  %7 = fptosi double %6 to i32, !dbg !44
  store i32 %7, ptr %3, align 4, !dbg !42
    #dbg_declare(ptr %4, !45, !DIExpression(), !47)
  store float 0x401F9999A0000000, ptr %4, align 4, !dbg !47
    #dbg_declare(ptr %5, !48, !DIExpression(), !49)
  %8 = load float, ptr %4, align 4, !dbg !50
  %9 = fptoui float %8 to i32, !dbg !51
  store i32 %9, ptr %5, align 4, !dbg !49
  %10 = load i32, ptr %3, align 4, !dbg !52
  %11 = icmp ne i32 %10, -2, !dbg !54
  br i1 %11, label %15, label %12, !dbg !55

12:                                               ; preds = %0
  %13 = load i32, ptr %5, align 4, !dbg !56
  %14 = icmp ne i32 %13, 7, !dbg !57
  br i1 %14, label %15, label %16, !dbg !58

15:                                               ; preds = %12, %0
  call void @reach_error(), !dbg !59
  br label %16, !dbg !59

16:                                               ; preds = %15, %12
  ret i32 0, !dbg !60
}

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nocallback noreturn nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { nocallback noreturn nounwind }

!llvm.dbg.cu = !{!17}
!llvm.module.flags = !{!22, !23, !24, !25, !26, !27, !28}
!llvm.ident = !{!29}

!0 = !DIGlobalVariableExpression(var: !1, expr: !DIExpression())
!1 = distinct !DIGlobalVariable(scope: null, file: !2, line: 3, type: !3, isLocal: true, isDefinition: true)
!2 = !DIFile(filename: "float_exact_fptosi_safe_true.c", directory: ".", checksumkind: CSK_MD5, checksum: "b5dbbcc2f6fecd00d25f83b249314850")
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
!17 = distinct !DICompileUnit(language: DW_LANG_C11, file: !2, producer: "Ubuntu clang version 19.1.1 (1ubuntu1~24.04.2)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, retainedTypes: !18, globals: !21, splitDebugInlining: false, nameTableKind: None)
!18 = !{!19, !20}
!19 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!20 = !DIBasicType(name: "unsigned int", size: 32, encoding: DW_ATE_unsigned)
!21 = !{!0, !7, !12}
!22 = !{i32 7, !"Dwarf Version", i32 5}
!23 = !{i32 2, !"Debug Info Version", i32 3}
!24 = !{i32 1, !"wchar_size", i32 4}
!25 = !{i32 8, !"PIC Level", i32 2}
!26 = !{i32 7, !"PIE Level", i32 2}
!27 = !{i32 7, !"uwtable", i32 2}
!28 = !{i32 7, !"frame-pointer", i32 2}
!29 = !{!"Ubuntu clang version 19.1.1 (1ubuntu1~24.04.2)"}
!30 = distinct !DISubprogram(name: "reach_error", scope: !2, file: !2, line: 3, type: !31, scopeLine: 3, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !17)
!31 = !DISubroutineType(types: !32)
!32 = !{null}
!33 = !DILocation(line: 3, column: 26, scope: !30)
!34 = distinct !DISubprogram(name: "main", scope: !2, file: !2, line: 8, type: !35, scopeLine: 8, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !17, retainedNodes: !37)
!35 = !DISubroutineType(types: !36)
!36 = !{!19}
!37 = !{}
!38 = !DILocalVariable(name: "d", scope: !34, file: !2, line: 8, type: !39)
!39 = !DIBasicType(name: "double", size: 64, encoding: DW_ATE_float)
!40 = !DILocation(line: 8, column: 25, scope: !34)
!41 = !DILocalVariable(name: "i", scope: !34, file: !2, line: 8, type: !19)
!42 = !DILocation(line: 8, column: 40, scope: !34)
!43 = !DILocation(line: 8, column: 49, scope: !34)
!44 = !DILocation(line: 8, column: 44, scope: !34)
!45 = !DILocalVariable(name: "f", scope: !34, file: !2, line: 8, type: !46)
!46 = !DIBasicType(name: "float", size: 32, encoding: DW_ATE_float)
!47 = !DILocation(line: 8, column: 58, scope: !34)
!48 = !DILocalVariable(name: "u", scope: !34, file: !2, line: 8, type: !20)
!49 = !DILocation(line: 8, column: 77, scope: !34)
!50 = !DILocation(line: 8, column: 91, scope: !34)
!51 = !DILocation(line: 8, column: 81, scope: !34)
!52 = !DILocation(line: 8, column: 98, scope: !53)
!53 = distinct !DILexicalBlock(scope: !34, file: !2, line: 8, column: 98)
!54 = !DILocation(line: 8, column: 100, scope: !53)
!55 = !DILocation(line: 8, column: 106, scope: !53)
!56 = !DILocation(line: 8, column: 109, scope: !53)
!57 = !DILocation(line: 8, column: 111, scope: !53)
!58 = !DILocation(line: 8, column: 98, scope: !34)
!59 = !DILocation(line: 8, column: 118, scope: !53)
!60 = !DILocation(line: 8, column: 133, scope: !34)
