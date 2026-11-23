; ModuleID = 'float_bits_roundtrip_safe_true.c'
source_filename = "float_bits_roundtrip_safe_true.c"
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
  %3 = alloca i64, align 8
  %4 = alloca double, align 8
  %5 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !36, !DIExpression(), !38)
  %6 = call double @__VERIFIER_nondet_double(), !dbg !39
  store double %6, ptr %2, align 8, !dbg !38
    #dbg_declare(ptr %3, !40, !DIExpression(), !42)
  %7 = load double, ptr %2, align 8, !dbg !43
  %8 = call i64 @__p2a_f2b_64(double noundef %7), !dbg !44
  store i64 %8, ptr %3, align 8, !dbg !42
  %9 = load i64, ptr %3, align 8, !dbg !45
  %10 = urem i64 %9, 4294967296, !dbg !46
  %11 = load i64, ptr %3, align 8, !dbg !47
  %12 = udiv i64 %11, 4294967296, !dbg !48
  %13 = mul i64 %12, 4294967296, !dbg !49
  %14 = add i64 %10, %13, !dbg !50
  store i64 %14, ptr %3, align 8, !dbg !51
    #dbg_declare(ptr %4, !52, !DIExpression(), !53)
  %15 = load i64, ptr %3, align 8, !dbg !54
  %16 = call double @__p2a_b2f_64(i64 noundef %15), !dbg !55
  store double %16, ptr %4, align 8, !dbg !53
    #dbg_declare(ptr %5, !56, !DIExpression(), !57)
  %17 = call i32 @__VERIFIER_nondet_int(), !dbg !58
  store i32 %17, ptr %5, align 4, !dbg !57
  %18 = load i32, ptr %5, align 4, !dbg !59
  %19 = icmp sgt i32 %18, 5, !dbg !61
  br i1 %19, label %20, label %29, !dbg !62

20:                                               ; preds = %0
  %21 = load double, ptr %4, align 8, !dbg !63
  %22 = load double, ptr %4, align 8, !dbg !64
  %23 = fcmp oeq double %21, %22, !dbg !65
  br i1 %23, label %24, label %29, !dbg !66

24:                                               ; preds = %20
  %25 = load i32, ptr %5, align 4, !dbg !67
  %26 = icmp slt i32 %25, 3, !dbg !70
  br i1 %26, label %27, label %28, !dbg !71

27:                                               ; preds = %24
  call void @reach_error(), !dbg !72
  br label %28, !dbg !72

28:                                               ; preds = %27, %24
  br label %29, !dbg !73

29:                                               ; preds = %28, %20, %0
  ret i32 0, !dbg !74
}

declare double @__VERIFIER_nondet_double() #2

declare i64 @__p2a_f2b_64(double noundef) #2

declare double @__p2a_b2f_64(i64 noundef) #2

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
!2 = !DIFile(filename: "float_bits_roundtrip_safe_true.c", directory: ".", checksumkind: CSK_MD5, checksum: "e6da9059561f30fa09f048f2deede0b4")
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
!31 = distinct !DISubprogram(name: "main", scope: !2, file: !2, line: 16, type: !32, scopeLine: 16, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !17, retainedNodes: !35)
!32 = !DISubroutineType(types: !33)
!33 = !{!34}
!34 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!35 = !{}
!36 = !DILocalVariable(name: "x", scope: !31, file: !2, line: 16, type: !37)
!37 = !DIBasicType(name: "double", size: 64, encoding: DW_ATE_float)
!38 = !DILocation(line: 16, column: 25, scope: !31)
!39 = !DILocation(line: 16, column: 29, scope: !31)
!40 = !DILocalVariable(name: "b", scope: !31, file: !2, line: 16, type: !41)
!41 = !DIBasicType(name: "unsigned long long", size: 64, encoding: DW_ATE_unsigned)
!42 = !DILocation(line: 16, column: 76, scope: !31)
!43 = !DILocation(line: 16, column: 93, scope: !31)
!44 = !DILocation(line: 16, column: 80, scope: !31)
!45 = !DILocation(line: 16, column: 101, scope: !31)
!46 = !DILocation(line: 16, column: 103, scope: !31)
!47 = !DILocation(line: 16, column: 122, scope: !31)
!48 = !DILocation(line: 16, column: 124, scope: !31)
!49 = !DILocation(line: 16, column: 141, scope: !31)
!50 = !DILocation(line: 16, column: 119, scope: !31)
!51 = !DILocation(line: 16, column: 99, scope: !31)
!52 = !DILocalVariable(name: "y", scope: !31, file: !2, line: 16, type: !37)
!53 = !DILocation(line: 16, column: 165, scope: !31)
!54 = !DILocation(line: 16, column: 182, scope: !31)
!55 = !DILocation(line: 16, column: 169, scope: !31)
!56 = !DILocalVariable(name: "n", scope: !31, file: !2, line: 16, type: !34)
!57 = !DILocation(line: 16, column: 190, scope: !31)
!58 = !DILocation(line: 16, column: 194, scope: !31)
!59 = !DILocation(line: 16, column: 223, scope: !60)
!60 = distinct !DILexicalBlock(scope: !31, file: !2, line: 16, column: 223)
!61 = !DILocation(line: 16, column: 225, scope: !60)
!62 = !DILocation(line: 16, column: 229, scope: !60)
!63 = !DILocation(line: 16, column: 232, scope: !60)
!64 = !DILocation(line: 16, column: 237, scope: !60)
!65 = !DILocation(line: 16, column: 234, scope: !60)
!66 = !DILocation(line: 16, column: 223, scope: !31)
!67 = !DILocation(line: 16, column: 246, scope: !68)
!68 = distinct !DILexicalBlock(scope: !69, file: !2, line: 16, column: 246)
!69 = distinct !DILexicalBlock(scope: !60, file: !2, line: 16, column: 240)
!70 = !DILocation(line: 16, column: 248, scope: !68)
!71 = !DILocation(line: 16, column: 246, scope: !69)
!72 = !DILocation(line: 16, column: 253, scope: !68)
!73 = !DILocation(line: 16, column: 268, scope: !69)
!74 = !DILocation(line: 16, column: 270, scope: !31)
