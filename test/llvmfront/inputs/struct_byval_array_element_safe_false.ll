; ModuleID = 'struct_byval_array_element_safe_false.c'
source_filename = "struct_byval_array_element_safe_false.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

%struct.triple = type { i64, i64, i64 }

@table = dso_local global [4 x %struct.triple] zeroinitializer, align 16, !dbg !0

; Function Attrs: noinline nounwind optnone uwtable
define dso_local i32 @main() #0 !dbg !22 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !27, !DIExpression(), !28)
  %3 = call i32 @__VERIFIER_nondet_int(), !dbg !28
  store i32 %3, ptr %2, align 4, !dbg !28
  %4 = load i32, ptr %2, align 4, !dbg !29
  %5 = icmp slt i32 %4, 0, !dbg !29
  br i1 %5, label %9, label %6, !dbg !29

6:                                                ; preds = %0
  %7 = load i32, ptr %2, align 4, !dbg !29
  %8 = icmp sge i32 %7, 4, !dbg !29
  br i1 %8, label %9, label %10, !dbg !31

9:                                                ; preds = %6, %0
  store i32 0, ptr %1, align 4, !dbg !29
  br label %30, !dbg !29

10:                                               ; preds = %6
  %11 = load i32, ptr %2, align 4, !dbg !32
  %12 = sext i32 %11 to i64, !dbg !32
  %13 = getelementptr inbounds [4 x %struct.triple], ptr @table, i64 0, i64 %12, !dbg !32
  %14 = getelementptr inbounds %struct.triple, ptr %13, i32 0, i32 0, !dbg !32
  store i64 1, ptr %14, align 8, !dbg !32
  %15 = load i32, ptr %2, align 4, !dbg !33
  %16 = sext i32 %15 to i64, !dbg !33
  %17 = getelementptr inbounds [4 x %struct.triple], ptr @table, i64 0, i64 %16, !dbg !33
  %18 = getelementptr inbounds %struct.triple, ptr %17, i32 0, i32 1, !dbg !33
  store i64 2, ptr %18, align 8, !dbg !33
  %19 = load i32, ptr %2, align 4, !dbg !34
  %20 = sext i32 %19 to i64, !dbg !34
  %21 = getelementptr inbounds [4 x %struct.triple], ptr @table, i64 0, i64 %20, !dbg !34
  %22 = getelementptr inbounds %struct.triple, ptr %21, i32 0, i32 2, !dbg !34
  store i64 3, ptr %22, align 8, !dbg !34
  %23 = load i32, ptr %2, align 4, !dbg !35
  %24 = sext i32 %23 to i64, !dbg !35
  %25 = getelementptr inbounds [4 x %struct.triple], ptr @table, i64 0, i64 %24, !dbg !35
  %26 = call i64 @sum(ptr noundef byval(%struct.triple) align 8 %25), !dbg !35
  %27 = icmp eq i64 %26, 6, !dbg !35
  br i1 %27, label %28, label %29, !dbg !37

28:                                               ; preds = %10
  call void @reach_error(), !dbg !35
  br label %29, !dbg !35

29:                                               ; preds = %28, %10
  store i32 0, ptr %1, align 4, !dbg !38
  br label %30, !dbg !38

30:                                               ; preds = %29, %9
  %31 = load i32, ptr %1, align 4, !dbg !39
  ret i32 %31, !dbg !39
}

declare i32 @__VERIFIER_nondet_int() #1

; Function Attrs: noinline nounwind optnone uwtable
define internal i64 @sum(ptr noundef byval(%struct.triple) align 8 %0) #0 !dbg !40 {
    #dbg_declare(ptr %0, !43, !DIExpression(), !44)
  %2 = getelementptr inbounds %struct.triple, ptr %0, i32 0, i32 0, !dbg !44
  %3 = load i64, ptr %2, align 8, !dbg !44
  %4 = getelementptr inbounds %struct.triple, ptr %0, i32 0, i32 1, !dbg !44
  %5 = load i64, ptr %4, align 8, !dbg !44
  %6 = add nsw i64 %3, %5, !dbg !44
  %7 = getelementptr inbounds %struct.triple, ptr %0, i32 0, i32 2, !dbg !44
  %8 = load i64, ptr %7, align 8, !dbg !44
  %9 = add nsw i64 %6, %8, !dbg !44
  ret i64 %9, !dbg !44
}

declare void @reach_error() #1

attributes #0 = { noinline nounwind optnone uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.dbg.cu = !{!2}
!llvm.module.flags = !{!14, !15, !16, !17, !18, !19, !20}
!llvm.ident = !{!21}

!0 = !DIGlobalVariableExpression(var: !1, expr: !DIExpression())
!1 = distinct !DIGlobalVariable(name: "table", scope: !2, file: !3, line: 6, type: !5, isLocal: false, isDefinition: true)
!2 = distinct !DICompileUnit(language: DW_LANG_C11, file: !3, producer: "Ubuntu clang version 19.1.1 (1ubuntu1~24.04.2)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, globals: !4, splitDebugInlining: false, nameTableKind: None)
!3 = !DIFile(filename: "struct_byval_array_element_safe_false.c", directory: ".", checksumkind: CSK_MD5, checksum: "65bfe01abe1128584e71a973592b1d52")
!4 = !{!0}
!5 = !DICompositeType(tag: DW_TAG_array_type, baseType: !6, size: 768, elements: !12)
!6 = distinct !DICompositeType(tag: DW_TAG_structure_type, name: "triple", file: !3, line: 5, size: 192, elements: !7)
!7 = !{!8, !10, !11}
!8 = !DIDerivedType(tag: DW_TAG_member, name: "a", scope: !6, file: !3, line: 5, baseType: !9, size: 64)
!9 = !DIBasicType(name: "long", size: 64, encoding: DW_ATE_signed)
!10 = !DIDerivedType(tag: DW_TAG_member, name: "b", scope: !6, file: !3, line: 5, baseType: !9, size: 64, offset: 64)
!11 = !DIDerivedType(tag: DW_TAG_member, name: "c", scope: !6, file: !3, line: 5, baseType: !9, size: 64, offset: 128)
!12 = !{!13}
!13 = !DISubrange(count: 4)
!14 = !{i32 7, !"Dwarf Version", i32 5}
!15 = !{i32 2, !"Debug Info Version", i32 3}
!16 = !{i32 1, !"wchar_size", i32 4}
!17 = !{i32 8, !"PIC Level", i32 2}
!18 = !{i32 7, !"PIE Level", i32 2}
!19 = !{i32 7, !"uwtable", i32 2}
!20 = !{i32 7, !"frame-pointer", i32 2}
!21 = !{!"Ubuntu clang version 19.1.1 (1ubuntu1~24.04.2)"}
!22 = distinct !DISubprogram(name: "main", scope: !3, file: !3, line: 8, type: !23, scopeLine: 8, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !26)
!23 = !DISubroutineType(types: !24)
!24 = !{!25}
!25 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!26 = !{}
!27 = !DILocalVariable(name: "i", scope: !22, file: !3, line: 9, type: !25)
!28 = !DILocation(line: 9, scope: !22)
!29 = !DILocation(line: 10, scope: !30)
!30 = distinct !DILexicalBlock(scope: !22, file: !3, line: 10)
!31 = !DILocation(line: 10, scope: !22)
!32 = !DILocation(line: 11, scope: !22)
!33 = !DILocation(line: 12, scope: !22)
!34 = !DILocation(line: 13, scope: !22)
!35 = !DILocation(line: 14, scope: !36)
!36 = distinct !DILexicalBlock(scope: !22, file: !3, line: 14)
!37 = !DILocation(line: 14, scope: !22)
!38 = !DILocation(line: 15, scope: !22)
!39 = !DILocation(line: 16, scope: !22)
!40 = distinct !DISubprogram(name: "sum", scope: !3, file: !3, line: 7, type: !41, scopeLine: 7, flags: DIFlagPrototyped, spFlags: DISPFlagLocalToUnit | DISPFlagDefinition, unit: !2, retainedNodes: !26)
!41 = !DISubroutineType(types: !42)
!42 = !{!9, !6}
!43 = !DILocalVariable(name: "t", arg: 1, scope: !40, file: !3, line: 7, type: !6)
!44 = !DILocation(line: 7, scope: !40)
