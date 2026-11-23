; ModuleID = 'struct_byval_field_forward_safe_false.c'
source_filename = "struct_byval_field_forward_safe_false.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

%struct.outer = type { i32, %struct.triple }
%struct.triple = type { i64, i64, i64 }

@o = dso_local global %struct.outer zeroinitializer, align 8, !dbg !0

; Function Attrs: noinline nounwind optnone uwtable
define dso_local i32 @main() #0 !dbg !24 {
  %1 = alloca i32, align 4
  %2 = alloca i64, align 8
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !28, !DIExpression(), !29)
  %3 = call i64 @__VERIFIER_nondet_long(), !dbg !29
  store i64 %3, ptr %2, align 8, !dbg !29
  %4 = load i64, ptr %2, align 8, !dbg !30
  %5 = icmp slt i64 %4, 0, !dbg !30
  br i1 %5, label %9, label %6, !dbg !30

6:                                                ; preds = %0
  %7 = load i64, ptr %2, align 8, !dbg !30
  %8 = icmp sgt i64 %7, 1000, !dbg !30
  br i1 %8, label %9, label %10, !dbg !32

9:                                                ; preds = %6, %0
  store i32 0, ptr %1, align 4, !dbg !30
  br label %20, !dbg !30

10:                                               ; preds = %6
  store i32 5, ptr @o, align 8, !dbg !33
  %11 = load i64, ptr %2, align 8, !dbg !34
  store i64 %11, ptr getelementptr inbounds (%struct.outer, ptr @o, i32 0, i32 1), align 8, !dbg !34
  store i64 0, ptr getelementptr inbounds (%struct.triple, ptr getelementptr inbounds (%struct.outer, ptr @o, i32 0, i32 1), i32 0, i32 1), align 8, !dbg !35
  %12 = load i64, ptr %2, align 8, !dbg !36
  %13 = mul nsw i64 2, %12, !dbg !36
  store i64 %13, ptr getelementptr inbounds (%struct.triple, ptr getelementptr inbounds (%struct.outer, ptr @o, i32 0, i32 1), i32 0, i32 2), align 8, !dbg !36
  %14 = call i64 @forward(ptr noundef byval(%struct.triple) align 8 getelementptr inbounds (%struct.outer, ptr @o, i32 0, i32 1)), !dbg !37
  %15 = load i64, ptr %2, align 8, !dbg !37
  %16 = mul nsw i64 3, %15, !dbg !37
  %17 = icmp eq i64 %14, %16, !dbg !37
  br i1 %17, label %18, label %19, !dbg !39

18:                                               ; preds = %10
  call void @reach_error(), !dbg !37
  br label %19, !dbg !37

19:                                               ; preds = %18, %10
  store i32 0, ptr %1, align 4, !dbg !40
  br label %20, !dbg !40

20:                                               ; preds = %19, %9
  %21 = load i32, ptr %1, align 4, !dbg !41
  ret i32 %21, !dbg !41
}

declare i64 @__VERIFIER_nondet_long() #1

; Function Attrs: noinline nounwind optnone uwtable
define internal i64 @forward(ptr noundef byval(%struct.triple) align 8 %0) #0 !dbg !42 {
    #dbg_declare(ptr %0, !45, !DIExpression(), !46)
  %2 = call i64 @last(ptr noundef byval(%struct.triple) align 8 %0), !dbg !46
  %3 = getelementptr inbounds %struct.triple, ptr %0, i32 0, i32 0, !dbg !46
  %4 = load i64, ptr %3, align 8, !dbg !46
  %5 = add nsw i64 %2, %4, !dbg !46
  ret i64 %5, !dbg !46
}

declare void @reach_error() #1

; Function Attrs: noinline nounwind optnone uwtable
define internal i64 @last(ptr noundef byval(%struct.triple) align 8 %0) #0 !dbg !47 {
    #dbg_declare(ptr %0, !48, !DIExpression(), !49)
  %2 = getelementptr inbounds %struct.triple, ptr %0, i32 0, i32 2, !dbg !49
  %3 = load i64, ptr %2, align 8, !dbg !49
  ret i64 %3, !dbg !49
}

attributes #0 = { noinline nounwind optnone uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.dbg.cu = !{!2}
!llvm.module.flags = !{!16, !17, !18, !19, !20, !21, !22}
!llvm.ident = !{!23}

!0 = !DIGlobalVariableExpression(var: !1, expr: !DIExpression())
!1 = distinct !DIGlobalVariable(name: "o", scope: !2, file: !3, line: 7, type: !5, isLocal: false, isDefinition: true)
!2 = distinct !DICompileUnit(language: DW_LANG_C11, file: !3, producer: "Ubuntu clang version 19.1.1 (1ubuntu1~24.04.2)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, globals: !4, splitDebugInlining: false, nameTableKind: None)
!3 = !DIFile(filename: "struct_byval_field_forward_safe_false.c", directory: ".", checksumkind: CSK_MD5, checksum: "e2f3611770288343b712e5601914b965")
!4 = !{!0}
!5 = distinct !DICompositeType(tag: DW_TAG_structure_type, name: "outer", file: !3, line: 6, size: 256, elements: !6)
!6 = !{!7, !9}
!7 = !DIDerivedType(tag: DW_TAG_member, name: "k", scope: !5, file: !3, line: 6, baseType: !8, size: 32)
!8 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!9 = !DIDerivedType(tag: DW_TAG_member, name: "t", scope: !5, file: !3, line: 6, baseType: !10, size: 192, offset: 64)
!10 = distinct !DICompositeType(tag: DW_TAG_structure_type, name: "triple", file: !3, line: 5, size: 192, elements: !11)
!11 = !{!12, !14, !15}
!12 = !DIDerivedType(tag: DW_TAG_member, name: "a", scope: !10, file: !3, line: 5, baseType: !13, size: 64)
!13 = !DIBasicType(name: "long", size: 64, encoding: DW_ATE_signed)
!14 = !DIDerivedType(tag: DW_TAG_member, name: "b", scope: !10, file: !3, line: 5, baseType: !13, size: 64, offset: 64)
!15 = !DIDerivedType(tag: DW_TAG_member, name: "c", scope: !10, file: !3, line: 5, baseType: !13, size: 64, offset: 128)
!16 = !{i32 7, !"Dwarf Version", i32 5}
!17 = !{i32 2, !"Debug Info Version", i32 3}
!18 = !{i32 1, !"wchar_size", i32 4}
!19 = !{i32 8, !"PIC Level", i32 2}
!20 = !{i32 7, !"PIE Level", i32 2}
!21 = !{i32 7, !"uwtable", i32 2}
!22 = !{i32 7, !"frame-pointer", i32 2}
!23 = !{!"Ubuntu clang version 19.1.1 (1ubuntu1~24.04.2)"}
!24 = distinct !DISubprogram(name: "main", scope: !3, file: !3, line: 10, type: !25, scopeLine: 10, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !27)
!25 = !DISubroutineType(types: !26)
!26 = !{!8}
!27 = !{}
!28 = !DILocalVariable(name: "x", scope: !24, file: !3, line: 11, type: !13)
!29 = !DILocation(line: 11, scope: !24)
!30 = !DILocation(line: 12, scope: !31)
!31 = distinct !DILexicalBlock(scope: !24, file: !3, line: 12)
!32 = !DILocation(line: 12, scope: !24)
!33 = !DILocation(line: 13, scope: !24)
!34 = !DILocation(line: 14, scope: !24)
!35 = !DILocation(line: 15, scope: !24)
!36 = !DILocation(line: 16, scope: !24)
!37 = !DILocation(line: 17, scope: !38)
!38 = distinct !DILexicalBlock(scope: !24, file: !3, line: 17)
!39 = !DILocation(line: 17, scope: !24)
!40 = !DILocation(line: 18, scope: !24)
!41 = !DILocation(line: 19, scope: !24)
!42 = distinct !DISubprogram(name: "forward", scope: !3, file: !3, line: 9, type: !43, scopeLine: 9, flags: DIFlagPrototyped, spFlags: DISPFlagLocalToUnit | DISPFlagDefinition, unit: !2, retainedNodes: !27)
!43 = !DISubroutineType(types: !44)
!44 = !{!13, !10}
!45 = !DILocalVariable(name: "t", arg: 1, scope: !42, file: !3, line: 9, type: !10)
!46 = !DILocation(line: 9, scope: !42)
!47 = distinct !DISubprogram(name: "last", scope: !3, file: !3, line: 8, type: !43, scopeLine: 8, flags: DIFlagPrototyped, spFlags: DISPFlagLocalToUnit | DISPFlagDefinition, unit: !2, retainedNodes: !27)
!48 = !DILocalVariable(name: "t", arg: 1, scope: !47, file: !3, line: 8, type: !10)
!49 = !DILocation(line: 8, scope: !47)
