; ModuleID = 'main_index_after_create_true.c'
source_filename = "main_index_after_create_true.c"
target datalayout = "e-m:e-p:32:32-p270:32:32-p271:32:32-p272:64:64-i128:128-f64:32:64-f80:32-n8:16:32-S128"
target triple = "i386-pc-linux-gnu"

@arr = dso_local global [10 x i32] zeroinitializer, align 4, !dbg !0

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @nothing(i32 noundef %0) #0 !dbg !18 {
  %2 = alloca i32, align 4
  store i32 %0, ptr %2, align 4
    #dbg_declare(ptr %2, !22, !DIExpression(), !23)
  ret i32 0, !dbg !24
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !25 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !28, !DIExpression(), !31)
    #dbg_declare(ptr %3, !32, !DIExpression(), !33)
  %4 = call i32 @__VERIFIER_nondet_int(), !dbg !34
  store i32 %4, ptr %3, align 4, !dbg !33
  %5 = load i32, ptr %3, align 4, !dbg !35
  %6 = icmp slt i32 %5, 0, !dbg !37
  br i1 %6, label %10, label %7, !dbg !38

7:                                                ; preds = %0
  %8 = load i32, ptr %3, align 4, !dbg !39
  %9 = icmp sge i32 %8, 10, !dbg !40
  br i1 %9, label %10, label %11, !dbg !41

10:                                               ; preds = %7, %0
  store i32 0, ptr %1, align 4, !dbg !42
  br label %23, !dbg !42

11:                                               ; preds = %7
  %12 = load i32, ptr %3, align 4, !dbg !43
  %13 = getelementptr inbounds [10 x i32], ptr @arr, i32 0, i32 %12, !dbg !44
  store i32 1, ptr %13, align 4, !dbg !45
  %14 = call i32 @pthread_create(ptr noundef %2, ptr noundef null, ptr noundef @nothing, i32 noundef 0), !dbg !46
  %15 = load i32, ptr %2, align 4, !dbg !47
  %16 = call i32 @pthread_join(i32 noundef %15, ptr noundef null), !dbg !48
  %17 = load i32, ptr %3, align 4, !dbg !49
  %18 = getelementptr inbounds [10 x i32], ptr @arr, i32 0, i32 %17, !dbg !51
  %19 = load i32, ptr %18, align 4, !dbg !51
  %20 = icmp ne i32 %19, 1, !dbg !52
  br i1 %20, label %21, label %22, !dbg !53

21:                                               ; preds = %11
  call void @reach_error(), !dbg !54
  br label %22, !dbg !54

22:                                               ; preds = %21, %11
  store i32 0, ptr %1, align 4, !dbg !55
  br label %23, !dbg !55

23:                                               ; preds = %22, %10
  %24 = load i32, ptr %1, align 4, !dbg !56
  ret i32 %24, !dbg !56
}

declare i32 @__VERIFIER_nondet_int() #1

declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, i32 noundef) #1

declare i32 @pthread_join(i32 noundef, ptr noundef) #1

declare void @reach_error() #1

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="i686" "target-features"="+cmov,+cx8,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="i686" "target-features"="+cmov,+cx8,+x87" "tune-cpu"="generic" }

!llvm.dbg.cu = !{!2}
!llvm.module.flags = !{!9, !10, !11, !12, !13, !14, !15, !16}
!llvm.ident = !{!17}

!0 = !DIGlobalVariableExpression(var: !1, expr: !DIExpression())
!1 = distinct !DIGlobalVariable(name: "arr", scope: !2, file: !3, line: 10, type: !5, isLocal: false, isDefinition: true)
!2 = distinct !DICompileUnit(language: DW_LANG_C11, file: !3, producer: "Ubuntu clang version 19.1.1 (1ubuntu1~24.04.2)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, globals: !4, splitDebugInlining: false, nameTableKind: None)
!3 = !DIFile(filename: "main_index_after_create_true.c", directory: "/w/benchmarks/C/concurrency", checksumkind: CSK_MD5, checksum: "7735386ed86069420dea9b1095238ca6")
!4 = !{!0}
!5 = !DICompositeType(tag: DW_TAG_array_type, baseType: !6, size: 320, elements: !7)
!6 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!7 = !{!8}
!8 = !DISubrange(count: 10)
!9 = !{i32 1, !"NumRegisterParameters", i32 0}
!10 = !{i32 7, !"Dwarf Version", i32 5}
!11 = !{i32 2, !"Debug Info Version", i32 3}
!12 = !{i32 1, !"wchar_size", i32 4}
!13 = !{i32 8, !"PIC Level", i32 2}
!14 = !{i32 7, !"PIE Level", i32 2}
!15 = !{i32 7, !"uwtable", i32 2}
!16 = !{i32 7, !"frame-pointer", i32 2}
!17 = !{!"Ubuntu clang version 19.1.1 (1ubuntu1~24.04.2)"}
!18 = distinct !DISubprogram(name: "nothing", scope: !3, file: !3, line: 11, type: !19, scopeLine: 11, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !21)
!19 = !DISubroutineType(types: !20)
!20 = !{!6, !6}
!21 = !{}
!22 = !DILocalVariable(name: "a", arg: 1, scope: !18, file: !3, line: 11, type: !6)
!23 = !DILocation(line: 11, column: 17, scope: !18)
!24 = !DILocation(line: 11, column: 22, scope: !18)
!25 = distinct !DISubprogram(name: "main", scope: !3, file: !3, line: 12, type: !26, scopeLine: 12, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !21)
!26 = !DISubroutineType(types: !27)
!27 = !{!6}
!28 = !DILocalVariable(name: "t", scope: !25, file: !3, line: 13, type: !29)
!29 = !DIDerivedType(tag: DW_TAG_typedef, name: "pthread_t", file: !3, line: 5, baseType: !30)
!30 = !DIBasicType(name: "unsigned long", size: 32, encoding: DW_ATE_unsigned)
!31 = !DILocation(line: 13, column: 13, scope: !25)
!32 = !DILocalVariable(name: "i", scope: !25, file: !3, line: 14, type: !6)
!33 = !DILocation(line: 14, column: 7, scope: !25)
!34 = !DILocation(line: 14, column: 11, scope: !25)
!35 = !DILocation(line: 15, column: 7, scope: !36)
!36 = distinct !DILexicalBlock(scope: !25, file: !3, line: 15, column: 7)
!37 = !DILocation(line: 15, column: 9, scope: !36)
!38 = !DILocation(line: 15, column: 13, scope: !36)
!39 = !DILocation(line: 15, column: 16, scope: !36)
!40 = !DILocation(line: 15, column: 18, scope: !36)
!41 = !DILocation(line: 15, column: 7, scope: !25)
!42 = !DILocation(line: 15, column: 25, scope: !36)
!43 = !DILocation(line: 16, column: 7, scope: !25)
!44 = !DILocation(line: 16, column: 3, scope: !25)
!45 = !DILocation(line: 16, column: 10, scope: !25)
!46 = !DILocation(line: 17, column: 3, scope: !25)
!47 = !DILocation(line: 18, column: 16, scope: !25)
!48 = !DILocation(line: 18, column: 3, scope: !25)
!49 = !DILocation(line: 19, column: 11, scope: !50)
!50 = distinct !DILexicalBlock(scope: !25, file: !3, line: 19, column: 7)
!51 = !DILocation(line: 19, column: 7, scope: !50)
!52 = !DILocation(line: 19, column: 14, scope: !50)
!53 = !DILocation(line: 19, column: 7, scope: !25)
!54 = !DILocation(line: 19, column: 20, scope: !50)
!55 = !DILocation(line: 20, column: 3, scope: !25)
!56 = !DILocation(line: 21, column: 1, scope: !25)
