; ModuleID = 'thread_argument_indexes_global_array_true.c'
source_filename = "thread_argument_indexes_global_array_true.c"
target datalayout = "e-m:e-p:32:32-p270:32:32-p271:32:32-p272:64:64-i128:128-f64:32:64-f80:32-n8:16:32-S128"
target triple = "i386-pc-linux-gnu"

@arr = dso_local global [10 x i32] zeroinitializer, align 4, !dbg !0

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @set(i32 noundef %0) #0 !dbg !18 {
  %2 = alloca i32, align 4
  store i32 %0, ptr %2, align 4
    #dbg_declare(ptr %2, !22, !DIExpression(), !23)
  %3 = load i32, ptr %2, align 4, !dbg !24
  %4 = getelementptr inbounds [10 x i32], ptr @arr, i32 0, i32 %3, !dbg !25
  store i32 1, ptr %4, align 4, !dbg !26
  ret i32 0, !dbg !27
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !28 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !31, !DIExpression(), !34)
  %3 = call i32 @pthread_create(ptr noundef %2, ptr noundef null, ptr noundef @set, i32 noundef 3), !dbg !35
  %4 = load i32, ptr %2, align 4, !dbg !36
  %5 = call i32 @pthread_join(i32 noundef %4, ptr noundef null), !dbg !37
  %6 = load i32, ptr getelementptr inbounds ([10 x i32], ptr @arr, i32 0, i32 3), align 4, !dbg !38
  %7 = icmp ne i32 %6, 1, !dbg !40
  br i1 %7, label %8, label %9, !dbg !41

8:                                                ; preds = %0
  call void @reach_error(), !dbg !42
  br label %9, !dbg !42

9:                                                ; preds = %8, %0
  ret i32 0, !dbg !43
}

declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, i32 noundef) #1

declare i32 @pthread_join(i32 noundef, ptr noundef) #1

declare void @reach_error() #1

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="i686" "target-features"="+cmov,+cx8,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="i686" "target-features"="+cmov,+cx8,+x87" "tune-cpu"="generic" }

!llvm.dbg.cu = !{!2}
!llvm.module.flags = !{!9, !10, !11, !12, !13, !14, !15, !16}
!llvm.ident = !{!17}

!0 = !DIGlobalVariableExpression(var: !1, expr: !DIExpression())
!1 = distinct !DIGlobalVariable(name: "arr", scope: !2, file: !3, line: 9, type: !5, isLocal: false, isDefinition: true)
!2 = distinct !DICompileUnit(language: DW_LANG_C11, file: !3, producer: "Ubuntu clang version 19.1.1 (1ubuntu1~24.04.2)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, globals: !4, splitDebugInlining: false, nameTableKind: None)
!3 = !DIFile(filename: "thread_argument_indexes_global_array_true.c", directory: "/w/benchmarks/C/concurrency", checksumkind: CSK_MD5, checksum: "e5b313bd62c4eac6cb80a27fece249d2")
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
!18 = distinct !DISubprogram(name: "set", scope: !3, file: !3, line: 10, type: !19, scopeLine: 10, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !21)
!19 = !DISubroutineType(types: !20)
!20 = !{!6, !6}
!21 = !{}
!22 = !DILocalVariable(name: "a", arg: 1, scope: !18, file: !3, line: 10, type: !6)
!23 = !DILocation(line: 10, column: 13, scope: !18)
!24 = !DILocation(line: 10, column: 22, scope: !18)
!25 = !DILocation(line: 10, column: 18, scope: !18)
!26 = !DILocation(line: 10, column: 25, scope: !18)
!27 = !DILocation(line: 10, column: 30, scope: !18)
!28 = distinct !DISubprogram(name: "main", scope: !3, file: !3, line: 11, type: !29, scopeLine: 11, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !21)
!29 = !DISubroutineType(types: !30)
!30 = !{!6}
!31 = !DILocalVariable(name: "t", scope: !28, file: !3, line: 12, type: !32)
!32 = !DIDerivedType(tag: DW_TAG_typedef, name: "pthread_t", file: !3, line: 5, baseType: !33)
!33 = !DIBasicType(name: "unsigned long", size: 32, encoding: DW_ATE_unsigned)
!34 = !DILocation(line: 12, column: 13, scope: !28)
!35 = !DILocation(line: 13, column: 3, scope: !28)
!36 = !DILocation(line: 14, column: 16, scope: !28)
!37 = !DILocation(line: 14, column: 3, scope: !28)
!38 = !DILocation(line: 15, column: 7, scope: !39)
!39 = distinct !DILexicalBlock(scope: !28, file: !3, line: 15, column: 7)
!40 = !DILocation(line: 15, column: 14, scope: !39)
!41 = !DILocation(line: 15, column: 7, scope: !28)
!42 = !DILocation(line: 15, column: 20, scope: !39)
!43 = !DILocation(line: 16, column: 3, scope: !28)
