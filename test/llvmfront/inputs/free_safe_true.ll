; ModuleID = 'p4_free_safe_true.c'
source_filename = "p4_free_safe_true.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

@memory0_freeIndex = dso_local global i32 1, align 4, !dbg !0
@memory0 = dso_local global [100000 x i32] zeroinitializer, align 16, !dbg !5

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @allocate_memory0(i32 noundef %0) #0 !dbg !19 {
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 %0, ptr %2, align 4
    #dbg_declare(ptr %2, !23, !DIExpression(), !24)
    #dbg_declare(ptr %3, !25, !DIExpression(), !26)
  %4 = load i32, ptr @memory0_freeIndex, align 4, !dbg !27
  store i32 %4, ptr %3, align 4, !dbg !26
  %5 = load i32, ptr %2, align 4, !dbg !28
  %6 = load i32, ptr @memory0_freeIndex, align 4, !dbg !29
  %7 = add nsw i32 %6, %5, !dbg !29
  store i32 %7, ptr @memory0_freeIndex, align 4, !dbg !29
  %8 = load i32, ptr %3, align 4, !dbg !30
  ret i32 %8, !dbg !31
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !32 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !35, !DIExpression(), !36)
  %3 = call i32 @allocate_memory0(i32 noundef 1), !dbg !37
  store i32 %3, ptr %2, align 4, !dbg !36
  %4 = load i32, ptr %2, align 4, !dbg !38
  %5 = sext i32 %4 to i64, !dbg !39
  %6 = getelementptr inbounds [100000 x i32], ptr @memory0, i64 0, i64 %5, !dbg !39
  store i32 4, ptr %6, align 4, !dbg !40
  %7 = load i32, ptr %2, align 4, !dbg !41
  %8 = sext i32 %7 to i64, !dbg !41
  %9 = inttoptr i64 %8 to ptr, !dbg !41
  call void @free(ptr noundef %9) #3, !dbg !42
  call void @free(ptr noundef null) #3, !dbg !43
  %10 = load i32, ptr %2, align 4, !dbg !44
  %11 = sext i32 %10 to i64, !dbg !46
  %12 = getelementptr inbounds [100000 x i32], ptr @memory0, i64 0, i64 %11, !dbg !46
  %13 = load i32, ptr %12, align 4, !dbg !46
  %14 = icmp ne i32 %13, 4, !dbg !47
  br i1 %14, label %15, label %16, !dbg !48

15:                                               ; preds = %0
  call void @reach_error(), !dbg !49
  br label %16, !dbg !49

16:                                               ; preds = %15, %0
  ret i32 0, !dbg !50
}

; Function Attrs: nounwind
declare void @free(ptr noundef) #1

declare void @reach_error() #2

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { nounwind }

!llvm.dbg.cu = !{!2}
!llvm.module.flags = !{!11, !12, !13, !14, !15, !16, !17}
!llvm.ident = !{!18}

!0 = !DIGlobalVariableExpression(var: !1, expr: !DIExpression())
!1 = distinct !DIGlobalVariable(name: "memory0_freeIndex", scope: !2, file: !3, line: 7, type: !8, isLocal: false, isDefinition: true)
!2 = distinct !DICompileUnit(language: DW_LANG_C11, file: !3, producer: "Ubuntu clang version 19.1.7 (++20250804090312+cd708029e0b2-1~exp1~20250804210325.79)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, globals: !4, splitDebugInlining: false, nameTableKind: None)
!3 = !DIFile(filename: "p4_free_safe_true.c", directory: "/w", checksumkind: CSK_MD5, checksum: "8d938d81d92baf9ecf7c46672dd8d591")
!4 = !{!0, !5}
!5 = !DIGlobalVariableExpression(var: !6, expr: !DIExpression())
!6 = distinct !DIGlobalVariable(name: "memory0", scope: !2, file: !3, line: 6, type: !7, isLocal: false, isDefinition: true)
!7 = !DICompositeType(tag: DW_TAG_array_type, baseType: !8, size: 3200000, elements: !9)
!8 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!9 = !{!10}
!10 = !DISubrange(count: 100000)
!11 = !{i32 7, !"Dwarf Version", i32 5}
!12 = !{i32 2, !"Debug Info Version", i32 3}
!13 = !{i32 1, !"wchar_size", i32 4}
!14 = !{i32 8, !"PIC Level", i32 2}
!15 = !{i32 7, !"PIE Level", i32 2}
!16 = !{i32 7, !"uwtable", i32 2}
!17 = !{i32 7, !"frame-pointer", i32 2}
!18 = !{!"Ubuntu clang version 19.1.7 (++20250804090312+cd708029e0b2-1~exp1~20250804210325.79)"}
!19 = distinct !DISubprogram(name: "allocate_memory0", scope: !3, file: !3, line: 8, type: !20, scopeLine: 8, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !22)
!20 = !DISubroutineType(types: !21)
!21 = !{!8, !8}
!22 = !{}
!23 = !DILocalVariable(name: "size", arg: 1, scope: !19, file: !3, line: 8, type: !8)
!24 = !DILocation(line: 8, column: 26, scope: !19)
!25 = !DILocalVariable(name: "a", scope: !19, file: !3, line: 8, type: !8)
!26 = !DILocation(line: 8, column: 38, scope: !19)
!27 = !DILocation(line: 8, column: 42, scope: !19)
!28 = !DILocation(line: 8, column: 82, scope: !19)
!29 = !DILocation(line: 8, column: 79, scope: !19)
!30 = !DILocation(line: 8, column: 95, scope: !19)
!31 = !DILocation(line: 8, column: 88, scope: !19)
!32 = distinct !DISubprogram(name: "main", scope: !3, file: !3, line: 9, type: !33, scopeLine: 9, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !22)
!33 = !DISubroutineType(types: !34)
!34 = !{!8}
!35 = !DILocalVariable(name: "p", scope: !32, file: !3, line: 10, type: !8)
!36 = !DILocation(line: 10, column: 7, scope: !32)
!37 = !DILocation(line: 10, column: 11, scope: !32)
!38 = !DILocation(line: 11, column: 11, scope: !32)
!39 = !DILocation(line: 11, column: 3, scope: !32)
!40 = !DILocation(line: 11, column: 14, scope: !32)
!41 = !DILocation(line: 12, column: 8, scope: !32)
!42 = !DILocation(line: 12, column: 3, scope: !32)
!43 = !DILocation(line: 13, column: 3, scope: !32)
!44 = !DILocation(line: 14, column: 15, scope: !45)
!45 = distinct !DILexicalBlock(scope: !32, file: !3, line: 14, column: 7)
!46 = !DILocation(line: 14, column: 7, scope: !45)
!47 = !DILocation(line: 14, column: 18, scope: !45)
!48 = !DILocation(line: 14, column: 7, scope: !32)
!49 = !DILocation(line: 14, column: 24, scope: !45)
!50 = !DILocation(line: 15, column: 3, scope: !32)
