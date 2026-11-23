; ModuleID = 'hoist/ptrbound_term_fc.c'
source_filename = "hoist/ptrbound_term_fc.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

@p2a_mem0_free = dso_local global i32 1, align 4, !dbg !0
@p2a_mem0 = dso_local global [100000 x i32] zeroinitializer, align 16, !dbg !5

; Function Attrs: noinline nounwind uwtable
define dso_local void @count(i32 noundef %0) #0 !dbg !19 {
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 %0, ptr %2, align 4
    #dbg_declare(ptr %2, !23, !DIExpression(), !24)
    #dbg_declare(ptr %3, !25, !DIExpression(), !26)
  store i32 0, ptr %3, align 4, !dbg !26
  br label %4, !dbg !27

4:                                                ; preds = %11, %1
  %5 = load i32, ptr %3, align 4, !dbg !28
  %6 = load i32, ptr %2, align 4, !dbg !29
  %7 = sext i32 %6 to i64, !dbg !30
  %8 = getelementptr inbounds [100000 x i32], ptr @p2a_mem0, i64 0, i64 %7, !dbg !30
  %9 = load i32, ptr %8, align 4, !dbg !30
  %10 = icmp slt i32 %5, %9, !dbg !31
  br i1 %10, label %11, label %14, !dbg !27

11:                                               ; preds = %4
  %12 = load i32, ptr %3, align 4, !dbg !32
  %13 = add nsw i32 %12, 1, !dbg !32
  store i32 %13, ptr %3, align 4, !dbg !32
  br label %4, !dbg !27, !llvm.loop !33

14:                                               ; preds = %4
  ret void, !dbg !34
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !35 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !38, !DIExpression(), !39)
    #dbg_declare(ptr %3, !40, !DIExpression(), !41)
  call void @__p2a_arbitrary_p2a_mem0(), !dbg !42
  %4 = call i32 @p2a_alloc0(i32 noundef 1), !dbg !43
  store i32 %4, ptr %2, align 4, !dbg !44
  %5 = call i32 @__VERIFIER_nondet_int(), !dbg !45
  %6 = load i32, ptr %2, align 4, !dbg !46
  %7 = sext i32 %6 to i64, !dbg !47
  %8 = getelementptr inbounds [100000 x i32], ptr @p2a_mem0, i64 0, i64 %7, !dbg !47
  store i32 %5, ptr %8, align 4, !dbg !48
  %9 = load i32, ptr %2, align 4, !dbg !49
  call void @count(i32 noundef %9), !dbg !50
  store i32 0, ptr %3, align 4, !dbg !51
  %10 = load i32, ptr %3, align 4, !dbg !52
  ret i32 %10, !dbg !53
}

; Function Attrs: noinline nounwind uwtable
define dso_local void @__p2a_arbitrary_p2a_mem0() #0 !dbg !54 {
  ret void, !dbg !57
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @p2a_alloc0(i32 noundef %0) #0 !dbg !58 {
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 %0, ptr %2, align 4
    #dbg_declare(ptr %2, !61, !DIExpression(), !62)
    #dbg_declare(ptr %3, !63, !DIExpression(), !64)
  %4 = load i32, ptr @p2a_mem0_free, align 4, !dbg !65
  store i32 %4, ptr %3, align 4, !dbg !66
  %5 = load i32, ptr %2, align 4, !dbg !67
  %6 = load i32, ptr @p2a_mem0_free, align 4, !dbg !68
  %7 = add nsw i32 %6, %5, !dbg !68
  store i32 %7, ptr @p2a_mem0_free, align 4, !dbg !68
  %8 = load i32, ptr %3, align 4, !dbg !69
  ret i32 %8, !dbg !70
}

declare i32 @__VERIFIER_nondet_int() #1

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.dbg.cu = !{!2}
!llvm.module.flags = !{!11, !12, !13, !14, !15, !16, !17}
!llvm.ident = !{!18}

!0 = !DIGlobalVariableExpression(var: !1, expr: !DIExpression())
!1 = distinct !DIGlobalVariable(name: "p2a_mem0_free", scope: !2, file: !3, line: 5, type: !8, isLocal: false, isDefinition: true)
!2 = distinct !DICompileUnit(language: DW_LANG_C11, file: !3, producer: "Ubuntu clang version 19.1.7 (++20250804090312+cd708029e0b2-1~exp1~20250804210325.79)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, globals: !4, splitDebugInlining: false, nameTableKind: None)
!3 = !DIFile(filename: "hoist/ptrbound_term_fc.c", directory: "/s", checksumkind: CSK_MD5, checksum: "c5ddaba89bed0d1adc39eecc26a19c8e")
!4 = !{!0, !5}
!5 = !DIGlobalVariableExpression(var: !6, expr: !DIExpression())
!6 = distinct !DIGlobalVariable(name: "p2a_mem0", scope: !2, file: !3, line: 4, type: !7, isLocal: false, isDefinition: true)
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
!19 = distinct !DISubprogram(name: "count", scope: !3, file: !3, line: 10, type: !20, scopeLine: 11, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !22)
!20 = !DISubroutineType(types: !21)
!21 = !{null, !8}
!22 = !{}
!23 = !DILocalVariable(name: "n", arg: 1, scope: !19, file: !3, line: 10, type: !8)
!24 = !DILocation(line: 10, column: 16, scope: !19)
!25 = !DILocalVariable(name: "i", scope: !19, file: !3, line: 12, type: !8)
!26 = !DILocation(line: 12, column: 7, scope: !19)
!27 = !DILocation(line: 13, column: 3, scope: !19)
!28 = !DILocation(line: 13, column: 10, scope: !19)
!29 = !DILocation(line: 13, column: 23, scope: !19)
!30 = !DILocation(line: 13, column: 14, scope: !19)
!31 = !DILocation(line: 13, column: 12, scope: !19)
!32 = !DILocation(line: 13, column: 29, scope: !19)
!33 = distinct !{!33, !27, !32}
!34 = !DILocation(line: 14, column: 3, scope: !19)
!35 = distinct !DISubprogram(name: "main", scope: !3, file: !3, line: 17, type: !36, scopeLine: 18, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !22)
!36 = !DISubroutineType(types: !37)
!37 = !{!8}
!38 = !DILocalVariable(name: "n_addr", scope: !35, file: !3, line: 19, type: !8)
!39 = !DILocation(line: 19, column: 7, scope: !35)
!40 = !DILocalVariable(name: "__retres", scope: !35, file: !3, line: 20, type: !8)
!41 = !DILocation(line: 20, column: 7, scope: !35)
!42 = !DILocation(line: 21, column: 3, scope: !35)
!43 = !DILocation(line: 22, column: 12, scope: !35)
!44 = !DILocation(line: 22, column: 10, scope: !35)
!45 = !DILocation(line: 23, column: 22, scope: !35)
!46 = !DILocation(line: 23, column: 12, scope: !35)
!47 = !DILocation(line: 23, column: 3, scope: !35)
!48 = !DILocation(line: 23, column: 20, scope: !35)
!49 = !DILocation(line: 24, column: 9, scope: !35)
!50 = !DILocation(line: 24, column: 3, scope: !35)
!51 = !DILocation(line: 25, column: 12, scope: !35)
!52 = !DILocation(line: 26, column: 10, scope: !35)
!53 = !DILocation(line: 26, column: 3, scope: !35)
!54 = distinct !DISubprogram(name: "__p2a_arbitrary_p2a_mem0", scope: !3, file: !3, line: 37, type: !55, scopeLine: 38, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2)
!55 = !DISubroutineType(types: !56)
!56 = !{null}
!57 = !DILocation(line: 39, column: 3, scope: !54)
!58 = distinct !DISubprogram(name: "p2a_alloc0", scope: !3, file: !3, line: 29, type: !59, scopeLine: 30, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !22)
!59 = !DISubroutineType(types: !60)
!60 = !{!8, !8}
!61 = !DILocalVariable(name: "n", arg: 1, scope: !58, file: !3, line: 29, type: !8)
!62 = !DILocation(line: 29, column: 20, scope: !58)
!63 = !DILocalVariable(name: "r", scope: !58, file: !3, line: 31, type: !8)
!64 = !DILocation(line: 31, column: 7, scope: !58)
!65 = !DILocation(line: 32, column: 7, scope: !58)
!66 = !DILocation(line: 32, column: 5, scope: !58)
!67 = !DILocation(line: 33, column: 20, scope: !58)
!68 = !DILocation(line: 33, column: 17, scope: !58)
!69 = !DILocation(line: 34, column: 10, scope: !58)
!70 = !DILocation(line: 34, column: 3, scope: !58)
