; ModuleID = 'hoist/storedec_term_fc.c'
source_filename = "hoist/storedec_term_fc.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

@p2a_mem0_free = dso_local global i32 1, align 4, !dbg !0
@p2a_mem0 = dso_local global [100000 x i32] zeroinitializer, align 16, !dbg !5

; Function Attrs: noinline nounwind uwtable
define dso_local void @f(i32 noundef %0) #0 !dbg !19 {
  %2 = alloca i32, align 4
  store i32 %0, ptr %2, align 4
    #dbg_declare(ptr %2, !23, !DIExpression(), !24)
  br label %3, !dbg !25

3:                                                ; preds = %9, %1
  %4 = load i32, ptr %2, align 4, !dbg !26
  %5 = sext i32 %4 to i64, !dbg !27
  %6 = getelementptr inbounds [100000 x i32], ptr @p2a_mem0, i64 0, i64 %5, !dbg !27
  %7 = load i32, ptr %6, align 4, !dbg !27
  %8 = icmp sgt i32 %7, 0, !dbg !28
  br i1 %8, label %9, label %15, !dbg !25

9:                                                ; preds = %3
  %10 = load i32, ptr %2, align 4, !dbg !29
  %11 = sext i32 %10 to i64, !dbg !30
  %12 = getelementptr inbounds [100000 x i32], ptr @p2a_mem0, i64 0, i64 %11, !dbg !30
  %13 = load i32, ptr %12, align 4, !dbg !31
  %14 = add nsw i32 %13, -1, !dbg !31
  store i32 %14, ptr %12, align 4, !dbg !31
  br label %3, !dbg !25, !llvm.loop !32

15:                                               ; preds = %3
  ret void, !dbg !33
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !34 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !37, !DIExpression(), !38)
    #dbg_declare(ptr %3, !39, !DIExpression(), !40)
  call void @__p2a_arbitrary_p2a_mem0(), !dbg !41
  %4 = call i32 @p2a_alloc0(i32 noundef 1), !dbg !42
  store i32 %4, ptr %2, align 4, !dbg !43
  %5 = call i32 @__VERIFIER_nondet_int(), !dbg !44
  %6 = load i32, ptr %2, align 4, !dbg !45
  %7 = sext i32 %6 to i64, !dbg !46
  %8 = getelementptr inbounds [100000 x i32], ptr @p2a_mem0, i64 0, i64 %7, !dbg !46
  store i32 %5, ptr %8, align 4, !dbg !47
  %9 = load i32, ptr %2, align 4, !dbg !48
  call void @f(i32 noundef %9), !dbg !49
  store i32 0, ptr %3, align 4, !dbg !50
  %10 = load i32, ptr %3, align 4, !dbg !51
  ret i32 %10, !dbg !52
}

; Function Attrs: noinline nounwind uwtable
define dso_local void @__p2a_arbitrary_p2a_mem0() #0 !dbg !53 {
  ret void, !dbg !56
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @p2a_alloc0(i32 noundef %0) #0 !dbg !57 {
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 %0, ptr %2, align 4
    #dbg_declare(ptr %2, !60, !DIExpression(), !61)
    #dbg_declare(ptr %3, !62, !DIExpression(), !63)
  %4 = load i32, ptr @p2a_mem0_free, align 4, !dbg !64
  store i32 %4, ptr %3, align 4, !dbg !65
  %5 = load i32, ptr %2, align 4, !dbg !66
  %6 = load i32, ptr @p2a_mem0_free, align 4, !dbg !67
  %7 = add nsw i32 %6, %5, !dbg !67
  store i32 %7, ptr @p2a_mem0_free, align 4, !dbg !67
  %8 = load i32, ptr %3, align 4, !dbg !68
  ret i32 %8, !dbg !69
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
!3 = !DIFile(filename: "hoist/storedec_term_fc.c", directory: "/s", checksumkind: CSK_MD5, checksum: "f76f9f974e39f67c861596c215b124e3")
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
!19 = distinct !DISubprogram(name: "f", scope: !3, file: !3, line: 10, type: !20, scopeLine: 11, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !22)
!20 = !DISubroutineType(types: !21)
!21 = !{null, !8}
!22 = !{}
!23 = !DILocalVariable(name: "n", arg: 1, scope: !19, file: !3, line: 10, type: !8)
!24 = !DILocation(line: 10, column: 12, scope: !19)
!25 = !DILocation(line: 12, column: 3, scope: !19)
!26 = !DILocation(line: 12, column: 19, scope: !19)
!27 = !DILocation(line: 12, column: 10, scope: !19)
!28 = !DILocation(line: 12, column: 22, scope: !19)
!29 = !DILocation(line: 12, column: 37, scope: !19)
!30 = !DILocation(line: 12, column: 28, scope: !19)
!31 = !DILocation(line: 12, column: 41, scope: !19)
!32 = distinct !{!32, !25, !31}
!33 = !DILocation(line: 13, column: 3, scope: !19)
!34 = distinct !DISubprogram(name: "main", scope: !3, file: !3, line: 16, type: !35, scopeLine: 17, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !22)
!35 = !DISubroutineType(types: !36)
!36 = !{!8}
!37 = !DILocalVariable(name: "n_addr", scope: !34, file: !3, line: 18, type: !8)
!38 = !DILocation(line: 18, column: 7, scope: !34)
!39 = !DILocalVariable(name: "__retres", scope: !34, file: !3, line: 19, type: !8)
!40 = !DILocation(line: 19, column: 7, scope: !34)
!41 = !DILocation(line: 20, column: 3, scope: !34)
!42 = !DILocation(line: 21, column: 12, scope: !34)
!43 = !DILocation(line: 21, column: 10, scope: !34)
!44 = !DILocation(line: 22, column: 22, scope: !34)
!45 = !DILocation(line: 22, column: 12, scope: !34)
!46 = !DILocation(line: 22, column: 3, scope: !34)
!47 = !DILocation(line: 22, column: 20, scope: !34)
!48 = !DILocation(line: 23, column: 5, scope: !34)
!49 = !DILocation(line: 23, column: 3, scope: !34)
!50 = !DILocation(line: 24, column: 12, scope: !34)
!51 = !DILocation(line: 25, column: 10, scope: !34)
!52 = !DILocation(line: 25, column: 3, scope: !34)
!53 = distinct !DISubprogram(name: "__p2a_arbitrary_p2a_mem0", scope: !3, file: !3, line: 36, type: !54, scopeLine: 37, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2)
!54 = !DISubroutineType(types: !55)
!55 = !{null}
!56 = !DILocation(line: 38, column: 3, scope: !53)
!57 = distinct !DISubprogram(name: "p2a_alloc0", scope: !3, file: !3, line: 28, type: !58, scopeLine: 29, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !22)
!58 = !DISubroutineType(types: !59)
!59 = !{!8, !8}
!60 = !DILocalVariable(name: "n", arg: 1, scope: !57, file: !3, line: 28, type: !8)
!61 = !DILocation(line: 28, column: 20, scope: !57)
!62 = !DILocalVariable(name: "r", scope: !57, file: !3, line: 30, type: !8)
!63 = !DILocation(line: 30, column: 7, scope: !57)
!64 = !DILocation(line: 31, column: 7, scope: !57)
!65 = !DILocation(line: 31, column: 5, scope: !57)
!66 = !DILocation(line: 32, column: 20, scope: !57)
!67 = !DILocation(line: 32, column: 17, scope: !57)
!68 = !DILocation(line: 33, column: 10, scope: !57)
!69 = !DILocation(line: 33, column: 3, scope: !57)
