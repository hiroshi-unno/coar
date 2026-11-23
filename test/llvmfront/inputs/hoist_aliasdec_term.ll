; ModuleID = 'hoist/aliasdec_term_fc.c'
source_filename = "hoist/aliasdec_term_fc.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

@p2a_mem0_free = dso_local global i32 1, align 4, !dbg !0
@p2a_mem0 = dso_local global [100000 x i32] zeroinitializer, align 16, !dbg !5

; Function Attrs: noinline nounwind uwtable
define dso_local void @f(i32 noundef %0, i32 noundef %1) #0 !dbg !19 {
  %3 = alloca i32, align 4
  %4 = alloca i32, align 4
  store i32 %0, ptr %3, align 4
    #dbg_declare(ptr %3, !23, !DIExpression(), !24)
  store i32 %1, ptr %4, align 4
    #dbg_declare(ptr %4, !25, !DIExpression(), !26)
  br label %5, !dbg !27

5:                                                ; preds = %11, %2
  %6 = load i32, ptr %3, align 4, !dbg !28
  %7 = sext i32 %6 to i64, !dbg !29
  %8 = getelementptr inbounds [100000 x i32], ptr @p2a_mem0, i64 0, i64 %7, !dbg !29
  %9 = load i32, ptr %8, align 4, !dbg !29
  %10 = icmp sgt i32 %9, 0, !dbg !30
  br i1 %10, label %11, label %17, !dbg !27

11:                                               ; preds = %5
  %12 = load i32, ptr %4, align 4, !dbg !31
  %13 = sext i32 %12 to i64, !dbg !32
  %14 = getelementptr inbounds [100000 x i32], ptr @p2a_mem0, i64 0, i64 %13, !dbg !32
  %15 = load i32, ptr %14, align 4, !dbg !33
  %16 = add nsw i32 %15, -1, !dbg !33
  store i32 %16, ptr %14, align 4, !dbg !33
  br label %5, !dbg !27, !llvm.loop !34

17:                                               ; preds = %5
  ret void, !dbg !35
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !36 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !39, !DIExpression(), !40)
    #dbg_declare(ptr %3, !41, !DIExpression(), !42)
  call void @__p2a_arbitrary_p2a_mem0(), !dbg !43
  %4 = call i32 @p2a_alloc0(i32 noundef 1), !dbg !44
  store i32 %4, ptr %2, align 4, !dbg !45
  %5 = call i32 @__VERIFIER_nondet_int(), !dbg !46
  %6 = load i32, ptr %2, align 4, !dbg !47
  %7 = sext i32 %6 to i64, !dbg !48
  %8 = getelementptr inbounds [100000 x i32], ptr @p2a_mem0, i64 0, i64 %7, !dbg !48
  store i32 %5, ptr %8, align 4, !dbg !49
  %9 = load i32, ptr %2, align 4, !dbg !50
  %10 = load i32, ptr %2, align 4, !dbg !51
  call void @f(i32 noundef %9, i32 noundef %10), !dbg !52
  store i32 0, ptr %3, align 4, !dbg !53
  %11 = load i32, ptr %3, align 4, !dbg !54
  ret i32 %11, !dbg !55
}

; Function Attrs: noinline nounwind uwtable
define dso_local void @__p2a_arbitrary_p2a_mem0() #0 !dbg !56 {
  ret void, !dbg !59
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @p2a_alloc0(i32 noundef %0) #0 !dbg !60 {
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 %0, ptr %2, align 4
    #dbg_declare(ptr %2, !63, !DIExpression(), !64)
    #dbg_declare(ptr %3, !65, !DIExpression(), !66)
  %4 = load i32, ptr @p2a_mem0_free, align 4, !dbg !67
  store i32 %4, ptr %3, align 4, !dbg !68
  %5 = load i32, ptr %2, align 4, !dbg !69
  %6 = load i32, ptr @p2a_mem0_free, align 4, !dbg !70
  %7 = add nsw i32 %6, %5, !dbg !70
  store i32 %7, ptr @p2a_mem0_free, align 4, !dbg !70
  %8 = load i32, ptr %3, align 4, !dbg !71
  ret i32 %8, !dbg !72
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
!3 = !DIFile(filename: "hoist/aliasdec_term_fc.c", directory: "/s", checksumkind: CSK_MD5, checksum: "189258ca3f68497c6f8a7c687ad4d529")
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
!21 = !{null, !8, !8}
!22 = !{}
!23 = !DILocalVariable(name: "n", arg: 1, scope: !19, file: !3, line: 10, type: !8)
!24 = !DILocation(line: 10, column: 12, scope: !19)
!25 = !DILocalVariable(name: "m", arg: 2, scope: !19, file: !3, line: 10, type: !8)
!26 = !DILocation(line: 10, column: 19, scope: !19)
!27 = !DILocation(line: 12, column: 3, scope: !19)
!28 = !DILocation(line: 12, column: 19, scope: !19)
!29 = !DILocation(line: 12, column: 10, scope: !19)
!30 = !DILocation(line: 12, column: 22, scope: !19)
!31 = !DILocation(line: 12, column: 37, scope: !19)
!32 = !DILocation(line: 12, column: 28, scope: !19)
!33 = !DILocation(line: 12, column: 41, scope: !19)
!34 = distinct !{!34, !27, !33}
!35 = !DILocation(line: 13, column: 3, scope: !19)
!36 = distinct !DISubprogram(name: "main", scope: !3, file: !3, line: 16, type: !37, scopeLine: 17, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !22)
!37 = !DISubroutineType(types: !38)
!38 = !{!8}
!39 = !DILocalVariable(name: "n_addr", scope: !36, file: !3, line: 18, type: !8)
!40 = !DILocation(line: 18, column: 7, scope: !36)
!41 = !DILocalVariable(name: "__retres", scope: !36, file: !3, line: 19, type: !8)
!42 = !DILocation(line: 19, column: 7, scope: !36)
!43 = !DILocation(line: 20, column: 3, scope: !36)
!44 = !DILocation(line: 21, column: 12, scope: !36)
!45 = !DILocation(line: 21, column: 10, scope: !36)
!46 = !DILocation(line: 22, column: 22, scope: !36)
!47 = !DILocation(line: 22, column: 12, scope: !36)
!48 = !DILocation(line: 22, column: 3, scope: !36)
!49 = !DILocation(line: 22, column: 20, scope: !36)
!50 = !DILocation(line: 23, column: 5, scope: !36)
!51 = !DILocation(line: 23, column: 12, scope: !36)
!52 = !DILocation(line: 23, column: 3, scope: !36)
!53 = !DILocation(line: 24, column: 12, scope: !36)
!54 = !DILocation(line: 25, column: 10, scope: !36)
!55 = !DILocation(line: 25, column: 3, scope: !36)
!56 = distinct !DISubprogram(name: "__p2a_arbitrary_p2a_mem0", scope: !3, file: !3, line: 36, type: !57, scopeLine: 37, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2)
!57 = !DISubroutineType(types: !58)
!58 = !{null}
!59 = !DILocation(line: 38, column: 3, scope: !56)
!60 = distinct !DISubprogram(name: "p2a_alloc0", scope: !3, file: !3, line: 28, type: !61, scopeLine: 29, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !22)
!61 = !DISubroutineType(types: !62)
!62 = !{!8, !8}
!63 = !DILocalVariable(name: "n", arg: 1, scope: !60, file: !3, line: 28, type: !8)
!64 = !DILocation(line: 28, column: 20, scope: !60)
!65 = !DILocalVariable(name: "r", scope: !60, file: !3, line: 30, type: !8)
!66 = !DILocation(line: 30, column: 7, scope: !60)
!67 = !DILocation(line: 31, column: 7, scope: !60)
!68 = !DILocation(line: 31, column: 5, scope: !60)
!69 = !DILocation(line: 32, column: 20, scope: !60)
!70 = !DILocation(line: 32, column: 17, scope: !60)
!71 = !DILocation(line: 33, column: 10, scope: !60)
!72 = !DILocation(line: 33, column: 3, scope: !60)
