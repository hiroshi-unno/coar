; ModuleID = 'hoist/zerotrip_true_fc.c'
source_filename = "hoist/zerotrip_true_fc.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

@p2a_mem0_free = dso_local global i32 1, align 4, !dbg !0
@p2a_mem0 = dso_local global [100000 x i32] zeroinitializer, align 16, !dbg !5

; Function Attrs: noinline nounwind uwtable
define dso_local void @reach_error() #0 !dbg !19 {
  call void @abort() #2, !dbg !22
  unreachable, !dbg !22
}

; Function Attrs: noreturn nounwind
declare void @abort() #1

; Function Attrs: noinline nounwind uwtable
define dso_local void @f(i32 noundef %0) #0 !dbg !23 {
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 %0, ptr %2, align 4
    #dbg_declare(ptr %2, !27, !DIExpression(), !28)
    #dbg_declare(ptr %3, !29, !DIExpression(), !30)
  store i32 0, ptr %3, align 4, !dbg !30
  br label %4, !dbg !31

4:                                                ; preds = %11, %1
  %5 = load i32, ptr %3, align 4, !dbg !32
  %6 = load i32, ptr %2, align 4, !dbg !33
  %7 = sext i32 %6 to i64, !dbg !34
  %8 = getelementptr inbounds [100000 x i32], ptr @p2a_mem0, i64 0, i64 %7, !dbg !34
  %9 = load i32, ptr %8, align 4, !dbg !34
  %10 = icmp slt i32 %5, %9, !dbg !35
  br i1 %10, label %11, label %14, !dbg !31

11:                                               ; preds = %4
  %12 = load i32, ptr %3, align 4, !dbg !36
  %13 = add nsw i32 %12, 1, !dbg !36
  store i32 %13, ptr %3, align 4, !dbg !36
  br label %4, !dbg !31, !llvm.loop !37

14:                                               ; preds = %4
  %15 = load i32, ptr %3, align 4, !dbg !38
  %16 = icmp slt i32 %15, 0, !dbg !40
  br i1 %16, label %17, label %18, !dbg !41

17:                                               ; preds = %14
  call void @reach_error(), !dbg !42
  br label %18, !dbg !42

18:                                               ; preds = %17, %14
  ret void, !dbg !43
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !44 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !47, !DIExpression(), !48)
    #dbg_declare(ptr %3, !49, !DIExpression(), !50)
  call void @__p2a_arbitrary_p2a_mem0(), !dbg !51
  %4 = call i32 @p2a_alloc0(i32 noundef 1), !dbg !52
  store i32 %4, ptr %2, align 4, !dbg !53
  %5 = load i32, ptr %2, align 4, !dbg !54
  %6 = sext i32 %5 to i64, !dbg !55
  %7 = getelementptr inbounds [100000 x i32], ptr @p2a_mem0, i64 0, i64 %6, !dbg !55
  store i32 -5, ptr %7, align 4, !dbg !56
  %8 = load i32, ptr %2, align 4, !dbg !57
  call void @f(i32 noundef %8), !dbg !58
  store i32 0, ptr %3, align 4, !dbg !59
  %9 = load i32, ptr %3, align 4, !dbg !60
  ret i32 %9, !dbg !61
}

; Function Attrs: noinline nounwind uwtable
define dso_local void @__p2a_arbitrary_p2a_mem0() #0 !dbg !62 {
  ret void, !dbg !63
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @p2a_alloc0(i32 noundef %0) #0 !dbg !64 {
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 %0, ptr %2, align 4
    #dbg_declare(ptr %2, !67, !DIExpression(), !68)
    #dbg_declare(ptr %3, !69, !DIExpression(), !70)
  %4 = load i32, ptr @p2a_mem0_free, align 4, !dbg !71
  store i32 %4, ptr %3, align 4, !dbg !72
  %5 = load i32, ptr %2, align 4, !dbg !73
  %6 = load i32, ptr @p2a_mem0_free, align 4, !dbg !74
  %7 = add nsw i32 %6, %5, !dbg !74
  store i32 %7, ptr @p2a_mem0_free, align 4, !dbg !74
  %8 = load i32, ptr %3, align 4, !dbg !75
  ret i32 %8, !dbg !76
}

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { noreturn nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { noreturn nounwind }

!llvm.dbg.cu = !{!2}
!llvm.module.flags = !{!11, !12, !13, !14, !15, !16, !17}
!llvm.ident = !{!18}

!0 = !DIGlobalVariableExpression(var: !1, expr: !DIExpression())
!1 = distinct !DIGlobalVariable(name: "p2a_mem0_free", scope: !2, file: !3, line: 5, type: !8, isLocal: false, isDefinition: true)
!2 = distinct !DICompileUnit(language: DW_LANG_C11, file: !3, producer: "Ubuntu clang version 19.1.7 (++20250804090312+cd708029e0b2-1~exp1~20250804210325.79)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, globals: !4, splitDebugInlining: false, nameTableKind: None)
!3 = !DIFile(filename: "hoist/zerotrip_true_fc.c", directory: "/s", checksumkind: CSK_MD5, checksum: "ffd4c6e5e36cc5e9aefea82427d5dc9e")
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
!19 = distinct !DISubprogram(name: "reach_error", scope: !3, file: !3, line: 10, type: !20, scopeLine: 11, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2)
!20 = !DISubroutineType(types: !21)
!21 = !{null}
!22 = !DILocation(line: 12, column: 3, scope: !19)
!23 = distinct !DISubprogram(name: "f", scope: !3, file: !3, line: 16, type: !24, scopeLine: 17, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !26)
!24 = !DISubroutineType(types: !25)
!25 = !{null, !8}
!26 = !{}
!27 = !DILocalVariable(name: "n", arg: 1, scope: !23, file: !3, line: 16, type: !8)
!28 = !DILocation(line: 16, column: 12, scope: !23)
!29 = !DILocalVariable(name: "i", scope: !23, file: !3, line: 18, type: !8)
!30 = !DILocation(line: 18, column: 7, scope: !23)
!31 = !DILocation(line: 19, column: 3, scope: !23)
!32 = !DILocation(line: 19, column: 10, scope: !23)
!33 = !DILocation(line: 19, column: 23, scope: !23)
!34 = !DILocation(line: 19, column: 14, scope: !23)
!35 = !DILocation(line: 19, column: 12, scope: !23)
!36 = !DILocation(line: 19, column: 29, scope: !23)
!37 = distinct !{!37, !31, !36}
!38 = !DILocation(line: 20, column: 7, scope: !39)
!39 = distinct !DILexicalBlock(scope: !23, file: !3, line: 20, column: 7)
!40 = !DILocation(line: 20, column: 9, scope: !39)
!41 = !DILocation(line: 20, column: 7, scope: !23)
!42 = !DILocation(line: 20, column: 14, scope: !39)
!43 = !DILocation(line: 21, column: 3, scope: !23)
!44 = distinct !DISubprogram(name: "main", scope: !3, file: !3, line: 24, type: !45, scopeLine: 25, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !26)
!45 = !DISubroutineType(types: !46)
!46 = !{!8}
!47 = !DILocalVariable(name: "n_addr", scope: !44, file: !3, line: 26, type: !8)
!48 = !DILocation(line: 26, column: 7, scope: !44)
!49 = !DILocalVariable(name: "__retres", scope: !44, file: !3, line: 27, type: !8)
!50 = !DILocation(line: 27, column: 7, scope: !44)
!51 = !DILocation(line: 28, column: 3, scope: !44)
!52 = !DILocation(line: 29, column: 12, scope: !44)
!53 = !DILocation(line: 29, column: 10, scope: !44)
!54 = !DILocation(line: 30, column: 12, scope: !44)
!55 = !DILocation(line: 30, column: 3, scope: !44)
!56 = !DILocation(line: 30, column: 20, scope: !44)
!57 = !DILocation(line: 31, column: 5, scope: !44)
!58 = !DILocation(line: 31, column: 3, scope: !44)
!59 = !DILocation(line: 32, column: 12, scope: !44)
!60 = !DILocation(line: 33, column: 10, scope: !44)
!61 = !DILocation(line: 33, column: 3, scope: !44)
!62 = distinct !DISubprogram(name: "__p2a_arbitrary_p2a_mem0", scope: !3, file: !3, line: 44, type: !20, scopeLine: 45, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2)
!63 = !DILocation(line: 46, column: 3, scope: !62)
!64 = distinct !DISubprogram(name: "p2a_alloc0", scope: !3, file: !3, line: 36, type: !65, scopeLine: 37, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !26)
!65 = !DISubroutineType(types: !66)
!66 = !{!8, !8}
!67 = !DILocalVariable(name: "n", arg: 1, scope: !64, file: !3, line: 36, type: !8)
!68 = !DILocation(line: 36, column: 20, scope: !64)
!69 = !DILocalVariable(name: "r", scope: !64, file: !3, line: 38, type: !8)
!70 = !DILocation(line: 38, column: 7, scope: !64)
!71 = !DILocation(line: 39, column: 7, scope: !64)
!72 = !DILocation(line: 39, column: 5, scope: !64)
!73 = !DILocation(line: 40, column: 20, scope: !64)
!74 = !DILocation(line: 40, column: 17, scope: !64)
!75 = !DILocation(line: 41, column: 10, scope: !64)
!76 = !DILocation(line: 41, column: 3, scope: !64)
