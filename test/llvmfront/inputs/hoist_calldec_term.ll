; ModuleID = 'hoist/calldec_term_fc.c'
source_filename = "hoist/calldec_term_fc.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

@p2a_mem0_free = dso_local global i32 1, align 4, !dbg !0
@p2a_mem0 = dso_local global [100000 x i32] zeroinitializer, align 16, !dbg !8
@gp = dso_local global i32 0, align 4, !dbg !5

; Function Attrs: noinline nounwind uwtable
define dso_local void @g() #0 !dbg !21 {
  %1 = load i32, ptr @gp, align 4, !dbg !24
  %2 = sext i32 %1 to i64, !dbg !25
  %3 = getelementptr inbounds [100000 x i32], ptr @p2a_mem0, i64 0, i64 %2, !dbg !25
  %4 = load i32, ptr %3, align 4, !dbg !26
  %5 = add nsw i32 %4, -1, !dbg !26
  store i32 %5, ptr %3, align 4, !dbg !26
  ret void, !dbg !27
}

; Function Attrs: noinline nounwind uwtable
define dso_local void @f(i32 noundef %0) #0 !dbg !28 {
  %2 = alloca i32, align 4
  store i32 %0, ptr %2, align 4
    #dbg_declare(ptr %2, !32, !DIExpression(), !33)
  %3 = load i32, ptr %2, align 4, !dbg !34
  store i32 %3, ptr @gp, align 4, !dbg !35
  br label %4, !dbg !36

4:                                                ; preds = %10, %1
  %5 = load i32, ptr %2, align 4, !dbg !37
  %6 = sext i32 %5 to i64, !dbg !38
  %7 = getelementptr inbounds [100000 x i32], ptr @p2a_mem0, i64 0, i64 %6, !dbg !38
  %8 = load i32, ptr %7, align 4, !dbg !38
  %9 = icmp sgt i32 %8, 0, !dbg !39
  br i1 %9, label %10, label %11, !dbg !36

10:                                               ; preds = %4
  call void @g(), !dbg !40
  br label %4, !dbg !36, !llvm.loop !41

11:                                               ; preds = %4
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
  %5 = call i32 @__VERIFIER_nondet_int(), !dbg !54
  %6 = load i32, ptr %2, align 4, !dbg !55
  %7 = sext i32 %6 to i64, !dbg !56
  %8 = getelementptr inbounds [100000 x i32], ptr @p2a_mem0, i64 0, i64 %7, !dbg !56
  store i32 %5, ptr %8, align 4, !dbg !57
  %9 = load i32, ptr %2, align 4, !dbg !58
  call void @f(i32 noundef %9), !dbg !59
  store i32 0, ptr %3, align 4, !dbg !60
  %10 = load i32, ptr %3, align 4, !dbg !61
  ret i32 %10, !dbg !62
}

; Function Attrs: noinline nounwind uwtable
define dso_local void @__p2a_arbitrary_p2a_mem0() #0 !dbg !63 {
  ret void, !dbg !64
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @p2a_alloc0(i32 noundef %0) #0 !dbg !65 {
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 %0, ptr %2, align 4
    #dbg_declare(ptr %2, !68, !DIExpression(), !69)
    #dbg_declare(ptr %3, !70, !DIExpression(), !71)
  %4 = load i32, ptr @p2a_mem0_free, align 4, !dbg !72
  store i32 %4, ptr %3, align 4, !dbg !73
  %5 = load i32, ptr %2, align 4, !dbg !74
  %6 = load i32, ptr @p2a_mem0_free, align 4, !dbg !75
  %7 = add nsw i32 %6, %5, !dbg !75
  store i32 %7, ptr @p2a_mem0_free, align 4, !dbg !75
  %8 = load i32, ptr %3, align 4, !dbg !76
  ret i32 %8, !dbg !77
}

declare i32 @__VERIFIER_nondet_int() #1

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }

!llvm.dbg.cu = !{!2}
!llvm.module.flags = !{!13, !14, !15, !16, !17, !18, !19}
!llvm.ident = !{!20}

!0 = !DIGlobalVariableExpression(var: !1, expr: !DIExpression())
!1 = distinct !DIGlobalVariable(name: "p2a_mem0_free", scope: !2, file: !3, line: 6, type: !7, isLocal: false, isDefinition: true)
!2 = distinct !DICompileUnit(language: DW_LANG_C11, file: !3, producer: "Ubuntu clang version 19.1.7 (++20250804090312+cd708029e0b2-1~exp1~20250804210325.79)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, globals: !4, splitDebugInlining: false, nameTableKind: None)
!3 = !DIFile(filename: "hoist/calldec_term_fc.c", directory: "/s", checksumkind: CSK_MD5, checksum: "6423297ecddab0960a3656479de09093")
!4 = !{!0, !5, !8}
!5 = !DIGlobalVariableExpression(var: !6, expr: !DIExpression())
!6 = distinct !DIGlobalVariable(name: "gp", scope: !2, file: !3, line: 4, type: !7, isLocal: false, isDefinition: true)
!7 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!8 = !DIGlobalVariableExpression(var: !9, expr: !DIExpression())
!9 = distinct !DIGlobalVariable(name: "p2a_mem0", scope: !2, file: !3, line: 5, type: !10, isLocal: false, isDefinition: true)
!10 = !DICompositeType(tag: DW_TAG_array_type, baseType: !7, size: 3200000, elements: !11)
!11 = !{!12}
!12 = !DISubrange(count: 100000)
!13 = !{i32 7, !"Dwarf Version", i32 5}
!14 = !{i32 2, !"Debug Info Version", i32 3}
!15 = !{i32 1, !"wchar_size", i32 4}
!16 = !{i32 8, !"PIC Level", i32 2}
!17 = !{i32 7, !"PIE Level", i32 2}
!18 = !{i32 7, !"uwtable", i32 2}
!19 = !{i32 7, !"frame-pointer", i32 2}
!20 = !{!"Ubuntu clang version 19.1.7 (++20250804090312+cd708029e0b2-1~exp1~20250804210325.79)"}
!21 = distinct !DISubprogram(name: "g", scope: !3, file: !3, line: 11, type: !22, scopeLine: 12, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2)
!22 = !DISubroutineType(types: !23)
!23 = !{null}
!24 = !DILocation(line: 13, column: 13, scope: !21)
!25 = !DILocation(line: 13, column: 4, scope: !21)
!26 = !DILocation(line: 13, column: 18, scope: !21)
!27 = !DILocation(line: 14, column: 3, scope: !21)
!28 = distinct !DISubprogram(name: "f", scope: !3, file: !3, line: 17, type: !29, scopeLine: 18, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !31)
!29 = !DISubroutineType(types: !30)
!30 = !{null, !7}
!31 = !{}
!32 = !DILocalVariable(name: "n", arg: 1, scope: !28, file: !3, line: 17, type: !7)
!33 = !DILocation(line: 17, column: 12, scope: !28)
!34 = !DILocation(line: 19, column: 8, scope: !28)
!35 = !DILocation(line: 19, column: 6, scope: !28)
!36 = !DILocation(line: 20, column: 3, scope: !28)
!37 = !DILocation(line: 20, column: 19, scope: !28)
!38 = !DILocation(line: 20, column: 10, scope: !28)
!39 = !DILocation(line: 20, column: 22, scope: !28)
!40 = !DILocation(line: 20, column: 27, scope: !28)
!41 = distinct !{!41, !36, !42}
!42 = !DILocation(line: 20, column: 29, scope: !28)
!43 = !DILocation(line: 21, column: 3, scope: !28)
!44 = distinct !DISubprogram(name: "main", scope: !3, file: !3, line: 24, type: !45, scopeLine: 25, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !31)
!45 = !DISubroutineType(types: !46)
!46 = !{!7}
!47 = !DILocalVariable(name: "n_addr", scope: !44, file: !3, line: 26, type: !7)
!48 = !DILocation(line: 26, column: 7, scope: !44)
!49 = !DILocalVariable(name: "__retres", scope: !44, file: !3, line: 27, type: !7)
!50 = !DILocation(line: 27, column: 7, scope: !44)
!51 = !DILocation(line: 28, column: 3, scope: !44)
!52 = !DILocation(line: 29, column: 12, scope: !44)
!53 = !DILocation(line: 29, column: 10, scope: !44)
!54 = !DILocation(line: 30, column: 22, scope: !44)
!55 = !DILocation(line: 30, column: 12, scope: !44)
!56 = !DILocation(line: 30, column: 3, scope: !44)
!57 = !DILocation(line: 30, column: 20, scope: !44)
!58 = !DILocation(line: 31, column: 5, scope: !44)
!59 = !DILocation(line: 31, column: 3, scope: !44)
!60 = !DILocation(line: 32, column: 12, scope: !44)
!61 = !DILocation(line: 33, column: 10, scope: !44)
!62 = !DILocation(line: 33, column: 3, scope: !44)
!63 = distinct !DISubprogram(name: "__p2a_arbitrary_p2a_mem0", scope: !3, file: !3, line: 44, type: !22, scopeLine: 45, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2)
!64 = !DILocation(line: 46, column: 3, scope: !63)
!65 = distinct !DISubprogram(name: "p2a_alloc0", scope: !3, file: !3, line: 36, type: !66, scopeLine: 37, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !31)
!66 = !DISubroutineType(types: !67)
!67 = !{!7, !7}
!68 = !DILocalVariable(name: "n", arg: 1, scope: !65, file: !3, line: 36, type: !7)
!69 = !DILocation(line: 36, column: 20, scope: !65)
!70 = !DILocalVariable(name: "r", scope: !65, file: !3, line: 38, type: !7)
!71 = !DILocation(line: 38, column: 7, scope: !65)
!72 = !DILocation(line: 39, column: 7, scope: !65)
!73 = !DILocation(line: 39, column: 5, scope: !65)
!74 = !DILocation(line: 40, column: 20, scope: !65)
!75 = !DILocation(line: 40, column: 17, scope: !65)
!76 = !DILocation(line: 41, column: 10, scope: !65)
!77 = !DILocation(line: 41, column: 3, scope: !65)
