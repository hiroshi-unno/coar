; ModuleID = 'hoist/exituse_true_fc.c'
source_filename = "hoist/exituse_true_fc.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

@p2a_mem0_free = dso_local global i32 1, align 4, !dbg !0
@p2a_mem0 = dso_local global [100000 x i32] zeroinitializer, align 16, !dbg !5

; Function Attrs: noinline nounwind uwtable
define dso_local void @reach_error() #0 !dbg !19 {
  call void @abort() #3, !dbg !22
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
  %15 = load i32, ptr %2, align 4, !dbg !38
  %16 = sext i32 %15 to i64, !dbg !40
  %17 = getelementptr inbounds [100000 x i32], ptr @p2a_mem0, i64 0, i64 %16, !dbg !40
  %18 = load i32, ptr %17, align 4, !dbg !40
  %19 = icmp sge i32 %18, 0, !dbg !41
  br i1 %19, label %20, label %29, !dbg !42

20:                                               ; preds = %14
  %21 = load i32, ptr %3, align 4, !dbg !43
  %22 = load i32, ptr %2, align 4, !dbg !45
  %23 = sext i32 %22 to i64, !dbg !46
  %24 = getelementptr inbounds [100000 x i32], ptr @p2a_mem0, i64 0, i64 %23, !dbg !46
  %25 = load i32, ptr %24, align 4, !dbg !46
  %26 = icmp ne i32 %21, %25, !dbg !47
  br i1 %26, label %27, label %28, !dbg !48

27:                                               ; preds = %20
  call void @reach_error(), !dbg !49
  br label %28, !dbg !49

28:                                               ; preds = %27, %20
  br label %29, !dbg !50

29:                                               ; preds = %28, %14
  ret void, !dbg !51
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !52 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !55, !DIExpression(), !56)
    #dbg_declare(ptr %3, !57, !DIExpression(), !58)
  call void @__p2a_arbitrary_p2a_mem0(), !dbg !59
  %4 = call i32 @p2a_alloc0(i32 noundef 1), !dbg !60
  store i32 %4, ptr %2, align 4, !dbg !61
  %5 = call i32 @__VERIFIER_nondet_int(), !dbg !62
  %6 = load i32, ptr %2, align 4, !dbg !63
  %7 = sext i32 %6 to i64, !dbg !64
  %8 = getelementptr inbounds [100000 x i32], ptr @p2a_mem0, i64 0, i64 %7, !dbg !64
  store i32 %5, ptr %8, align 4, !dbg !65
  %9 = load i32, ptr %2, align 4, !dbg !66
  call void @f(i32 noundef %9), !dbg !67
  store i32 0, ptr %3, align 4, !dbg !68
  %10 = load i32, ptr %3, align 4, !dbg !69
  ret i32 %10, !dbg !70
}

; Function Attrs: noinline nounwind uwtable
define dso_local void @__p2a_arbitrary_p2a_mem0() #0 !dbg !71 {
  ret void, !dbg !72
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @p2a_alloc0(i32 noundef %0) #0 !dbg !73 {
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 %0, ptr %2, align 4
    #dbg_declare(ptr %2, !76, !DIExpression(), !77)
    #dbg_declare(ptr %3, !78, !DIExpression(), !79)
  %4 = load i32, ptr @p2a_mem0_free, align 4, !dbg !80
  store i32 %4, ptr %3, align 4, !dbg !81
  %5 = load i32, ptr %2, align 4, !dbg !82
  %6 = load i32, ptr @p2a_mem0_free, align 4, !dbg !83
  %7 = add nsw i32 %6, %5, !dbg !83
  store i32 %7, ptr @p2a_mem0_free, align 4, !dbg !83
  %8 = load i32, ptr %3, align 4, !dbg !84
  ret i32 %8, !dbg !85
}

declare i32 @__VERIFIER_nondet_int() #2

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { noreturn nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { noreturn nounwind }

!llvm.dbg.cu = !{!2}
!llvm.module.flags = !{!11, !12, !13, !14, !15, !16, !17}
!llvm.ident = !{!18}

!0 = !DIGlobalVariableExpression(var: !1, expr: !DIExpression())
!1 = distinct !DIGlobalVariable(name: "p2a_mem0_free", scope: !2, file: !3, line: 7, type: !8, isLocal: false, isDefinition: true)
!2 = distinct !DICompileUnit(language: DW_LANG_C11, file: !3, producer: "Ubuntu clang version 19.1.7 (++20250804090312+cd708029e0b2-1~exp1~20250804210325.79)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, globals: !4, splitDebugInlining: false, nameTableKind: None)
!3 = !DIFile(filename: "hoist/exituse_true_fc.c", directory: "/s", checksumkind: CSK_MD5, checksum: "ee82c660f6c427db39cf46c70ffd1b07")
!4 = !{!0, !5}
!5 = !DIGlobalVariableExpression(var: !6, expr: !DIExpression())
!6 = distinct !DIGlobalVariable(name: "p2a_mem0", scope: !2, file: !3, line: 6, type: !7, isLocal: false, isDefinition: true)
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
!19 = distinct !DISubprogram(name: "reach_error", scope: !3, file: !3, line: 12, type: !20, scopeLine: 13, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2)
!20 = !DISubroutineType(types: !21)
!21 = !{null}
!22 = !DILocation(line: 14, column: 3, scope: !19)
!23 = distinct !DISubprogram(name: "f", scope: !3, file: !3, line: 18, type: !24, scopeLine: 19, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !26)
!24 = !DISubroutineType(types: !25)
!25 = !{null, !8}
!26 = !{}
!27 = !DILocalVariable(name: "n", arg: 1, scope: !23, file: !3, line: 18, type: !8)
!28 = !DILocation(line: 18, column: 12, scope: !23)
!29 = !DILocalVariable(name: "i", scope: !23, file: !3, line: 20, type: !8)
!30 = !DILocation(line: 20, column: 7, scope: !23)
!31 = !DILocation(line: 21, column: 3, scope: !23)
!32 = !DILocation(line: 21, column: 10, scope: !23)
!33 = !DILocation(line: 21, column: 23, scope: !23)
!34 = !DILocation(line: 21, column: 14, scope: !23)
!35 = !DILocation(line: 21, column: 12, scope: !23)
!36 = !DILocation(line: 21, column: 29, scope: !23)
!37 = distinct !{!37, !31, !36}
!38 = !DILocation(line: 22, column: 16, scope: !39)
!39 = distinct !DILexicalBlock(scope: !23, file: !3, line: 22, column: 7)
!40 = !DILocation(line: 22, column: 7, scope: !39)
!41 = !DILocation(line: 22, column: 19, scope: !39)
!42 = !DILocation(line: 22, column: 7, scope: !23)
!43 = !DILocation(line: 23, column: 9, scope: !44)
!44 = distinct !DILexicalBlock(scope: !39, file: !3, line: 23, column: 9)
!45 = !DILocation(line: 23, column: 23, scope: !44)
!46 = !DILocation(line: 23, column: 14, scope: !44)
!47 = !DILocation(line: 23, column: 11, scope: !44)
!48 = !DILocation(line: 23, column: 9, scope: !39)
!49 = !DILocation(line: 23, column: 27, scope: !44)
!50 = !DILocation(line: 23, column: 24, scope: !44)
!51 = !DILocation(line: 24, column: 3, scope: !23)
!52 = distinct !DISubprogram(name: "main", scope: !3, file: !3, line: 27, type: !53, scopeLine: 28, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !26)
!53 = !DISubroutineType(types: !54)
!54 = !{!8}
!55 = !DILocalVariable(name: "n_addr", scope: !52, file: !3, line: 29, type: !8)
!56 = !DILocation(line: 29, column: 7, scope: !52)
!57 = !DILocalVariable(name: "__retres", scope: !52, file: !3, line: 30, type: !8)
!58 = !DILocation(line: 30, column: 7, scope: !52)
!59 = !DILocation(line: 31, column: 3, scope: !52)
!60 = !DILocation(line: 32, column: 12, scope: !52)
!61 = !DILocation(line: 32, column: 10, scope: !52)
!62 = !DILocation(line: 33, column: 22, scope: !52)
!63 = !DILocation(line: 33, column: 12, scope: !52)
!64 = !DILocation(line: 33, column: 3, scope: !52)
!65 = !DILocation(line: 33, column: 20, scope: !52)
!66 = !DILocation(line: 34, column: 5, scope: !52)
!67 = !DILocation(line: 34, column: 3, scope: !52)
!68 = !DILocation(line: 35, column: 12, scope: !52)
!69 = !DILocation(line: 36, column: 10, scope: !52)
!70 = !DILocation(line: 36, column: 3, scope: !52)
!71 = distinct !DISubprogram(name: "__p2a_arbitrary_p2a_mem0", scope: !3, file: !3, line: 47, type: !20, scopeLine: 48, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2)
!72 = !DILocation(line: 49, column: 3, scope: !71)
!73 = distinct !DISubprogram(name: "p2a_alloc0", scope: !3, file: !3, line: 39, type: !74, scopeLine: 40, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !26)
!74 = !DISubroutineType(types: !75)
!75 = !{!8, !8}
!76 = !DILocalVariable(name: "n", arg: 1, scope: !73, file: !3, line: 39, type: !8)
!77 = !DILocation(line: 39, column: 20, scope: !73)
!78 = !DILocalVariable(name: "r", scope: !73, file: !3, line: 41, type: !8)
!79 = !DILocation(line: 41, column: 7, scope: !73)
!80 = !DILocation(line: 42, column: 7, scope: !73)
!81 = !DILocation(line: 42, column: 5, scope: !73)
!82 = !DILocation(line: 43, column: 20, scope: !73)
!83 = !DILocation(line: 43, column: 17, scope: !73)
!84 = !DILocation(line: 44, column: 10, scope: !73)
!85 = !DILocation(line: 44, column: 3, scope: !73)
