; ModuleID = 'fcin/malloc_read_false_fc.c'
source_filename = "fcin/malloc_read_false_fc.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

@p2a_mem0_free = dso_local global i32 1, align 4, !dbg !0
@.str = private unnamed_addr constant [2 x i8] c"0\00", align 1, !dbg !10
@.str.1 = private unnamed_addr constant [4 x i8] c"m.c\00", align 1, !dbg !16
@.str.2 = private unnamed_addr constant [12 x i8] c"reach_error\00", align 1, !dbg !21
@p2a_mem0 = dso_local global [100000 x i32] zeroinitializer, align 16, !dbg !26

; Function Attrs: noinline nounwind uwtable
define dso_local void @reach_error() #0 !dbg !39 {
  call void @__assert_fail(ptr noundef @.str, ptr noundef @.str.1, i32 noundef 3, ptr noundef @.str.2) #2, !dbg !42
  unreachable, !dbg !42
}

; Function Attrs: nocallback noreturn nounwind
declare void @__assert_fail(ptr noundef, ptr noundef, i32 noundef, ptr noundef) #1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !43 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !47, !DIExpression(), !48)
  call void @__p2a_arbitrary_p2a_mem0(), !dbg !49
    #dbg_declare(ptr %3, !50, !DIExpression(), !51)
  %4 = call i32 @p2a_alloc0(i32 noundef 1), !dbg !52
  store i32 %4, ptr %3, align 4, !dbg !51
  %5 = load i32, ptr %3, align 4, !dbg !53
  %6 = sext i32 %5 to i64, !dbg !55
  %7 = getelementptr inbounds [100000 x i32], ptr @p2a_mem0, i64 0, i64 %6, !dbg !55
  %8 = load i32, ptr %7, align 4, !dbg !55
  %9 = icmp eq i32 %8, 0, !dbg !56
  br i1 %9, label %10, label %11, !dbg !57

10:                                               ; preds = %0
  call void @reach_error(), !dbg !58
  br label %11, !dbg !58

11:                                               ; preds = %10, %0
  store i32 0, ptr %2, align 4, !dbg !59
  %12 = load i32, ptr %2, align 4, !dbg !60
  ret i32 %12, !dbg !61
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
attributes #1 = { nocallback noreturn nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { nocallback noreturn nounwind }

!llvm.dbg.cu = !{!2}
!llvm.module.flags = !{!31, !32, !33, !34, !35, !36, !37}
!llvm.ident = !{!38}

!0 = !DIGlobalVariableExpression(var: !1, expr: !DIExpression())
!1 = distinct !DIGlobalVariable(name: "p2a_mem0_free", scope: !2, file: !3, line: 11, type: !6, isLocal: false, isDefinition: true)
!2 = distinct !DICompileUnit(language: DW_LANG_C11, file: !3, producer: "Ubuntu clang version 19.1.7 (++20250804090312+cd708029e0b2-1~exp1~20250804210325.79)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, retainedTypes: !4, globals: !9, splitDebugInlining: false, nameTableKind: None)
!3 = !DIFile(filename: "fcin/malloc_read_false_fc.c", directory: "/s", checksumkind: CSK_MD5, checksum: "432112fccf545cedafd4c91948ba44d4")
!4 = !{!5, !6, !7}
!5 = !DIBasicType(name: "unsigned int", size: 32, encoding: DW_ATE_unsigned)
!6 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!7 = !DIDerivedType(tag: DW_TAG_typedef, name: "size_t", file: !3, line: 2, baseType: !8)
!8 = !DIBasicType(name: "unsigned long", size: 64, encoding: DW_ATE_unsigned)
!9 = !{!0, !10, !16, !21, !26}
!10 = !DIGlobalVariableExpression(var: !11, expr: !DIExpression())
!11 = distinct !DIGlobalVariable(scope: null, file: !3, line: 18, type: !12, isLocal: true, isDefinition: true)
!12 = !DICompositeType(tag: DW_TAG_array_type, baseType: !13, size: 16, elements: !14)
!13 = !DIBasicType(name: "char", size: 8, encoding: DW_ATE_signed_char)
!14 = !{!15}
!15 = !DISubrange(count: 2)
!16 = !DIGlobalVariableExpression(var: !17, expr: !DIExpression())
!17 = distinct !DIGlobalVariable(scope: null, file: !3, line: 18, type: !18, isLocal: true, isDefinition: true)
!18 = !DICompositeType(tag: DW_TAG_array_type, baseType: !13, size: 32, elements: !19)
!19 = !{!20}
!20 = !DISubrange(count: 4)
!21 = !DIGlobalVariableExpression(var: !22, expr: !DIExpression())
!22 = distinct !DIGlobalVariable(scope: null, file: !3, line: 18, type: !23, isLocal: true, isDefinition: true)
!23 = !DICompositeType(tag: DW_TAG_array_type, baseType: !13, size: 96, elements: !24)
!24 = !{!25}
!25 = !DISubrange(count: 12)
!26 = !DIGlobalVariableExpression(var: !27, expr: !DIExpression())
!27 = distinct !DIGlobalVariable(name: "p2a_mem0", scope: !2, file: !3, line: 10, type: !28, isLocal: false, isDefinition: true)
!28 = !DICompositeType(tag: DW_TAG_array_type, baseType: !6, size: 3200000, elements: !29)
!29 = !{!30}
!30 = !DISubrange(count: 100000)
!31 = !{i32 7, !"Dwarf Version", i32 5}
!32 = !{i32 2, !"Debug Info Version", i32 3}
!33 = !{i32 1, !"wchar_size", i32 4}
!34 = !{i32 8, !"PIC Level", i32 2}
!35 = !{i32 7, !"PIE Level", i32 2}
!36 = !{i32 7, !"uwtable", i32 2}
!37 = !{i32 7, !"frame-pointer", i32 2}
!38 = !{!"Ubuntu clang version 19.1.7 (++20250804090312+cd708029e0b2-1~exp1~20250804210325.79)"}
!39 = distinct !DISubprogram(name: "reach_error", scope: !3, file: !3, line: 16, type: !40, scopeLine: 17, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2)
!40 = !DISubroutineType(types: !41)
!41 = !{null}
!42 = !DILocation(line: 18, column: 3, scope: !39)
!43 = distinct !DISubprogram(name: "main", scope: !3, file: !3, line: 22, type: !44, scopeLine: 23, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !46)
!44 = !DISubroutineType(types: !45)
!45 = !{!6}
!46 = !{}
!47 = !DILocalVariable(name: "__retres", scope: !43, file: !3, line: 24, type: !6)
!48 = !DILocation(line: 24, column: 7, scope: !43)
!49 = !DILocation(line: 25, column: 3, scope: !43)
!50 = !DILocalVariable(name: "p", scope: !43, file: !3, line: 26, type: !6)
!51 = !DILocation(line: 26, column: 7, scope: !43)
!52 = !DILocation(line: 27, column: 5, scope: !43)
!53 = !DILocation(line: 28, column: 16, scope: !54)
!54 = distinct !DILexicalBlock(scope: !43, file: !3, line: 28, column: 7)
!55 = !DILocation(line: 28, column: 7, scope: !54)
!56 = !DILocation(line: 28, column: 19, scope: !54)
!57 = !DILocation(line: 28, column: 7, scope: !43)
!58 = !DILocation(line: 28, column: 25, scope: !54)
!59 = !DILocation(line: 29, column: 12, scope: !43)
!60 = !DILocation(line: 30, column: 10, scope: !43)
!61 = !DILocation(line: 30, column: 3, scope: !43)
!62 = distinct !DISubprogram(name: "__p2a_arbitrary_p2a_mem0", scope: !3, file: !3, line: 41, type: !40, scopeLine: 42, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2)
!63 = !DILocation(line: 43, column: 3, scope: !62)
!64 = distinct !DISubprogram(name: "p2a_alloc0", scope: !3, file: !3, line: 33, type: !65, scopeLine: 34, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !46)
!65 = !DISubroutineType(types: !66)
!66 = !{!6, !6}
!67 = !DILocalVariable(name: "n", arg: 1, scope: !64, file: !3, line: 33, type: !6)
!68 = !DILocation(line: 33, column: 20, scope: !64)
!69 = !DILocalVariable(name: "r", scope: !64, file: !3, line: 35, type: !6)
!70 = !DILocation(line: 35, column: 7, scope: !64)
!71 = !DILocation(line: 36, column: 7, scope: !64)
!72 = !DILocation(line: 36, column: 5, scope: !64)
!73 = !DILocation(line: 37, column: 20, scope: !64)
!74 = !DILocation(line: 37, column: 17, scope: !64)
!75 = !DILocation(line: 38, column: 10, scope: !64)
!76 = !DILocation(line: 38, column: 3, scope: !64)
