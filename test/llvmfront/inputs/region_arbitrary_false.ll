; ModuleID = 'in/arbitrary_false.c'
source_filename = "in/arbitrary_false.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

@.str = private unnamed_addr constant [2 x i8] c"0\00", align 1, !dbg !0
@.str.1 = private unnamed_addr constant [4 x i8] c"t.c\00", align 1, !dbg !7
@.str.2 = private unnamed_addr constant [12 x i8] c"reach_error\00", align 1, !dbg !12
@p2a_mem0 = dso_local global [4 x i32] zeroinitializer, align 16, !dbg !17

; Function Attrs: noinline nounwind uwtable
define dso_local void @reach_error() #0 !dbg !31 {
  call void @__assert_fail(ptr noundef @.str, ptr noundef @.str.1, i32 noundef 3, ptr noundef @.str.2) #3, !dbg !34
  unreachable, !dbg !34
}

; Function Attrs: nocallback noreturn nounwind
declare void @__assert_fail(ptr noundef, ptr noundef, i32 noundef, ptr noundef) #1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @__p2a_wrap_u32(i32 noundef %0) #0 !dbg !35 {
  %2 = alloca i32, align 4
  store i32 %0, ptr %2, align 4
    #dbg_declare(ptr %2, !40, !DIExpression(), !41)
  %3 = load i32, ptr %2, align 4, !dbg !42
  ret i32 %3, !dbg !43
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @__p2a_wrap_s32(i32 noundef %0) #0 !dbg !44 {
  %2 = alloca i32, align 4
  store i32 %0, ptr %2, align 4
    #dbg_declare(ptr %2, !47, !DIExpression(), !48)
  %3 = load i32, ptr %2, align 4, !dbg !49
  ret i32 %3, !dbg !50
}

; Function Attrs: noinline nounwind uwtable
define dso_local void @__ptr2arr_assume(i32 noundef %0) #0 !dbg !51 {
  %2 = alloca i32, align 4
  store i32 %0, ptr %2, align 4
    #dbg_declare(ptr %2, !54, !DIExpression(), !55)
  %3 = load i32, ptr %2, align 4, !dbg !56
  %4 = icmp ne i32 %3, 0, !dbg !56
  br i1 %4, label %6, label %5, !dbg !58

5:                                                ; preds = %1
  call void @exit(i32 noundef 0) #4, !dbg !59
  unreachable, !dbg !59

6:                                                ; preds = %1
  ret void, !dbg !60
}

; Function Attrs: noreturn
declare void @exit(i32 noundef) #2

; Function Attrs: noinline nounwind uwtable
define dso_local void @__p2a_arbitrary_p2a_mem0() #0 !dbg !61 {
  ret void, !dbg !62
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !63 {
  %1 = alloca i32, align 4
  store i32 0, ptr %1, align 4
  call void @__p2a_arbitrary_p2a_mem0(), !dbg !66
  %2 = load i32, ptr getelementptr inbounds ([4 x i32], ptr @p2a_mem0, i64 0, i64 1), align 4, !dbg !67
  %3 = icmp eq i32 %2, 0, !dbg !69
  br i1 %3, label %4, label %5, !dbg !70

4:                                                ; preds = %0
  call void @reach_error(), !dbg !71
  br label %5, !dbg !71

5:                                                ; preds = %4, %0
  ret i32 0, !dbg !72
}

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nocallback noreturn nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { noreturn "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { nocallback noreturn nounwind }
attributes #4 = { noreturn }

!llvm.dbg.cu = !{!19}
!llvm.module.flags = !{!23, !24, !25, !26, !27, !28, !29}
!llvm.ident = !{!30}

!0 = !DIGlobalVariableExpression(var: !1, expr: !DIExpression())
!1 = distinct !DIGlobalVariable(scope: null, file: !2, line: 4, type: !3, isLocal: true, isDefinition: true)
!2 = !DIFile(filename: "in/arbitrary_false.c", directory: "/s", checksumkind: CSK_MD5, checksum: "4cc5c2483b1f67bfe37bb2583731bff0")
!3 = !DICompositeType(tag: DW_TAG_array_type, baseType: !4, size: 16, elements: !5)
!4 = !DIBasicType(name: "char", size: 8, encoding: DW_ATE_signed_char)
!5 = !{!6}
!6 = !DISubrange(count: 2)
!7 = !DIGlobalVariableExpression(var: !8, expr: !DIExpression())
!8 = distinct !DIGlobalVariable(scope: null, file: !2, line: 4, type: !9, isLocal: true, isDefinition: true)
!9 = !DICompositeType(tag: DW_TAG_array_type, baseType: !4, size: 32, elements: !10)
!10 = !{!11}
!11 = !DISubrange(count: 4)
!12 = !DIGlobalVariableExpression(var: !13, expr: !DIExpression())
!13 = distinct !DIGlobalVariable(scope: null, file: !2, line: 4, type: !14, isLocal: true, isDefinition: true)
!14 = !DICompositeType(tag: DW_TAG_array_type, baseType: !4, size: 96, elements: !15)
!15 = !{!16}
!16 = !DISubrange(count: 12)
!17 = !DIGlobalVariableExpression(var: !18, expr: !DIExpression())
!18 = distinct !DIGlobalVariable(name: "p2a_mem0", scope: !19, file: !2, line: 10, type: !21, isLocal: false, isDefinition: true)
!19 = distinct !DICompileUnit(language: DW_LANG_C11, file: !2, producer: "Ubuntu clang version 19.1.7 (++20250804090312+cd708029e0b2-1~exp1~20250804210325.79)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, globals: !20, splitDebugInlining: false, nameTableKind: None)
!20 = !{!0, !7, !12, !17}
!21 = !DICompositeType(tag: DW_TAG_array_type, baseType: !22, size: 128, elements: !10)
!22 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!23 = !{i32 7, !"Dwarf Version", i32 5}
!24 = !{i32 2, !"Debug Info Version", i32 3}
!25 = !{i32 1, !"wchar_size", i32 4}
!26 = !{i32 8, !"PIC Level", i32 2}
!27 = !{i32 7, !"PIE Level", i32 2}
!28 = !{i32 7, !"uwtable", i32 2}
!29 = !{i32 7, !"frame-pointer", i32 2}
!30 = !{!"Ubuntu clang version 19.1.7 (++20250804090312+cd708029e0b2-1~exp1~20250804210325.79)"}
!31 = distinct !DISubprogram(name: "reach_error", scope: !2, file: !2, line: 4, type: !32, scopeLine: 4, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !19)
!32 = !DISubroutineType(types: !33)
!33 = !{null}
!34 = !DILocation(line: 4, column: 26, scope: !31)
!35 = distinct !DISubprogram(name: "__p2a_wrap_u32", scope: !2, file: !2, line: 7, type: !36, scopeLine: 7, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !19, retainedNodes: !39)
!36 = !DISubroutineType(types: !37)
!37 = !{!38, !38}
!38 = !DIBasicType(name: "unsigned int", size: 32, encoding: DW_ATE_unsigned)
!39 = !{}
!40 = !DILocalVariable(name: "v", arg: 1, scope: !35, file: !2, line: 7, type: !38)
!41 = !DILocation(line: 7, column: 42, scope: !35)
!42 = !DILocation(line: 7, column: 54, scope: !35)
!43 = !DILocation(line: 7, column: 47, scope: !35)
!44 = distinct !DISubprogram(name: "__p2a_wrap_s32", scope: !2, file: !2, line: 8, type: !45, scopeLine: 8, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !19, retainedNodes: !39)
!45 = !DISubroutineType(types: !46)
!46 = !{!22, !22}
!47 = !DILocalVariable(name: "v", arg: 1, scope: !44, file: !2, line: 8, type: !22)
!48 = !DILocation(line: 8, column: 24, scope: !44)
!49 = !DILocation(line: 8, column: 36, scope: !44)
!50 = !DILocation(line: 8, column: 29, scope: !44)
!51 = distinct !DISubprogram(name: "__ptr2arr_assume", scope: !2, file: !2, line: 9, type: !52, scopeLine: 9, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !19, retainedNodes: !39)
!52 = !DISubroutineType(types: !53)
!53 = !{null, !22}
!54 = !DILocalVariable(name: "c", arg: 1, scope: !51, file: !2, line: 9, type: !22)
!55 = !DILocation(line: 9, column: 27, scope: !51)
!56 = !DILocation(line: 9, column: 37, scope: !57)
!57 = distinct !DILexicalBlock(scope: !51, file: !2, line: 9, column: 36)
!58 = !DILocation(line: 9, column: 36, scope: !51)
!59 = !DILocation(line: 9, column: 40, scope: !57)
!60 = !DILocation(line: 9, column: 49, scope: !51)
!61 = distinct !DISubprogram(name: "__p2a_arbitrary_p2a_mem0", scope: !2, file: !2, line: 10, type: !32, scopeLine: 10, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !19)
!62 = !DILocation(line: 10, column: 55, scope: !61)
!63 = distinct !DISubprogram(name: "main", scope: !2, file: !2, line: 10, type: !64, scopeLine: 10, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !19)
!64 = !DISubroutineType(types: !65)
!65 = !{!22}
!66 = !DILocation(line: 10, column: 74, scope: !63)
!67 = !DILocation(line: 10, column: 106, scope: !68)
!68 = distinct !DILexicalBlock(scope: !63, file: !2, line: 10, column: 106)
!69 = !DILocation(line: 10, column: 118, scope: !68)
!70 = !DILocation(line: 10, column: 106, scope: !63)
!71 = !DILocation(line: 10, column: 124, scope: !68)
!72 = !DILocation(line: 10, column: 139, scope: !63)
