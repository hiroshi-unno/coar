; ModuleID = 'in/wrap_signed_true.c'
source_filename = "in/wrap_signed_true.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

@.str = private unnamed_addr constant [2 x i8] c"0\00", align 1, !dbg !0
@.str.1 = private unnamed_addr constant [4 x i8] c"t.c\00", align 1, !dbg !7
@.str.2 = private unnamed_addr constant [12 x i8] c"reach_error\00", align 1, !dbg !12

; Function Attrs: noinline nounwind uwtable
define dso_local void @reach_error() #0 !dbg !29 {
  call void @__assert_fail(ptr noundef @.str, ptr noundef @.str.1, i32 noundef 3, ptr noundef @.str.2) #3, !dbg !32
  unreachable, !dbg !32
}

; Function Attrs: nocallback noreturn nounwind
declare void @__assert_fail(ptr noundef, ptr noundef, i32 noundef, ptr noundef) #1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @__p2a_wrap_u32(i32 noundef %0) #0 !dbg !33 {
  %2 = alloca i32, align 4
  store i32 %0, ptr %2, align 4
    #dbg_declare(ptr %2, !38, !DIExpression(), !39)
  %3 = load i32, ptr %2, align 4, !dbg !40
  ret i32 %3, !dbg !41
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @__p2a_wrap_s32(i32 noundef %0) #0 !dbg !42 {
  %2 = alloca i32, align 4
  store i32 %0, ptr %2, align 4
    #dbg_declare(ptr %2, !45, !DIExpression(), !46)
  %3 = load i32, ptr %2, align 4, !dbg !47
  ret i32 %3, !dbg !48
}

; Function Attrs: noinline nounwind uwtable
define dso_local void @__ptr2arr_assume(i32 noundef %0) #0 !dbg !49 {
  %2 = alloca i32, align 4
  store i32 %0, ptr %2, align 4
    #dbg_declare(ptr %2, !52, !DIExpression(), !53)
  %3 = load i32, ptr %2, align 4, !dbg !54
  %4 = icmp ne i32 %3, 0, !dbg !54
  br i1 %4, label %6, label %5, !dbg !56

5:                                                ; preds = %1
  call void @exit(i32 noundef 0) #4, !dbg !57
  unreachable, !dbg !57

6:                                                ; preds = %1
  ret void, !dbg !58
}

; Function Attrs: noreturn
declare void @exit(i32 noundef) #2

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !59 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !61, !DIExpression(), !62)
  store i32 -1, ptr %2, align 4, !dbg !62
    #dbg_declare(ptr %3, !63, !DIExpression(), !64)
  %4 = load i32, ptr %2, align 4, !dbg !65
  %5 = call i32 @__p2a_wrap_s32(i32 noundef %4), !dbg !66
  store i32 %5, ptr %3, align 4, !dbg !64
  %6 = load i32, ptr %3, align 4, !dbg !67
  %7 = icmp ne i32 %6, -1, !dbg !69
  br i1 %7, label %8, label %9, !dbg !70

8:                                                ; preds = %0
  call void @reach_error(), !dbg !71
  br label %9, !dbg !71

9:                                                ; preds = %8, %0
  ret i32 0, !dbg !72
}

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nocallback noreturn nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { noreturn "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { nocallback noreturn nounwind }
attributes #4 = { noreturn }

!llvm.dbg.cu = !{!17}
!llvm.module.flags = !{!21, !22, !23, !24, !25, !26, !27}
!llvm.ident = !{!28}

!0 = !DIGlobalVariableExpression(var: !1, expr: !DIExpression())
!1 = distinct !DIGlobalVariable(scope: null, file: !2, line: 4, type: !3, isLocal: true, isDefinition: true)
!2 = !DIFile(filename: "in/wrap_signed_true.c", directory: "/s", checksumkind: CSK_MD5, checksum: "ba17d4701850482aac1b58b494e18149")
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
!17 = distinct !DICompileUnit(language: DW_LANG_C11, file: !2, producer: "Ubuntu clang version 19.1.7 (++20250804090312+cd708029e0b2-1~exp1~20250804210325.79)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, retainedTypes: !18, globals: !20, splitDebugInlining: false, nameTableKind: None)
!18 = !{!19}
!19 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!20 = !{!0, !7, !12}
!21 = !{i32 7, !"Dwarf Version", i32 5}
!22 = !{i32 2, !"Debug Info Version", i32 3}
!23 = !{i32 1, !"wchar_size", i32 4}
!24 = !{i32 8, !"PIC Level", i32 2}
!25 = !{i32 7, !"PIE Level", i32 2}
!26 = !{i32 7, !"uwtable", i32 2}
!27 = !{i32 7, !"frame-pointer", i32 2}
!28 = !{!"Ubuntu clang version 19.1.7 (++20250804090312+cd708029e0b2-1~exp1~20250804210325.79)"}
!29 = distinct !DISubprogram(name: "reach_error", scope: !2, file: !2, line: 4, type: !30, scopeLine: 4, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !17)
!30 = !DISubroutineType(types: !31)
!31 = !{null}
!32 = !DILocation(line: 4, column: 26, scope: !29)
!33 = distinct !DISubprogram(name: "__p2a_wrap_u32", scope: !2, file: !2, line: 7, type: !34, scopeLine: 7, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !17, retainedNodes: !37)
!34 = !DISubroutineType(types: !35)
!35 = !{!36, !36}
!36 = !DIBasicType(name: "unsigned int", size: 32, encoding: DW_ATE_unsigned)
!37 = !{}
!38 = !DILocalVariable(name: "v", arg: 1, scope: !33, file: !2, line: 7, type: !36)
!39 = !DILocation(line: 7, column: 42, scope: !33)
!40 = !DILocation(line: 7, column: 54, scope: !33)
!41 = !DILocation(line: 7, column: 47, scope: !33)
!42 = distinct !DISubprogram(name: "__p2a_wrap_s32", scope: !2, file: !2, line: 8, type: !43, scopeLine: 8, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !17, retainedNodes: !37)
!43 = !DISubroutineType(types: !44)
!44 = !{!19, !19}
!45 = !DILocalVariable(name: "v", arg: 1, scope: !42, file: !2, line: 8, type: !19)
!46 = !DILocation(line: 8, column: 24, scope: !42)
!47 = !DILocation(line: 8, column: 36, scope: !42)
!48 = !DILocation(line: 8, column: 29, scope: !42)
!49 = distinct !DISubprogram(name: "__ptr2arr_assume", scope: !2, file: !2, line: 9, type: !50, scopeLine: 9, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !17, retainedNodes: !37)
!50 = !DISubroutineType(types: !51)
!51 = !{null, !19}
!52 = !DILocalVariable(name: "c", arg: 1, scope: !49, file: !2, line: 9, type: !19)
!53 = !DILocation(line: 9, column: 27, scope: !49)
!54 = !DILocation(line: 9, column: 37, scope: !55)
!55 = distinct !DILexicalBlock(scope: !49, file: !2, line: 9, column: 36)
!56 = !DILocation(line: 9, column: 36, scope: !49)
!57 = !DILocation(line: 9, column: 40, scope: !55)
!58 = !DILocation(line: 9, column: 49, scope: !49)
!59 = distinct !DISubprogram(name: "main", scope: !2, file: !2, line: 10, type: !60, scopeLine: 10, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !17, retainedNodes: !37)
!60 = !DISubroutineType(types: !18)
!61 = !DILocalVariable(name: "u", scope: !59, file: !2, line: 10, type: !36)
!62 = !DILocation(line: 10, column: 31, scope: !59)
!63 = !DILocalVariable(name: "y", scope: !59, file: !2, line: 10, type: !19)
!64 = !DILocation(line: 10, column: 52, scope: !59)
!65 = !DILocation(line: 10, column: 76, scope: !59)
!66 = !DILocation(line: 10, column: 56, scope: !59)
!67 = !DILocation(line: 10, column: 84, scope: !68)
!68 = distinct !DILexicalBlock(scope: !59, file: !2, line: 10, column: 84)
!69 = !DILocation(line: 10, column: 86, scope: !68)
!70 = !DILocation(line: 10, column: 84, scope: !59)
!71 = !DILocation(line: 10, column: 93, scope: !68)
!72 = !DILocation(line: 10, column: 108, scope: !59)
