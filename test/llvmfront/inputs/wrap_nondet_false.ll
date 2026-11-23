; ModuleID = 'in/wrap_nondet_false.c'
source_filename = "in/wrap_nondet_false.c"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-pc-linux-gnu"

@.str = private unnamed_addr constant [2 x i8] c"0\00", align 1, !dbg !0
@.str.1 = private unnamed_addr constant [4 x i8] c"t.c\00", align 1, !dbg !7
@.str.2 = private unnamed_addr constant [12 x i8] c"reach_error\00", align 1, !dbg !12

; Function Attrs: noinline nounwind uwtable
define dso_local void @reach_error() #0 !dbg !27 {
  call void @__assert_fail(ptr noundef @.str, ptr noundef @.str.1, i32 noundef 3, ptr noundef @.str.2) #4, !dbg !30
  unreachable, !dbg !30
}

; Function Attrs: nocallback noreturn nounwind
declare void @__assert_fail(ptr noundef, ptr noundef, i32 noundef, ptr noundef) #1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @__p2a_wrap_u32(i32 noundef %0) #0 !dbg !31 {
  %2 = alloca i32, align 4
  store i32 %0, ptr %2, align 4
    #dbg_declare(ptr %2, !36, !DIExpression(), !37)
  %3 = load i32, ptr %2, align 4, !dbg !38
  ret i32 %3, !dbg !39
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @__p2a_wrap_s32(i32 noundef %0) #0 !dbg !40 {
  %2 = alloca i32, align 4
  store i32 %0, ptr %2, align 4
    #dbg_declare(ptr %2, !44, !DIExpression(), !45)
  %3 = load i32, ptr %2, align 4, !dbg !46
  ret i32 %3, !dbg !47
}

; Function Attrs: noinline nounwind uwtable
define dso_local void @__ptr2arr_assume(i32 noundef %0) #0 !dbg !48 {
  %2 = alloca i32, align 4
  store i32 %0, ptr %2, align 4
    #dbg_declare(ptr %2, !51, !DIExpression(), !52)
  %3 = load i32, ptr %2, align 4, !dbg !53
  %4 = icmp ne i32 %3, 0, !dbg !53
  br i1 %4, label %6, label %5, !dbg !55

5:                                                ; preds = %1
  call void @exit(i32 noundef 0) #5, !dbg !56
  unreachable, !dbg !56

6:                                                ; preds = %1
  ret void, !dbg !57
}

; Function Attrs: noreturn
declare void @exit(i32 noundef) #2

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !58 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !61, !DIExpression(), !62)
  %3 = call i32 @__VERIFIER_nondet_uint(), !dbg !63
  store i32 %3, ptr %2, align 4, !dbg !62
  %4 = load i32, ptr %2, align 4, !dbg !64
  %5 = icmp eq i32 %4, -1, !dbg !66
  br i1 %5, label %6, label %14, !dbg !67

6:                                                ; preds = %0
  %7 = load i32, ptr %2, align 4, !dbg !68
  %8 = add i32 %7, 1, !dbg !70
  %9 = call i32 @__p2a_wrap_u32(i32 noundef %8), !dbg !71
  store i32 %9, ptr %2, align 4, !dbg !72
  %10 = load i32, ptr %2, align 4, !dbg !73
  %11 = icmp eq i32 %10, 0, !dbg !75
  br i1 %11, label %12, label %13, !dbg !76

12:                                               ; preds = %6
  call void @reach_error(), !dbg !77
  br label %13, !dbg !77

13:                                               ; preds = %12, %6
  br label %14, !dbg !78

14:                                               ; preds = %13, %0
  ret i32 0, !dbg !79
}

declare i32 @__VERIFIER_nondet_uint() #3

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nocallback noreturn nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #2 = { noreturn "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #4 = { nocallback noreturn nounwind }
attributes #5 = { noreturn }

!llvm.dbg.cu = !{!17}
!llvm.module.flags = !{!19, !20, !21, !22, !23, !24, !25}
!llvm.ident = !{!26}

!0 = !DIGlobalVariableExpression(var: !1, expr: !DIExpression())
!1 = distinct !DIGlobalVariable(scope: null, file: !2, line: 4, type: !3, isLocal: true, isDefinition: true)
!2 = !DIFile(filename: "in/wrap_nondet_false.c", directory: "/s", checksumkind: CSK_MD5, checksum: "6c6f7325298621ef5f599a165f46daba")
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
!17 = distinct !DICompileUnit(language: DW_LANG_C11, file: !2, producer: "Ubuntu clang version 19.1.7 (++20250804090312+cd708029e0b2-1~exp1~20250804210325.79)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, globals: !18, splitDebugInlining: false, nameTableKind: None)
!18 = !{!0, !7, !12}
!19 = !{i32 7, !"Dwarf Version", i32 5}
!20 = !{i32 2, !"Debug Info Version", i32 3}
!21 = !{i32 1, !"wchar_size", i32 4}
!22 = !{i32 8, !"PIC Level", i32 2}
!23 = !{i32 7, !"PIE Level", i32 2}
!24 = !{i32 7, !"uwtable", i32 2}
!25 = !{i32 7, !"frame-pointer", i32 2}
!26 = !{!"Ubuntu clang version 19.1.7 (++20250804090312+cd708029e0b2-1~exp1~20250804210325.79)"}
!27 = distinct !DISubprogram(name: "reach_error", scope: !2, file: !2, line: 4, type: !28, scopeLine: 4, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !17)
!28 = !DISubroutineType(types: !29)
!29 = !{null}
!30 = !DILocation(line: 4, column: 26, scope: !27)
!31 = distinct !DISubprogram(name: "__p2a_wrap_u32", scope: !2, file: !2, line: 7, type: !32, scopeLine: 7, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !17, retainedNodes: !35)
!32 = !DISubroutineType(types: !33)
!33 = !{!34, !34}
!34 = !DIBasicType(name: "unsigned int", size: 32, encoding: DW_ATE_unsigned)
!35 = !{}
!36 = !DILocalVariable(name: "v", arg: 1, scope: !31, file: !2, line: 7, type: !34)
!37 = !DILocation(line: 7, column: 42, scope: !31)
!38 = !DILocation(line: 7, column: 54, scope: !31)
!39 = !DILocation(line: 7, column: 47, scope: !31)
!40 = distinct !DISubprogram(name: "__p2a_wrap_s32", scope: !2, file: !2, line: 8, type: !41, scopeLine: 8, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !17, retainedNodes: !35)
!41 = !DISubroutineType(types: !42)
!42 = !{!43, !43}
!43 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!44 = !DILocalVariable(name: "v", arg: 1, scope: !40, file: !2, line: 8, type: !43)
!45 = !DILocation(line: 8, column: 24, scope: !40)
!46 = !DILocation(line: 8, column: 36, scope: !40)
!47 = !DILocation(line: 8, column: 29, scope: !40)
!48 = distinct !DISubprogram(name: "__ptr2arr_assume", scope: !2, file: !2, line: 9, type: !49, scopeLine: 9, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !17, retainedNodes: !35)
!49 = !DISubroutineType(types: !50)
!50 = !{null, !43}
!51 = !DILocalVariable(name: "c", arg: 1, scope: !48, file: !2, line: 9, type: !43)
!52 = !DILocation(line: 9, column: 27, scope: !48)
!53 = !DILocation(line: 9, column: 37, scope: !54)
!54 = distinct !DILexicalBlock(scope: !48, file: !2, line: 9, column: 36)
!55 = !DILocation(line: 9, column: 36, scope: !48)
!56 = !DILocation(line: 9, column: 40, scope: !54)
!57 = !DILocation(line: 9, column: 49, scope: !48)
!58 = distinct !DISubprogram(name: "main", scope: !2, file: !2, line: 10, type: !59, scopeLine: 10, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !17, retainedNodes: !35)
!59 = !DISubroutineType(types: !60)
!60 = !{!43}
!61 = !DILocalVariable(name: "u", scope: !58, file: !2, line: 10, type: !34)
!62 = !DILocation(line: 10, column: 31, scope: !58)
!63 = !DILocation(line: 10, column: 35, scope: !58)
!64 = !DILocation(line: 10, column: 65, scope: !65)
!65 = distinct !DILexicalBlock(scope: !58, file: !2, line: 10, column: 65)
!66 = !DILocation(line: 10, column: 67, scope: !65)
!67 = !DILocation(line: 10, column: 65, scope: !58)
!68 = !DILocation(line: 10, column: 104, scope: !69)
!69 = distinct !DILexicalBlock(scope: !65, file: !2, line: 10, column: 83)
!70 = !DILocation(line: 10, column: 106, scope: !69)
!71 = !DILocation(line: 10, column: 89, scope: !69)
!72 = !DILocation(line: 10, column: 87, scope: !69)
!73 = !DILocation(line: 10, column: 117, scope: !74)
!74 = distinct !DILexicalBlock(scope: !69, file: !2, line: 10, column: 117)
!75 = !DILocation(line: 10, column: 119, scope: !74)
!76 = !DILocation(line: 10, column: 117, scope: !69)
!77 = !DILocation(line: 10, column: 126, scope: !74)
!78 = !DILocation(line: 10, column: 141, scope: !69)
!79 = !DILocation(line: 10, column: 143, scope: !58)
